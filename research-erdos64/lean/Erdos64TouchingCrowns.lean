import Erdos64LongFive

/-! A single contact between two crowns cannot occupy two vertices of one ordinary triangle. -/
namespace Erdos64TouchingCrowns
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64PentagonPolygons Erdos64TriangleRouting Erdos64CrownMatching
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Positions 0..4 follow the pure five-ring from the distant turn. Positions
5,6 complete the ordinary triangle with the marked position 2. -/
structure Frame (L : Layout Q G) where
  q : Fin 7 ↪ P L
  za : L.J.Adj (q 0) (q 1)
  ax : L.J.Adj (q 1) (q 2)
  xc : L.J.Adj (q 2) (q 3)
  cb : L.J.Adj (q 3) (q 4)
  bz : L.J.Adj (q 4) (q 0)
  xy : L.J.Adj (q 2) (q 5)
  yt : L.J.Adj (q 5) (q 6)
  tx : L.J.Adj (q 6) (q 2)
  a : turnAt L (q 0) (q 1) (q 2)=.adjacent
  c : turnAt L (q 2) (q 3) (q 4)=.adjacent
  b : turnAt L (q 3) (q 4) (q 0)=.adjacent
  y : turnAt L (q 2) (q 5) (q 6)=.adjacent
  t : turnAt L (q 2) (q 6) (q 5)=.adjacent

namespace Frame
variable (H : Frame L)

theorem nodes (indices : List (Fin 7)) (extra : List (P L)) (ni : indices.Nodup) (ne : extra.Nodup)
    (apart : ∀ p∈extra,p∉Set.range H.q) : (indices.map H.q++extra).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨ni.map H.q.injective,ne,?_⟩
  rintro _ m ex;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact apart _ ex ⟨i,rfl⟩

private theorem certify {m n : ℕ} (C : Polygon L m) (indices : List (Fin (m+1))) (nd : indices.Nodup)
    (size : indices.length=n) (marks : ∀ i∈indices,C.turn L i=.adjacent) :
    n ≤ count (C.turn L) .adjacent := by
  classical
  have sub : indices.toFinset⊆Finset.univ.filter (fun i => C.turn L i=.adjacent) := by
    intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,marks _ (List.mem_toFinset.mp hi)⟩
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,size] at h;exact h

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no8 no16 in
theorem no_direct : ¬L.J.Adj (H.q 5) (H.q 0) := by
  intro yz
  exact H.q.injective.ne (by decide : (1:Fin 7)≠5)
    (square_free L cubic no8 no16 (H.q.injective.ne (by decide : (0:Fin 7)≠2)) H.za H.ax.symm yz.symm H.xy)

include cubic no4 no8 no16 in
theorem no_two {u : P L} (fresh : u∉Set.range H.q) (yu : L.J.Adj (H.q 5) u) (uz : L.J.Adj u (H.q 0)) : False := by
  let l := ([0,1,2,6,5] : List (Fin 7)).map H.q++[u]
  have nd : l.Nodup := H.nodes _ _ (by decide) (by simp) (by simpa using fresh)
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let C : Polygon L 5 := ⟨q,by
    intro i;fin_cases i;exacts [H.za,H.ax,H.tx.symm,H.yt.symm,yu,uz]⟩
  have ac : 2 ≤ count (C.turn L) .adjacent := certify C [1,3] (by decide) rfl (by
    intro i hi;rcases (show i=1 ∨ i=3 by simpa using hi) with rfl|rfl;exacts [H.a,H.t])
  have csz := C.counts L
  have first : turnAt L (H.q 6) (H.q 5) u=.adjacent :=
    Polygon.six_rigid L (D:=C) cubic no4 no8 no16 (by omega) 4
  let l' := ([0,4,3,2,5] : List (Fin 7)).map H.q++[u]
  have nd' : l'.Nodup := H.nodes _ _ (by decide) (by simp) (by simpa using fresh)
  let q' : Fin 6 ↪ P L := ⟨l'.get,nd'.injective_get⟩
  let D : Polygon L 5 := ⟨q',by
    intro i;fin_cases i;exacts [H.bz.symm,H.cb.symm,H.xc.symm,H.xy,yu,uz]⟩
  have ad : 2 ≤ count (D.turn L) .adjacent := certify D [1,2] (by decide) rfl (by
    intro i hi;rcases (show i=1 ∨ i=2 by simpa using hi) with rfl|rfl
    exacts [(turn_symm _ _ _).trans H.b,(turn_symm _ _ _).trans H.c])
  have dsz := D.counts L
  have second : turnAt L (H.q 2) (H.q 5) u=.adjacent :=
    Polygon.six_rigid L (D:=D) cubic no4 no8 no16 (by omega) 4
  exact (Erdos64ResetWalk.parallel_pair _ _ (portTo L (H.q 5) u) H.y).elim (fun h => h second) (fun h => h first)

include cubic no4 no8 no16 no32 in
theorem no_three {u v : P L} (fu : u∉Set.range H.q) (fv : v∉Set.range H.q) (uv : L.J.Adj u v)
    (yu : L.J.Adj (H.q 5) u) (vz : L.J.Adj v (H.q 0))
    (near : turnAt L (H.q 5) u v=.adjacent ∨ turnAt L u v (H.q 0)=.adjacent) : False := by
  let l := ([0,4,3,2,6,5] : List (Fin 7)).map H.q++[u,v]
  have nd : l.Nodup := H.nodes _ _ (by decide) (by simp [uv.ne]) (by simpa using And.intro fu fv)
  let q : Fin 8 ↪ P L := ⟨l.get,nd.injective_get⟩
  let C : Polygon L 7 := ⟨q,by
    intro i;fin_cases i;exacts [H.bz.symm,H.cb.symm,H.xc.symm,H.tx.symm,H.yt.symm,yu,uv,vz]⟩
  have known : C.turn L 1=.adjacent ∧ C.turn L 2=.adjacent ∧ C.turn L 4=.adjacent :=
    ⟨(turn_symm _ _ _).trans H.b,(turn_symm _ _ _).trans H.c,H.t⟩
  have mark : ∃ k : Fin 8,(k=6 ∨ k=7) ∧ C.turn L k=.adjacent := near.elim (fun h => ⟨6,.inl rfl,h⟩) (fun h => ⟨7,.inr rfl,h⟩)
  obtain ⟨k,where',ok⟩ := mark
  have ac : 4 ≤ count (C.turn L) .adjacent := certify C [1,2,4,k] (by rcases where' with rfl|rfl <;> decide) rfl (by
    intro i hi;rcases (show i=1 ∨ i=2 ∨ i=4 ∨ i=k by simpa using hi) with rfl|rfl|rfl|rfl
    exacts [known.1,known.2.1,known.2.2,ok])
  have sz := C.counts L
  exact Polygon.no_eight L (D:=C) cubic no4 no8 no16 no32 (by omega)

end Frame
private def reversed (F : Five (L:=L)) : Five (L:=L) where
  q := ⟨fun i => F.q (-i),fun _ _ h => neg_injective (F.q.injective h)⟩
  edge i := by
    change L.J.Adj (F.q (-i)) (F.q (-(i+1)))
    rw [show -(i+1)= -i-1 by abel];exact F.prev L _

private theorem reversal (F : Five (L:=L)) (i : Fin 5) : (reversed F).turn L i=F.turn L (-i) := by
  change turnAt L (F.q (-(i-1))) (F.q (-i)) (F.q (-(i+1)))=_
  rw [show -(i-1)= -i+1 by abel,show -(i+1)= -i-1 by abel]
  exact turn_symm _ _ _

private theorem orient (F : Five (L:=L)) (base : Based F) {x : P L} (marked : x∈(crown F).opposite) :
    ∃ B : Five (L:=L),Based B ∧ B.q 0=F.q 0 ∧ B.q 2=x ∧ Set.range B.q=Set.range F.q := by
  rcases (show x=F.q 2 ∨ x=F.q 3 from marked) with h|h
  · exact ⟨F,base,rfl,h.symm,rfl⟩
  · refine ⟨reversed F,⟨?_,?_⟩,rfl,h.symm,?_⟩
    · rw [reversal,neg_zero];exact base.1
    · intro i ne;rw [reversal];exact base.2 _ (neg_ne_zero.mpr ne)
    · apply Set.Subset.antisymm
      · rintro _ ⟨i,rfl⟩;exact ⟨-i,rfl⟩
      · rintro _ ⟨i,rfl⟩;exact ⟨-i,congrArg F.q (neg_neg i)⟩

private theorem ordinary (T : Triangle L) {x y t : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (tt : t∈T.vertices) (xy : x≠y) (yt : y≠t) (xt : x≠t) : turnAt L x y t=.adjacent := by
  obtain ⟨i,rfl⟩ := tx;obtain ⟨j,rfl⟩ := ty;obtain ⟨k,rfl⟩ := tt
  have classify : ∀ i j k : Fin 3,i≠j → j≠k → i≠k → (i=j-1 ∧ k=j+1) ∨ (i=j+1 ∧ k=j-1) := by decide
  rcases classify i j k (fun e => xy (congrArg T.q e)) (fun e => yt (congrArg T.q e)) (fun e => xt (congrArg T.q e))
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [T.ordinary j,(turn_symm _ _ _).trans (T.ordinary j)]

theorem frame (T : Triangle L) (F : Five (L:=L)) (base : Based F) {x y : P L}
    (marked : x∈(crown F).opposite) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (touch : ∀ u,u∈T.vertices → u∈Set.range F.q → u=x) :
    ∃ H : Frame L,H.q 0=F.q 0 ∧ H.q 2=x ∧ H.q 5=y ∧ Set.range H.q⊆Set.range F.q∪T.vertices := by
  classical
  obtain ⟨K,bk,kz,kx,cover⟩ := orient F base marked
  obtain ⟨t,tt,nt,nyt⟩ := T.third_vertex tx ty
  let front := ([0,1,2,3,4] : List (Fin 5)).map K.q
  let l := front++[y,t]
  have sub (u : P L) (h : u∈front) : u∈Set.range F.q := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;rw [←cover];exact ⟨i,rfl⟩
  have nd : l.Nodup := by
    rw [List.nodup_append'];refine ⟨List.Nodup.map K.q.injective (by decide : ([0,1,2,3,4] : List (Fin 5)).Nodup),
      by simp [Ne.symm nyt],?_⟩
    intro u hu hi;rcases (show u=y ∨ u=t by simpa using hi) with rfl|rfl
    exacts [xy.symm (touch _ ty (sub _ hu)),nt (touch _ tt (sub _ hu))]
  let q : Fin 7 ↪ P L := ⟨l.get,nd.injective_get⟩
  let H : Frame L := ⟨q,K.edge 0,K.edge 1,K.edge 2,K.edge 3,K.edge 4,
    kx ▸ T.adjacent tx ty xy,T.adjacent ty tt nyt.symm,kx ▸ T.adjacent tt tx nt,
    bk.2 1 (by decide),bk.2 3 (by decide),bk.2 4 (by decide),
    kx ▸ ordinary T tx ty tt xy nyt.symm nt.symm,kx ▸ ordinary T tx tt ty nt.symm nyt xy⟩
  refine ⟨H,kz,kx,rfl,?_⟩
  rintro _ ⟨i,rfl⟩
  have m : H.q i∈l := List.get_mem l i
  rcases List.mem_append.mp m with a|b
  · exact .inl (sub _ a)
  · rcases (show H.q i=y ∨ H.q i=t by simpa using b) with h|h
    exacts [.inr (h ▸ ty),.inr (h ▸ tt)]

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no4 no8 no16 in
theorem pure_pure (T : Triangle L) (F D : Five (L:=L)) (base : Based F) {x y : P L}
    (marked : x∈(crown F).opposite) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (touchF : ∀ u,u∈T.vertices → u∈Set.range F.q → u=x)
    (touchD : ∀ u,u∈T.vertices → u∈Set.range D.q → u=y)
    (meet : ∀ u,u∈Set.range F.q → u∈Set.range D.q → u=F.q 0)
    (dy : y∈Set.range D.q) (dz : F.q 0∈Set.range D.q) : False := by
  obtain ⟨H,hz,_,hy,cover⟩ := frame T F base marked tx ty xy touchF
  have sy : H.q 5∈Set.range D.q := hy ▸ dy
  have sz : H.q 0∈Set.range D.q := hz ▸ dz
  by_cases near : L.J.Adj (H.q 5) (H.q 0)
  · exact H.no_direct cubic no8 no16 near
  obtain ⟨u,du,yu,zu⟩ := (crown D).middle sy sz (H.q.injective.ne (by decide : (5:Fin 7)≠0)) near
  have fresh : u∉Set.range H.q := by
    intro hu;rcases cover hu with m|m
    · exact zu.ne ((meet _ m du).trans hz.symm).symm
    · exact yu.ne ((touchD _ m du).trans hy.symm).symm
  exact H.no_two cubic no4 no8 no16 fresh yu zu.symm

include cubic no4 no8 no16 no32 in
theorem pure_long (T : Triangle L) (F : Five (L:=L)) (W : Erdos64ResetWalk.Passage L)
    (base : Based F) (pat : W.pattern 4 0 1) {x y : P L}
    (marked : x∈(crown F).opposite) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (touchF : ∀ u,u∈T.vertices → u∈Set.range F.q → u=x)
    (touchW : ∀ u : P L,u∈T.vertices → u.1∈Set.range W.q → u=y)
    (meet : ∀ u : P L,u∈Set.range F.q → u.1∈Set.range W.q → u=F.q 0)
    (wy : y.1∈Set.range W.q) (wz : (F.q 0).1∈Set.range W.q) : False := by
  obtain ⟨H,hz,_,hy,cover⟩ := frame T F base marked tx ty xy touchF
  obtain ⟨D,rangeD⟩ := Erdos64LongDisjoint.present W pat
  let p (i : Fin 4) : P L := ⟨D.q i.succ,D.pent _ (Fin.succ_ne_zero _)⟩
  have inj : Injective p := fun i j h => Fin.succ_injective _ (D.q.injective (congrArg Subtype.val h))
  have inW (i : Fin 4) : (p i).1∈Set.range W.q := rangeD ▸ Set.mem_range_self i.succ
  have onChain {h : P L} (m : h.1∈Set.range W.q) : h∈Set.range p := by
    rw [←rangeD] at m;obtain ⟨i,hi⟩ := m
    by_cases zero : i=0
    · exact (D.dyad ((zero ▸ hi) ▸ h.2)).elim
    · obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr zero
      exact ⟨k,Subtype.ext hi⟩
  obtain ⟨i,iy⟩ := onChain (h:=H.q 5) (hy ▸ wy)
  obtain ⟨j,jz⟩ := onChain (h:=H.q 0) (hz ▸ wz)
  have ij : i≠j := fun e => H.q.injective.ne (by decide : (5:Fin 7)≠0) (iy.symm.trans ((congrArg p e).trans jz))
  have fresh (k : Fin 4) (ki : k≠i) (kj : k≠j) : p k∉Set.range H.q := by
    intro ht;rcases cover ht with m|m
    · exact kj (inj ((meet _ m (inW k)).trans (hz.symm.trans jz.symm)))
    · exact ki (inj ((touchW _ m (inW k)).trans (hy.symm.trans iy.symm)))
  have step (i j : Fin 4) (edge : i.val+1=j.val) : L.J.Adj (p i) (p j) := by
    have same : i.succ+(1:Fin 5)=j.succ := by apply Fin.ext;simp [Fin.val_add,Fin.val_succ];omega
    have w := D.wire i.succ;rw [same] at w;exact ⟨_,_,w⟩
  have adj (i j : Fin 4) (edge : i.val+1=j.val ∨ j.val+1=i.val) : L.J.Adj (p i) (p j) :=
    edge.elim (step i j) (fun h => (step j i h).symm)
  have near : turnAt L (p 0) (p 1) (p 2)=.adjacent := by
    have a : portTo L (p 1) (p 0)=D.a 2 := port_exact L cubic no4 no8 (L.wired_symm (D.wire 1))
    have b : portTo L (p 1) (p 2)=D.b 2 := port_exact L cubic no4 no8 (D.wire 2)
    rw [turnAt,a,b];exact D.near _ (by decide)
  have classify : ∀ i j : Fin 4,i≠j →
      (i.val+1=j.val ∨ j.val+1=i.val) ∨ (∃ k : Fin 4,(i.val+1=k.val ∨ k.val+1=i.val) ∧ (k.val+1=j.val ∨ j.val+1=k.val)) ∨
      (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) := by decide
  rcases classify i j ij with a|⟨k,ik,kj⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have v := adj i j a;rw [iy,jz] at v;exact H.no_direct cubic no8 no16 v
  · have a := adj i k ik;have b := adj k j kj;rw [iy] at a;rw [jz] at b
    exact H.no_two cubic no4 no8 no16 (fresh k (by intro eq;subst k;omega) (by intro eq;subst k;omega)) a b
  · have a := step 0 1 (by decide);have b := step 1 2 (by decide);have c := step 2 3 (by decide)
    rw [iy] at a;rw [jz] at c;rw [iy] at near
    exact H.no_three cubic no4 no8 no16 no32 (fresh 1 (by decide) (by decide)) (fresh 2 (by decide) (by decide)) b a c (.inl near)
  · have a := (step 2 3 (by decide)).symm;have b := (step 1 2 (by decide)).symm;have c := (step 0 1 (by decide)).symm
    rw [iy] at a;rw [jz] at c;rw [jz] at near
    exact H.no_three cubic no4 no8 no16 no32 (fresh 2 (by decide) (by decide)) (fresh 1 (by decide) (by decide)) b a c
      (.inr ((turn_symm _ _ _).trans near))

end Erdos64TouchingCrowns
