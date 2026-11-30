import Erdos64LongDisjoint

/-! A pure exceptional five-ring meets a four-pentagon theta ring only at its distant turn. -/
namespace Erdos64LongFive
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64MixedTriangleContact Erdos64MixedSpectrum Erdos64SingleSplice
open Erdos64PentagonPolygons Erdos64LongDisjoint
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

structure PureArc (L : Layout Q G) (x y : Q) where
  a : ℕ
  b : ℕ
  few : b ≤ 1
  inside : Set Q
  freshX : x∉inside
  freshY : y∉inside
  s : Fin 5
  t : Fin 5
  enter : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (x,s) q
  leave : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (y,t) q
  route : ∀ k,Attain a b 0 k → Outside G (body L inside) ((L.tile x).point s) ((L.tile y).point t) k

def PureArc.flip {x y : Q} (A : PureArc L x y) : PureArc L y x :=
  ⟨A.a,A.b,A.few,A.inside,A.freshY,A.freshX,A.t,A.s,A.leave,A.enter,fun k h => (A.route k h).symm⟩

/-- Path-length choices split over disjoint families of pieces. -/
theorem split_weights {a b d a' b' d' N : ℕ} (h : Attain (a+a') (b+b') (d+d') N) :
    ∃ r s,Attain a b d r ∧ Attain a' b' d' s ∧ r+s=N := by
  obtain ⟨x,hx,y,hy,sum⟩ := h
  let u := min x (a+d);let v := min y (b+d)
  refine ⟨lo a b d+3*u+v,lo a' b' d'+3*(x-u)+(y-v),⟨u,?_,v,?_,rfl⟩,⟨x-u,?_,y-v,?_,rfl⟩,?_⟩
  all_goals dsimp [u,v,lo] at *;omega

theorem single_pentagon {i j : Fin 5} : ∃ a b : ℕ,a+b=1 ∧ ∀ N,Attain a b 0 N → (pentKind i j).cost N := by
  by_cases e : j-i=1 ∨ j-i=4
  · refine ⟨1,0,rfl,?_⟩
    rintro N ⟨x,hx,y,hy,sum⟩;rw [pentKind,if_pos e];change N=2 ∨ N=5
    dsimp [lo] at sum;omega
  · refine ⟨0,1,rfl,?_⟩
    rintro N ⟨x,hx,y,hy,sum⟩;rw [pentKind,if_neg e];change N=3 ∨ N=4
    dsimp [lo] at sum;omega

theorem mixed_length {a b : ℕ} (p : a+b=3 ∨ a+b=5 ∨ a+b=6 ∨ a+b=7) (few : b ≤ 3) :
    Attain a b 1 16 ∨ Attain a b 1 32 := by
  have fit : Fits a b 1 16 ∨ Fits a b 1 32 := by
    rcases p with h|h|h|h <;> by_cases z : b=0 <;> unfold Fits lo hi <;> omega
  exact fit.imp realize realize

theorem arcs [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    {x y : Q} (ne : x≠y) (px : (L.tile x).isPent) (py : (L.tile y).isPent)
    (A : Arc L x y) (B : PureArc L x y) (apart : Disjoint A.inside B.inside)
    (size : A.n+B.a+B.b+1=3 ∨ A.n+B.a+B.b+1=5 ∨ A.n+B.a+B.b+1=6 ∨ A.n+B.a+B.b+1=7) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  have different {q : Q} {a b : Fin 5} (u : ∃ r : Q×Fin 5,r.1∈A.inside ∧ L.Wired (q,a) r)
      (v : ∃ r : Q×Fin 5,r.1∈B.inside ∧ L.Wired (q,b) r) : a≠b := by
    rintro rfl;obtain ⟨r,hr,wr⟩ := u;obtain ⟨s,hs,ws⟩ := v
    obtain rfl := L.wired_unique cubic wr ws;exact Set.disjoint_left.mp apart hr hs
  obtain ⟨ax,bx,xone,cx⟩ := single_pentagon (i:=B.s) (j:=A.s)
  obtain ⟨ay,by',yone,cy⟩ := single_pentagon (i:=A.t) (j:=B.t)
  let a := (A.n-1+B.a)+(ax+ay);let b := (0+B.b)+(bx+by')
  have lower := A.lower;have small := B.few
  have same : a+b=A.n+B.a+B.b+1 := by dsimp [a,b];omega
  have few : b ≤ 3 := by dsimp [b];omega
  have lift {N : ℕ} (att : Attain a b 1 N) (big : 3 ≤ N) : cycleGraph N ⊑ G := by
    obtain ⟨i,j,hi,hj,sum⟩ := split_weights (a:=A.n-1+B.a) (a':=ax+ay) (b:=0+B.b) (b':=bx+by')
      (d:=1+0) (d':=0+0) att
    obtain ⟨r,s,ar,bs,row⟩ := split_weights (a:=A.n-1) (b:=0) (d:=1) (d':=0) hi
    obtain ⟨u,v,xu,yv,col⟩ := split_weights (a:=ax) (b:=bx) (d:=0) (d':=0) hj
    have xp := (L.tile x).pent_paths px (Ne.symm (different A.enter B.enter)) (cx _ xu)
    have yp := (L.tile y).pent_paths py (different A.leave B.leave) (cy _ yv)
    have path := splice (A.route r ar) (B.route s bs).symm yp xp (body_disjoint apart)
      (body_tile A.freshY) (body_tile A.freshX) (body_tile B.freshY) (body_tile B.freshX)
      (L.apart y x ne.symm) (by omega)
    rwa [show r+s+v+u=N by omega] at path
  rcases mixed_length (a:=a) (b:=b) (same ▸ size) few with h|h
  exacts [.inl (lift h (by decide)),.inr (lift h (by decide))]

abbrev Five := Erdos64CrownMatching.Five (L:=L)
namespace Pure
variable (F : Five (L:=L)) [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
  (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include cubic no4 no8 in
noncomputable def passage : Passage L where
  m := 4
  q := F.q.trans (Function.Embedding.subtype _)
  en i := portTo L (F.q i) (F.q (i-1))
  ex' i := portTo L (F.q i) (F.q (i+1))
  ne i := distinct_ports L cubic no4 no8 (F.prev L i) (F.edge i)
    (F.q.injective.ne ((by decide : ∀ k : Fin 5,k-1≠k+1) i))
  wire i := by simpa using port_wire L cubic no4 no8 (F.edge i)
  regular i h := (h (F.q i).2).elim

theorem passage_turn : (passage F cubic no4 no8).turn=F.turn L := by
  funext i;change (L.tile (F.q i).1).turn _ _=_;simp only [Tile.turn,if_pos (F.q i).2];rfl

theorem passage_pattern (one : count (F.turn L) .distant=1) : (passage F cubic no4 no8).pattern 4 1 0 := by
  have c := F.counts L;have h := Erdos64MixedCount.total (F.turn L)
  have h' : count (F.turn L) .adjacent=4 ∧ count (F.turn L) .central=0 := by omega
  exact ⟨by rw [passage_turn];exact h'.1,by rw [passage_turn];exact one,by rw [passage_turn];exact h'.2⟩

include cubic no4 no8 in
/-- Follow a segment of two, three, or four edges in the positive cyclic orientation. -/
theorem arc (one : count (F.turn L) .distant=1) (s t : Fin 5) (d : ℕ)
    (dl : 2 ≤ d) (du : d ≤ 4) (finish : (s.val+d)%5=t.val) :
    ∃ B : PureArc L (F.q s).1 (F.q t).1,B.a+B.b+1=d ∧ B.inside⊆Set.range (fun j => (F.q j).1) := by
  classical
  let n := d-1
  have nl : 1 ≤ n := by dsimp [n];omega
  have nu : n ≤ 3 := by dsimp [n];omega
  let _ : NeZero n := ⟨by omega⟩
  let idx (i : Fin n) : Fin 5 := ⟨(s.val+i.val+1)%5,by omega⟩
  let tail : Fin n := ⟨n-1,by omega⟩
  have sl := s.isLt
  have inj : Injective idx := by
    intro i j eq;have e := congrArg Fin.val eq
    change (s.val+i.val+1)%5=(s.val+j.val+1)%5 at e
    apply Fin.ext;have := i.isLt;have := j.isLt;omega
  have before (i : Fin n) : idx i≠s ∧ idx i≠t := by
    have := i.isLt
    constructor <;> intro e <;> have h := congrArg Fin.val e
    · change (s.val+i.val+1)%5=s.val at h;omega
    · change (s.val+i.val+1)%5=t.val at h;dsimp [n] at *;omega
  have first : s+1=idx 0 := by apply Fin.ext;simp [idx,Fin.val_add]
  have last : idx tail+1=t := by apply Fin.ext;change ((s.val+(n-1)+1)%5+1)%5=t.val;dsimp [n];omega
  have next (i : Fin n) (h : i.val+1 < n) : idx i+1=idx (i+1) := by
    apply Fin.ext
    have nbig : 1 < n := by omega
    have o : (1 : Fin n).val=1 := Nat.mod_eq_of_lt nbig
    simp only [idx,Fin.val_add,Fin.val_one,o];rw [Nat.mod_eq_of_lt h];omega
  let W := passage F cubic no4 no8
  let q (i : Fin n) := (F.q (idx i)).1
  let inside := Set.range q
  have wc (i : Fin 5) : L.Wired ((F.q i).1,W.ex' i) ((F.q (i+1)).1,W.en (i+(1:Fin 5))) := W.wire i
  have wstart := wc s;rw [first] at wstart
  have wend := wc (idx tail);rw [last] at wend
  let f (i : Fin n) := F.turn L (idx i)
  let A (i : Fin n) := (L.tile (q i)).carrier
  let entry (i : Fin n) := (L.tile (q i)).point (W.en (idx i))
  let exit' (i : Fin n) := (L.tile (q i)).point (W.ex' (idx i))
  have union : body L inside=⋃ i,A i := by
    ext z;constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩;exact Set.mem_iUnion.mpr ⟨i,h⟩
    · rintro hz;obtain ⟨i,h⟩ := Set.mem_iUnion.mp hz;exact ⟨q i,⟨i,rfl⟩,h⟩
  have zero : count f .central=0 := by
    simp only [count,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro i _;rcases F.possible L (idx i) with e|e <;> change F.turn L (idx i)≠.central <;> rw [e] <;> decide
  have few : count f .distant ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2;have hj' := (Finset.mem_filter.mp hj).2
    exact inj (Finset.card_le_one.mp one.le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩))
  have dis (i j : Fin n) (ij : i≠j) : Disjoint (A i) (A j) :=
    L.apart _ _ (fun h => ij (inj (F.q.injective (Subtype.ext h))))
  have links (i : Fin n) (h : i.val+1 < n) : G.Adj (exit' i) (entry (i+1)) := by
    have wr := wc (idx i);rw [next i h] at wr;exact wr.2
  have get (k : ℕ) (att : Attain (count f .adjacent) (count f .distant) 0 k) :
      Outside G (body L inside) ((L.tile (F.q s).1).point (W.ex' s)) ((L.tile (F.q t).1).point (W.en t)) k := by
    obtain ⟨weights',cs,ws⟩ := weights f (n:=k) (by rwa [zero])
    have block (i : Fin n) : InPiece G (A i) (entry i) (exit' i) (weights' i) := by
      apply (L.tile (q i)).turn_path (W.ne _) (W.regular _)
      change ((passage F cubic no4 no8).turn (idx i)).cost (weights' i)
      rw [passage_turn];exact cs i
    refine ⟨entry 0,exit' tail,wstart.2,?_,wend.2⟩
    rw [union,←ws];exact path_blocks A entry exit' weights' block dis links
  refine ⟨⟨count f .adjacent,count f .distant,few,inside,?_,?_,W.ex' s,W.en t,?_,?_,get⟩,?_,?_⟩
  · rintro ⟨i,e⟩;exact (before i).1 (F.q.injective (Subtype.ext e))
  · rintro ⟨i,e⟩;exact (before i).2 (F.q.injective (Subtype.ext e))
  · exact ⟨_,⟨0,rfl⟩,wstart⟩
  · exact ⟨_,⟨tail,rfl⟩,L.wired_symm wend⟩
  · have total := Erdos64MixedCount.total f
    change count f .adjacent+count f .distant+1=d;dsimp [n] at total;omega
  · rintro _ ⟨i,rfl⟩;exact ⟨idx i,rfl⟩

end Pure
/-- The two complementary arcs have lengths d and 5-d. One has an interior
pentagon and yields a ring of an admissible size, including the six-pentagon case. -/
theorem select_arc {n d : ℕ} (hn : 1 ≤ n) (hu : n ≤ 3) (hd : 1 ≤ d) (he : d ≤ 4) :
    (2 ≤ d ∧ (n+d=3 ∨ n+d=5 ∨ n+d=6 ∨ n+d=7)) ∨
    (2 ≤ 5-d ∧ (n+(5-d)=3 ∨ n+(5-d)=5 ∨ n+(5-d)=6 ∨ n+(5-d)=7)) := by omega

namespace Long
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G)
include cubic no4 no8 no16 no32 in
theorem one_contact (Z : Based L) (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    {i j u v : Fin 5} (ij : Z.q i=(F.q j).1) (uv : Z.q u=(F.q v).1) : i=u := by
  classical
  by_contra diff
  let rangeF := Set.range (fun j => (F.q j).1)
  let S := Finset.univ.filter (fun t : Fin 5 => Z.q t∈rangeF)
  have mem (t : Fin 5) : t∈S ↔ Z.q t∈rangeF := by simp [S]
  have im := (mem i).mpr ⟨j,ij.symm⟩;have um := (mem u).mpr ⟨v,uv.symm⟩
  have nn : S.Nonempty := ⟨i,im⟩
  let l := S.min' nn;let r := S.max' nn
  have lm : l∈S := S.min'_mem nn;have rm : r∈S := S.max'_mem nn
  have bound (z : Fin 5) (hz : z∈S) : l ≤ z ∧ z ≤ r := ⟨S.min'_le z hz,S.le_max' z hz⟩
  have lr : l < r := by have := bound i im;have := bound u um;exact lt_of_le_of_ne (bound l lm).2 (by intro eq;exact diff (by omega))
  obtain ⟨s,hs⟩ := (mem r).mp rm;obtain ⟨t,ht⟩ := (mem l).mp lm
  have lpos : l≠0 := fun h => Z.dyad ((h ▸ ht) ▸ (F.q t).2)
  have rpos : r≠0 := fun h => Z.dyad ((h ▸ hs) ▸ (F.q s).2)
  have st : s≠t := fun h => lr.ne (Z.q.injective (ht.symm.trans ((congrArg (fun z : Fin 5 => (F.q z).1) h).symm.trans hs)))
  obtain ⟨A,aa⟩ := Z.arc l r lr lpos
  have exclude (q : Q) (h : q∈A.inside) : q∉rangeF := by
    obtain ⟨k,bk,rfl⟩ := aa q h
    intro e;have b := bound k ((mem k).mpr e);omega
  have glue {g h : Q} (B : PureArc L g h) (g' : g=Z.q r) (h' : h=Z.q l)
      (rangeB : B.inside⊆rangeF)
      (size : A.n+B.a+B.b+1=3 ∨ A.n+B.a+B.b+1=5 ∨ A.n+B.a+B.b+1=6 ∨ A.n+B.a+B.b+1=7) : False := by
    subst g;subst h
    have sep : Disjoint A.inside B.inside := Set.disjoint_left.mpr (fun z hz h' => exclude z hz (rangeB h'))
    exact (arcs cubic (Z.q.injective.ne lr.ne.symm) (Z.pent r rpos) (Z.pent l lpos) A B sep size).elim no16 no32
  let d := (t.val+5-s.val)%5
  have sv := s.isLt;have tv := t.isLt
  have neq : s.val≠t.val := fun e => st (Fin.ext e)
  have dlo : 1 ≤ d := by dsimp [d];omega
  have dhi : d ≤ 4 := by dsimp [d];omega
  rcases select_arc A.lower A.upper dlo dhi with ⟨ok,size⟩|⟨ok,size⟩
  · obtain ⟨B,len,sub⟩ := Pure.arc F cubic no4 no8 one s t d ok dhi (by dsimp [d];omega)
    apply glue B hs ht sub
    omega
  · obtain ⟨B,len,sub⟩ := Pure.arc F cubic no4 no8 one t s (5-d) ok (by omega) (by dsimp [d];omega)
    apply glue B.flip hs ht sub
    change A.n+B.a+B.b+1=3 ∨ A.n+B.a+B.b+1=5 ∨ A.n+B.a+B.b+1=6 ∨ A.n+B.a+B.b+1=7
    omega

include cubic no4 no8 no16 no32 in
theorem only_distant (Z : Based L) (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    {i j : Fin 5} (touch : Z.q i=(F.q j).1) : F.turn L j=.distant := by
  apply (F.possible L j).resolve_left
  intro adj
  have zi : i≠0 := fun h => Z.dyad ((h ▸ touch) ▸ (F.q j).2)
  let W := Z.passage;let P := Pure.passage F cubic no4 no8
  let A := startAt W i;let B := startAt P j
  have az : A.turn 0=.adjacent := by change Z.passage.turn (i+(0:Fin 5))=_;rw [add_zero,Z.turn,if_neg zi]
  have bf : B.turn 0=.adjacent := by
    change (Pure.passage F cubic no4 no8).turn (j+(0:Fin 5))=_
    rw [add_zero,Pure.passage_turn];exact adj
  apply no32 (shared_ordinary_forces_32 A B cubic (.inr (start_pattern _ _ Z.pattern))
    (.inl (start_pattern _ _ (Pure.passage_pattern F cubic no4 no8 one))) az bf
    (by change Z.q (i+0)=(F.q (j+0)).1;simpa using touch) ?_)
  intro u v eq;change Fin 4 at u v
  have h := one_contact cubic no4 no8 no16 no32 Z F one (i:=i+u.succ) (j:=j+v.succ) eq touch
  exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact h))

include cubic no4 no8 no16 no32 in
theorem passage_only_distant (W : Passage L) (p : W.pattern 4 0 1) (F : Five (L:=L))
    (one : count (F.turn L) .distant=1) {i : Fin 5} (touch : (F.q i).1∈Set.range W.q) :
    F.turn L i=.distant := by
  obtain ⟨Z,eq⟩ := present W p
  rw [←eq] at touch;obtain ⟨j,h⟩ := touch
  exact only_distant cubic no4 no8 no16 no32 Z F one h

include cubic no4 no8 no16 no32 in
theorem avoids_opposite (W : Passage L) (p : W.pattern 4 0 1) (i : Fin (W.m+1)) (port : Fin 5) :
    ¬Erdos64CrownMatching.OppositeWire (L:=L) (W.q i) port := by
  rintro ⟨F,u,v,base,opp,_,_,eq,_⟩
  have one := Erdos64CrownMatching.based_count F base
  have forbid (j : Fin 5) (nonzero : j≠0) (val : u=F.q j) : False := by
    have mem : (F.q j).1∈Set.range W.q := ⟨i,eq.symm.trans (congrArg Subtype.val val)⟩
    have far := passage_only_distant cubic no4 no8 no16 no32 W p F one mem
    rw [base.2 j nonzero] at far;contradiction
  rcases (show u=F.q 2 ∨ u=F.q 3 from opp) with h|h
  exacts [forbid 2 (by decide) h,forbid 3 (by decide) h]

end Long
end Erdos64LongFive
