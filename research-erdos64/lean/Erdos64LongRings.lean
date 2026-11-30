import Erdos64RbbMarks

/-! A common midpoint wire determines the first edge of every regular
theta ring with four adjacent pentagon turns. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64MixedSpectrum
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

structure Long (L : Layout Q G) (d : Q) (x : P L) (r : Fin 5) where
  u : P L
  v : P L
  w : P L
  distinct : [x,u,v,w].Nodup
  xu : L.J.Adj x u
  uv : L.J.Adj u v
  vw : L.J.Adj v w
  h : Fin 5
  t : Fin 5
  last : L.Wired (w.1,t) (d,h)
  ax : pentKind r (portTo L x u)=.adjacent
  au : turnAt L x u v=.adjacent
  av : turnAt L u v w=.adjacent
  aw : pentKind (portTo L w v) t=.adjacent

/-- Two distinct neighbors of one attachment on a pentagon are distant. -/
theorem fork_turn {r i j : Fin 5} (a : pentKind r i=.adjacent) (b : pentKind r j=.adjacent) (ne : i≠j) :
    pentKind i j=.distant := by
  have limits (u : Fin 5) (h : pentKind r u=.adjacent) : u-r=1 ∨ u-r=4 := by
    by_contra miss;simp [pentKind,miss] at h
  have diff : j-i=(j-r)-(i-r) := by abel
  have uniq : i-r≠j-r := fun e => ne (by simpa using congrArg (·+r) e)
  rcases limits i a with f|f <;> rcases limits j b with g|g <;> rw [g,f] at diff
  all_goals first | exact (uniq (f.trans g.symm)).elim | simp [pentKind,diff]

/-- At least one adjacent pentagon turn on a triangle through an arbitrary
theta piece forces an 8- or 16-cycle. The theta can use any two distinct ports. -/
theorem theta_triangle [Fintype V] [DecidableRel G.Adj] (cubic : ∀ z,G.degree z=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {d : Q} (dyad : ¬(L.tile d).isPent) (x y : P L) (adj : L.J.Adj x y)
    {i j s t : Fin 5} (dx : L.Wired (d,i) (x.1,s)) (yd : L.Wired (y.1,t) (d,j))
    (near : pentKind (portTo L y x) t=.adjacent) : cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  let l := [d,x.1,y.1]
  have miss (p : P L) : d≠p.1 := fun e => dyad (e ▸ p.2)
  have diff : x.1≠y.1 := fun e => adj.ne (Subtype.ext e)
  have nd : l.Nodup := by simp [l,miss,diff]
  let q : Fin 3 ↪ Q := ⟨l.get,nd.injective_get⟩
  let a : Fin 3 → Fin 5 := ![j,s,portTo L y x]
  let b : Fin 3 → Fin 5 := ![i,portTo L x y,t]
  have wire (k : Fin 3) : L.Wired (q k,b k) (q (k+1),a (k+1)) := by
    fin_cases k
    · exact dx
    · change L.Wired (x.1,portTo L x y) (y.1,portTo L y x)
      exact port_wire L cubic no4 no8 adj
    · exact yd
  have ne := compatible_ports cubic q a b wire (by decide)
  let c := shape (numbering j) (numbering i)
  let z := pentKind s (portTo L x y)
  have choices : ∃ k m n,c.cost k ∧ z.cost m ∧ Turn.adjacent.cost n ∧ (k+m+n=8 ∨ k+m+n=16) := by
    have zz : z=.adjacent ∨ z=.distant := by unfold z pentKind;split <;> simp
    rcases zz with e|e <;> rw [e] <;> cases c
    exacts [⟨4,2,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,
      ⟨6,5,5,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inr rfl⟩,⟨6,5,5,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inr rfl⟩,
      ⟨4,2,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,⟨3,3,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,
      ⟨2,4,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,⟨3,3,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,
      ⟨7,4,5,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inr rfl⟩]
  obtain ⟨k,m,n,hk,hm,hn,total⟩ := choices
  have get {N : ℕ} (e : k+m+n=N) (large : 3≤N) : cycleGraph N ⊑ G := by
    apply (L.ring q a b wire).lift ![k,m,n] _ _ large
    · intro z;fin_cases z
      · exact (L.tile d).dyad_paths dyad (ne 0) hk
      · exact (L.tile x.1).pent_paths x.2 (ne 1) hm
      · exact (L.tile y.1).pent_paths y.2 (ne 2) (near ▸ hn)
    · simp [Fin.sum_univ_succ];omega
  exact total.elim (fun h => .inl (get h (by decide))) (fun h => .inr (get h (by decide)))

namespace Long
variable {d : Q} {x : P L} {r : Fin 5}
variable (C D : Long L d x r)
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ z,G.degree z=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem separate :
    x≠C.u ∧ x≠C.v ∧ x≠C.w ∧ C.u≠C.v ∧ C.u≠C.w ∧ C.v≠C.w := by
  simpa only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_nil,
    List.not_mem_nil,not_false_eq_true,and_true,and_assoc] using C.distinct

include cubic no4 no8 in
theorem fork (different : C.u≠D.u) : turnAt L C.u x D.u=.distant :=
  fork_turn C.ax D.ax (distinct_ports L cubic no4 no8 C.xu D.xu different)

include cubic no4 no8 in
/-- Intersecting prefixes of lengths one and two would give an octagon. -/
theorem first_ne_second (different : C.u≠D.u) : C.u≠D.v := by
  intro contact
  let l := [x,D.u,D.v]
  have sep := D.separate
  have nd : l.Nodup := by simp [l,sep.1,sep.2.1,sep.2.2.2.1]
  let q : Fin 3 ↪ P L := ⟨l.get,nd.injective_get⟩
  let A : Polygon L 2 := ⟨q,by
    intro i;fin_cases i
    · exact D.xu
    · exact D.uv
    · change L.J.Adj D.v x;rw [←contact];exact C.xu.symm⟩
  have t0 : A.turn L 0=.distant := by
    change turnAt L D.v x D.u=.distant;rw [←contact];exact C.fork D cubic no4 no8 different
  have t1 : A.turn L 1=.adjacent := D.au
  have total := A.counts L
  have positive : 0<count (A.turn L) .distant := Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t0⟩⟩
  have pa : 0<count (A.turn L) .adjacent := Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t1⟩⟩
  apply no8 (A.realize L cubic no4 no8 (by decide) _ (by decide))
  apply Erdos64MixedSpectrum.realize;unfold Fits lo hi;omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Prefix lengths one and three would give two different common neighbors. -/
theorem first_ne_third (sq : Erdos64CrownOverlap.SquareFree L.J) : C.u≠D.w := by
  intro e
  have tail : L.J.Adj x D.w := e ▸ C.xu
  have sep := D.separate
  exact sep.2.2.2.2.1 (sq sep.2.1 D.xu D.uv.symm tail D.vw)

include cubic no4 no8 no16 in
/-- A penultimate vertex cannot be the other route's last vertex. The
remaining pentagon and the common theta close a triangle. -/
theorem second_ne_third (dyad : ¬(L.tile d).isPent) : C.v≠D.w := by
  intro e
  have dx : L.Wired (d,D.h) (C.v.1,D.t) := by rw [e];exact L.wired_symm D.last
  exact (theta_triangle cubic no4 no8 dyad C.v C.w C.vw dx C.last C.aw).elim no8 no16

omit [Fintype V] [DecidableRel G.Adj] in
theorem second_ne_second (sq : Erdos64CrownOverlap.SquareFree L.J) (different : C.u≠D.u) : C.v≠D.v := by
  intro contact
  have vu : L.J.Adj C.v D.u := by rw [contact];exact D.uv.symm
  exact different (sq C.separate.2.1 C.xu C.uv.symm D.xu vu)

include cubic no4 no8 no16 in
theorem third_ne_third (different : C.u≠D.u) : C.w≠D.w := by
  intro eqw
  have sq := square_free L cubic no8 no16
  have sc := C.separate;have sd := D.separate
  have cv := C.first_ne_second D cubic no4 no8 different
  have dv := D.first_ne_second C cubic no4 no8 different.symm
  have vv := C.second_ne_second D sq different
  let l := [x,C.u,C.v,C.w,D.v,D.u]
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let A : Polygon L 5 := ⟨q,by
    intro i;fin_cases i
    · exact C.xu
    · exact C.uv
    · exact C.vw
    · change L.J.Adj C.w D.v;rw [eqw];exact D.vw.symm
    · exact D.uv.symm
    · exact D.xu.symm⟩
  have t0 : A.turn L 0=.distant := D.fork C cubic no4 no8 different.symm
  have t1 : A.turn L 1=.adjacent := C.au
  have t2 : A.turn L 2=.adjacent := C.av
  have lower : 2≤count (A.turn L) .adjacent := by
    have sub : ({1,2}:Finset (Fin 6))⊆univ.filter (fun i => A.turn L i=.adjacent) := by
      intro i hi;rcases Finset.mem_insert.mp hi with rfl|e
      exact mem_filter.mpr ⟨mem_univ _,t1⟩
      obtain rfl := mem_singleton.mp e
      exact mem_filter.mpr ⟨mem_univ _,t2⟩
    exact (by decide : 2≤({1,2}:Finset (Fin 6)).card).trans (Finset.card_le_card sub)
  have size := A.counts L
  have rigid := Polygon.six_rigid L cubic no4 no8 no16 (D:=A) (by omega) 0
  rw [t0] at rigid;contradiction

include cubic no4 no8 no16 in
/-- If the first neighbors differ, every later pentagon on either route
is disjoint from the other route's three corresponding pentagons. -/
theorem tails_disjoint (dyad : ¬(L.tile d).isPent) (different : C.u≠D.u) :
    ∀ z, z∈[C.u,C.v,C.w] → z∉[D.u,D.v,D.w] := by
  have sq := square_free L cubic no8 no16
  have a := C.first_ne_second D cubic no4 no8 different
  have b := D.first_ne_second C cubic no4 no8 different.symm
  have c := C.first_ne_third D sq
  have e := D.first_ne_third C sq
  have f := C.second_ne_second D sq different
  have g := C.second_ne_third D cubic no4 no8 no16 dyad
  have h := D.second_ne_third C cubic no4 no8 no16 dyad
  have j := C.third_ne_third D cubic no4 no8 no16 different
  simp only [List.mem_cons]
  grind

include cubic no4 no8 in
/-- Joining two internally disjoint routes gives six adjacent pentagon turns.
Four long arcs and two short arcs contribute 24. The distant turn at the
fork complements a four- or five-vertex path at the theta to eight. -/
theorem disjoint_cycle (dyad : ¬(L.tile d).isPent) (different : C.u≠D.u)
    (apart : ∀ z,z∈[C.u,C.v,C.w] → z∉[D.u,D.v,D.w]) : cycleGraph 32 ⊑ G := by
  let l := [d,C.w.1,C.v.1,C.u.1,x.1,D.u.1,D.v.1,D.w.1]
  have miss (p : P L) : d≠p.1 := fun e => dyad (e ▸ p.2)
  have sc := C.separate;have sd := D.separate
  have wu := apart C.w (by simp);have vu := apart C.v (by simp);have uu := apart C.u (by simp)
  simp only [List.mem_cons] at wu vu uu
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      Subtype.val_inj,miss,not_or]
    grind
  let q : Fin 8 ↪ Q := ⟨l.get,nd.injective_get⟩
  let a : Fin 8 → Fin 5 := ![D.h,C.t,portTo L C.v C.w,portTo L C.u C.v,
    portTo L x C.u,portTo L D.u x,portTo L D.v D.u,portTo L D.w D.v]
  let b : Fin 8 → Fin 5 := ![C.h,portTo L C.w C.v,portTo L C.v C.u,portTo L C.u x,
    portTo L x D.u,portTo L D.u D.v,portTo L D.v D.w,D.t]
  have wire (i : Fin 8) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    exacts [L.wired_symm C.last,port_wire L cubic no4 no8 C.vw.symm,
      port_wire L cubic no4 no8 C.uv.symm,port_wire L cubic no4 no8 C.xu.symm,
      port_wire L cubic no4 no8 D.xu,port_wire L cubic no4 no8 D.uv,
      port_wire L cubic no4 no8 D.vw,D.last]
  have ne := compatible_ports cubic q a b wire (by decide)
  obtain ⟨s,hs,path⟩ : ∃ s,(s=4 ∨ s=5) ∧ (L.tile d).Path (a 0) (b 0) s := by
    rcases (L.tile d).four_or_five (ne 0) with h|h;exact ⟨4,.inl rfl,h⟩;exact ⟨5,.inr rfl,h⟩
  have ordinary (i : Fin 8) (p : (L.tile (q i)).isPent) (turn : pentKind (a i) (b i)=.adjacent) {n : ℕ}
      (length : n=2 ∨ n=5) : (L.tile (q i)).Path (a i) (b i) n :=
    (L.tile _).pent_paths p (ne i) (turn ▸ length)
  have forked := C.fork D cubic no4 no8 different
  have far : (L.tile (q 4)).Path (a 4) (b 4) (8-s) := by
    apply (L.tile _).pent_paths x.2 (ne 4)
    change (turnAt L C.u x D.u).cost (8-s);rw [forked];change 8-s=3 ∨ 8-s=4;omega
  apply (L.ring q a b wire).lift ![s,5,5,5,8-s,5,2,2] _ _ (by decide)
  · intro i;fin_cases i
    exacts [path,ordinary 1 C.w.2 ((kind_symm _ _).trans C.aw) (.inr rfl),
      ordinary 2 C.v.2 ((turn_symm _ _ _).trans C.av) (.inr rfl),
      ordinary 3 C.u.2 ((turn_symm _ _ _).trans C.au) (.inr rfl),far,
      ordinary 5 D.u.2 D.au (.inr rfl),ordinary 6 D.v.2 D.av (.inl rfl),ordinary 7 D.w.2 D.aw (.inl rfl)]
  · simp [Fin.sum_univ_succ];omega

include cubic no4 no8 no16 in
/-- The first pentagon-to-pentagon wire from a fixed midpoint attachment
is common to all four-pentagon rings with ordinary turns. -/
theorem first_unique (no32 : ¬cycleGraph 32 ⊑ G) (dyad : ¬(L.tile d).isPent) : C.u=D.u := by
  by_contra different
  exact no32 (C.disjoint_cycle D cubic no4 no8 dyad different (C.tails_disjoint D cubic no4 no8 no16 dyad different))

end Long
end Erdos64LongRings
