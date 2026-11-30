import Erdos64DistantJunction
import Erdos64TriangleRouting

/-! A regular dyad shortcut and the exclusion of contacts between RBB and AAA triangles. -/
namespace Erdos64MixedTriangleContact
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64DyadFactor Erdos64ResetWalk Erdos64PentagonPolygons Erdos64TriangleRouting
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Read a cyclic passage starting at any prescribed piece, keeping its orientation. -/
def startAt (W : Passage L) (r : Fin (W.m+1)) : Passage L where
  m := W.m
  q := ⟨fun i => W.q (r+i),fun _ _ h => add_left_cancel (W.q.injective h)⟩
  en i := W.en (r+i)
  ex' i := W.ex' (r+i)
  ne i := W.ne _
  wire i := by
    change L.Wired (W.q (r+i),W.ex' (r+i)) (W.q (r+(i+1)),W.en (r+(i+1)))
    simpa only [add_assoc] using W.wire (r+i)
  regular i h := W.regular _ h

theorem start_pattern (W : Passage L) (r : Fin (W.m+1)) {a b d : ℕ} (h : W.pattern a b d) :
    (startAt W r).pattern a b d := by
  let e : Fin (W.m+1) ≃ Fin (W.m+1) := ⟨fun i => r+i,fun j => j-r,by intro i;simp,by intro j;simp⟩
  have keep (v : Turn) : count (startAt W r).turn v=count W.turn v := by
    simp only [count,card_filter];exact e.sum_comp (fun i => if W.turn i=v then 1 else 0)
  exact ⟨(keep _).trans h.1,(keep _).trans h.2.1,(keep _).trans h.2.2⟩

/-- Three pentagons and one regular dyad always realize length sixteen, for
every choice of the three pentagon turns. -/
theorem four_regular (W : Passage L) (size : W.m=3) (one : count W.turn .central=1) : cycleGraph 16 ⊑ G := by
  have t := Erdos64MixedCount.total W.turn
  have ok : Attain (count W.turn .adjacent) (count W.turn .distant) 1 16 :=
    realize (by unfold Fits lo hi;omega)
  exact W.lift ⟨rfl,rfl,one⟩ ok (by decide)

/-- If regular ports of a dyad lead to different pentagons, a two-edge
pentagon path between those pentagons gives an actual sixteen-cycle. -/
theorem dyad_shortcut [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    {d : Q} (dyad : ¬(L.tile d).isPent) (x z y : P L) (xy : x≠y)
    (xz : L.J.Adj x z) (zy : L.J.Adj z y)
    {u v i j : Fin 5} (dx : L.Wired (d,u) (x.1,i)) (yd : L.Wired (y.1,j) (d,v))
    (regular : Regular (numbering v) (numbering u)) : cycleGraph 16 ⊑ G := by
  obtain ⟨ax,az,e⟩ := xz;obtain ⟨bz,by',h⟩ := zy
  have neq (p : P L) : d≠p.1 := fun eq => dyad (eq ▸ p.2)
  have nexy : x.1≠y.1 := fun eq => xy (Subtype.ext eq)
  let l := [d,x.1,z.1,y.1]
  have nd : l.Nodup := by simp [l,neq,e.1,h.1,nexy]
  let q : Fin 4 ↪ Q := ⟨l.get,nd.injective_get⟩
  let depart : Fin 4 → Fin 5 := ![u,ax,bz,j]
  let arrive : Fin 4 → Fin 5 := ![i,az,by',v]
  have wire (k : Fin 4) : L.Wired (q k,depart k) (q (k+1),arrive k) := by
    fin_cases k;exacts [dx,e,h,yd]
  let W : Passage L := {
    m := 3
    q := q
    en := fun k => arrive (k-1)
    ex' := depart
    ne := by
      intro k eq
      have prev := L.wired_symm (wire (k-1));rw [sub_add_cancel,eq] at prev
      have bad := q.injective (congrArg Prod.fst (L.wired_unique cubic prev (wire k)))
      exact (by decide : ∀ k : Fin 4,k-1≠k+1) k bad
    wire := fun k => by simpa using wire k
    regular := by
      intro k hk;fin_cases k
      exacts [regular,(hk x.2).elim,(hk z.2).elim,(hk y.2).elim] }
  apply four_regular W rfl
  have c0 : W.turn 0=.central := by
    change (L.tile d).turn _ _=_;simp [Tile.turn,dyad]
  have c1 : W.turn 1≠.central := ((L.tile x.1).turn_pent _ _).mpr x.2
  have c2 : W.turn 2≠.central := ((L.tile z.1).turn_pent _ _).mpr z.2
  have c3 : W.turn 3≠.central := ((L.tile y.1).turn_pent _ _).mpr y.2
  apply Finset.card_eq_one.mpr;refine ⟨0,?_⟩
  ext k;change (k∈Finset.univ.filter (fun k : Fin 4 => W.turn k=.central)) ↔ k∈({0}:Finset (Fin 4))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  fin_cases k
  · exact ⟨fun _ => rfl,fun _ => c0⟩
  · exact iff_of_false c1 (by decide : (1:Fin 4)≠0)
  · exact iff_of_false c2 (by decide : (2:Fin 4)≠0)
  · exact iff_of_false c3 (by decide : (3:Fin 4)≠0)

/-- The two pentagons of an RBB triangle are both disjoint, as quotient
vertices, from every ordinary triangle. This uses only 4, 8 and 16. -/
theorem rbb_avoids_ordinary_triangle [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (W : Passage L) (bb : W.pattern 0 2 1) (T : Triangle L) :
    ∀ (i : Fin (W.m+1)) (j : Fin 3),W.q i≠(T.q j).1 := by
  obtain ⟨m,q,a,b,ne,wire,regular⟩ := W
  let W : Passage L := ⟨m,q,a,b,ne,wire,regular⟩
  change W.pattern 0 2 1 at bb
  have sz := Erdos64MixedCount.total W.turn
  rw [bb.1,bb.2.1,bb.2.2] at sz
  change 0+2+1=m+1 at sz
  obtain rfl : m=2 := by omega
  obtain ⟨k,only⟩ := Finset.card_eq_one.mp bb.2.2
  have centre (i : Fin 3) : W.turn i=.central ↔ i=k := by
    simpa using Finset.ext_iff.mp only i
  have piece (i : Fin 3) : (L.tile (W.q i)).isPent ↔ i≠k :=
    ((L.tile _).turn_pent (W.en i) (W.ex' i)).symm.trans (not_congr (centre i))
  have dyad : ¬(L.tile (W.q k)).isPent := fun h => (piece k).mp h rfl
  have sides : ∀ v w : Fin 3,v≠w → v=w+1 ∨ v=w-1 := by decide
  let x : P L := ⟨W.q (k+1),(piece _).mpr (by simp)⟩
  let y : P L := ⟨W.q (k-1),(piece _).mpr (by simp)⟩
  have xy : x≠y := by
    intro eq
    have no := W.q.injective (congrArg Subtype.val eq)
    exact (by decide : ∀ k : Fin 3,k+1≠k-1) k no
  have not_both : ¬(x∈T.vertices ∧ y∈T.vertices) := by
    rintro ⟨tx,ty⟩
    obtain ⟨z,tz,zx,zy⟩ := T.third_vertex tx ty
    have prev := W.wire (k-1);rw [sub_add_cancel] at prev
    exact no16 (dyad_shortcut cubic dyad x z y xy (T.adjacent tx tz zx.symm)
      (T.adjacent tz ty zy) (W.wire k) prev (W.regular k dyad))
  have allowed (u v : Fin 3) (eq : W.q u=(T.q v).1) : T.q v=x ∨ T.q v=y := by
    have pu := (piece u).mp (eq ▸ (T.q v).2)
    rcases sides u k pu with eu|eu
    · exact .inl (Subtype.ext (eq.symm.trans (congrArg W.q eu)))
    · exact .inr (Subtype.ext (eq.symm.trans (congrArg W.q eu)))
  intro i j contact
  have unique (u v : Fin 3) (e : W.q u=(T.q v).1) : T.q v=T.q j := by
    have mem (t : Fin 3) : T.q t∈T.vertices := ⟨t,rfl⟩
    rcases allowed u v e with h|h <;> rcases allowed i j contact with g|g
    · exact h.trans g.symm
    · exact (not_both ⟨h ▸ mem v,g ▸ mem j⟩).elim
    · exact (not_both ⟨g ▸ mem j,h ▸ mem v⟩).elim
    · exact h.trans g.symm
  let R := startAt W i;let A := T.passage cubic no4 no8 j
  have same : R.q 0=A.q 0 := by
    change W.q (i+0)=(T.q (j+0)).1;simpa using contact
  have apart (u v : Fin 2) : R.q u.succ≠A.q v.succ := by
    intro e
    have back := T.q.injective (unique (i+u.succ) (j+v.succ) e)
    exact Fin.succ_ne_zero v (add_left_cancel (show j+v.succ=j+0 by rw [add_zero];exact back))
  have pat : R.pattern 0 2 1 := start_pattern W i bb
  have miss : ∀ s,R.turn s≠.adjacent := by simpa [count] using pat.1
  have not_c := ((L.tile _).turn_pent (R.en 0) (R.ex' 0)).mpr
    (show (L.tile (R.q 0)).isPent by rw [same];exact (T.q (j+0)).2)
  have far : R.turn 0=.distant := by
    change R.turn 0≠.central at not_c
    cases e : R.turn 0 <;> first | rfl | exact ((miss 0) e).elim | exact (not_c e).elim
  have allA : A.turn=fun _ => .adjacent := by
    funext z;exact T.passage_turn cubic no4 no8 j z
  have pa : A.pattern 3 0 0 := by
    unfold Passage.pattern;rw [allA];simp [count];rfl
  exact no16 (Erdos64SingleSplice.distant_splice_of_costs (n:=8) (r:=4) R A cubic
    (by change 1≤2;decide) (by change 1≤2;decide) (.inl far) same apart
    (Erdos64SingleSplice.tail_realizes R pat far (by unfold Fits lo hi;decide))
    (Erdos64SingleSplice.tail_realizes A pa (congrFun allA 0) (by unfold Fits lo hi;decide)))

/-- A local forbidden subgraph for the unrestricted conjecture. The dyad is
a theta(2,3,3) traversed from its midpoint to a peripheral vertex. The other
three pieces are disjoint pentagons, with arbitrary distinct entry and exit
ports. No degree bound, global partition, or finiteness of G is needed. -/
theorem dyad_three_pentagons_spectrum {X : Type*} (H : SimpleGraph X) (d : Node ↪ X)
    (theta : ∀ u v,Edge u v → H.Adj (d u) (d v)) (p : Fin 3 → Fin 5 ↪ X)
    (pent : ∀ i k,H.Adj (p i k) (p i (k+1)))
    (dp : ∀ i,Disjoint (Set.range d) (Set.range (p i)))
    (pp : ∀ i j,i≠j → Disjoint (Set.range (p i)) (Set.range (p j)))
    (a b : Fin 3 → Fin 5) (distinct : ∀ i,a i≠b i)
    (first : H.Adj (d (.side false false)) (p 0 (a 0)))
    (h01 : H.Adj (p 0 (b 0)) (p 1 (a 1))) (h12 : H.Adj (p 1 (b 1)) (p 2 (a 2)))
    (last : H.Adj (p 2 (b 2)) (d .mid)) {n : ℕ}
    (lower : 12≤n) (upper : n≤19) (residue : n%3≠2) : cycleGraph n ⊑ H := by
  let piece : Fin 4 → Set X := Fin.cons (Set.range d) (fun i => Set.range (p i))
  let enter : Fin 4 → X := Fin.cons (d .mid) (fun i => p i (a i))
  let leave : Fin 4 → X := Fin.cons (d (.side false false)) (fun i => p i (b i))
  let R : Ring H 4 := {
    piece := piece,entry := enter,exit := leave
    apart := by
      intro i j ne
      refine Fin.cases ?_ (fun u => ?_) i j ne
      · intro t h;refine Fin.cases (fun n => (n rfl).elim) (fun v _ => dp v) t h
      · intro t h;refine Fin.cases (fun _ => (dp u).symm) (fun v n => pp u v (fun eq => n (congrArg Fin.succ eq))) t h
    link := by intro i;fin_cases i;exacts [first,h01,h12,last] }
  let t (i : Fin 3) := pentKind (a i) (b i)
  let all : Fin 4 → Turn := Fin.cons .central t
  have none : count t .central=0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff];intro i _;unfold t pentKind;split <;> decide
  have central : count all .central=1 := by rw [Erdos64MixedNetwork.count_cons,none];rfl
  have size := Erdos64MixedCount.total all
  have att : Attain (count all .adjacent) (count all .distant) (count all .central) n := by
    rw [central];apply realize;unfold Fits lo hi
    by_cases zero : count all .distant=0 <;> omega
  obtain ⟨weights',cost,total⟩ := weights all att
  apply R.lift weights' _ total (by omega)
  intro i;refine Fin.cases ?_ (fun k => ?_) i
  · let D : Tile H := .theta d theta
    have ok : (D.turn 0 1).cost (weights' 0) := by
      change ((Tile.theta d theta).turn 0 1).cost _
      have c : Turn.central.cost (weights' 0) := cost 0
      simpa [Tile.turn,Tile.isPent] using c
    exact D.turn_path (by decide : (0:Fin 5)≠1) (fun _ => .inl ⟨rfl,by decide⟩) ok
  · exact pentagon_paths (p k) (pent k) (a k) (b k) (distinct k) _ (cost k.succ)

end Erdos64MixedTriangleContact
