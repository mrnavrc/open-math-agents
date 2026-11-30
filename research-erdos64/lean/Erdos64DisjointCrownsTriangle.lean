import Erdos64LongTriangle
import Erdos64TriangleDetour

/-! Detours through two disjoint exceptional rings that meet distinct
pentagons of an ordinary triangle yield a simple cycle of length 32. -/
namespace Erdos64DisjointCrownsTriangle
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64MixedSpectrum
open Erdos64TriangleRouting Erdos64LongDisjoint Erdos64SingleSplice Erdos64LongTriangle
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

private theorem crown_tail (W : Passage L) (five : W.pattern 4 1 0 ∨ W.pattern 4 0 1)
    (ordinary : W.turn 0=.adjacent) : 1≤W.m ∧ TailCost W 10 := by
  have total := Erdos64MixedCount.total W.turn
  rcases five with h|h
  · have sz := h.1;have ds := h.2.1;have th := h.2.2
    exact ⟨by omega,tail_realizes W h ordinary (by unfold Fits lo hi;decide)⟩
  · have sz := h.1;have ds := h.2.1;have th := h.2.2
    exact ⟨by omega,tail_realizes W h ordinary (by unfold Fits lo hi;decide)⟩

private theorem junction_path [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (W : Passage L) (five : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (ordinary : W.turn 0=.adjacent)
    (x u v : P L) (gate : W.q 0=x.1) (xu : L.J.Adj x u) (xv : L.J.Adj x v)
    (freshU : u.1∉Set.range W.q) (freshV : v.1∉Set.range W.q)
    (near : turnAt L u x v=.adjacent) :
    InPiece G (body L (Set.range W.q)) ((L.tile x.1).point (portTo L x u)) ((L.tile x.1).point (portTo L x v)) 15 := by
  obtain ⟨wm,w10⟩ := crown_tail W five ordinary
  have pent : (L.tile (W.q 0)).isPent := gate ▸ x.2
  have wa : pentKind (W.en 0) (W.ex' 0)=.adjacent := by simpa [Passage.turn,Tile.turn,pent] using ordinary
  have ed (i) : G.Adj ((L.tile x.1).point i) ((L.tile x.1).point (i+1)) := by
    have px := x.2
    cases e : L.tile x.1 with
    | pent c iso => exact c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))
    | theta f h => rw [e] at px;exact px.elim
  have diff (k : Fin 5) (side : k=W.en 0 ∨ k=W.ex' 0)
      (z : P L) (wire : L.J.Adj x z) (fresh : z.1∉Set.range W.q) : k≠portTo L x z := by
    intro eq
    obtain ⟨i,ei⟩ := gate_neighbor W cubic wm k side
    rw [gate,eq] at ei
    have dest : L.dest x.1 (portTo L x z)=z.1 := congrArg Prod.fst (L.mate_of_wire cubic (port_wire L cubic no4 no8 wire))
    exact fresh ⟨i.succ,ei.symm.trans dest⟩
  have op := (cut W wm 10 w10).symm
  have df := exterior_disjoint_gate W
  rw [gate] at op df
  have got := Erdos64TriangleDetour.ordinary_detour (L.tile x.1).point ed near wa (W.ne 0)
    (diff _ (.inl rfl) u xu freshU) (diff _ (.inl rfl) v xv freshV)
    (diff _ (.inr rfl) u xu freshU) (diff _ (.inr rfl) v xv freshV) op df
  obtain ⟨l,len,nd,chain,head,last,mem⟩ := got
  refine ⟨l,len,nd,chain,head,last,fun w hw => ?_⟩
  rcases mem w hw with outside|onGate
  · obtain ⟨i,wi⟩ := Set.mem_iUnion.mp outside
    exact ⟨W.q i.succ,⟨i.succ,rfl⟩,wi⟩
  · obtain ⟨k,rfl⟩ := onGate
    exact ⟨x.1,⟨0,gate⟩,(L.tile x.1).mem k⟩

/-- Each distinguished ring has a 10-vertex exterior path. Inserting a
five-vertex crossing at each junction gives two 15-vertex sides of the
triangle; its third pentagon contributes the final two vertices. -/
theorem double_detour [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (W Z : Passage L) (hw : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (hz : Z.pattern 4 1 0 ∨ Z.pattern 4 0 1)
    (ow : W.turn 0=.adjacent) (oz : Z.turn 0=.adjacent) (apart : Disjoint (Set.range W.q) (Set.range Z.q))
    (T : Triangle L) (x y : P L) (gx : W.q 0=x.1) (gy : Z.q 0=y.1)
    (tx : x∈T.vertices) (ty : y∈T.vertices)
    (singleW : ∀ z∈T.vertices,z.1∈Set.range W.q → z=x) (singleZ : ∀ z∈T.vertices,z.1∈Set.range Z.q → z=y) :
    cycleGraph 32 ⊑ G := by
  have xy : x≠y := by
    intro e;exact Set.disjoint_left.mp apart (show x.1∈Set.range W.q from ⟨0,gx⟩) (e ▸ (show y.1∈Set.range Z.q from ⟨0,gy⟩))
  obtain ⟨z,tz,zx,zy⟩ := T.third_vertex tx ty
  have xa := T.adjacent tx ty xy;have ya := T.adjacent ty tz zy.symm;have za := T.adjacent tz tx zx
  have xz := triangle_turn T ty tx tz xy.symm zy.symm zx.symm
  have yz := triangle_turn T tz ty tx zy zx xy.symm
  have zz := triangle_turn T tx tz ty zx.symm xy zy
  have zw : z.1∉Set.range W.q := fun h => zx (singleW z tz h)
  have zz' : z.1∉Set.range Z.q := fun h => zy (singleZ z tz h)
  have pw := junction_path cubic no4 no8 W hw ow x z y gx za.symm xa zw (fun h => xy (singleW y ty h).symm) xz
  have pz := junction_path cubic no4 no8 Z hz oz y x z gy xa.symm ya (fun h => xy (singleZ x tx h)) zz' yz
  have pn := distinct_ports L cubic no4 no8 ya.symm za xy.symm
  have third := (L.tile z.1).pent_paths z.2 pn (n:=2) (show (pentKind (portTo L z y) (portTo L z x)).cost 2 by
    change (turnAt L y z x).cost 2;rw [zz];exact .inl rfl)
  let entry : Fin 3 → V := ![(L.tile x.1).point (portTo L x z),(L.tile y.1).point (portTo L y x),
    (L.tile z.1).point (portTo L z y)]
  let exit' : Fin 3 → V := ![(L.tile x.1).point (portTo L x y),(L.tile y.1).point (portTo L y z),
    (L.tile z.1).point (portTo L z x)]
  have wx := body_disjoint (L:=L) apart
  have wz := body_tile (L:=L) zw;have yz' := body_tile (L:=L) zz'
  let R : Ring G 3 := {
    piece := ![body L (Set.range W.q),body L (Set.range Z.q),(L.tile z.1).carrier],entry := entry,exit := exit'
    apart := by
      intro i j ne;fin_cases i <;> fin_cases j
      all_goals first | exact (ne rfl).elim | exact wx | exact wx.symm | exact wz | exact wz.symm | exact yz' | exact yz'.symm
    link := by
      intro i;fin_cases i
      exacts [(port_wire L cubic no4 no8 xa).2,(port_wire L cubic no4 no8 ya).2,(port_wire L cubic no4 no8 za).2] }
  apply R.lift ![15,15,2] _ _ (by decide)
  · intro i;fin_cases i;exacts [pw,pz,third]
  · simp [Fin.sum_univ_succ]

theorem start_range (W : Passage L) (i : Fin (W.m+1)) :
    Set.range (Erdos64MixedTriangleContact.startAt W i).q=Set.range W.q := by
  ext q;constructor
  · rintro ⟨j,e⟩;change Fin (W.m+1) at j;exact ⟨i+j,e⟩
  · rintro ⟨j,e⟩;refine ⟨j-i,?_⟩
    change W.q (i+(j-i))=q;simpa using e

/-- The gate can occur at any position in either of the two oriented rings. -/
theorem disjoint_crowns [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (W Z : Passage L) (hw : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (hz : Z.pattern 4 1 0 ∨ Z.pattern 4 0 1)
    (i : Fin (W.m+1)) (j : Fin (Z.m+1)) (ow : W.turn i=.adjacent) (oz : Z.turn j=.adjacent)
    (apart : Disjoint (Set.range W.q) (Set.range Z.q)) (T : Triangle L) (x y : P L)
    (gx : W.q i=x.1) (gy : Z.q j=y.1) (tx : x∈T.vertices) (ty : y∈T.vertices)
    (sw : ∀ z∈T.vertices,z.1∈Set.range W.q → z=x) (sz : ∀ z∈T.vertices,z.1∈Set.range Z.q → z=y) :
    cycleGraph 32 ⊑ G := by
  let A := Erdos64MixedTriangleContact.startAt W i;let B := Erdos64MixedTriangleContact.startAt Z j
  have pat (U : Passage L) (k : Fin (U.m+1)) (hh : U.pattern 4 1 0 ∨ U.pattern 4 0 1) :=
    hh.imp (Erdos64MixedTriangleContact.start_pattern U k) (Erdos64MixedTriangleContact.start_pattern U k)
  have rw' := start_range W i;have rz := start_range Z j
  refine double_detour cubic no4 no8 A B (pat W i hw) (pat Z j hz) ?_ ?_ ?_ T x y ?_ ?_ tx ty ?_ ?_
  · change W.turn (i+(0 : Fin (W.m+1)))=.adjacent;rw [add_zero];exact ow
  · change Z.turn (j+(0 : Fin (Z.m+1)))=.adjacent;rw [add_zero];exact oz
  · simpa only [A,B,rw',rz] using apart
  · change W.q (i+(0 : Fin (W.m+1)))=x.1;rw [add_zero];exact gx
  · change Z.q (j+(0 : Fin (Z.m+1)))=y.1;rw [add_zero];exact gy
  · simpa only [A,rw'] using sw
  · simpa only [B,rz] using sz

/-- All exceptional mixed five-rings meeting a fixed ordinary triangle
use the same theta piece. -/
theorem one_dyad [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (F H : Based L) (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (fx : x.1∈Set.range F.q) (hy : y.1∈Set.range H.q) : F.q 0=H.q 0 := by
  by_contra diff
  obtain ⟨i,gi⟩ := fx;obtain ⟨j,gj⟩ := hy
  have near (A : Based L) (u : Fin 5) (z : P L) (same : A.q u=z.1) : A.passage.turn u=.adjacent := by
    have ne : u≠0 := by rintro rfl;exact A.dyad (same ▸ z.2)
    exact (A.turn u).trans (if_neg ne)
  have apart := F.disjoint cubic no16 no32 H diff
  exact no32 (disjoint_crowns cubic no4 no8 F.passage H.passage (.inr F.pattern) (.inr H.pattern)
    i j (near F i x gi) (near H j y gj) apart T x y gi gj tx ty
    (fun z hz e => at_most_one cubic no4 no8 no16 F T hz tx e ⟨i,gi⟩)
    (fun z hz e => at_most_one cubic no4 no8 no16 H T hz ty e ⟨j,gj⟩))

end Erdos64DisjointCrownsTriangle
