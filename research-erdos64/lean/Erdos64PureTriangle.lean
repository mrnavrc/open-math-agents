import Erdos64LongFive
import Erdos64LongRings
import Erdos64LongTriangle

/-! Exceptional pure five-rings can meet ordinary triangles at one ordinary pentagon only. -/
namespace Erdos64PureTriangle
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64MixedSpectrum
open Erdos64TriangleRouting Erdos64LongRings Erdos64LongTriangle Erdos64SingleSplice Erdos64MixedTriangleContact
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ z,G.degree z=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)

include cubic no4 no8 no16 in
theorem edge_detour (B : Five (L:=L)) (one : count (B.turn L) .distant=1)
    (T : Triangle L) (m0 : B.q 0∈T.vertices) (m1 : B.q 1∈T.vertices) : False := by
  let sq := square_free L cubic no8 no16
  have Bne {i j : Fin 5} (h : i≠j) : B.q i≠B.q j := B.q.injective.ne h
  have n01 := Bne (by decide : (0:Fin 5)≠1)
  obtain ⟨z,tz,z0,z1⟩ := T.third_vertex m0 m1
  have z0a := T.adjacent tz m0 z0
  have z1a := T.adjacent tz m1 z1
  have z2 : z≠B.q 2 := by
    intro e;rw [e] at z0a;exact (crown B).no_chord sq 0 z0a.symm
  have z3 : z≠B.q 3 := by
    intro e;rw [e] at z0a;exact (crown B).no_chord sq 3 z0a
  have z4 : z≠B.q 4 := by
    intro e;rw [e] at z1a;exact (crown B).no_chord sq 4 z1a
  let l := [B.q 0,z,B.q 1,B.q 2,B.q 3,B.q 4]
  have nd : l.Nodup := by
    simp [l,B.q.injective.eq_iff,z0.symm,z1,z2,z3,z4]
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let A : Polygon L 5 := ⟨q,by
    intro i;fin_cases i
    exacts [z0a.symm,z1a,B.edge 1,B.edge 2,B.edge 3,B.edge 4]⟩
  have oneA (i j : Fin 5) (ne : i≠j) : B.turn L i=.adjacent ∨ B.turn L j=.adjacent := by
    by_contra! bad
    obtain ⟨k,unique⟩ := Finset.card_eq_one.mp one
    have test (u : Fin 5) : B.turn L u=.distant ↔ u=k := by simpa using Finset.ext_iff.mp unique u
    exact ne (((test _).mp ((B.possible L i).resolve_left bad.1)).trans
      ((test _).mp ((B.possible L j).resolve_left bad.2)).symm)
  have t1 : A.turn L 1=.adjacent := triangle_turn T m1 tz m0 z1.symm n01.symm z0
  have lower {j : Fin 6} (j1 : (1:Fin 6)≠j) (tj : A.turn L j=.adjacent) : 2≤count (A.turn L) .adjacent := by
    have sub : ({1,j}:Finset (Fin 6))⊆univ.filter (fun i => A.turn L i=.adjacent) := by
      intro i e;rcases Finset.mem_insert.mp e with rfl|e
      exact mem_filter.mpr ⟨mem_univ _,t1⟩
      obtain rfl := mem_singleton.mp e
      exact mem_filter.mpr ⟨mem_univ _,tj⟩
    have size : ({1,j}:Finset (Fin 6)).card=2 := by simp [j1]
    exact size ▸ card_le_card sub
  have atLeast : 2≤count (A.turn L) .adjacent := by
    rcases oneA 2 3 (by decide) with a|b
    exacts [lower (j:=3) (by decide) a,lower (j:=4) (by decide) b]
  have total := A.counts L
  have rigid := Polygon.six_rigid L cubic no4 no8 no16 (D:=A) (by omega)
  rcases oneA 0 1 (by decide) with a|a
  · have nearT := triangle_turn T tz m0 m1 z0 z1 n01
    have nearB : turnAt L (B.q 1) (B.q 0) (B.q 4)=.adjacent := (turn_symm _ _ _).trans a
    have cross : A.turn L 0=.distant := fork_turn nearB nearT
      (distinct_ports L cubic no4 no8 (B.edge 4).symm z0a.symm z4.symm)
    exact (by decide : Turn.adjacent≠.distant) ((rigid 0).symm.trans cross)
  · have nearT := triangle_turn T tz m1 m0 z1 z0 n01.symm
    have cross : A.turn L 2=.distant := fork_turn nearT a
      (distinct_ports L cubic no4 no8 z1a.symm (B.edge 1) z2)
    exact (by decide : Turn.adjacent≠.distant) ((rigid 2).symm.trans cross)

include cubic no4 no8 no16 in
theorem at_most_one (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (fx : x∈Set.range F.q) (fy : y∈Set.range F.q) : x=y := by
  by_contra diff
  obtain ⟨B,hx,hy,bcount⟩ := read_edge F (square_free L cubic no8 no16) fx fy (T.adjacent tx ty diff)
  exact edge_detour cubic no4 no8 no16 B (bcount.trans one) T (hx ▸ tx) (hy ▸ ty)

include cubic no4 no8 no16 in
theorem contact_ordinary (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    (T : Triangle L) (i : Fin 5) (touch : F.q i∈T.vertices) : F.turn L i=.adjacent := by
  apply (F.possible L i).resolve_right
  intro distant
  obtain ⟨j,hj⟩ := touch
  let W := Erdos64LongFive.Pure.passage F cubic no4 no8
  let R := startAt W i
  let Z := T.passage cubic no4 no8 j
  have pat := start_pattern W i (Erdos64LongFive.Pure.passage_pattern F cubic no4 no8 one)
  have far : R.turn 0=.distant := by
    change W.turn (i+(0:Fin 5))=.distant;rw [add_zero]
    exact (congrFun (Erdos64LongFive.Pure.passage_turn F cubic no4 no8) i).trans distant
  have turnZ : Z.turn=fun _ => .adjacent := funext (T.passage_turn cubic no4 no8 j)
  have tp : Z.pattern 3 0 0 := by unfold Passage.pattern;rw [turnZ];simp [count];rfl
  have gate : R.q 0=Z.q 0 := by change (F.q (i+0)).1=(T.q (j+0)).1;simpa using congrArg Subtype.val hj.symm
  have apart (u : Fin R.m) (v : Fin Z.m) : R.q u.succ≠Z.q v.succ := by
    change Fin 4 at u;change Fin 2 at v
    intro e
    have ef : F.q (i+u.succ)=T.q (j+v.succ) := Subtype.ext e
    have t : F.q (i+u.succ)∈T.vertices := ⟨j+v.succ,ef.symm⟩
    have orig : F.q i∈T.vertices := ⟨j,hj⟩
    have eq := F.q.injective (at_most_one cubic no4 no8 no16 F one T t orig ⟨_,rfl⟩ ⟨_,rfl⟩)
    exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact eq))
  exact no16 (distant_splice_of_costs (n:=8) (r:=4) R Z cubic (by change 1≤4;decide) (by change 1≤2;decide)
    (.inl far) gate apart (tail_realizes R pat far (by unfold Fits lo hi;decide))
    (tail_realizes Z tp (congrFun turnZ 0) (by unfold Fits lo hi;decide)))

end Erdos64PureTriangle
