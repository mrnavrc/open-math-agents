import Erdos64TouchingCrowns
import Erdos64PureTriangle
import Erdos64LongTriangle

/-! A common pentagon of two marked rings cannot give a second occupied
vertex of the same ordinary triangle. -/
namespace Erdos64PrivateMarks
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64TriangleRouting
open Erdos64MixedTriangleContact Erdos64SingleSplice
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)

omit [Fintype V] [DecidableRel G.Adj] in
theorem opp_mem (C : Five (L:=L)) {p : P L} (h : p∈(crown C).opposite) : p∈Set.range C.q := by
  rcases (show p=C.q 2 ∨ p=C.q 3 from h) with e|e;exact ⟨2,e.symm⟩;exact ⟨3,e.symm⟩

include cubic no4 no8 no32 in
theorem private_distant (F D : Five (L:=L)) (bf : Based F) (bd : Based D)
    {i j : Fin 5} (eq : F.q i=D.q j)
    (only : ∀ u v : P L,u∈Set.range F.q → u∈Set.range D.q → v∈Set.range F.q → v∈Set.range D.q → u=v) :
    i=0 ∨ j=0 := by
  by_contra! h
  let W := Erdos64LongFive.Pure.passage F cubic no4 no8
  let Z := Erdos64LongFive.Pure.passage D cubic no4 no8
  let A := startAt W i;let B := startAt Z j
  have far (u : Fin 4) (v : Fin 4) : A.q u.succ≠B.q v.succ := by
    intro e
    have same : F.q (i+u.succ)=D.q (j+v.succ) := Subtype.ext e
    have z := only _ _ ⟨i+u.succ,rfl⟩ ⟨j+v.succ,same.symm⟩ ⟨i,rfl⟩ ⟨j,eq.symm⟩
    exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact F.q.injective z))
  have a0 : A.turn 0=.adjacent := by
    change W.turn (i+(0:Fin 5))=_;rw [add_zero];exact (congrFun (Erdos64LongFive.Pure.passage_turn F cubic no4 no8) i).trans (bf.2 i h.1)
  have b0 : B.turn 0=.adjacent := by
    change Z.turn (j+(0:Fin 5))=_;rw [add_zero];exact (congrFun (Erdos64LongFive.Pure.passage_turn D cubic no4 no8) j).trans (bd.2 j h.2)
  apply no32 (shared_ordinary_forces_32 A B cubic
    (.inl (start_pattern W i (Erdos64LongFive.Pure.passage_pattern F cubic no4 no8 (based_count F bf))))
    (.inl (start_pattern Z j (Erdos64LongFive.Pure.passage_pattern D cubic no4 no8 (based_count D bd)))) a0 b0 _ far)
  change (F.q (i+0)).1=(D.q (j+0)).1;simp only [add_zero];exact congrArg Subtype.val eq

include cubic no4 no8 no16 no32 in
theorem pure_pair_touch (T : Triangle L) (F D : Five (L:=L)) (bf : Based F) (bd : Based D)
    {x y : P L} (mx : x∈(crown F).opposite) (my : y∈(crown D).opposite)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (meet : ∃ z,z∈Set.range F.q ∧ z∈Set.range D.q)
    (only : ∀ u v : P L,u∈Set.range F.q → u∈Set.range D.q → v∈Set.range F.q → v∈Set.range D.q → u=v) : False := by
  obtain ⟨z,⟨i,hi⟩,⟨j,hj⟩⟩ := meet
  have touch (A : Five (L:=L)) (b : Based A) {v : P L} (m : v∈(crown A).opposite) (t : v∈T.vertices)
      (u : P L) (ut : u∈T.vertices) (uf : u∈Set.range A.q) : u=v :=
    Erdos64PureTriangle.at_most_one cubic no4 no8 no16 A (based_count A b) T ut t uf (opp_mem A m)
  rcases private_distant cubic no4 no8 no32 F D bf bd (hi.trans hj.symm) only with rfl|rfl
  · have dz : F.q 0∈Set.range D.q := ⟨j,hj.trans hi.symm⟩
    exact Erdos64TouchingCrowns.pure_pure cubic no4 no8 no16 T F D bf mx tx ty xy (touch F bf mx tx) (touch D bd my ty)
      (fun u cu du => only u _ cu du ⟨0,rfl⟩ dz) (opp_mem D my) dz
  · have fz : D.q 0∈Set.range F.q := ⟨i,hi.trans hj.symm⟩
    exact Erdos64TouchingCrowns.pure_pure cubic no4 no8 no16 T D F bd my ty tx xy.symm (touch D bd my ty) (touch F bf mx tx)
      (fun u du cu => only u _ cu du fz ⟨0,rfl⟩) (opp_mem F mx) fz

include cubic no4 no8 no16 no32 in
theorem mixed_pure_touch (T : Triangle L) (B : Erdos64LongDisjoint.Based L) (F : Five (L:=L)) (bf : Based F)
    {x y : P L} (mx : x∈(crown F).opposite) (by' : y.1∈Set.range B.q)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (meet : ∃ z : P L,z∈Set.range F.q ∧ z.1∈Set.range B.q) : False := by
  have only (z : P L) (fz : z∈Set.range F.q) (bz : z.1∈Set.range B.q) : z=F.q 0 := by
    obtain ⟨i,rfl⟩ := fz;obtain ⟨j,hj⟩ := bz
    have far := Erdos64LongFive.Long.only_distant cubic no4 no8 no16 no32 B F (based_count F bf) hj
    by_cases zero : i=0
    · rw [zero]
    · rw [bf.2 i zero] at far;contradiction
  obtain ⟨z,fz,bz⟩ := meet
  have gate : (F.q 0).1∈Set.range B.q := only z fz bz ▸ bz
  apply Erdos64TouchingCrowns.pure_long cubic no4 no8 no16 no32 T F B.passage bf B.pattern mx tx ty xy _ _ only by' gate
  · intro u tu fu;exact Erdos64PureTriangle.at_most_one cubic no4 no8 no16 F (based_count F bf) T tu tx fu (opp_mem F mx)
  · intro u tu bu;exact Erdos64LongTriangle.at_most_one cubic no4 no8 no16 B T tu ty bu by'
end Erdos64PrivateMarks
