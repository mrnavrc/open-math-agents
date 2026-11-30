import Erdos64MixedBranch

namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount
variable {Q V : Type*} {G : SimpleGraph V}

def tick (c : ℕ) : Bool := decide (c%4=3)

section
variable [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include cubic no4 no8

theorem Layout.clock_exit [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj]
    (x y : Q) (low : ∀ q (p : (L.tile q).isPent),q≠x → q≠y → L.J.degree ⟨q,p⟩≤2)
    (q : Q) (i : Fin 5) (far : Bool) : ∃ j, i≠j ∧ L.dest q j≠q ∧
      ((L.tile q).isPent → pentKind i j=pentTurn far ∧ L.dest q j≠L.dest q i ∧
        (q≠x → q≠y → (L.tile (L.dest q i)).isPent → ¬(L.tile (L.dest q j)).isPent)) ∧
      (¬(L.tile q).isPent → Regular (numbering i) (numbering j)) := by
  classical
  by_cases p : (L.tile q).isPent
  · by_cases h : (q≠x ∧ q≠y) ∧ (L.tile (L.dest q i)).isPent
    · obtain ⟨j,ij,kind,exitD⟩ := L.low_select_kind cubic no4 no8 p i far h.2 (low q p h.1.1 h.1.2)
      exact ⟨j,ij,L.pent_cross cubic no4 p j,fun _ => ⟨kind,fun e => exitD (e ▸ h.2),fun _ _ _ => exitD⟩,
        fun np => (np p).elim⟩
    · obtain ⟨j,ij,kind,avoid⟩ := L.pent_select cubic no4 no8 p i far (·=L.dest q i)
        (fun _ _ a b _ _ => a.trans b.symm) (fun _ a => Or.inr a.symm)
      exact ⟨j,ij,L.pent_cross cubic no4 p j,fun _ => ⟨kind,avoid,fun qx qy inc => (h ⟨⟨qx,qy⟩,inc⟩).elim⟩,
        fun np => (np p).elim⟩
  · obtain ⟨j,h,out⟩ := L.dyad_turn cubic no4 p i
    have ij : i≠j := by rintro rfl;rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact b a
    exact ⟨j,ij,out,fun yes => (p yes).elim,fun _ => h⟩

open Classical in
/-- The clock counts only pentagons strictly after the prescribed start.
Its initial phase puts the first distant turn at the third such pentagon. -/
theorem Layout.clock_walk [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj]
    (x y : Q) (low : ∀ q (p : (L.tile q).isPent),q≠x → q≠y → L.J.degree ⟨q,p⟩≤2)
    (edge : L.Joins x y) :
    ∃ (z : ℕ → Q × Fin 5) (out : ℕ → Fin 5) (clock : ℕ → ℕ), (z 0).1=x ∧ (z 1).1=y ∧
      (∀ t,z (t+1)=L.mate ((z t).1,out t)) ∧ (∀ t,(z t).1≠(z (t+1)).1) ∧
      (∀ t,0<t → (z t).2≠out t) ∧
      (∀ t,0<t → ¬(L.tile (z t).1).isPent → Regular (numbering (z t).2) (numbering (out t))) ∧
      clock 1=1 ∧ (∀ t,clock (t+2)=clock (t+1)+
        (if (L.tile (z (t+1)).1).isPent then 1 else 0)) ∧
      ∀ t,(L.tile (z (t+1)).1).isPent →
        pentKind (z (t+1)).2 (out (t+1))=pentTurn (tick (clock (t+1))) ∧ (z (t+2)).1≠(z t).1 ∧
        ((z (t+1)).1≠x → (z (t+1)).1≠y → (L.tile (z t).1).isPent → ¬(L.tile (z (t+2)).1).isPent) := by
  classical
  choose sel different cross pent dyad using L.clock_exit cubic no4 no8 x y low
  obtain ⟨seed,other,wire⟩ := edge
  let f (v : (Q × Fin 5) × ℕ) :=
    (L.mate (v.1.1,sel v.1.1 v.1.2 (tick v.2)),v.2 + if (L.tile v.1.1).isPent then 1 else 0)
  let state : ℕ → (Q × Fin 5) × ℕ := Nat.rec ((x,seed),1) (fun t v =>
    if t=0 then (L.mate (x,seed),1) else f v)
  let z (t : ℕ) := (state t).1
  let clock (t : ℕ) := (state t).2
  let out (t : ℕ) := if t=0 then seed else sel (z t).1 (z t).2 (tick (clock t))
  have step (t : ℕ) : z (t+1)=L.mate ((z t).1,out t) := by cases t <;> rfl
  have prev (t : ℕ) : L.dest (z (t+1)).1 (z (t+1)).2=(z t).1 := by
    unfold Layout.dest;rw [Prod.mk.eta,step,L.mate_involutive cubic]
  have one : (z 1).1=y := congrArg Prod.fst (L.mate_of_wire cubic wire)
  refine ⟨z,out,clock,rfl,one,step,?_,?_,?_,rfl,fun _ => rfl,?_⟩
  · intro t
    cases t with
    | zero => change x≠(z 1).1;rw [one];exact wire.1
    | succ t => rw [step (t+1)];exact (cross _ _ _).symm
  · rintro (_|t) h
    · omega
    · exact different _ _ _
  · rintro (_|t) h
    · omega
    · exact dyad _ _ _
  · intro t p
    obtain ⟨kind,avoid,leave⟩ := pent _ _ (tick (clock (t+1))) p
    rw [prev] at avoid leave
    have next : L.dest (z (t+1)).1 (sel (z (t+1)).1 (z (t+1)).2 (tick (clock (t+1))))=(z (t+2)).1 :=
      congrArg Prod.fst (step (t+1)).symm
    rw [next] at avoid leave
    exact ⟨kind,avoid,leave⟩
end

end Erdos64MixedNetwork
