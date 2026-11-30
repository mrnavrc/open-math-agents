import Erdos64ResetResult

/-! Length tests for splicing rings and for deleting a matching of pentagon wires. -/
namespace Erdos64ResetWalk
open SimpleGraph Erdos64MixedCount Erdos64MixedPieces Erdos64MixedSpectrum Erdos64MixedNetwork Erdos64MixedRings

theorem Passage.two_dyads {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G} (W : Passage L)
    {a b : ℕ} (shape : W.pattern a b 2) (lower : 2 ≤ a+b) (upper : a+b ≤ 6) (distant : b ≤ 2) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  by_cases small : a+b ≤ 4
  · exact .inl (W.lift shape (realize (by unfold Fits lo hi; omega)) (by decide))
  · exact .inr (W.lift shape (realize (by unfold Fits lo hi; omega)) (by decide))

/-- First-intersection possibilities along the two routes from the midpoint's neighboring pentagon. -/
theorem first_meeting {a b : ℕ} (lower : 3 ≤ a+b) (upper : a+b ≤ 6) (someB : 1 ≤ b)
    (fewB : b ≤ 2) : Attain a b 0 8 ∨ Attain a b 0 16 ∨ (a=4 ∧ b=1) := by
  have h : Fits a b 0 8 ∨ Fits a b 0 16 ∨ (a=4 ∧ b=1) := by unfold Fits lo hi;omega
  exact h.imp realize (fun h => h.imp_left realize)

/-- A pure three- or five-piece return allowed by the phase rule has only two possible obstructions. -/
theorem pure_short {a b : ℕ} (short : a+b=3 ∨ a+b=5) (spacing : 3*b ≤ a+b+4) :
    Attain a b 0 8 ∨ Attain a b 0 16 ∨ (a=3 ∧ b=0) ∨ (a=4 ∧ b=1) := by
  have h : Fits a b 0 8 ∨ Fits a b 0 16 ∨ (a=3 ∧ b=0) ∨ (a=4 ∧ b=1) := by
    unfold Fits lo hi; omega
  exact h.imp realize (fun h => h.imp_left realize)

/-- All the arbitrary dyad turns used in the single-dyad splices. The pairs (a,b) list
the numbers of adjacent and distant pentagon turns on the new ring. -/
theorem anchor_splice (C : ClosingDyad) {a b : ℕ}
    (cases' : (a=2 ∧ b=0) ∨ (a=1 ∧ b=1) ∨ (a=1 ∧ b=2) ∨
      (a=6 ∧ b=1) ∨ (a=4 ∧ b=1) ∨ (a=3 ∧ b=2)) :
    ∃ c, C.cost c ∧ (ShiftFits a b 0 8 c ∨ ShiftFits a b 0 16 c ∨ ShiftFits a b 0 32 c) := by
  let usable c := C.cost c ∧ (ShiftFits a b 0 8 c ∨ ShiftFits a b 0 16 c ∨ ShiftFits a b 0 32 c)
  have h : usable 2 ∨ usable 3 ∨ usable 4 ∨ usable 5 ∨ usable 6 ∨ usable 7 := by
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals cases C <;> norm_num [usable,ClosingDyad.cost,ShiftFits,Fits,lo,hi]
  rcases h with h|h|h|h|h|h
  exacts [⟨2,h⟩,⟨3,h⟩,⟨4,h⟩,⟨5,h⟩,⟨6,h⟩,⟨7,h⟩]

/-- If one wire is deleted from a pentagon, at most one port in a double link
can be unable to take a requested turn. A double link uses adjacent ports. -/
theorem parallel_pair (u v r : Fin 5) (uv : pentKind u v=.adjacent) :
    (pentKind u r≠.adjacent ∨ pentKind v r≠.adjacent) := by
  have diff (i j : Fin 5) (h : pentKind i j=.adjacent) : j-i=1 ∨ j-i=4 := by
    by_contra missing
    simp [pentKind,missing] at h
  by_contra! both
  have eq : r-u=(r-v)+(v-u) := by abel
  rcases diff u r both.1 with a|a <;> rcases diff v r both.2 with b|b <;>
    rcases diff u v uv with c|c <;> rw [a,b,c] at eq <;> exact absurd eq (by decide)

/-- Replacing a common triangle edge by its other two edges (or bypassing the
middle of a three-pentagon overlap) produces these lengths. -/
theorem triangle_detour {a b : ℕ} (pieces : a+b=3 ∨ a+b=5) (few : b ≤ 2) :
    Attain a b 1 16 := realize (by unfold Fits lo hi; omega)

/-- Splicing an all-adjacent pentagon triangle into two disjoint RAAAA
rings at two different vertices contributes five vertices at each junction. -/
theorem two_triangle_splices : Attain 7 0 2 (32-10) := by
  exact ⟨0,by decide,2,by decide,rfl⟩

theorem Passage.pure_five_spectrum {Q V : Type*} {G : SimpleGraph V} [Fintype V]
    {L : Layout Q G} (W : Passage L) (shape : W.pattern 4 1 0) :
    W.support.ncard=25 ∧ ∀ x y : ℕ, x≤4 → y≤1 → cycleGraph (11+3*x+y) ⊑ G.induce W.support := by
  obtain ⟨a,b,d⟩ := shape
  have total' := total W.turn
  have size := W.support_size
  refine ⟨by omega,?_⟩
  intro x y hx hy
  exact W.support_lift (a:=4) (b:=1) (d:=0) ⟨a,b,d⟩
    ⟨x,by omega,y,by omega,by simp [lo]⟩ (by omega)

end Erdos64ResetWalk
