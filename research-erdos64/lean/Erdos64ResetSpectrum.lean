import Erdos64MixedPentagons

/-! The distant turn is scheduled on the third pentagon of each run, then every fourth. -/
namespace Erdos64ResetSpectrum
open Erdos64MixedSpectrum

private theorem dyadic_between (l u : ℕ) (hl : 4 ≤ l) (wide : 2*(l-1) ≤ u) :
    ∃ k : ℕ,2 ≤ k ∧ l ≤ 2^k ∧ 2^k ≤ u := by
  let k := (l-1).log2
  have nz : l-1 ≠ 0 := by omega
  have lower : 2^k ≤ l-1 := (Nat.le_log2 nz).mp le_rfl
  have upper : l-1 < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have one : 1 ≤ k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  exact ⟨k+1,by omega,by omega,by rw [pow_succ]; omega⟩

theorem close_pent {a b d : ℕ} (pent : 1 ≤ a+b) (length : 2 ≤ a+b+d)
    (lower : a+b ≤ 4*b+4+2*d) (upper : 4*b ≤ a+b+d+6) (spacing : 3*b ≤ a+b+4)
    (pure : d=0 → a+b≠3 ∧ a+b≠5)
    (triangle : ¬(a=0 ∧ b=2 ∧ d=1)) (five : ¬(a=4 ∧ b=0 ∧ d=1)) :
    ∃ k : ℕ,2 ≤ k ∧ Attain a b d (2^k) := by
  by_cases wide : 2*(lo a b d-1) ≤ hi a b d ∧ 2 ≤ b+d
  · obtain ⟨k,hk,l,u⟩ := dyadic_between _ _ (by dsimp [lo];omega) wide.1
    exact ⟨k,hk,realize ⟨l,u,.inl wide.2⟩⟩
  have near : Fits a b d 4 ∨ Fits a b d 8 ∨ Fits a b d 16 ∨ Fits a b d 32 ∨ Fits a b d 64 := by
    dsimp [Fits,lo,hi] at *
    by_cases dense : 2 ≤ b+d
    · simp only [dense,true_or,and_true] at *
      omega
    · have sb : b=0 ∨ b=1 := by omega
      have sd : d=0 ∨ d=1 := by omega
      rcases sb with rfl|rfl <;> rcases sd with rfl|rfl <;> simp_all <;> omega
  rcases near with h|h|h|h|h
  exacts [⟨2,by decide,realize h⟩,⟨3,by decide,realize h⟩,⟨4,by decide,realize h⟩,
    ⟨5,by decide,realize h⟩,⟨6,by decide,realize h⟩]

theorem close_dyad {a b d : ℕ} (C : ClosingDyad)
    (length : 1 ≤ a+b+d) (doubleLink : a+b+d=1 → d=1)
    (lower : a+b ≤ 4*b+2+2*d) (upper : 4*b ≤ a+b+d+1) :
    ∃ k : ℕ,2 ≤ k ∧ ∃ c,C.cost c ∧ ∃ l,Attain a b d l ∧ l+c=2^k := by
  by_cases dense : 2 ≤ b+d
  · have width : lo a b d+4 ≤ hi a b d := by dsimp [lo,hi];omega
    have twice : 2*(lo a b d+4-1) ≤ hi a b d+6 := by dsimp [lo,hi];omega
    obtain ⟨k,hk,l,u⟩ := dyadic_between _ _ (by omega : 4 ≤ lo a b d+4) twice
    have ends : ∃ s t,2 ≤ s ∧ s ≤ 4 ∧ C.cost s ∧ 6 ≤ t ∧ t ≤ 7 ∧ C.cost t := by
      cases C
      exacts [⟨3,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr (Or.inl rfl))⟩,
        ⟨2,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩,
        ⟨3,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩,
        ⟨4,7,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩]
    obtain ⟨s,t,hs,hs',cs,ht,ht',ct⟩ := ends
    by_cases left : 2^k ≤ hi a b d+s
    · exact ⟨k,hk,s,cs,shift_realize ⟨by omega,by omega,by omega,.inl dense⟩⟩
    · exact ⟨k,hk,t,ct,shift_realize ⟨by omega,by omega,by omega,.inl dense⟩⟩
  · by_cases zero : b=0
    · subst b
      exact sparse_dyad_closing C (by omega) (by omega) (by omega)
    · exact dyad_closing C length doubleLink (by omega) (by omega) (by omega)

end Erdos64ResetSpectrum
