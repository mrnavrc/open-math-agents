import Mathlib

/-! A finite interval qualification for the modular cycle-length argument in
Duran Ballester's 2026 working paper on the Erdős–Gyárfás problem. -/

namespace Erdos64PaperReview

/-- All lengths supplied by at most `copies` increments and an independently
available offset between zero and `width`, inclusive. -/
def Block (base step copies width n : ℕ) : Prop :=
  ∃ t ≤ copies, ∃ r ≤ width, n = base + step*t + r

/-- A residue test recognizes a length exactly when its quotient is in range. -/
theorem block_iff {base step copies width n : ℕ} (width_lt : width < step) :
    Block base step copies width n ↔
      base ≤ n ∧ (n-base)/step ≤ copies ∧ (n-base)%step ≤ width := by
  constructor
  · rintro ⟨t,ht,r,hr,rfl⟩
    have small : r < step := lt_of_le_of_lt hr width_lt
    have pos : 0 < step := Nat.zero_lt_of_lt width_lt
    have cut : base + step*t + r - base = r + step*t := by omega
    rw [cut,Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,zero_add]
    exact ⟨by omega,ht,hr⟩
  · rintro ⟨low,quot,rem⟩
    refine ⟨(n-base)/step,quot,(n-base)%step,rem,?_⟩
    have := Nat.mod_add_div (n-base) step
    omega

private theorem dyadic_scale (s k : ℕ) : (2:ℕ)^(k+4*s)=2^k * 16^s := by
  rw [pow_add,pow_mul];norm_num

private theorem scale_residue (s : ℕ) : 16^s%15=1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ,Nat.mul_mod,ih]

/-- Arbitrarily large bounded spectra have an admissible dyadic residue and
straddle a power of two, even though no member of the spectrum is dyadic. -/
theorem missed_power_at_every_scale (s : ℕ) :
    let scale := 16^s
    let base := 167*scale
    let copies := 10*scale
    base < 2^(8+4*s) ∧ 2^(8+4*s) < base+15*copies+12 ∧
      2^(9+4*s)%15=base%15 ∧
      ∀ k : ℕ, ¬Block base 15 copies 12 (2^k) := by
  dsimp only
  have pos : 0 < (16:ℕ)^s := by positivity
  have residue := scale_residue s
  rw [dyadic_scale s 8,dyadic_scale s 9]
  norm_num only [Nat.reducePow]
  refine ⟨by omega,by omega,by omega,?_⟩
  rintro k ⟨t,ht,r,hr,e⟩
  by_cases low : k ≤ 7+4*s
  · have h := Nat.pow_le_pow_right (by decide : 0<2) low
    rw [dyadic_scale s 7] at h;norm_num only [Nat.reducePow] at h;omega
  by_cases high : 9+4*s ≤ k
  · have h := Nat.pow_le_pow_right (by decide : 0<2) high
    rw [dyadic_scale s 9] at h;norm_num only [Nat.reducePow] at h;omega
  have k_eq : k=8+4*s := by omega
  rw [k_eq,dyadic_scale s 8] at e;norm_num only [Nat.reducePow] at e;omega

#print axioms block_iff
#print axioms missed_power_at_every_scale

end Erdos64PaperReview
