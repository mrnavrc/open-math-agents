import Erdos64MixedCounts

namespace Erdos64ResetWalk
open Erdos64MixedCount

def marked (p : ℕ → Bool) (c : ℕ → Fin 4) (t : ℕ) := p t && decide (c t=3)

private def credit (c : Fin 4) := c.val-1

private theorem phase_step (c : Fin 4) :
    4*(if c=3 then 1 else 0)+(c+1).val=c.val+1 ∧
    3*(if c=3 then 1 else 0)+credit (c+1) ≤ 1+credit c := by
  fin_cases c <;> decide

/-- The phase change telescopes at each pentagon. Resetting the phase to
one costs at most one in the first inequality and two in the second. -/
private theorem telescope (p : ℕ → Bool) (c : ℕ → Fin 4)
    (reset : ∀ t,p t=false → c (t+1)=1) (advance : ∀ t,0<t → p t=true → c (t+1)=c t+1)
    (s n : ℕ) (pos : 0<s) :
    let P := tally p s n
    let B := tally (marked p c) s n
    let d := n-P
    4*B+(c (s+n)).val ≤ P+(c s).val+d ∧ P+(c s).val ≤ 4*B+(c (s+n)).val+2*d ∧
      3*B+credit (c (s+n)) ≤ P+credit (c s) := by
  dsimp only
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    have h := ih (s+1) (by omega)
    rw [show s+1+n=s+(n+1) by omega] at h
    have bd := tally_le p (s+1) n
    have phase := phase_step (c s)
    have size := (c s).isLt
    cases bit : p s with
    | false =>
      have r := reset s bit
      rw [r] at h
      simp only [tally,marked,bit,Bool.false_and,Bool.false_eq_true,↓reduceIte,zero_add]
      change _ ∧ _ ∧ _ at h
      simp only [credit,Fin.val_one] at *
      omega
    | true =>
      have r := advance s pos bit
      rw [r] at h
      simp only [tally,marked,bit,Bool.true_and,decide_eq_true_eq,↓reduceIte]
      change _ ∧ _ ∧ _ at h
      omega

theorem bounds (p : ℕ → Bool) (c : ℕ → Fin 4)
    (reset : ∀ t,p t=false → c (t+1)=1) (advance : ∀ t,0<t → p t=true → c (t+1)=c t+1)
    (s n : ℕ) (pos : 0<s) :
    let P := tally p s n
    let B := tally (marked p c) s n
    let d := n-P
    4*B ≤ P+(c s).val+d ∧ P+(c s).val ≤ 4*B+3+2*d ∧ 3*B ≤ P+2 := by
  dsimp only
  have h := telescope p c reset advance s n pos
  have e := (c (s+n)).isLt
  have a := (c s).isLt
  dsimp [credit] at h
  omega

end Erdos64ResetWalk
