import Erdos64MixedPentagons
/-! Counting consecutive pentagons along a first-return segment. -/
namespace Erdos64MixedCount
open Erdos64MixedRings Finset

def tally (p : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if p s then 1 else 0)+tally p (s+1) n

theorem tally_le (p : ℕ → Bool) (s n : ℕ) : tally p s n≤n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := ih (s+1)
    unfold tally;split <;> omega

theorem tally_last (p : ℕ → Bool) (s n : ℕ) :
    tally p s (n+1)=tally p s n + (if p (s+n) then 1 else 0) := by
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    change _+tally p (s+1) (n+1)=_+tally p (s+1) n+_
    rw [ih]
    simp [Nat.add_left_comm,Nat.add_comm]

/-- Each occurrence of a nonpentagon separates two runs of at most two pentagons. -/
theorem bounded_runs (p : ℕ → Bool) (s n : ℕ)
    (runs : ∀ u,s≤u → u+2<s+n → p u=true → p (u+1)=true → p (u+2)=false) :
    tally p s n≤2*(n-tally p s n+1) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have le := tally_le p s n
    by_cases small : n≤2
    · omega
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    have tail (d m : ℕ) (de : 1≤d) (eq : d+m=k+3) :
        tally p (s+d) m≤2*(m-tally p (s+d) m+1) :=
      ih m (by omega) (s+d) (fun u hu he => runs u (by omega) (by omega))
    cases a : p s with
    | false =>
      have h := tail 1 (k+2) (by decide) (by omega)
      simpa only [tally,a,Bool.false_eq_true,↓reduceIte,zero_add] using
        (show tally p (s+1) (k+2) ≤ 2*(k+3-tally p (s+1) (k+2)+1) by omega)
    | true =>
      cases b : p (s+1) with
      | false =>
        have h := tail 2 (k+1) (by decide) (by omega)
        have bound := tally_le p (s+2) (k+1)
        change (if p s then 1 else 0)+((if p (s+1) then 1 else 0)+tally p (s+2) (k+1))≤_
        change _≤2*(k+3-((if p s then 1 else 0)+((if p (s+1) then 1 else 0)+tally p (s+2) (k+1)))+1)
        simp only [a,b,↓reduceIte,Bool.false_eq_true,zero_add]
        omega
      | true =>
        have c := runs s le_rfl (by omega) a b
        have h := tail 3 k (by decide) (by omega)
        have bound := tally_le p (s+3) k
        change (if p s then 1 else 0)+((if p (s+1) then 1 else 0)+((if p (s+2) then 1 else 0)+tally p (s+3) k))≤_
        change _≤2*(k+3-((if p s then 1 else 0)+((if p (s+1) then 1 else 0)+((if p (s+2) then 1 else 0)+tally p (s+3) k)))+1)
        simp only [a,b,c,↓reduceIte,Bool.false_eq_true,zero_add]
        omega

theorem sum_bits (p : ℕ → Bool) (s n : ℕ) :
    (∑ i : Fin n,if p (s+i.val) then 1 else 0)=tally p s n := by
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simpa [tally,Fin.val_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      congrArg (fun x : ℕ => (if p s then 1 else 0)+x) (ih (s+1))

theorem total {n : ℕ} (t : Fin n → Turn) :
    count t .adjacent+count t .distant+count t .central=n := by
  unfold count
  simp only [card_filter,←sum_add_distrib]
  have h (i : Fin n) : (if t i=.adjacent then 1 else 0)+(if t i=.distant then 1 else 0)+
      (if t i=.central then 1 else 0)=1 := by cases e : t i <;> simp
  simp [h]

theorem pent_count {n : ℕ} (t : Fin n → Turn) (p : ℕ → Bool) (s : ℕ)
    (spec : ∀ i,t i≠.central ↔ p (s+i.val)=true) :
    count t .adjacent+count t .distant=tally p s n := by
  unfold count;rw [←sum_bits];simp only [card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := spec i
  cases eq : t i <;> simp_all

end Erdos64MixedCount
