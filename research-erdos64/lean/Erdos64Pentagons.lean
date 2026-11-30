import FormalConjectures.ErdosProblems.«64»

/-!
# Cycle lengths across a factor of pentagons

The two routes through a pentagon have lengths 1 and 4, or 2 and 3.
On a quotient cycle with q turns, b of the latter type, the attainable
lengths are 2*q+b+3*x+y for 0 ≤ x ≤ q-b, 0 ≤ y ≤ b. The theorems below
verify the arithmetic in the pentagon-factor argument.
-/

namespace Erdos64Pentagons

theorem lift_lengths {a b k : ℕ} (size : a+b = 2^k) :
    ∃ x ≤ a, ∃ y ≤ b, 2*(2^k)+b+3*x+y = 2*(2^k) ∨
      2*(2^k)+b+3*x+y = 4*(2^k) := by
  by_cases hb : b = 0
  · exact ⟨0, by omega, 0, by omega, Or.inl (by omega)⟩
  have coprime : ¬ 3 ∣ 2^k :=
    fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have parts : a = 3 * (a/3) + a%3 := by omega
  have rem : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases rem with r | r | r
  · exact ⟨2*(a/3), by omega, b, le_rfl, Or.inr (by omega)⟩
  · exact ⟨2*(a/3)+1, by omega, b-1, by omega, Or.inr (by omega)⟩
  · have enough : b ≠ 1 := by
      rintro rfl
      exact coprime ⟨a/3+1, by omega⟩
    exact ⟨2*(a/3)+2, by omega, b-2, by omega, Or.inr (by omega)⟩

/-- Two or more turns of the second type fill the gaps between the multiples
of three. The resulting interval runs from 2*q+b through 5*q-b. -/
theorem fill_interval {q b n : ℕ} (hb : 2 ≤ b) (bq : b ≤ q)
    (lo : 2*q+b ≤ n) (hi : n ≤ 5*q-b) :
    ∃ x ≤ q-b, ∃ y ≤ b, 2*q+b+3*x+y = n := by
  let d := n-(2*q+b)
  have gap : n = 2*q+b+d := by dsimp [d]; omega
  by_cases small : d/3 ≤ q-b
  · exact ⟨d/3, small, d%3, by omega, by omega⟩
  · exact ⟨q-b, le_rfl, d-3*(q-b), by omega, by omega⟩

private theorem power_in_double_interval {l : ℕ} (hl : 4 ≤ l) :
    ∃ k : ℕ, 2 ≤ k ∧ l ≤ 2^k ∧ 2^k ≤ 2*l := by
  have nz : l-1 ≠ 0 := by omega
  let k := (l-1).log2
  have below : 2^k ≤ l-1 := (Nat.le_log2 nz).mp le_rfl
  have above : l-1 < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have one : 1 ≤ k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  refine ⟨k+1, by omega, by omega, ?_⟩
  rw [pow_succ]
  omega

/-- The multiples of four from start+1 through start+q-1 give the
prescribed turns, and the closing turn can contribute zero or one. -/
theorem schedule_bounds (start q closing : ℕ) (hq : 1 ≤ q) (hc : closing ≤ 1) :
    (q-1)/4 ≤ (start+(q-1))/4 - start/4 + closing ∧
    (start+(q-1))/4 - start/4 + closing ≤ (q+2)/4+1 := by omega

/-- For a simple first-return cycle, all but its closing turn follow the
schedule with one second-type turn every four steps. This theorem handles
all lengths at least six, including the ends of the dyadic intervals. -/
theorem scheduled_lift {q b : ℕ} (length : 6 ≤ q)
    (lower : (q-1)/4 ≤ b) (upper : b ≤ (q+2)/4+1) :
    ∃ (x : ℕ), x ≤ q-b ∧ ∃ (y : ℕ), y ≤ b ∧ ∃ (k : ℕ), 2 ≤ k ∧
      2*q+b+3*x+y = 2^k := by
  by_cases small : b ≤ 1
  · have one : b = 1 := by omega
    have qs : q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases qs with rfl | rfl | rfl
    · exact ⟨1, by omega, 0, by omega, 4, by decide, by omega⟩
    · exact ⟨0, by omega, 1, by omega, 4, by decide, by omega⟩
    · exact ⟨5, by omega, 0, by omega, 5, by decide, by omega⟩
  have choose {k : ℕ} (hk : 2 ≤ k) (lo : 2*q+b ≤ 2^k) (hi : 2^k ≤ 5*q-b) :
      ∃ (x : ℕ), x ≤ q-b ∧ ∃ (y : ℕ), y ≤ b ∧ ∃ (j : ℕ), 2 ≤ j ∧
        2*q+b+3*x+y = 2^j := by
    obtain ⟨x, hx, y, hy, eq⟩ := fill_interval (by omega : 2 ≤ b) (by omega) lo hi
    exact ⟨x, hx, y, hy, k, hk, eq⟩
  by_cases wide : 3*b ≤ q
  · obtain ⟨k, hk, lo, hi⟩ := power_in_double_interval (by omega : 4 ≤ 2*q+b)
    exact choose hk lo (by omega)
  have windows : (2*q+b ≤ 16 ∧ 16 ≤ 5*q-b) ∨ (2*q+b ≤ 32 ∧ 32 ≤ 5*q-b) ∨
      (2*q+b ≤ 64 ∧ 64 ≤ 5*q-b) := by omega
  rcases windows with h | h | h
  · exact choose (k := 4) (by decide) h.1 h.2
  · exact choose (k := 5) (by decide) h.1 h.2
  · exact choose (k := 6) (by decide) h.1 h.2

/-- The two possible forbidden return vertices already have a common
neighbor along the path. In a square-free graph at most one can also
neighbor the current vertex. Therefore two distinct possible exits suffice. -/
theorem safe_exit {V : Type*} {H : SimpleGraph V}
    (square : ∀ {u v s t}, u ≠ v → H.Adj u s → H.Adj v s →
      H.Adj u t → H.Adj v t → s = t)
    {current middle s t x y : V} (cm : current ≠ middle)
    (ms : H.Adj middle s) (mt : H.Adj middle t) (xy : x ≠ y)
    (cx : H.Adj current x) (cy : H.Adj current y) :
    (x ≠ s ∧ x ≠ t) ∨ (y ≠ s ∧ y ≠ t) := by
  by_contra! bad
  have hx : x = s ∨ x = t := by by_cases h : x = s <;> simp_all
  have hy : y = s ∨ y = t := by by_cases h : y = s <;> simp_all
  exact xy (square cm cx (hx.elim (fun h => h ▸ ms) (fun h => h ▸ mt))
    cy (hy.elim (fun h => h ▸ ms) (fun h => h ▸ mt)))

end Erdos64Pentagons
