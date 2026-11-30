import Mathlib

/-! The first-return and length estimates for a mixed factor of dyads and at most
two pentagons. The companion manuscript supplies the graph realization. -/
namespace Erdos64DyadExceptions

/-- Once two central turns are available, each unit gap between adjacent
multiples of three can be filled. The sum is the number of edges in the lift. -/
theorem interval {m n : ℕ} (hm : 2 ≤ m) (lo : 3*m ≤ n) (hi : n ≤ 7*m) :
    ∃ x ≤ m, ∃ y ≤ m, 3*m+3*x+y = n := by
  let d := n-3*m
  let x := min m (d/3)
  refine ⟨x,min_le_left ..,d-3*x,?_,?_⟩ <;> dsimp [x,d] <;> omega

private theorem power_above (lo : ℕ) (large : 4 ≤ lo) :
    ∃ k : ℕ, 2 ≤ k ∧ lo ≤ 2^k ∧ 2^k ≤ 2*lo := by
  let k := (lo-1).log2
  have nz : lo-1 ≠ 0 := by omega
  have lower : 2^k ≤ lo-1 := (Nat.le_log2 nz).mp le_rfl
  have upper : lo-1 < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have one : 1 ≤ k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  exact ⟨k+1,by omega,by omega,by rw [pow_succ]; omega⟩

/-- The interior has m regular dyads and at most one adjacent-port pentagon.
A closing route of cost four or five suffices, for every positive m. -/
theorem exceptional_lift {m c : ℕ} (positive : 1 ≤ m) (pentagon : Bool)
    (close : c=4 ∨ c=5) :
    ∃ x ≤ m, ∃ y ≤ m, ∃ p : ℕ, (if pentagon then p=2 ∨ p=5 else p=0) ∧
      ∃ k : ℕ, 2 ≤ k ∧ 3*m+3*x+y+p+c=2^k := by
  by_cases one : m=1
  · subst m
    cases pentagon <;> rcases close with rfl|rfl
    · exact ⟨0,by decide,1,by decide,0,rfl,3,by decide,by decide⟩
    · exact ⟨0,by decide,0,by decide,0,rfl,3,by decide,by decide⟩
    · exact ⟨1,by decide,1,by decide,5,Or.inr rfl,4,by decide,by decide⟩
    · exact ⟨1,by decide,0,by decide,5,Or.inr rfl,4,by decide,by decide⟩
  let p : ℕ := if pentagon then 2 else 0
  have choice : (if pentagon then p=2 ∨ p=5 else p=0) := by cases pentagon <;> simp [p]
  have small : p ≤ 2 := by cases pentagon <;> simp [p]
  have pick : ∃ k : ℕ, 2 ≤ k ∧ 3*m+p+c ≤ 2^k ∧ 2^k ≤ 7*m+p+c := by
    by_cases three : m ≤ 3
    · exact ⟨4,by decide,by norm_num; omega,by norm_num; omega⟩
    by_cases six : m ≤ 6
    · exact ⟨5,by decide,by norm_num; omega,by norm_num; omega⟩
    obtain ⟨k,hk,lo,hi⟩ := power_above (3*m+p+c) (by omega)
    exact ⟨k,hk,lo,by omega⟩
  obtain ⟨k,hk,lo,hi⟩ := pick
  obtain ⟨x,hx,y,hy,eq⟩ := interval (m:=m) (n:=2^k-p-c) (by omega) (by omega) (by omega)
  exact ⟨x,hx,y,hy,p,choice,k,hk,by omega⟩

/-- A first repeated piece, starting at one marked piece when there are at
most two, leaves at most one marked piece strictly inside the return.
Forbidding an immediate return at a marked interior piece guarantees
at least one unmarked piece in the interior. -/
theorem marked_first_return {Q : Type*} [Finite Q] (r : ℕ → Q) (marked : Q → Prop)
    (two : ∀ u v, marked u → marked v → u ≠ r 0 → v ≠ r 0 → u=v)
    (cross : ∀ n, r n ≠ r (n+1))
    (avoid : ∀ n, marked (r (n+1)) → r n ≠ r (n+2)) :
    ∃ s t : ℕ, s+1 < t ∧ r s=r t ∧ Set.InjOn r (Set.Iio t) ∧
      (∀ i j, s < i → i < t → s < j → j < t → marked (r i) → marked (r j) → i=j) ∧
      ∃ i,s < i ∧ i < t ∧ ¬marked (r i) := by
  classical
  have collision : ∃ t, ∃ s < t, r s=r t := by
    have h : ¬ Function.Injective r := not_injective_infinite_finite r
    simp only [Function.Injective,not_forall] at h
    obtain ⟨i,j,h⟩ := h
    have eq : r i=r j := by tauto
    have ne : i≠j := by tauto
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨j,i,l,eq⟩
    · exact ⟨i,j,l,eq.symm⟩
  let t := Nat.find collision
  obtain ⟨s,st,back⟩ := Nat.find_spec collision
  change s < t at st
  change r s=r t at back
  have length : s+1 < t := by
    by_contra! h
    exact cross s (by simpa only [show s+1=t by omega] using back)
  have unique : Set.InjOn r (Set.Iio t) := by
    intro i hi j hj eq
    change i < t at hi
    change j < t at hj
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · exact Nat.find_min collision hj ⟨i,h,eq⟩
    · exact Nat.find_min collision hi ⟨j,h,eq.symm⟩
  have away {i} (ls : s < i) (lt : i < t) : r i ≠ r 0 := by
    intro e
    have h := unique lt (show 0 < t by omega) e
    omega
  have atMost (i j : ℕ) (si : s < i) (it : i < t) (sj : s < j) (jt : j < t)
      (mi : marked (r i)) (mj : marked (r j)) : i=j :=
    unique it jt (two _ _ mi mj (away si it) (away sj jt))
  refine ⟨s,t,length,back,unique,atMost,?_⟩
  by_cases first : marked (r (s+1))
  · have more : s+2 < t := by
      by_contra! h
      exact avoid s first (by simpa only [show s+2=t by omega] using back)
    refine ⟨s+2,by omega,more,fun bad => ?_⟩
    have clash := atMost (s+1) (s+2) (by omega) length (by omega) more first bad
    omega
  · exact ⟨s+1,by omega,length,first⟩

end Erdos64DyadExceptions
