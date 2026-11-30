import FormalConjectures.ErdosProblems.«64»
import Mathlib.Data.Finset.Sigma

/-!
# Routing through comparable cycles

A cycle of length L admits any prescribed positive route difference w < L
of the same parity. To handle both parities we take route choices in pairs
when necessary and collect ten copies of each ternary place value.
-/

namespace Erdos64CycleRouting

open Finset
open scoped BigOperators

/-- Every integer from zero through the sum is a subset sum of the list. -/
def Covers (s : List ℕ) := ∀ n ≤ s.sum, ∃ t : List ℕ, t.Sublist s ∧ t.sum = n

theorem extend_interval {s : List ℕ} (h : Covers s) (w : ℕ) (hw : w ≤ s.sum + 1) :
    Covers (w :: s) := by
  intro n hn
  by_cases small : n ≤ s.sum
  · obtain ⟨t,ht,rfl⟩ := h n small
    exact ⟨t,ht.cons _ ,rfl⟩
  · simp only [List.sum_cons] at hn
    have rem : n-w ≤ s.sum := by omega
    obtain ⟨t,ht,hs⟩ := h (n-w) rem
    exact ⟨w :: t, ht.cons_cons _, by simp only [List.sum_cons,hs]; omega⟩

private theorem equal_copies {s : List ℕ} (h : Covers s) (w : ℕ) (hw : w ≤ s.sum+1)
    (n : ℕ) : Covers (List.replicate n w ++ s) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    apply extend_interval ih
    simp only [List.sum_append]
    omega

def seed : ℕ → List ℕ
  | 0 => []
  | r+1 => List.replicate 10 (3^r) ++ seed r

theorem seed_sum (r : ℕ) : (seed r).sum + 5 = 5*3^r := by
  induction r with
  | zero => decide
  | succ r ih => simp only [seed,List.sum_append,List.sum_replicate_nat,pow_succ]; omega

theorem seed_covers (r : ℕ) : Covers (seed r) := by
  induction r with
  | zero => intro n hn; exact ⟨[],.refl _, by simpa [seed,eq_comm] using hn⟩
  | succ r ih =>
    have prev := seed_sum r
    have pos : 0 < 3^r := pow_pos (by decide) _
    exact equal_copies ih _ (by omega) 10

theorem full_interval (r : ℕ) (extra : List ℕ) (bound : ∀ w ∈ extra, w ≤ (seed r).sum+1) :
    Covers (extra ++ seed r) := by
  induction extra with
  | nil => exact seed_covers _
  | cons w rest ih =>
    apply extend_interval (ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))) w
    have h := bound w (List.mem_cons_self ..)
    simp only [List.sum_append]
    omega

/-- If the long routes reach twice the short-route length, a simple lift
of power-of-two length can be chosen from the complete interval. -/
theorem dyadic_route {r base : ℕ} (extra : List ℕ) (large : 4 ≤ base)
    (bound : ∀ w ∈ extra, w ≤ (seed r).sum + 1) (width : base ≤ (extra ++ seed r).sum) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ t : List ℕ, t.Sublist (extra ++ seed r) ∧ base + t.sum = 2^k := by
  let k := (base-1).log2
  have nz : base-1 ≠ 0 := by omega
  have lower : 2^k ≤ base-1 := (Nat.le_log2 nz).mp le_rfl
  have upper : base-1 < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self k)
  have hk : 1 ≤ k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  have d : 2^(k+1)-base ≤ (extra ++ seed r).sum := by rw [pow_succ]; omega
  obtain ⟨t,sub,tot⟩ := full_interval r extra bound _ d
  exact ⟨k+1,by omega,t,sub,by omega⟩

/-- With 22 occurrences per place, two arbitrary reservations leave enough
even switches and pairs of odd switches to supply ten full units. -/
theorem ten_bundles (single paired : ℕ) (many : 20 ≤ single+paired) :
    ∃ a ≤ single, ∃ b, 2*b ≤ paired ∧ a+b=10 := by
  exact ⟨min single 10, by omega, 10-min single 10, by omega, by omega⟩

theorem doubled_route {r base : ℕ} (extra : List ℕ) (large : 8 ≤ base) (even : Even base)
    (bound : ∀ w ∈ extra, w ≤ (seed r).sum + 1) (width : base ≤ 2*(extra ++ seed r).sum) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ t : List ℕ, t.Sublist (extra ++ seed r) ∧ base + 2*t.sum = 2^k := by
  obtain ⟨b,rfl⟩ := even
  obtain ⟨k,h,t,sub,eq⟩ := dyadic_route extra (by omega : 4 ≤ b) bound (by omega)
  exact ⟨k+1,by omega,t,sub,by rw [pow_succ,← eq]; omega⟩

/-- D is the lower polygon length, and 66r is one full turn schedule. -/
theorem choose_places (D : ℕ) (hD : 1000000 ≤ D) :
    ∃ r : ℕ, 12 ≤ r ∧ D ≤ 2*3^r ∧ 2*3^(r-1) < D ∧ 128*(396*r+12) ≤ D := by
  have aux (n : ℕ) (hn : 12 ≤ n) : 128*(396*(n+1)+12) ≤ 2*3^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [pow_succ]; nlinarith only [ih]
  have ex : ∃ k : ℕ, D ≤ 2*3^k := ⟨D,by
    have h := Nat.lt_pow_self (by decide : 1 < 3) (n := D)
    omega⟩
  let r := Nat.find ex
  have up : D ≤ 2*3^r := Nat.find_spec ex
  have hr : 12 ≤ r := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show r ≤ 11 by omega)
    norm_num at this
    omega
  have low : 2*3^(r-1) < D := Nat.lt_of_not_ge (Nat.find_min ex (show r-1 < r by omega))
  refine ⟨r,hr,up,low,?_⟩
  by_cases eq : r=12
  · omega
  · have := aux (r-1) (by omega)
    omega

/-- Two free turns leave more ordered pairs than can feed forbidden exits. -/
theorem enough_pairs {D T : ℕ} (mem : 128*(T+2) ≤ D) :
    2*(T*(2*D)) < (2*(D/8)-1-T)^2 := by
  let p := 2*(D/8)-1-T
  have hp : 5*p ≥ D := by dsimp [p]; omega
  have positive : 256 ≤ D := by omega
  have hprod := Nat.mul_le_mul hp hp
  have hmem := Nat.mul_le_mul_right D mem
  change 2*(T*(2*D)) < p^2
  nlinarith [hprod,hmem]

/-- At most six extra edges come from the two arms of the fan. -/
theorem cheap_fraction {q c : ℕ} (long : 400 ≤ q) (cheap : 2*((q-7)/3) ≤ c) :
    21*q+120 ≤ 33*c := by omega

/-- Width beyond the starting length pays for at most two parity reservations. -/
theorem width_budget {D q : ℕ} (large : 80 ≤ D) (cheap : Finset (Fin q))
    (count : 21*q+120 ≤ 33*cheap.card) (L d link : Fin q → ℕ)
    (lengths : ∀ i, D ≤ L i ∧ L i ≤ 2*D)
    (arcs : ∀ i, 2*d i ≤ L i) (cheapArc : ∀ i ∈ cheap, 8*d i ≤ L i)
    (links : ∀ i, 40*link i ≤ D) :
    (∑ i : Fin q, (link i + d i)) + 6*D ≤ ∑ i : Fin q, (L i - 2*d i) := by
  have point (i : Fin q) : 20*(link i+d i)+ (if i ∈ cheap then 12*D else 0) ≤
      20*(L i-2*d i)+(if i ∈ cheap then 0 else 21*D) := by
    obtain ⟨a,b⟩ := lengths i
    have hl := links i
    have ha := arcs i
    by_cases hi : i ∈ cheap
    · have hc := cheapArc i hi
      simp only [if_pos hi,add_zero]
      omega
    · simp only [if_neg hi,add_zero]
      omega
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin q))) (fun i _ => point i)
  have yes : (∑ i : Fin q, if i ∈ cheap then 12*D else 0) = cheap.card*(12*D) := by
    rw [← Finset.sum_filter]; simp
  have no : (∑ i : Fin q, if i ∈ cheap then 0 else 21*D) = (q-cheap.card)*(21*D) := by
    have swap (i : Fin q) : (if i ∈ cheap then 0 else 21*D) =
        (if i ∉ cheap then 21*D else 0) := by by_cases h : i ∈ cheap <;> simp [h]
    simp_rw [swap]
    rw [← Finset.sum_filter]
    have compl : (univ.filter (fun i : Fin q => i ∉ cheap)) = univ \ cheap := by ext; simp
    rw [compl,Finset.sum_const_nat (m := 21*D) (by simp),
      Finset.card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, yes, no] at h
  rw [Finset.sum_add_distrib]
  have cap : cheap.card ≤ q := by simpa using cheap.card_le_univ
  have hc := Nat.mul_le_mul_right D count
  have eq : (q-cheap.card)*D+cheap.card*D = q*D := by rw [← Nat.add_mul,Nat.sub_add_cancel cap]
  nlinarith

/-- Two freely chosen turns followed by one prescribed turn can avoid the
lookback set. Given the final vertex y and its predecessor x, reversal of the
prescribed rotation determines the preceding vertex u uniquely. -/
theorem escape_three {V : Type*} [DecidableEq V]
    (U F : Finset V) (second neighbors : V → Finset V) (exit : V → V → V)
    (bad : Finset (Σ _ : V, V)) (m T M : ℕ)
    (mode : V → V → Bool) (firstSize : m ≤ U.card) (secondSize : ∀ u ∈ U, m ≤ (second u).card)
    (memory : F.card ≤ T) (degree : ∀ y, (neighbors y).card ≤ M)
    (incidence : ∀ u ∈ U, ∀ x ∈ second u, Sigma.mk u x ∉ bad → x ∈ neighbors (exit x u))
    (reverseExit : ∀ x u v, Sigma.mk u x ∉ bad → Sigma.mk v x ∉ bad →
      mode x u = mode x v → exit x u = exit x v → u=v)
    (room : 2*(T*M) + bad.card < (m-T)^2) :
    ∃ u ∈ U, u ∉ F ∧ ∃ x ∈ second u, x ∉ F ∧ Sigma.mk u x ∉ bad ∧ exit x u ∉ F := by
  classical
  let C : Finset (Σ _ : V, V) := (U \ F).sigma (fun u => second u \ F)
  let K : Finset (Σ _ : V, V) := F.sigma neighbors
  have rows : m-T ≤ (U \ F).card :=
    (show m-T ≤ U.card-F.card by omega).trans (Finset.le_card_sdiff F U)
  have low : (m-T)^2 ≤ C.card := by
    rw [pow_two,show C.card = ∑ u ∈ U \ F, (second u \ F).card from Finset.card_sigma ..]
    calc
      (m-T)*(m-T) ≤ (U \ F).card*(m-T) := Nat.mul_le_mul_right _ rows
      _ = ∑ _u ∈ U \ F, (m-T) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u hu => by
        have sz := secondSize u (mem_sdiff.mp hu).1
        have keep := Finset.le_card_sdiff F (second u)
        omega)
  have high : K.card ≤ T*M := by
    rw [show K.card = ∑ y ∈ F, (neighbors y).card from Finset.card_sigma ..]
    calc
      _ ≤ ∑ _y ∈ F, M := Finset.sum_le_sum (fun y _ => degree y)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right M memory
  by_contra! fail
  let image (p : Σ _ : V, V) : (Σ _ : V, V) × Bool := (⟨exit p.2 p.1,p.2⟩,mode p.2 p.1)
  have map : Set.MapsTo image (↑(C \ bad)) (↑(K ×ˢ (univ : Finset Bool))) := by
    rintro ⟨u,x⟩ hp
    obtain ⟨hc,hb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hu,hx⟩ := Finset.mem_sigma.mp hc
    obtain ⟨hu,nu⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hx,nx⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨fail u hu nu x hx nx hb,incidence u hu x hx hb⟩, mem_univ _⟩
  have inj : Set.InjOn image (↑(C \ bad)) := by
    rintro ⟨u,x⟩ hp ⟨v,y⟩ hs he
    have xy : x=y := congrArg (fun p : (Σ _ : V, V) × Bool => p.1.2) he
    subst y
    have same := reverseExit x u v (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hs).2
      (congrArg Prod.snd he) (congrArg (fun p : (Σ _ : V, V) × Bool => p.1.1) he)
    subst v
    rfl
  have upper := Finset.card_le_card_of_injOn image map inj
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at upper
  have loss := Finset.le_card_sdiff bad C
  omega

/-- Two arms have a common binary label and contacts separated by more than
one period. The labels are the sums of the arm and path-prefix signs. -/
theorem spaced_contacts (contact : Finset ℕ) (label : ℕ → Bool) (P : ℕ)
    (many : 2*(P+1) < contact.card) :
    ∃ i ∈ contact, ∃ j ∈ contact, i+P < j ∧ label i = label j := by
  classical
  have span (s : Finset ℕ) (large : P+1 < s.card) :
      ∃ i ∈ s, ∃ j ∈ s, i+P < j := by
    have nonempty := Finset.card_pos.mp (by omega : 0 < s.card)
    let i := s.min' nonempty
    refine ⟨i,Finset.min'_mem _ _,?_⟩
    by_contra! small
    have bound : s ⊆ Finset.Icc i (i+P) := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le s x hx,small x hx⟩
    have h := Finset.card_le_card bound
    rw [Nat.card_Icc] at h
    omega
  let a := contact.filter (fun i => label i = true)
  let b := contact.filter (fun i => ¬label i = true)
  have sum : a.card + b.card = contact.card := Finset.card_filter_add_card_filter_not ..
  by_cases big : P+1 < a.card
  · obtain ⟨i,hi,j,hj,gap⟩ := span a big
    obtain ⟨ic,il⟩ := Finset.mem_filter.mp hi
    obtain ⟨jc,jl⟩ := Finset.mem_filter.mp hj
    exact ⟨i,ic,j,jc,gap,il.trans jl.symm⟩
  · obtain ⟨i,hi,j,hj,gap⟩ := span b (by omega)
    obtain ⟨ic,il⟩ := Finset.mem_filter.mp hi
    obtain ⟨jc,jl⟩ := Finset.mem_filter.mp hj
    exact ⟨i,ic,j,jc,gap,by grind⟩

end Erdos64CycleRouting
