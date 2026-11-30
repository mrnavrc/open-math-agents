import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Parity selection for uniform two-edge subdivisions

In a binary incidence system with three neighbors per column and at most three
per row, a nonempty set of columns can have at most one odd row whenever the
number of rows exceeds the number of columns by at most one. Pair the selected
incidences at each row. Each surviving edge then represents two original edges.
-/

namespace Erdos64Parity

open Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop) [DecidableRel R]

/-- Count the selected column neighbors of a row. -/
def rowCount (S : Finset A) (b : B) := (S.filter (R · b)).card

omit [Fintype A] [Fintype B] in
private theorem binary_support (J : Finset A) (K : Finset B) (dims : K.card < J.card) :
    ∃ S : Finset A, S.Nonempty ∧ S ⊆ J ∧ ∀ b ∈ K, rowCount R S b % 2 = 0 := by
  classical
  let F (x : J → ZMod 2) (b : K) : ZMod 2 :=
    ∑ a : J, if R a.val b.val then x a else 0
  have cards : Fintype.card (K → ZMod 2) < Fintype.card (J → ZMod 2) := by
    simpa [Fintype.card_fun, ZMod.card] using
      (Nat.pow_lt_pow_right (by decide : 1 < 2) dims)
  obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F cards
  let T : Finset J := univ.filter fun a => x a ≠ y a
  let S := T.map (Function.Embedding.subtype _)
  have hx (a : J) : (if a ∈ T then (1 : ZMod 2) else 0) = x a - y a := by
    by_cases h : x a = y a
    · simp [T,h]
    · have h' : x a - y a ≠ 0 := sub_ne_zero.mpr h
      have u : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      simp [T,h,u _ h']
  obtain ⟨e, he⟩ := Function.ne_iff.mp ne
  refine ⟨S, Finset.Nonempty.map (show T.Nonempty from ⟨e, by simpa [T] using he⟩), ?_, ?_⟩
  · intro a ha
    obtain ⟨c, _, rfl⟩ := mem_map.mp ha
    exact c.property
  · intro b hb
    have hsum := congrFun eq (⟨b,hb⟩ : K)
    change (∑ a : J, if R a.val b then x a else 0) =
      ∑ a : J, if R a.val b then y a else 0 at hsum
    have zer : (∑ a : J, if R a.val b then (if a ∈ T then (1 : ZMod 2) else 0) else 0) = 0 := by
      simp_rw [hx]
      have hterm (a : J) : (if R a.val b then x a - y a else 0) =
          (if R a.val b then x a else 0) - (if R a.val b then y a else 0) := by
        by_cases h : R a.val b <;> simp [h]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have cnt : ((rowCount R S b : ℕ) : ZMod 2) = 0 := by
      convert zer using 1
      simp only [rowCount, S, Finset.filter_map, Finset.card_map]
      rw [← Finset.sum_filter]
      rw [Finset.sum_boole]
      congr 2
      ext a
      change a ∈ T.filter (fun u : J => R u.val b) ↔
        a ∈ (univ.filter (fun u : J => R u.val b)).filter (fun u => u ∈ T)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    simpa [ZMod.val_natCast] using congrArg ZMod.val cnt

/-- One more row than columns is allowed. First omit a triple and its
column. Toggling that column complements the three unchecked parity bits. -/
theorem select_columns [Nonempty A] (dimensions : Fintype.card B ≤ Fintype.card A + 1)
    (triple : ∀ a, (univ.filter (R a)).card = 3) :
    ∃ S : Finset A, S.Nonempty ∧ (univ.filter (fun b => rowCount R S b % 2 = 1)).card ≤ 1 := by
  classical
  let a₀ : A := Classical.arbitrary A
  let D := univ.filter (R a₀)
  let J := univ.erase a₀
  have dj : (univ \ D).card < J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
    have dc : D.card = 3 := triple _
    have bc : D.card ≤ Fintype.card B := Finset.card_le_univ _
    simp only [J, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨S, hs, hJ, zero⟩ := binary_support R J (univ \ D) dj
  have miss : a₀ ∉ S := fun h => (Finset.mem_erase.mp (hJ h)).1 rfl
  let O := univ.filter fun b => rowCount R S b % 2 = 1
  have inside : O ⊆ D := by
    intro b hb
    by_contra hn
    have := zero b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hn⟩)
    exact (by omega : rowCount R S b % 2 ≠ 1) (Finset.mem_filter.mp hb).2
  by_cases small : O.card ≤ 1
  · exact ⟨S, hs, small⟩
  · refine ⟨insert a₀ S, ⟨a₀, Finset.mem_insert_self ..⟩, ?_⟩
    have put (b : B) : rowCount R (insert a₀ S) b =
        rowCount R S b + (if R a₀ b then 1 else 0) := by
      by_cases h : R a₀ b <;> simp [rowCount, Finset.filter_insert, h, miss]
    have flip : univ.filter (fun b => rowCount R (insert a₀ S) b % 2 = 1) = D \ O := by
      ext b
      by_cases h : R a₀ b
      · simp [put, D, O, h]; omega
      · have hn : b ∉ D := by simp [D, h]
        have z := zero b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hn⟩)
        simp [put, D, O, h, z]
    rw [flip, Finset.card_sdiff_of_subset inside]
    have : D.card = 3 := triple _
    omega

/-- Counting incidences sharply bounds the number of selected columns. -/
theorem size_bound (triple : ∀ a, (univ.filter (R a)).card = 3)
    (capacity : ∀ b, (univ.filter (R · b)).card ≤ 3)
    (S : Finset A) (one : (univ.filter (fun b => rowCount R S b % 2 = 1)).card ≤ 1) :
    3*S.card ≤ 2*Fintype.card B + 1 := by
  classical
  have total : 3*S.card = ∑ b, rowCount R S b := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := S) (t := univ)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, triple, rowCount, Nat.mul_comm] using h
  have point (b : B) : rowCount R S b ≤ 2+(if rowCount R S b % 2 = 1 then 1 else 0) := by
    have cap : rowCount R S b ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (capacity b)
    split <;> omega
  rw [total]
  apply (Finset.sum_le_sum (fun b (_ : b ∈ univ) => point b)).trans
  simpa [Finset.sum_add_distrib, Nat.mul_comm] using Nat.add_le_add_left one (2*Fintype.card B)

/-- In a square incidence system any chosen row can be the exception. -/
theorem prescribe_row [Nonempty A] (dimensions : Fintype.card B ≤ Fintype.card A)
    (j : B) : ∃ S : Finset A, S.Nonempty ∧ ∀ b, b ≠ j → rowCount R S b % 2 = 0 := by
  classical
  have dims : (univ.erase j).card < (univ : Finset A).card := by
    rw [card_erase_of_mem (mem_univ j), card_univ, card_univ]
    have := Fintype.card_pos (α := A)
    omega
  obtain ⟨S, hs, _, zero⟩ := binary_support R univ (univ.erase j) dims
  exact ⟨S, hs, fun b h => zero b (by simp [h])⟩

/-- At equality, all ordinary rows contain two points and the exceptional row three. -/
theorem equality_rows [DecidableEq B] (triple : ∀ a, (univ.filter (R a)).card = 3)
    (capacity : ∀ b, (univ.filter (R · b)).card ≤ 3) (S : Finset A) (j : B)
    (ordinary : ∀ b, b ≠ j → rowCount R S b % 2 = 0)
    (tight : 3*S.card = 2*Fintype.card B + 1) :
    ∀ b, rowCount R S b = 2 + (if b = j then 1 else 0) := by
  classical
  have cap (b : B) : rowCount R S b ≤ 3 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (capacity b)
  let upper (b : B) := 2 + (if b = j then 1 else 0)
  have point (b : B) : rowCount R S b ≤ upper b := by
    have h := cap b
    by_cases hj : b = j
    · simpa [upper,hj] using h
    · have := ordinary b hj
      simp [upper,hj]
      omega
  have total := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := S) (t := univ)
  have eq : (∑ b, rowCount R S b) = ∑ b, upper b := by
    calc
      _ = 3*S.card := by simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, triple,
        rowCount, Nat.mul_comm] using total.symm
      _ = _ := by simpa [upper, Finset.sum_add_distrib,Nat.mul_comm] using tight
  intro b
  by_contra ne
  have lt := lt_of_le_of_ne (point b) ne
  have := Finset.sum_lt_sum (s := (univ : Finset B)) (fun i _ => point i) ⟨b, mem_univ _, lt⟩
  omega

/-- The graph on the branch vertices supplied by rows of size two. -/
def pairedGraph (P : B → Finset A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ b, x ∈ P b ∧ y ∈ P b
  symm := ⟨by rintro x y ⟨h,b,hx,hy⟩; exact ⟨h.symm,b,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- With no square in the incidence graph, each used row at a given vertex gives
exactly one neighbor of that vertex, and different rows give different neighbors. -/
theorem paired_degree (P : B → Finset A) (pairs : ∀ b, (P b).card = 0 ∨ (P b).card = 2)
    (uniqueRow : ∀ x y : A, x ≠ y → ∀ b c, x ∈ P b → y ∈ P b → x ∈ P c → y ∈ P c → b = c)
    (x : A) : open Classical in (pairedGraph P).degree x = (univ.filter (fun b => x ∈ P b)).card := by
  classical
  let rows := univ.filter (fun b => x ∈ P b)
  have other (b : B) (hb : b ∈ rows) : ∃! y, x ≠ y ∧ y ∈ P b := by
    have hx := (Finset.mem_filter.mp hb).2
    have pos := Finset.card_pos.mpr (show (P b).Nonempty from ⟨x,hx⟩)
    obtain ⟨u,v,ne,h⟩ := Finset.card_eq_two.mp ((pairs b).resolve_left (by omega))
    rw [h] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨v, ⟨ne, .inr rfl⟩, fun y hy => hy.2.resolve_left (Ne.symm hy.1)⟩
    · exact ⟨u, ⟨ne.symm, .inl rfl⟩, fun y hy => hy.2.resolve_right (Ne.symm hy.1)⟩
  let f (b : B) (hb : b ∈ rows) := (other b hb).choose
  have hf (b : B) (hb : b ∈ rows) := (other b hb).choose_spec
  symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij f
  · intro b hb
    exact ((pairedGraph P).mem_neighborFinset _ _).mpr
      ⟨(hf b hb).1.1, b, (mem_filter.mp hb).2, (hf b hb).1.2⟩
  · intro b hb c hc eq
    apply uniqueRow x (f b hb) (hf b hb).1.1 b c (mem_filter.mp hb).2 (hf b hb).1.2
      (mem_filter.mp hc).2
    exact eq ▸ (hf c hc).1.2
  · intro y hy
    obtain ⟨hne,b,hxb,hyb⟩ := ((pairedGraph P).mem_neighborFinset _ _).mp hy
    have hb : b ∈ rows := mem_filter.mpr ⟨mem_univ _,hxb⟩
    exact ⟨b, hb, ((hf b hb).2 y ⟨hne,hyb⟩).symm⟩

open SimpleGraph

/- The cyclic indexing follows the Left to Solve HaarTwoQuotient reduction
(PR 6558) and its subsequent subdivision lemma. Here the branch vertices
and pair midpoints embed disjointly in an arbitrary ambient graph. -/
lemma adj_mod {n : ℕ} (hn : 2≤n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j.val = (i.val+1)%n ∨ i.val = (j.val+1)%n := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  rw [cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  simp only [Fin.ext_iff,Fin.val_add,Fin.val_one,add_comm 1]
  tauto

lemma cycle_from_period {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (p : ℕ → V) (stepEdge : ∀ k,G.Adj (p k) (p (k+1))) (last : p m=p 0)
    (distinct : ∀ i j, i < m → j < m → p i=p j → i=j) : cycleGraph m ⊑ G := by
  have along (i j : Fin m) (h : j.val=(i.val+1)%m) : G.Adj (p i.val) (p j.val) := by
    rw [h]
    by_cases hk : i.val+1 < m
    · rw [Nat.mod_eq_of_lt hk]; exact stepEdge _
    · have eq : i.val+1=m := by omega
      rw [eq,Nat.mod_self,←last,←congrArg p eq]; exact stepEdge _
  exact ⟨⟨⟨fun i => p i.val,fun {i j} h =>
    ((adj_mod hm i j).mp h).elim (along i j) (fun k => (along j i k).symm)⟩,
    fun i j h => Fin.ext (distinct i j i.isLt j.isLt h)⟩⟩

theorem subdivided_cycle {X E V : Type*} (B : SimpleGraph X) (G : SimpleGraph V)
    (vertex : X ↪ V) (middle : E ↪ V) (separate : ∀ x e, vertex x ≠ middle e) (l r : E → X)
    (covers : ∀ x y,B.Adj x y → ∃ z,(x=l z ∧ y=r z) ∨ (x=r z ∧ y=l z))
    (hl : ∀ z,G.Adj (vertex (l z)) (middle z))
    (hr : ∀ z,G.Adj (vertex (r z)) (middle z))
    {n : ℕ} (hn : 3≤n) (cycle : cycleGraph n ⊑ B) : cycleGraph (2*n) ⊑ G := by
  classical
  obtain ⟨f⟩ := cycle
  let idx (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ (by omega)⟩
  let next (i : Fin n) := idx (i.val+1)
  have succIdx (k : ℕ) : next (idx k)=idx (k+1) := by
    apply Fin.ext
    exact Nat.mod_add_mod k n 1
  have e (i : Fin n) := covers (f i) (f (next i))
    (f.toHom.map_adj ((adj_mod (by omega) i (next i)).mpr (.inl rfl)))
  choose z hz using e
  have step (i : Fin n) : G.Adj (vertex (f i)) (middle (z i)) ∧
      G.Adj (vertex (f (next i))) (middle (z i)) := by
    rcases hz i with ⟨e,e'⟩|⟨e,e'⟩ <;> rw [e,e'] <;>
      first | exact ⟨hl _,hr _⟩ | exact ⟨hr _,hl _⟩
  have inc (i : Fin n) : (next i).val=i.val+1 ∨ (next i).val=0 ∧ i.val+1=n := by
    by_cases hi : i.val+1<n
    · exact .inl (Nat.mod_eq_of_lt hi)
    · have h : i.val+1=n := by omega
      exact .inr ⟨by simp [next,idx,h],h⟩
  have notflip (i : Fin n) : next (next i) ≠ i := by
    intro eq
    have ev := congrArg Fin.val eq
    rcases inc i with h|h <;> rcases inc (next i) with t|t <;> omega
  have zi : Function.Injective z := by
    intro i j eq
    have x := hz i
    have y := hz j
    rw [eq] at x
    have alt : f i=f j ∨ (f (next i)=f j ∧ f (next j)=f i) := by grind
    rcases alt with same|⟨sj,si⟩
    · exact f.injective same
    · have e1 := f.injective sj
      have e2 := f.injective si
      exact (notflip i ((congrArg next e1).trans e2)).elim
  let p (k : ℕ) : V := if k%2=0 then vertex (f (idx (k/2))) else
    middle (z (idx (k/2)))
  apply cycle_from_period G (2*n) (by omega) p
  · intro k
    by_cases ke : k%2=0
    · have ne : (k+1)%2≠0 := by omega
      simpa [p,ke,ne,show (k+1)/2=k/2 by omega] using (step (idx (k/2))).1
    · have even : (k+1)%2=0 := by omega
      simpa [p,ke,even,show (k+1)/2=k/2+1 by omega,succIdx] using (step (idx (k/2))).2.symm
  · simp [p,idx]
  · intro i j hi hj eq
    have house (i j : ℕ) (hi : i<2*n) (hj : j<2*n) (eq : idx (i/2)=idx (j/2)) : i/2=j/2 := by
      simpa [idx,Nat.mod_eq_of_lt (show i/2<n by omega),Nat.mod_eq_of_lt (show j/2<n by omega)]
        using congrArg Fin.val eq
    by_cases ei : i%2=0 <;> by_cases ej : j%2=0 <;> simp only [p,ei,ej,if_true,if_false,Function.Embedding.apply_eq_iff_eq] at eq
    · have := house _ _ hi hj (f.injective eq)
      omega
    · exact (separate _ _ eq).elim
    · exact (separate _ _ eq.symm).elim
    · have := house _ _ hi hj (zi eq)
      omega


omit [Fintype A] in
/-- Given selected incidences at each row, pair them and record the one lost
incidence at its branch vertex. The set of defective branch vertices has size at most one. -/
theorem pair_rows [DecidableEq A] (T : B → Finset A) (capacity : ∀ b, (T b).card ≤ 3)
    (one : (univ.filter (fun b => (T b).card % 2 = 1)).card ≤ 1) :
    ∃ (P : B → Finset A) (D : Finset A), D.card ≤ 1 ∧ (∀ b, P b ⊆ T b) ∧
      (∀ b, (P b).card = 0 ∨ (P b).card = 2) ∧
      ∀ a, (univ.filter (fun b => a ∈ P b)).card + (if a ∈ D then 1 else 0) =
        (univ.filter (fun b => a ∈ T b)).card := by
  classical
  let O := univ.filter (fun b => (T b).card % 2 = 1)
  by_cases empty : O = ∅
  · refine ⟨T, ∅, by simp, fun _ => Finset.Subset.rfl, ?_, by simp⟩
    intro b
    have hn : b ∉ O := by simp [empty]
    have notodd : (T b).card % 2 ≠ 1 := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := capacity b
    omega
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have oj : O = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun b hb => (Finset.card_le_one.mp one) _ hb _ hj⟩
    have odd := (mem_filter.mp hj).2
    have pos : (T j).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := pos
    let P (b : B) := if b = j then (T b).erase x else T b
    refine ⟨P, {x}, by simp, ?_, ?_, ?_⟩
    · intro b
      by_cases h : b = j <;> simp [P,h,Finset.erase_subset]
    · intro b
      by_cases h : b = j
      · subst b
        have := capacity j
        simp only [P,if_pos rfl, Finset.card_erase_of_mem hx]
        omega
      · have hn : b ∉ O := by simpa [oj] using h
        have notodd : (T b).card % 2 ≠ 1 := fun u => hn (mem_filter.mpr ⟨mem_univ _,u⟩)
        have := capacity b
        simp only [P,if_neg h]
        omega
    · intro a
      by_cases ha : a = x
      · subst a
        have q : univ.filter (fun b => x ∈ P b) = (univ.filter (fun b => x ∈ T b)).erase j := by
          ext b
          by_cases hb : b = j <;> simp [P,hb]
        have hjx : j ∈ univ.filter (fun b => x ∈ T b) := mem_filter.mpr ⟨mem_univ _,hx⟩
        rw [q,Finset.card_erase_of_mem hjx]
        have : (univ.filter (fun b => x ∈ T b)).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        have := Finset.card_pos.mpr this
        simp only [mem_singleton_self, if_true]
        omega
      · have q (b : B) : a ∈ P b ↔ a ∈ T b := by
          by_cases hb : b = j <;> simp [P,hb,ha]
        simp [q,ha]

omit [Fintype A] [Fintype B] in
/-- Each cycle in the graph of pairs lifts to a simple cycle of doubled length. -/
theorem paired_cycle {V : Type*} (G : SimpleGraph V) (P : B → Finset A)
    (vertex : A ↪ V) (middle : B ↪ V) (separate : ∀ x b, vertex x ≠ middle b)
    (pairs : ∀ b, (P b).card = 0 ∨ (P b).card = 2)
    (inc : ∀ a b, a ∈ P b → G.Adj (vertex a) (middle b))
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ pairedGraph P) :
    cycleGraph (2*n) ⊑ G := by
  classical
  let E := { b : B // (P b).card = 2 }
  have ends (b : E) := Finset.card_eq_two.mp b.property
  choose l r ne eq using ends
  apply subdivided_cycle (pairedGraph P) G vertex
    ((Function.Embedding.subtype _).trans middle) (fun a b => separate a b.val) l r ?_ ?_ ?_ hn cycle
  · rintro x y ⟨xy,b,hx,hy⟩
    have pos := Finset.card_pos.mpr (show (P b).Nonempty from ⟨x,hx⟩)
    let e : E := ⟨b,(pairs b).resolve_left (by omega)⟩
    refine ⟨e,?_⟩
    change x ∈ P e.val at hx
    change y ∈ P e.val at hy
    rw [eq e] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    grind
  · intro e
    apply inc (l e) e.val
    simp [eq e]
  · intro e
    apply inc (r e) e.val
    simp [eq e]

/-- Single-descent certificate in an arbitrary ambient graph. A selected vertex
set supports a simple cubic graph with at most one missing incidence, and every
simple cycle of the new graph doubles to a simple cycle of the original graph. -/
theorem parity_descent [Nonempty A] {V : Type*} (G : SimpleGraph V)
    (vertex : A ↪ V) (middle : B ↪ V) (separate : ∀ a b, vertex a ≠ middle b)
    (inc : ∀ a b, R a b → G.Adj (vertex a) (middle b))
    (uniqueRow : ∀ x y : A, x ≠ y → ∀ b c, R x b → R y b → R x c → R y c → b = c)
    (dimensions : Fintype.card B ≤ Fintype.card A + 1)
    (triple : ∀ a, (univ.filter (R a)).card = 3)
    (capacity : ∀ b, (univ.filter (R · b)).card ≤ 3) :
    open Classical in
    ∃ (S : Finset A) (K : SimpleGraph S) (D : Finset S),
      S.Nonempty ∧ 3*S.card ≤ 2*Fintype.card B + 1 ∧ D.card ≤ 1 ∧
      (∀ a, K.degree a + (if a ∈ D then 1 else 0) = 3) ∧
      (∀ n, 3 ≤ n → cycleGraph n ⊑ K → cycleGraph (2*n) ⊑ G) := by
  classical
  obtain ⟨S,hs,odd⟩ := select_columns R dimensions triple
  let T (b : B) : Finset S := univ.filter (fun x : S => R x.val b)
  have Tcard (b : B) : (T b).card = rowCount R S b := by
    symm
    apply Finset.card_bij (fun a (ha : a ∈ S.filter (R · b)) => (⟨a,(mem_filter.mp ha).1⟩ : S))
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    · intro a _ c _ h
      exact congrArg Subtype.val h
    · intro x hx
      exact ⟨x.val, mem_filter.mpr ⟨x.property,(mem_filter.mp hx).2⟩, rfl⟩
  have cap (b : B) : (T b).card ≤ 3 := by
    rw [Tcard]
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (capacity b)
  obtain ⟨P,D,hd,sub,pairs,counts⟩ := pair_rows T cap (by simpa only [Tcard] using odd)
  have rel (x : S) (b : B) (h : x ∈ P b) : R x.val b := (mem_filter.mp (sub b h)).2
  refine ⟨S,pairedGraph P,D,hs,size_bound R triple capacity S odd,hd,?_,?_⟩
  · intro x
    rw [paired_degree P pairs (fun u v ne b c hu hv hu' hv' =>
      uniqueRow u.val v.val (fun h => ne (Subtype.ext h)) b c
        (rel _ _ hu) (rel _ _ hv) (rel _ _ hu') (rel _ _ hv'))]
    have c := counts x
    have t : (univ.filter (fun b => x ∈ T b)).card = 3 := by simpa [T] using triple x.val
    convert (c.trans t) using 1
    congr 2
    ext b
    simp
  · intro n hn cycle
    exact paired_cycle G P ((Function.Embedding.subtype _).trans vertex) middle
      (fun x b => separate x.val b) pairs (fun x b h => inc _ _ (rel _ _ h)) hn cycle

/-- When two extra rows admit no parity selection, the three nonzero vectors in a
binary plane color the rows. Every triple in the column span sees three distinct colors. -/
theorem quotient_colors [DecidableEq B] (M : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2))
    (inj : Function.Injective M) (dimensions : Fintype.card B = Fintype.card A + 2)
    (noUnit : ∀ b : B, Pi.single b (1 : ZMod 2) ∉ M.range) :
    ∃ color : B → (Fin 2 → ZMod 2), (∀ b, color b ≠ 0) ∧ ∀ u v w : B,
      Pi.single u (1 : ZMod 2) + Pi.single v 1 + Pi.single w 1 ∈ M.range →
        color u ≠ color v ∧ color u ≠ color w ∧ color v ≠ color w := by
  classical
  let W := M.range
  have dim := W.finrank_quotient_add_finrank
  have rank : Module.finrank (ZMod 2) W = Fintype.card A := by
    simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj inj
  rw [rank, Module.finrank_fintype_fun_eq_card] at dim
  let e : ((B → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; omega)
  let q := e.toLinearMap.comp W.mkQ
  have ker (x : B → ZMod 2) : q x = 0 ↔ x ∈ W := by
    simp [q,Submodule.mkQ_apply]
  let color (b : B) := q (Pi.single b 1)
  have nz (b : B) : color b ≠ 0 := fun z => noUnit b ((ker _).mp z)
  refine ⟨color,nz,?_⟩
  intro u v w mem
  have h : color u + color v + color w = 0 := by
    simpa only [color,map_add] using (ker _).mpr mem
  have twice (f : Fin 2 → ZMod 2) : f + f = 0 := by
    have two : ∀ x : ZMod 2, x+x=0 := by decide
    exact funext (fun i => two (f i))
  constructor
  · intro eq
    exact nz w (by simpa only [eq,twice,zero_add] using h)
  constructor
  · intro eq
    have h' : color u + color w + color v = 0 := by rw [add_right_comm]; exact h
    exact nz v (by simpa only [eq,twice,zero_add] using h')
  · intro eq
    exact nz u (by simpa only [add_assoc,eq,twice,add_zero] using h)

/-- The two smallest color classes give a smaller instance after retaining
the full-degree vertices in the first class. -/
theorem color_class_descent {a b c n s : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (size : n+2 = a+b+c) (capacity : n ≤ 3*a) (full : a ≤ s+(3*a-n)) (large : 4 ≤ a) :
    2 ≤ s ∧ b ≤ s+2 ∧ b < n+2 := by omega

end Erdos64Parity
