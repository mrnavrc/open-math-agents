import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Hall.Basic
import FormalConjectures.ErdosProblems.«64»

/-!
# Matching contractions and cycle lengths

A minimum-order counterexample yields a covering of all nonempty subsets
of a triangle-free matching by cycle-length constraints. The proof constructs
the quotient, lifts a simple cycle, and applies Alon–Füredi and Hall.
The final theorem, forced_defect, identifies when a cycle must use every
selected edge. No upper bound on the order of the graph is assumed.
-/

namespace Erdos64Matching

open Finset MvPolynomial
open scoped BigOperators

/-- The Boolean-grid case of Alon–Füredi, with the exceptional vertex at one. -/
theorem degree_of_corner {E : Type*} [Fintype E] (p : MvPolynomial E ℚ)
    (corner : eval (fun _ => 1) p ≠ 0)
    (vanish : ∀ x : E → ℚ, (∀ e, x e = 0 ∨ x e = 1) →
      x ≠ (fun _ => 1) → eval x p = 0) :
    Fintype.card E ≤ p.totalDegree := by
  classical
  by_contra! h
  let t : E →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have ht (e : E) : t e = 1 := by simp [t]
  have count : t.degree = Fintype.card E := by simp [Finsupp.degree_eq_sum, ht]
  let a := eval (fun _ => 1) p
  have ha : -a ≠ 0 := neg_ne_zero.mpr corner
  let q := monomial t (-a) + p
  have htdeg : (monomial t (-a)).totalDegree = t.degree := totalDegree_monomial t ha
  have hz : p.coeff t = 0 := coeff_eq_zero_of_totalDegree_lt (by
    change p.totalDegree < t.degree
    omega)
  have hq : q.coeff t ≠ 0 := by simpa [q, coeff_monomial, hz] using ha
  have hdeg : q.totalDegree = t.degree := by
    dsimp only [q]
    rw [totalDegree_add_eq_left_of_totalDegree_lt, htdeg]
    omega
  obtain ⟨x, hx, hnon⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    q t hq hdeg (fun _ => ({0,1} : Finset ℚ)) (by intro e; simp [ht])
  have hx' (e : E) : x e = 0 ∨ x e = 1 := by simpa using hx e
  have evalq : eval x q = -a * (∏ e, x e) + eval x p := by
    simp [q, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ht]
  apply hnon
  rw [evalq]
  by_cases hone : x = fun _ => 1
  · simp [hone, a]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hone
    have hx0 : x e = 0 := (hx' e).resolve_right he
    rw [Finset.prod_eq_zero (Finset.mem_univ e) hx0, vanish x hx' hone]
    ring

/-- For affine forms covering the nonempty selections of coordinates, assign
each coordinate a different form in which it occurs with nonzero coefficient.
The coefficients may count several matching edges changed by one choice. -/
theorem distinct_witnesses {E I : Type*} [Fintype I]
    (w : I → E → ℚ) (d : I → ℚ) (positive : ∀ i, d i ≠ 0)
    (cover : ∀ S : Finset E, S.Nonempty → ∃ i, ∑ e ∈ S, w i e = d i) :
    ∃ f : E → I, Function.Injective f ∧ ∀ e, w (f e) e ≠ 0 := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun e i => w i e ≠ 0)).mp
  intro A
  let J : Finset I := univ.filter fun i => ∃ e ∈ A, w i e ≠ 0
  let L (i : I) : MvPolynomial A ℚ :=
    C (d i) + ∑ e : A, C (w i e) * (X e - 1)
  let p := ∏ i ∈ J, L i
  have evalL (x : A → ℚ) (i : I) :
      eval x (L i) = d i + ∑ e : A, w i e * (x e - 1) := by simp [L]
  have corner : eval (fun _ => 1) p ≠ 0 := by
    simpa [p, evalL] using Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ J) => positive i)
  have vanish (x : A → ℚ) (binary : ∀ e, x e = 0 ∨ x e = 1)
      (off : x ≠ fun _ => 1) : eval x p = 0 := by
    let Z : Finset A := univ.filter fun e => x e = 0
    let S : Finset E := Z.map (Function.Embedding.subtype _)
    obtain ⟨e, he⟩ := Function.ne_iff.mp off
    have hem : e ∈ Z := by simpa [Z] using (binary e).resolve_right he
    obtain ⟨i, hi⟩ := cover S ⟨e.val, Finset.mem_map.mpr ⟨e, hem, rfl⟩⟩
    have hs : ∑ a ∈ Z, w i a.val = d i := by simpa [S] using hi
    have hiJ : i ∈ J := by
      have hn : ∑ a ∈ Z, w i a.val ≠ 0 := hs ▸ positive i
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact mem_filter.mpr ⟨mem_univ i, a.val, a.property, ha⟩
    change eval x (∏ i ∈ J, L i) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero hiJ
    rw [evalL]
    have hterm (a : A) : w i a * (x a - 1) = if x a = 0 then -(w i a) else 0 := by
      rcases binary a with h | h <;> simp [h]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_neg_distrib]
    change d i + -(∑ a ∈ Z, w i a.val) = 0
    rw [hs, add_neg_cancel]
  have hL (i : I) : (L i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    apply totalDegree_finsetSum_le
    intro e _
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add, sub_eq_add_neg]
    have hconst : (-(1 : MvPolynomial A ℚ)).totalDegree = 0 := by
      simpa only [map_neg, map_one] using (totalDegree_C (σ := A) (-1 : ℚ))
    exact (totalDegree_add _ _).trans (by simp [hconst])
  have lower := degree_of_corner p corner vanish
  have upper := (totalDegree_finsetProd J L).trans
    (Finset.sum_le_sum (fun i (_ : i ∈ J) => hL i))
  simpa [p, J] using lower.trans upper

/-- The dyadic quotient of a matching contraction is the unique preceding
power of two, since a simple cycle can lose at most half its edges. -/
theorem preceding_power {n t k : ℕ} (lost : 0 < t) (matching : 2*t ≤ n)
    (lifted : n = 2^k + t) (avoidsDouble : n ≠ 2^(k+1)) :
    2^k < n ∧ n < 2^(k+1) := by
  rw [pow_succ] at *
  omega

open SimpleGraph

section Lift

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  (π : V → W) (sel : Sym2 V → Bool)
  (internal : ∀ {a b}, G.Adj a b → (sel s(a,b) = true ↔ π a = π b))
  (block : ∀ {a b}, π a = π b → a = b ∨ G.Adj a b)
  (link : ∀ {i j}, H.Adj i j → ∃ a b, π a = i ∧ π b = j ∧ G.Adj a b)

include internal block link

private theorem lift_path {i j} (p : H.Walk i j) (hp : p.IsPath)
    {a b : V} (ha : π a = i) (hb : π b = j) :
    ∃ r : G.Walk a b, r.IsPath ∧ (∀ z ∈ r.support, π z ∈ p.support) ∧
      r.length = p.length + r.edges.countP sel ∧ r.edges.countP sel ≤ p.length + 1 := by
  induction p generalizing a b with
  | nil =>
    rcases block (ha.trans hb.symm) with h | h
    · subst b
      exact ⟨.nil, by simp, by simpa using ha, by simp⟩
    · have hs := (internal h).2 (ha.trans hb.symm)
      exact ⟨h.toWalk, h.isPath_toWalk, by simp [ha, hb], by simp [hs]⟩
  | @cons i j k ij q ih =>
    obtain ⟨hq, hi⟩ := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨a', c, ha', hc, ac⟩ := link ij
    obtain ⟨r, hr, support, len, bound⟩ := ih hq hc hb
    have skip (z : V) (hz : π z = i) : z ∉ r.support :=
      fun h => hi (hz ▸ support z h)
    have cross : sel s(a',c) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact ij.ne (ha'.symm.trans (((internal ac).mp h).trans hc))
    let r' := r.cons ac
    have hr' : r'.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hr, skip a' ha'⟩
    have hs' : ∀ z ∈ r'.support, π z ∈ (q.cons ij).support := by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · simp [h, ha']
      · exact List.mem_cons_of_mem _ (support z h)
    have hl' : r'.length = (q.cons ij).length + r'.edges.countP sel := by
      simp [r', Walk.length_cons, Walk.edges_cons, cross, len, Nat.add_right_comm]
    have count' : r'.edges.countP sel ≤ q.length + 1 := by simpa [r', cross] using bound
    rcases block (ha.trans ha'.symm) with h | h
    · subst a'
      exact ⟨_, hr', hs', hl', count'.trans (Nat.le_succ _)⟩
    · have hin : sel s(a,a') = true := (internal h).mpr (ha.trans ha'.symm)
      refine ⟨r'.cons h, (Walk.cons_isPath_iff _ _).mpr ⟨hr', ?_⟩, ?_, ?_, ?_⟩
      · simpa only [r', Walk.support_cons, List.mem_cons, not_or] using And.intro h.ne (skip a ha)
      · intro z hz
        rcases List.mem_cons.mp hz with s | s
        · simp [s, ha]
        · exact hs' z s
      · simp [Walk.length_cons, Walk.edges_cons, hin, hl', Nat.add_assoc]
      · simpa [hin, Walk.length_cons] using Nat.succ_le_succ count'

/-- Lift a simple quotient cycle through clique blocks. Each edge inside a
block adds exactly one to the quotient length. A contracted matching is the
special case of blocks with one or two vertices. -/
theorem lift_cycle {i} (q : H.Walk i i) (hq : q.IsCycle) :
    ∃ a, ∃ r : G.Walk a a, r.IsCycle ∧ r.length = q.length + r.edges.countP sel ∧
      r.edges.countP sel ≤ q.length := by
  cases q with
  | nil => simp at hq
  | @cons _ j _ ij p =>
    obtain ⟨a, b, ha, hb, ab⟩ := link ij
    have hp := ((Walk.cons_isCycle_iff _ _).mp hq).1
    obtain ⟨r, hr, _, hl, bound⟩ := lift_path π sel internal block link p hp hb ha
    have cross : sel s(a,b) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => ij.ne (ha.symm.trans (((internal ab).mp h).trans hb))
    refine ⟨a, r.cons ab, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa, ?_⟩, ?_, ?_⟩
    · have := hq.three_le_length
      simp only [Walk.length_cons] at *
      omega
    · simp [Walk.length_cons, Walk.edges_cons, cross, hl, Nat.add_right_comm]
    · simpa [cross, Walk.length_cons] using bound

end Lift

section Quotient

variable {V W : Type*} {G M : SimpleGraph V}

/-- Singleton blocks and endpoints of matching edges form an equivalence relation. -/
def matchingSetoid (M : SimpleGraph V)
    (matching : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c) : Setoid V where
  r a b := a = b ∨ M.Adj a b
  iseqv := ⟨fun _ => .inl rfl, fun h => h.elim (fun e => .inl e.symm) (fun e => .inr e.symm),
    fun h h' => by
      rcases h with rfl | h
      · exact h'
      rcases h' with rfl | h'
      · exact Or.inr h
      exact Or.inl (matching h.symm h')⟩

/-- Contracting any matching of triangle-free edges in a square-free graph
preserves minimum degree at least three. -/
theorem minDegree_map_matching [Fintype V] [Fintype W] [Nonempty W] [DecidableRel G.Adj]
    (π : V → W) [DecidableRel (G.map π).Adj] (onto : Function.Surjective π)
    (fiber : ∀ a b, π a = π b ↔ a = b ∨ M.Adj a b)
    (sub : M ≤ G) (matching : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c)
    (triangle : ∀ {a b x}, M.Adj a b → G.Adj a x → G.Adj b x → False)
    (square : ∀ {a b x y}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    (deg : 3 ≤ G.minDegree) : 3 ≤ (G.map π).minDegree := by
  classical
  have size (a : V) : 2 < (G.neighborFinset a).card := deg.trans (G.minDegree_le_degree a)
  have diff {a x y : V} (ax : G.Adj a x) (ay : G.Adj a y) (h : x ≠ y) : π x ≠ π y :=
    fun eq => triangle (((fiber x y).mp eq).resolve_left h) ax.symm ay.symm
  apply (G.map π).le_minDegree_of_forall_le_degree
  intro i
  obtain ⟨a, rfl⟩ := onto i
  change 2 < ((G.map π).neighborFinset (π a)).card
  apply Finset.two_lt_card_iff.mpr
  by_cases mate : ∃ d, M.Adj a d
  · obtain ⟨d, ad⟩ := mate
    have ad' := sub ad
    have pad := (fiber a d).mpr (.inr ad)
    have erased : 1 < ((G.neighborFinset a).erase d).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ad')]
      have := size a
      omega
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.mp erased
    obtain ⟨xd, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨yd, hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨z, hz, za⟩ := Finset.exists_mem_ne (s := G.neighborFinset d) (by have := size d; omega) a
    have ax := (G.mem_neighborFinset _ _).mp hx
    have ay := (G.mem_neighborFinset _ _).mp hy
    have dz := (G.mem_neighborFinset _ _).mp hz
    have outside {b c t : V} (bc : M.Adj b c) (bt : G.Adj b t) (tc : t ≠ c) : π b ≠ π t :=
      fun h => tc (matching (((fiber b t).mp h).resolve_left bt.ne) bc)
    have separate {t : V} (at' : G.Adj a t) (td : t ≠ d) : π t ≠ π z := by
      intro eq
      rcases (fiber t z).mp eq with rfl | tz
      · exact triangle ad at' dz
      · exact td (square za.symm at' (sub tz).symm ad' dz.symm)
    refine ⟨π x, π y, π z, ?_, ?_, ?_, diff ax ay xy, separate ax xd, separate ay yd⟩
    · exact ((G.map π).mem_neighborFinset _ _).mpr (G.map_adj_apply' ax (outside ad ax xd))
    · exact ((G.map π).mem_neighborFinset _ _).mpr (G.map_adj_apply' ay (outside ad ay yd))
    · rw [pad]
      exact ((G.map π).mem_neighborFinset _ _).mpr (G.map_adj_apply' dz (outside ad.symm dz za))
  · obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := Finset.two_lt_card_iff.mp (size a)
    have outside {t : V} (at' : G.Adj a t) : (G.map π).Adj (π a) (π t) :=
      G.map_adj_apply' at' (fun h => mate ⟨t, ((fiber a t).mp h).resolve_left at'.ne⟩)
    simp only [SimpleGraph.mem_neighborFinset] at hx hy hz ⊢
    exact ⟨π x, π y, π z, outside hx, outside hy, outside hz, diff hx hy xy, diff hx hz xz,
      diff hy hz yz⟩

end Quotient

universe u

/-- A cycle of the length in the original Erdős 64 statement. -/
def Dyadic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- The local square obstruction used by the quotient degree argument.
This is the four-cycle construction also used in team reduction R3.H1.R2. -/
private theorem common_unique {V : Type*} {G : SimpleGraph V} (avoid : ¬ Dyadic G)
    {a b x y} (ab : a ≠ b) (ax : G.Adj a x) (bx : G.Adj b x)
    (ay : G.Adj a y) (by' : G.Adj b y) : x = y := by
  by_contra xy
  let c : G.Walk a a := .cons ax (.cons bx.symm (.cons by' (.cons ay.symm .nil)))
  apply avoid
  refine ⟨2, a, c, by decide, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by exact (by decide : 3 ≤ 4)⟩, rfl⟩
  rw [show c = _ from rfl, Walk.tail_cons]
  apply (Walk.isPath_copy _ _ _).mpr
  simp [Walk.cons_isPath_iff, bx.ne.symm, xy, ax.ne.symm, by'.ne, ab.symm, ay.ne.symm]

/-- Every nonempty triangle-free matching in a minimum-order counterexample
has a cycle whose distance from the preceding power counts the selected
edges on the cycle. The exponent is determined by the cycle length alone. -/
theorem matching_contraction {V : Type u} [Fintype V] {G M : SimpleGraph V}
    [DecidableRel G.Adj] (deg : 3 ≤ G.minDegree) (avoid : ¬ Dyadic G)
    (smaller : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → Dyadic H)
    (sub : M ≤ G) (matching : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c)
    (triangle : ∀ {a b x}, M.Adj a b → G.Adj a x → G.Adj b x → False)
    (nonempty : ∃ a b, M.Adj a b) (sel : Sym2 V → Bool)
    (marks : ∀ a b, sel s(a,b) = true ↔ M.Adj a b) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      2 ≤ c.length.log2 ∧ 0 < c.edges.countP sel ∧
      c.length = 2^c.length.log2 + c.edges.countP sel := by
  classical
  let W := Quotient (matchingSetoid M matching)
  let π : V → W := Quotient.mk _
  have fiber (a b : V) : π a = π b ↔ a = b ∨ M.Adj a b := Quotient.eq
  obtain ⟨a, b, ab⟩ := nonempty
  let _ : Nonempty W := ⟨π a⟩
  let _ : Fintype W := Fintype.ofFinite _
  have onto : Function.Surjective π := Quotient.mk_surjective
  have order := Fintype.card_lt_of_surjective_not_injective π onto
    (fun inj => ab.ne (inj ((fiber a b).mpr (.inr ab))))
  have degree := minDegree_map_matching π onto fiber sub matching triangle (common_unique avoid) deg
  obtain ⟨k, w, q, hk, hq, lq⟩ := smaller W (G.map π) order degree
  have internal {a b : V} (h : G.Adj a b) : sel s(a,b) = true ↔ π a = π b := by
    rw [marks, fiber, or_iff_right h.ne]
  obtain ⟨v, c, hc, len, bound⟩ := lift_cycle π sel internal
    (fun h => ((fiber _ _).mp h).imp_right (fun e => sub e))
    (fun h => by
      obtain ⟨_, a, b, ab, ha, hb⟩ := (SimpleGraph.map_adj' _ _ _ _).mp h
      exact ⟨a, b, ha, hb, ab⟩) q hq
  rw [lq] at len bound
  have pos : 0 < c.edges.countP sel := by
    by_contra! h
    exact avoid ⟨k, v, c, hk, hc, by omega⟩
  have next : c.length ≠ 2^(k+1) := fun h => avoid ⟨k+1, v, c, by omega, hc, h⟩
  obtain ⟨lower, upper⟩ := preceding_power pos (by omega) len next
  have nonzero : c.length ≠ 0 := by have := hc.three_le_length; omega
  have lowerLog : k ≤ c.length.log2 := (Nat.le_log2 nonzero).mpr lower.le
  have upperLog : c.length.log2 < k+1 := by
    by_contra! h
    exact upper.not_ge ((Nat.le_log2 nonzero).mp h)
  have ident : c.length.log2 = k := by omega
  exact ⟨v, c, hc, ident ▸ hk, pos, ident ▸ len⟩

/-- A signature records which edges of a fixed matching occur on a cycle
and how far its length lies above the preceding power of two. -/
def Realizes {V : Type*} (G : SimpleGraph V) (A : Finset (Sym2 V))
    (T : Finset A) (d : ℕ) : Prop :=
  0 < d ∧ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 2 ≤ c.length.log2 ∧
    c.length = 2^c.length.log2 + d ∧ ∀ e : A, e ∈ T ↔ e.val ∈ c.edges

/-- Select any nonempty subset of an eligible matching. Its intersection
with some cycle counts exactly the distance to the preceding power of two. -/
theorem cycle_on_selection {V : Type u} [Fintype V] {G M : SimpleGraph V}
    [DecidableRel G.Adj] (deg : 3 ≤ G.minDegree) (avoid : ¬ Dyadic G)
    (smaller : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → Dyadic H)
    (sub : M ≤ G) (matching : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c)
    (triangle : ∀ {a b x}, M.Adj a b → G.Adj a x → G.Adj b x → False)
    [DecidableEq V] (U : Finset (Sym2 V)) (hu : (↑U : Set (Sym2 V)) ⊆ M.edgeSet)
    (hn : U.Nonempty) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 2 ≤ c.length.log2 ∧
      0 < (U.filter (· ∈ c.edges)).card ∧
      c.length = 2^c.length.log2 + (U.filter (· ∈ c.edges)).card := by
  classical
  let N := SimpleGraph.fromEdgeSet (↑U : Set (Sym2 V))
  have nr {a b : V} : N.Adj a b ↔ s(a,b) ∈ U :=
    ⟨fun h => h.1, fun h => ⟨h, (show M.Adj a b from hu h).ne⟩⟩
  have nm : N ≤ M := fun _ _ h => hu (nr.mp h)
  obtain ⟨⟨a,b⟩, he⟩ := hn
  let mark (e : Sym2 V) := decide (e ∈ U)
  obtain ⟨v, c, hc, hk, pos, len⟩ := matching_contraction deg avoid smaller (nm.trans sub)
    (fun h h' => matching (nm h) (nm h')) (fun h => triangle (nm h))
    ⟨a, b, nr.mpr he⟩ mark (fun _ _ => by simpa [mark] using nr.symm)
  have eq : U.filter (· ∈ c.edges) = c.edges.toFinset.filter (· ∈ U) := by
    ext e
    simp [and_comm]
  have count : (U.filter (· ∈ c.edges)).card = c.edges.countP mark :=
    (congrArg Finset.card eq).trans hc.edges_nodup.card_eq_countP
  exact ⟨v, c, hc, hk, count ▸ pos, count ▸ len⟩

/-- Distinct edges of a triangle-free matching in any minimum-order
counterexample admit distinct cycle signatures, each containing its edge. -/
theorem matching_cycle_representatives {V : Type u} [Fintype V] {G M : SimpleGraph V}
    [DecidableRel G.Adj] (deg : 3 ≤ G.minDegree) (avoid : ¬ Dyadic G)
    (smaller : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → Dyadic H)
    (sub : M ≤ G) (matching : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c)
    (triangle : ∀ {a b x}, M.Adj a b → G.Adj a x → G.Adj b x → False)
    (A : Finset (Sym2 V)) (hA : (↑A : Set (Sym2 V)) ⊆ M.edgeSet) :
    ∃ f : A → Finset A × ℕ, Function.Injective f ∧
      ∀ e, e ∈ (f e).1 ∧ (f e).2 ≤ A.card ∧ Realizes G A (f e).1 (f e).2 := by
  classical
  let I := {p : Finset A × Fin (A.card+1) // Realizes G A p.1 p.2.val}
  let w (i : I) (e : A) : ℚ := if e ∈ i.val.1 then 1 else 0
  let d (i : I) : ℚ := i.val.2.val
  have hd (i : I) : d i ≠ 0 := by
    change (i.val.2.val : ℚ) ≠ 0
    exact_mod_cast i.property.1.ne'
  have cover (S : Finset A) (nonempty : S.Nonempty) : ∃ i, ∑ e ∈ S, w i e = d i := by
    let U := S.map (Function.Embedding.subtype _)
    have incl : (↑U : Set (Sym2 V)) ⊆ M.edgeSet := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
      exact hA e.property
    obtain ⟨v, c, hc, hk, pos, len⟩ :=
      cycle_on_selection deg avoid smaller sub matching triangle U incl nonempty.map
    let T : Finset A := univ.filter fun e => e.val ∈ c.edges
    have ht (e : A) : e ∈ T ↔ e.val ∈ c.edges := by simp [T]
    have seteq : (S.filter (· ∈ T)).map (Function.Embedding.subtype _) =
        U.filter (· ∈ c.edges) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, U, ht,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨e, ⟨hs, hm⟩, rfl⟩
        exact ⟨⟨e, hs, rfl⟩, hm⟩
      · rintro ⟨⟨e, hs, rfl⟩, hm⟩
        exact ⟨e, ⟨hs, hm⟩, rfl⟩
    have count : (S.filter (· ∈ T)).card = (U.filter (· ∈ c.edges)).card :=
      (Finset.card_map _).symm.trans (congrArg Finset.card seteq)
    have cap : (S.filter (· ∈ T)).card ≤ A.card := by
      exact (Finset.card_filter_le ..).trans (by simpa using Finset.card_le_univ S)
    let i : I := ⟨(T, ⟨(U.filter (· ∈ c.edges)).card, by omega⟩), pos, v, c, hc, hk, len, ht⟩
    refine ⟨i, ?_⟩
    simp only [i, w, d, Finset.sum_boole]
    exact_mod_cast count
  obtain ⟨f, hf, hmem⟩ := distinct_witnesses w d hd cover
  refine ⟨fun e => ((f e).val.1, (f e).val.2.val), ?_, fun e => ⟨?_, Nat.le_of_lt_succ (f e).val.2.isLt, (f e).property⟩⟩
  · intro x y eq
    have eqT := congrArg (Prod.fst : Finset A × ℕ → _) eq
    have eqd := congrArg (Prod.snd : Finset A × ℕ → _) eq
    exact hf (Subtype.ext (Prod.ext eqT (Fin.ext eqd)))
  · by_contra h
    exact hmem e (by simp [w, h])

/-- If no cycle of smaller positive defect distinguishes the selected edges,
there is a cycle containing them all with defect exactly their number. -/
theorem forced_defect {V : Type u} [Fintype V] {G M : SimpleGraph V}
    [DecidableRel G.Adj] (deg : 3 ≤ G.minDegree) (avoid : ¬ Dyadic G)
    (smaller : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → Dyadic H)
    (sub : M ≤ G) (matching : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c)
    (triangle : ∀ {a b x}, M.Adj a b → G.Adj a x → G.Adj b x → False)
    (A : Finset (Sym2 V)) (hA : (↑A : Set (Sym2 V)) ⊆ M.edgeSet) (hn : A.Nonempty)
    (together : ∀ (v : V) (c : G.Walk v v), c.IsCycle → 2 ≤ c.length.log2 →
      0 < c.length - 2^c.length.log2 → c.length - 2^c.length.log2 < A.card →
      ∀ e ∈ A, ∀ f ∈ A, e ∈ c.edges → f ∈ c.edges) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧
      c.length = 2^k + A.card ∧ ∀ e ∈ A, e ∈ c.edges := by
  classical
  obtain ⟨v, c, hc, hk, pos, len⟩ :=
    cycle_on_selection deg avoid smaller sub matching triangle A hA hn
  let T := A.filter (· ∈ c.edges)
  have all : T = A := by
    by_contra ne
    have less : T.card < A.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., ne⟩)
    obtain ⟨e, he⟩ := Finset.card_pos.mp pos
    obtain ⟨ea, ec⟩ := Finset.mem_filter.mp he
    have diff : c.length - 2^c.length.log2 = T.card := by dsimp [T]; omega
    apply ne
    exact Finset.filter_true_of_mem fun f hf =>
      together v c hc hk (diff ▸ pos) (diff ▸ less) e ea f hf ec
  refine ⟨c.length.log2, v, c, hk, hc, ?_, ?_⟩
  · exact len.trans (congrArg (2^c.length.log2 + ·) (congrArg Finset.card all))
  · intro e he
    exact (Finset.mem_filter.mp (all ▸ he : e ∈ T)).2

end Erdos64Matching
