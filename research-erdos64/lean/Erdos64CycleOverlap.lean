import FormalConjectures.ErdosProblems.«64»

/-!
# Cycle lengths forced by overlapping odd cycles

If every edge of a finite nonempty cubic graph lies on a cycle of length
`2*t+1` and the girth is at least `2*t-1`, the graph contains a simple cycle of
length `2*t` or `4*t`. A separate odd-neighborhood argument allows three
near-dyadic lengths on a family of cycles meeting along single edges.

The local proof compares the four routes to an interior vertex shared by two
cycles. The cubic case chooses an edge contained in as many of the covering
cycles as possible. Earlier team work on pentagons and the question about
9-cycles appear in Left to Solve note #573805.
-/

namespace Erdos64CycleOverlap

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w x : V} {n : ℕ}

private theorem pair_length_ne_one (p q : G.Walk u v) : p.length + q.length ≠ 1 := by
  intro h
  rcases (show p.length = 0 ∧ q.length = 1 ∨ q.length = 0 ∧ p.length = 1 by omega) with h | h
  · exact (Walk.adj_of_length_eq_one h.2).ne (Walk.eq_of_length_eq_zero h.1)
  · exact (Walk.adj_of_length_eq_one h.2).ne (Walk.eq_of_length_eq_zero h.1)

/-- Extracting a cycle from two distinct paths cannot discard exactly one edge. -/
private theorem extract_cycle {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length ≤ p.length + q.length ∧
      c.length + 1 ≠ p.length + q.length := by
  obtain ⟨w, z, a, b, ⟨l, r, rfl⟩, ⟨l', r', rfl⟩, hc⟩ := hp.exists_isCycle_of_ne hq hne
  refine ⟨w, a.append b.reverse, hc, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have := pair_length_ne_one l l'
  have := pair_length_ne_one r r'
  omega

private theorem first_of_append {p : G.Walk u x} (q : G.Walk x v) (h : u ≠ x) :
    (p.append q).snd = p.snd := by
  cases p with
  | nil => exact (h rfl).elim
  | cons => simp

private theorem start_not_in_tail {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support] at h
  exact (List.nodup_cons.mp h).1

/-- Two cycles formed by an edge and two length-2t return paths branch at both ends.
Their union forces a cycle of length at most 2t-2, exactly 2t, or exactly 4t. -/
theorem cycle_of_overlap {t : ℕ} (ht : 1 ≤ t) (uv : G.Adj u v) {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (lp : p.length = 2*t) (lq : q.length = 2*t)
    (atStart : p.snd ≠ q.snd) (atEnd : p.reverse.snd ≠ q.reverse.snd) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧
      (c.length + 2 ≤ 2*t ∨ c.length = 2*t ∨ c.length = 4*t) := by
  classical
  by_cases small : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧
      (c.length + 2 ≤ 2*t ∨ c.length = 2*t)
  · obtain ⟨w, c, hc, h | h⟩ := small
    · exact ⟨w, c, hc, Or.inl h⟩
    · exact ⟨w, c, hc, Or.inr (Or.inl h)⟩
  have bound {i j : V} {a b : G.Walk i j} (ha : a.IsPath) (hb : b.IsPath) (hs : a.snd ≠ b.snd) :
      2*t ≤ a.length + b.length + 1 ∧ a.length + b.length ≠ 2*t := by
    obtain ⟨w, c, hc, hle, hgap⟩ := extract_cycle ha hb (fun e => hs (congrArg Walk.snd e))
    have h : ¬ (c.length + 2 ≤ 2*t ∨ c.length = 2*t) := fun h => small ⟨w, c, hc, h⟩
    omega
  refine ⟨u, p.append q.reverse, hp.isCycle_append hq.reverse ?_ (Or.inl (by omega)), ?_⟩
  · rw [List.disjoint_left]
    intro z hzp hzq
    have hzu : z ≠ u := fun e => start_not_in_tail hp (e ▸ hzp)
    have hzv : z ≠ v := fun e => start_not_in_tail hq.reverse (e ▸ hzq)
    have zp : z ∈ p.support := List.mem_of_mem_tail hzp
    have zq : z ∈ q.support := by simpa using List.mem_of_mem_tail hzq
    obtain ⟨a, b, ha, hb, rfl⟩ := hp.mem_support_iff_exists_append.mp zp
    obtain ⟨d, e, hd, he, rfl⟩ := hq.mem_support_iff_exists_append.mp zq
    rw [first_of_append _ hzu.symm, first_of_append _ hzu.symm] at atStart
    rw [Walk.reverse_append, Walk.reverse_append, first_of_append _ hzv.symm,
      first_of_append _ hzv.symm] at atEnd
    have prepend {a' : G.Walk u z} {b' : G.Walk z v} (h : (a'.append b').IsPath)
        (hb' : b'.IsPath) : (Walk.cons uv b'.reverse).IsPath := by
      apply (Walk.cons_isPath_iff _ _).mpr
      refine ⟨hb'.reverse, ?_⟩
      simpa only [Walk.support_reverse, List.mem_reverse] using
        fun hu => h.ne_of_mem_support_of_append hzu.symm a'.start_mem_support hu rfl
    have first_ne_end {a' : G.Walk u z} {b' : G.Walk z v} (h : (a'.append b').IsPath) :
        a'.snd ≠ v := h.ne_of_mem_support_of_append hzv.symm
          (a'.getVert_mem_support 1) b'.end_mem_support
    -- At this common vertex the four totals are i+j, 4t-i-j, 2t+1+i-j,
    -- and 2t+1+j-i. Each is at least 2t-1 and cannot be 2t. Their
    -- simultaneous bounds and parities are inconsistent.
    have ab := bound ha hd atStart
    have ba := bound hb.reverse he.reverse atEnd
    have ae := bound ha (prepend hq he) (by simpa using first_ne_end hp)
    have db := bound hd (prepend hp hb) (by simpa using first_ne_end hq)
    simp only [Walk.length_reverse, Walk.length_cons, Walk.length_append] at ba ae db lp lq
    omega
  · simp only [Walk.length_append, Walk.length_reverse, lp, lq]
    omega

/-- At girth at least 2^k - 1 the short alternative is impossible. -/
theorem dyadic_of_overlap {k : ℕ} (hk : 2 ≤ k) (hg : 2^k ≤ G.girth + 1)
    (uv : G.Adj u v) {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (lp : p.length = 2^k) (lq : q.length = 2^k)
    (atStart : p.snd ≠ q.snd) (atEnd : p.reverse.snd ≠ q.reverse.snd) :
    ∃ (j : ℕ) (w : V) (c : G.Walk w w), 2 ≤ j ∧ c.IsCycle ∧ c.length = 2^j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have E : 2^(i+1) = 2 * 2^i := by rw [pow_succ, Nat.mul_comm]
  obtain ⟨w, c, hc, short | hit | doubled⟩ := cycle_of_overlap (t := 2^i)
    (Nat.one_le_pow _ _ (by decide)) uv hp hq (lp.trans E) (lq.trans E) atStart atEnd
  · have := G.girth_le_length hc
    omega
  · exact ⟨i+1, w, c, hk, hc, hit.trans E.symm⟩
  · refine ⟨i+1+1, w, c, by omega, hc, ?_⟩
    rw [pow_succ, E]
    omega

private abbrev Route (G : SimpleGraph V) (n : ℕ) (u v : V) :=
  {p : G.Path u v // p.val.length = n}

private def back (p : Route G n u v) : Route G n v u :=
  ⟨⟨p.val.val.reverse, p.val.property.reverse⟩, by simpa using p.property⟩

private def backEquiv : Route G n u v ≃ Route G n v u where
  toFun := back
  invFun := back
  left_inv p := by apply Subtype.ext; apply Subtype.ext; simp [back]
  right_inv p := by apply Subtype.ext; apply Subtype.ext; simp [back]

/-- Make the first edge of the path the closing edge of the same cycle. -/
private def pivot (uv : G.Adj u v) (p : Route G n u v) (hs : p.val.val.snd = w) :
    Route G n u w := by
  have hn : ¬ p.val.val.Nil := Walk.not_nil_of_ne uv.ne
  refine ⟨⟨(Walk.cons uv p.val.val.tail.reverse).copy rfl hs, ?_⟩, ?_⟩
  · rw [Walk.isPath_copy, Walk.cons_isPath_iff]
    refine ⟨p.val.property.tail.reverse, ?_⟩
    have hh := p.val.property.support_nodup
    rw [← p.val.val.cons_support_tail hn, List.nodup_cons] at hh
    simpa only [Walk.support_reverse, List.mem_reverse] using hh.1
  · simpa only [Walk.length_copy, Walk.length_cons, Walk.length_reverse,
      Walk.length_tail_add_one hn] using p.property

private theorem pivot_snd (uv : G.Adj u v) (p : Route G n u v) (hs : p.val.val.snd = w) :
    (pivot uv p hs).val.val.snd = v := by
  subst w
  exact Walk.snd_cons _ _

private theorem pivot_support (uv : G.Adj u v) (p : Route G n u v) (hs : p.val.val.snd = w) :
    (pivot uv p hs).val.val.support = u :: p.val.val.support.tail.reverse := by
  simp only [pivot, Walk.support_copy, Walk.support_cons, Walk.support_reverse,
    Walk.support_tail_of_not_nil _ (Walk.not_nil_of_ne uv.ne)]

private theorem first_adj (p : Route G n u v) (uv : G.Adj u v) : G.Adj u p.val.val.snd :=
  p.val.val.adj_snd (Walk.not_nil_of_ne uv.ne)

private theorem first_ne (p : Route G n u v) (hn : 2 ≤ n) : p.val.val.snd ≠ v := by
  have hl := p.property
  exact fun h => by
    have := (p.val.property.getVert_eq_end_iff (i := 1) (by omega)).mp h
    omega

private theorem third_neighbor [Fintype V] [DecidableRel G.Adj]
    (deg : G.degree u = 3) (uv : G.Adj u v) (uw : G.Adj u w) (hvw : v ≠ w) :
    ∃ z, G.Adj u z ∧ z ≠ v ∧ z ≠ w ∧ ∀ y, G.Adj u y → y = v ∨ y = w ∨ y = z := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,h⟩ := Finset.card_eq_three.mp
    (show (G.neighborFinset u).card = 3 by simpa using deg)
  have all (y : V) : G.Adj u y ↔ y = a ∨ y = b ∨ y = c := by
    rw [← G.mem_neighborFinset u y, h]
    simp
  have hv := (all v).mp uv
  have hw := (all w).mp uw
  rcases hv with h | h | h <;> rcases hw with e | e | e <;>
    first | exact (hvw (h.trans e.symm)).elim |
      (refine ⟨a, ?_, ?_, ?_, ?_⟩ <;> grind [all a]) |
      (refine ⟨b, ?_, ?_, ?_, ?_⟩ <;> grind [all b]) |
      (refine ⟨c, ?_, ?_, ?_, ?_⟩ <;> grind [all c])

private theorem route_from_first {c : G.Walk u u} (hc : c.IsCycle)
    (hl : c.length = n + 1) (h : c.snd = v) : Nonempty (Route G n u v) := by
  have ht := Walk.length_tail_add_one hc.not_nil
  exact ⟨⟨⟨c.tail.reverse.copy rfl h, (Walk.isPath_copy ..).mpr hc.isPath_tail.reverse⟩,
    by simp only [Walk.length_copy, Walk.length_reverse]; omega⟩⟩

private theorem route_from_cycle {o : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hl : c.length = n + 1) (he : s(u,v) ∈ c.edges) : Nonempty (Route G n u v) := by
  classical
  have hu := c.fst_mem_support_of_mem_edges he
  let d := c.rotate u hu
  have hd : d.IsCycle := hc.rotate hu
  have ld : d.length = n + 1 := by simpa [d] using hl
  have ed : s(u,v) ∈ d.edges := (c.rotate_edges u hu).mem_iff.mpr he
  clear_value d
  cases d with
  | nil => simp at ed
  | cons h r =>
    rw [Walk.edges_cons, List.mem_cons] at ed
    rcases ed with first | later
    · apply route_from_first hd ld
      rw [Walk.snd_cons]
      simpa [h.ne.symm] using first.symm
    · have last := ((Walk.cons_isCycle_iff _ _).mp hd).1.eq_penultimate_of_mem_edges later
      apply route_from_first hd.reverse (by simpa using ld)
      rw [Walk.reverse_cons, first_of_append _ h.ne, Walk.snd_reverse]
      exact last.symm

section Cubic

variable [Fintype V] [DecidableRel G.Adj]

/-- At either end of a most frequently covered edge, covering cycles have at least two possible departures. -/
private theorem two_starts (hn : 2 ≤ n) (uv : G.Adj u v) (deg : G.degree u = 3)
    (cover : ∀ y, G.Adj u y → Nonempty (Route G n u y))
    (maximal : ∀ y, G.Adj u y →
      Nat.card (Route G n u y) ≤ Nat.card (Route G n u v)) :
    ∃ p q : Route G n u v, p.val.val.snd ≠ q.val.val.snd := by
  classical
  obtain ⟨p⟩ := cover v uv
  let w := p.val.val.snd
  have uw : G.Adj u w := first_adj p uv
  have hwv : w ≠ v := first_ne p hn
  by_contra! only
  have forced (q : Route G n u v) : q.val.val.snd = w := only q p
  obtain ⟨z, uz, hzv, hzw, exhaust⟩ := third_neighbor deg uv uw hwv.symm
  obtain ⟨r⟩ := cover z uz
  have hrw : r.val.val.snd = w := by
    rcases exhaust _ (first_adj r uz) with h | h | h
    · exact (hzw ((pivot_snd uz r h).symm.trans (forced (pivot uz r h)))).elim
    · exact h
    · exact (first_ne r hn h).elim
  -- Rotating every path onto uw is injective. The cycle through uz gives
  -- one more path on uw, contradicting the maximal count on uv.
  let f (q : Route G n u v) : Route G n u w := pivot uv q (forced q)
  have injective : Function.Injective f := by
    intro a b eq
    have sameSupport := congrArg (fun s : Route G n u w => s.val.val.support) eq
    simp only [f, pivot_support, List.cons.injEq, true_and, List.reverse_inj] at sameSupport
    apply Subtype.ext
    apply Subtype.ext
    apply Walk.ext_support
    rw [← a.val.val.cons_tail_support, ← b.val.val.cons_tail_support, sameSupport]
  have missing : pivot uz r hrw ∉ Set.range f := by
    rintro ⟨q, eq⟩
    have h := congrArg (fun s : Route G n u w => s.val.val.snd) eq
    exact hzv (by simpa only [f, pivot_snd] using h.symm)
  have lt := Fintype.card_lt_of_injective_of_notMem f injective missing
  have maximal' := maximal w uw
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at maximal'
  exact (not_lt_of_ge maximal') lt

/-- Reverse paths to compare the same maximum at both ends, then select two paths branching at both ends. -/
private theorem branching_edge [Nonempty V] (hn : 2 ≤ n) (cubic : ∀ y, G.degree y = 3)
    (cover : ∀ a b, G.Adj a b → Nonempty (Route G n a b)) :
    ∃ (a b : V) (_ : G.Adj a b) (p q : Route G n a b),
      p.val.val.snd ≠ q.val.val.snd ∧ p.val.val.reverse.snd ≠ q.val.val.reverse.snd := by
  classical
  let a₀ : V := Classical.arbitrary V
  obtain ⟨b₀, edge₀⟩ := (G.degree_pos_iff_exists_adj a₀).mp (by rw [cubic]; decide)
  have : Nonempty G.Dart := ⟨⟨(a₀, b₀), edge₀⟩⟩
  let load (d : G.Dart) := Nat.card (Route G n d.fst d.snd)
  obtain ⟨d, _, maxd⟩ := Finset.exists_max_image Finset.univ load Finset.univ_nonempty
  have flipCount (a b : V) : Nat.card (Route G n a b) = Nat.card (Route G n b a) :=
    Nat.card_congr backEquiv
  have max' (y : V) (h : G.Adj d.fst y) := maxd (⟨(d.fst, y), h⟩ : G.Dart) (Finset.mem_univ _)
  obtain ⟨p, q, hpq⟩ := two_starts hn d.adj (cubic _) (cover _) max'
  have max'' (y : V) (h : G.Adj d.snd y) :
      Nat.card (Route G n d.snd y) ≤ Nat.card (Route G n d.snd d.fst) := by
    rw [flipCount d.snd d.fst]
    exact maxd (⟨(d.snd, y), h⟩ : G.Dart) (Finset.mem_univ _)
  obtain ⟨r, s, hrs⟩ := two_starts hn d.adj.symm (cubic _) (cover _) max''
  refine ⟨d.fst, d.snd, d.adj, ?_⟩
  by_cases hpq' : p.val.val.reverse.snd = q.val.val.reverse.snd
  · obtain ⟨t, ht⟩ : ∃ t : Route G n d.snd d.fst, t.val.val.snd ≠ p.val.val.reverse.snd := by
      by_cases hr : r.val.val.snd = p.val.val.reverse.snd
      · exact ⟨s, fun hs => hrs (hr.trans hs.symm)⟩
      · exact ⟨r, hr⟩
    have ht' : (back t).val.val.reverse.snd ≠ p.val.val.reverse.snd := by
      simpa only [back, Walk.reverse_reverse] using ht
    by_cases h : (back t).val.val.snd = p.val.val.snd
    · exact ⟨back t, q, h ▸ hpq, fun he => ht' (he.trans hpq'.symm)⟩
    · exact ⟨back t, p, h, ht'⟩
  · exact ⟨p, q, hpq, hpq'⟩

/-- In a nonempty finite cubic graph of girth at least 2t-1, coverage of every
edge by (2t+1)-cycles forces a 2t-cycle or a 4t-cycle. -/
theorem lengths_of_cubic_cycle_cover [Nonempty V] {t : ℕ} (ht : 1 ≤ t)
    (cubic : ∀ y, G.degree y = 3) (hg : 2*t ≤ G.girth + 1)
    (cover : ∀ (a b : V), G.Adj a b →
      ∃ (o : V) (c : G.Walk o o), c.IsCycle ∧ c.length = 2*t + 1 ∧ s(a,b) ∈ c.edges) :
    ∃ (o : V) (c : G.Walk o o), c.IsCycle ∧ (c.length = 2*t ∨ c.length = 4*t) := by
  obtain ⟨a, b, uv, p, q, hs, he⟩ := branching_edge (G := G) (n := 2*t) (by omega) cubic (by
    intro a b h
    obtain ⟨o, c, hc, hl, he⟩ := cover a b h
    exact route_from_cycle c hc hl he)
  obtain ⟨w, c, hc, short | hit⟩ := cycle_of_overlap ht uv p.val.property q.val.property
    p.property q.property hs he
  · have := G.girth_le_length hc
    omega
  · exact ⟨w, c, hc, hit⟩

/-- Power-of-two cycle conclusion for the cubic graphs covered by the previous theorem. -/
theorem dyadic_of_cubic_cycle_cover [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    (cubic : ∀ y, G.degree y = 3) (hg : 2^k ≤ G.girth + 1)
    (cover : ∀ (a b : V), G.Adj a b →
      ∃ (o : V) (c : G.Walk o o), c.IsCycle ∧ c.length = 2^k + 1 ∧ s(a,b) ∈ c.edges) :
    ∃ (j : ℕ) (o : V) (c : G.Walk o o), 2 ≤ j ∧ c.IsCycle ∧ c.length = 2^j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have E : 2^(i+1) = 2 * 2^i := by rw [pow_succ, Nat.mul_comm]
  obtain ⟨w, c, hc, hit | doubled⟩ := lengths_of_cubic_cycle_cover (t := 2^i)
    (Nat.one_le_pow _ _ (by decide)) cubic (E ▸ hg) (E ▸ cover)
  · exact ⟨i+1, w, c, hk, hc, hit.trans E.symm⟩
  · refine ⟨i+1+1, w, c, by omega, hc, ?_⟩
    rw [pow_succ, E]
    omega

end Cubic


/-- Cutting the shared edge produces a path that stays on the original cycle. -/
private theorem supported_route {o : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hl : c.length = n+1) (he : s(u,v) ∈ c.edges) :
    ∃ p : Route G n u v, p.val.val.support ⊆ c.support := by
  classical
  let d := c.rotate u (c.fst_mem_support_of_mem_edges he)
  have hd : d.IsCycle := hc.rotate _
  have ld : d.length = n+1 := by simpa [d] using hl
  have ed : s(u,v) ∈ d.edges := (c.rotate_edges u _).mem_iff.mpr he
  have sub : d.support ⊆ c.support := fun z hz => (c.mem_support_rotate_iff ..).mp hz
  clear_value d
  have cut {f : G.Walk u u} (hf : f.IsCycle) (lf : f.length = n+1)
      (h : f.snd = v) (inside : f.support ⊆ c.support) :
      ∃ p : Route G n u v, p.val.val.support ⊆ c.support := by
    have len := Walk.length_tail_add_one hf.not_nil
    refine ⟨⟨⟨f.tail.reverse.copy rfl h, (Walk.isPath_copy ..).mpr hf.isPath_tail.reverse⟩,
      by simp only [Walk.length_copy, Walk.length_reverse]; omega⟩, ?_⟩
    intro z hz
    apply inside
    exact List.mem_of_mem_tail (by simpa only [Walk.support_copy, Walk.support_reverse,
      List.mem_reverse, Walk.support_tail_of_not_nil _ hf.not_nil] using hz)
  cases d with
  | nil => simp at ed
  | cons h r =>
    rw [Walk.edges_cons, List.mem_cons] at ed
    rcases ed with first | later
    · exact cut hd ld ((Walk.snd_cons ..).trans (by simpa [h.ne.symm] using first.symm)) sub
    · apply cut hd.reverse (by simpa using ld)
      · rw [Walk.reverse_cons, first_of_append _ h.ne, Walk.snd_reverse]
        exact (((Walk.cons_isCycle_iff _ _).mp hd).1.eq_penultimate_of_mem_edges later).symm
      · simpa only [Walk.support_reverse, List.reverse_subset] using sub

/-- The two cycles contain an edge and have no other common vertex. -/
def MeetAlongEdge {a b : V} (p : G.Walk a a) (q : G.Walk b b) : Prop :=
  ∃ u v : V, s(u,v) ∈ p.edges ∧ s(u,v) ∈ q.edges ∧
    ∀ z, z ∈ p.support → z ∈ q.support → z = u ∨ z = v

private theorem double_boundary {a b : V} {p : G.Walk a a} {q : G.Walk b b}
    (hp : p.IsCycle) (hq : q.IsCycle) (hn : 2 ≤ n) (lp : p.length = n+1)
    (lq : q.length = n+1) (meet : MeetAlongEdge p q) :
    ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = 2*n := by
  obtain ⟨u, v, ep, eq, only⟩ := meet
  obtain ⟨r, hr⟩ := supported_route p hp lp ep
  obtain ⟨s, hs⟩ := supported_route q hq lq eq
  have lr := r.property
  have ls := s.property
  refine ⟨u, r.val.val.append s.val.val.reverse,
    r.val.property.isCycle_append s.val.property.reverse ?_ (Or.inl (by omega)), ?_⟩
  · rw [List.disjoint_left]
    intro z zr zs
    have zq := hs (by simpa only [Walk.support_reverse, List.mem_reverse] using List.mem_of_mem_tail zs)
    rcases only z (hr (List.mem_of_mem_tail zr)) zq with h | h
    · exact start_not_in_tail r.val.property (h ▸ zr)
    · exact start_not_in_tail s.val.property.reverse (h ▸ zs)
  · simp only [Walk.length_append, Walk.length_reverse, lr, ls]
    omega

/-- A proper three-coloring would leave only two colors around the hub.
An odd closed walk in its neighborhood prevents this. -/
private theorem odd_neighborhood {F : Type*} (D : SimpleGraph F) (hub : F)
    {x : D.neighborSet hub} (rim : (D.induce (D.neighborSet hub)).Walk x x)
    (odd : Odd rim.length) : ¬ D.Colorable 3 := by
  rintro ⟨C⟩
  let H := D.induce (D.neighborSet hub)
  let hue (v : D.neighborSet hub) : {i : Fin 3 // i ≠ C hub} :=
    ⟨C v.val, (C.valid v.property).symm⟩
  let palette : H.Coloring {i : Fin 3 // i ≠ C hub} :=
    .mk hue (fun {a b} h e => C.valid (show D.Adj a.val b.val from h) (congrArg Subtype.val e))
  have two : H.Colorable 2 := by
    exact ⟨H.recolorOfCardLE (β := Fin 2) (by simp) palette⟩
  exact (Nat.not_even_iff_odd.mpr odd) (two_colorable_iff_forall_loop_even.mp two x rim)

/-- A family of near-dyadic cycles of at most three lengths. In the graph of
their single-edge intersections, an odd ring of neighbors of one member forces
a dyadic cycle in the original graph. No girth bound is required. -/
theorem dyadic_of_odd_neighborhood {F : Type*} (D : SimpleGraph F) (root : F → V)
    (face : ∀ f, G.Walk (root f) (root f)) (simple : ∀ f, (face f).IsCycle)
    (color : F → Fin 3) (exponent : Fin 3 → ℕ) (positive : ∀ i, 1 ≤ exponent i)
    (size : ∀ f, (face f).length = 2^(exponent (color f)) + 1)
    (meet : ∀ ⦃i j⦄, D.Adj i j → MeetAlongEdge (face i) (face j))
    (hub : F) {x : D.neighborSet hub} (rim : (D.induce (D.neighborSet hub)).Walk x x)
    (odd : Odd rim.length) :
    ∃ (j : ℕ) (v : V) (c : G.Walk v v), 2 ≤ j ∧ c.IsCycle ∧ c.length = 2^j := by
  by_contra no
  apply odd_neighborhood D hub rim odd
  refine ⟨.mk color (fun {i j} ij same => ?_)⟩
  have t := positive (color i)
  have hyp : 2 ≤ 2^(exponent (color i)) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) t : 2^1 ≤ _)
  obtain ⟨v, c, hc, len⟩ := double_boundary (simple i) (simple j) hyp
    (size i) (by simpa only [same] using size j) (meet ij)
  exact no ⟨exponent (color i) + 1, v, c, by omega, hc, by rw [pow_succ, len, Nat.mul_comm]⟩

end Erdos64CycleOverlap
