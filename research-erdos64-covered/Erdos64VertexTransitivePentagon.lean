import Erdos64PentagonCoveredTheorem

/-! # Power-of-two cycles in vertex-transitive cubic graphs containing a pentagon -/

namespace Erdos64PentagonCovered
open SimpleGraph

/-- The images of one pentagon under graph automorphisms cover the entire graph. -/
theorem vertex_transitive_pentagon {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x, G.degree x = 3)
    (transitive : ∀ x y, ∃ g : G ≃g G, g x = y) (pentagon : cycleGraph 5 ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨c⟩ := pentagon
  let _ : Nonempty V := ⟨c 0⟩
  apply power_of_two_cycle G cubic
  intro x
  obtain ⟨g, hx⟩ := transitive (c 0) x
  exact ⟨g.toCopy.comp c, 0, hx⟩

/-- In particular, a finite vertex-transitive cubic graph of girth five has a
simple cycle of power-of-two length. -/
theorem vertex_transitive_girth_five {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x, G.degree x = 3)
    (transitive : ∀ x y, ∃ g : G ≃g G, g x = y) (girth : G.girth = 5) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  apply vertex_transitive_pentagon G cubic transitive
  apply (cycleGraph_isContained_iff (by decide : 2 < 5)).mpr
  obtain ⟨v, w, cycle, len⟩ := G.exists_girth_eq_length.mpr (by
    intro acyclic
    have := G.girth_eq_zero.mpr acyclic
    omega)
  exact ⟨v, w, cycle, len.symm.trans girth⟩

end Erdos64PentagonCovered
