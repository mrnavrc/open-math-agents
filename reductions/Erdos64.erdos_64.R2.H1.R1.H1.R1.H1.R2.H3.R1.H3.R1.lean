import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1
import Mathlib

/-! Two small induced subgraphs with prescribed sets of cycle lengths in a
pentagon-covered cubic counterexample. A separate seven-vertex dyad
belongs to each of the two induced subgraphs. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1_H3_R1
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Nonempty V →
    (∀ x,G.degree x=3) → (∀ x,∃ c : (cycleGraph 5).Copy G,x∈Set.range c) →
    (¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) →
    let rich := (fun U : Set _ => (U.ncard=17 ∧ ∀ t : ℕ,9 ≤ t → t ≤ 15 → cycleGraph t ⊑ G.induce U) ∨ (U.ncard=27 ∧ ∀ x y : ℕ,x ≤ 5 → y ≤ 1 → cycleGraph (11+3*x+y) ⊑ G.induce U))
    ∃ S T : Set V,rich S ∧ rich T ∧ 7 ≤ (S\T).ncard ∧ 7 ≤ (T\S).ncard

/-- The remaining six-pentagon case supplies both small regions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    (∀ x, ∃ p : (cycleGraph 5).Copy G, x ∈ Set.range p) →
    (∃ c : Fin 6 → (cycleGraph 5).Copy G,
      Function.Injective (fun i => Set.range (c i)) ∧
      ∀ i (q : (cycleGraph 5).Copy G), Set.range q ≠ Set.range (c i) →
        ∀ x, x ∈ Set.range (c i) → x ∉ Set.range q) →
    (let rich := (fun U : Set _ => (U.ncard=17 ∧ ∀ t : ℕ,9 ≤ t → t ≤ 15 → cycleGraph t ⊑ G.induce U) ∨ (U.ncard=27 ∧ ∀ x y : ℕ,x ≤ 5 → y ≤ 1 → cycleGraph (11+3*x+y) ⊑ G.induce U))
     ∃ S T : Set (Fin n), rich S ∧ rich T ∧ 7 ≤ (S\T).ncard ∧ 7 ≤ (T\S).ncard) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1.H3 := by
  classical
  intro force remaining n G _ conn cubic tri pairs five eight far collar even large cover isolated
  by_cases found : ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G
  · obtain ⟨k,hk,cy⟩ := found
    have enough : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v,w,hw,len⟩ := (cycleGraph_isContained_iff enough).mp cy
    exact ⟨k,v,w,hk,hw,len⟩
  · exact remaining n G conn cubic tri pairs five eight far collar even large cover isolated
      (force (Fin n) G ⟨⟨0,by omega⟩⟩ cubic cover found)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1_H3_R1
