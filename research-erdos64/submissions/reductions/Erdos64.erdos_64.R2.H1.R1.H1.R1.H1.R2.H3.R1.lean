import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-! Count the isolated pentagons in a hypothetical cubic counterexample.
For H2 take H to be adjacency between isolated pentagons via external edges.
The mixed first-return argument gives an edge outside any prescribed edge,
and a second routing policy forces two vertices of degree at least three. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1
open SimpleGraph Finset

/-- Square-free graphs with two high-degree vertices and an edge disjoint
from each specified edge have at least six vertices. -/
def H1 : Prop :=
  ∀ (P : Type) [Fintype P] (H : SimpleGraph P) [DecidableRel H.Adj],
    (∀ {a b s t : P}, a≠b → H.Adj a s → H.Adj b s → H.Adj a t → H.Adj b t → s=t) →
    (∀ x y,H.Adj x y → ∃ u v,H.Adj u v ∧ u≠x ∧ u≠y ∧ v≠x ∧ v≠y) →
    (∃ x y,x≠y ∧ 3 ≤ H.degree x ∧ 3 ≤ H.degree y) → 6 ≤ Fintype.card P

/-- Extract the isolated pentagons and their adjacency graph. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Nonempty V →
    (∀ x,G.degree x=3) →
    (∀ x,∃ c : (cycleGraph 5).Copy G,x∈Set.range c) →
    (¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) →
    ∃ (P : Type) (_ : Fintype P) (H : SimpleGraph P) (_ : DecidableRel H.Adj),
      (∀ {a b s t : P}, a≠b → H.Adj a s → H.Adj b s → H.Adj a t → H.Adj b t → s=t) ∧
      (∀ x y,H.Adj x y → ∃ u v,H.Adj u v ∧ u≠x ∧ u≠y ∧ v≠x ∧ v≠y) ∧
      (∃ x y,x≠y ∧ 3 ≤ H.degree x ∧ 3 ≤ H.degree y) ∧
      ∃ c : P → (cycleGraph 5).Copy G, Function.Injective (fun i => Set.range (c i)) ∧
        ∀ i (q : (cycleGraph 5).Copy G), Set.range q ≠ Set.range (c i) →
          ∀ x, x ∈ Set.range (c i) → x ∉ Set.range q

/-- The remaining girth-five branch has six distinct isolated pentagons. -/
def H3 : Prop :=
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
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2.H3 := by
  classical
  intro size structureCase remaining n G _ conn cubic tri pair five eight radius collar even large cover _
  by_cases done : ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G
  · obtain ⟨k,hk,cy⟩ := done
    have enough : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v,p,path,len⟩ := (cycleGraph_isContained_iff enough).mp cy
    exact ⟨k,v,p,hk,path,len⟩
  · obtain ⟨P,fp,H,adj,square,escape,high,c,inj,isolated⟩ :=
      structureCase (Fin n) G ⟨⟨0,by omega⟩⟩ cubic cover done
    have bound := size P H square escape high
    let f : Fin 6 ↪ P := (Fin.castLEEmb bound).trans (Fintype.equivFin P).symm.toEmbedding
    apply remaining n G conn cubic tri pair five eight radius collar even large cover
    exact ⟨fun i => c (f i),inj.comp f.injective,fun i => isolated (f i)⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1
