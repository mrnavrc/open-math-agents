import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-! A pentagon is labeled cyclically. In a dyad, port 0 is the midpoint of the
short arm, 1--2 and 3--4 are the two longer arms, and u and v are the poles.
The three turn labels encode adjacent pentagon ports, distant pentagon ports,
and a middle-to-peripheral dyad passage. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2
open SimpleGraph

/-- Vertexwise coverage supplies a finite layout. A counterexample cannot
break all four exceptional ring types with one marked port per pentagon. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Nonempty V →
    (∀ x,G.degree x=3) → (∀ x,∃ c : (cycleGraph 5).Copy G, x∈Set.range c) →
    (¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) →
    ∃ Q : Type, Finite Q ∧ Nonempty Q ∧ ∃ (pent : Q → Bool) (port : Q → Fin 5 ↪ V) (piece : Q → Set V),
      ((∀ x, ∃ q, x ∈ piece q) ∧
       (∀ q r, q ≠ r → Disjoint (piece q) (piece r)) ∧
       (∀ q, pent q = true →
         ∃ c : (cycleGraph 5).Copy G, (∀ i, c i = port q i) ∧ piece q = Set.range c ∧
           ∀ c' : (cycleGraph 5).Copy G, Set.range c' ≠ Set.range c → Disjoint (Set.range c) (Set.range c')) ∧
       (∀ q, pent q = false → ∃ u v, u ≠ v ∧ u ∉ Set.range (port q) ∧ v ∉ Set.range (port q) ∧
         piece q = insert u (insert v (Set.range (port q))) ∧
         G.Adj u (port q 0) ∧ G.Adj v (port q 0) ∧
         G.Adj u (port q 1) ∧ G.Adj (port q 1) (port q 2) ∧ G.Adj (port q 2) v ∧
         G.Adj u (port q 3) ∧ G.Adj (port q 3) (port q 4) ∧ G.Adj (port q 4) v)) ∧
      ¬(∃ mark : Q → Fin 5 → Prop,
          (∀ q i, mark q i → pent q = true) ∧ (∀ q i j, mark q i → mark q j → i = j) ∧
          ∀ (m : ℕ) (q : Fin (m+1) ↪ Q) (en ex' : Fin (m+1) → Fin 5),
            (∀ i, en i ≠ ex' i) →
            (∀ i, q i ≠ q (i+1) ∧ G.Adj (port (q i) (ex' i)) (port (q (i+1)) (en (i+1)))) →
            (∀ i, pent (q i) = false → en i = 0 ∨ ex' i = 0) →
            let turn := fun i => if pent (q i) then
              (if ex' i - en i = 1 ∨ ex' i - en i = 4 then (0 : Fin 3) else 1) else 2
            let count := fun t : Fin 3 => (Finset.univ.filter (fun i => turn i = t)).card
            ((count 0, count 1, count 2) = (0,2,1) ∨ (count 0, count 1, count 2) = (4,0,1) ∨
             (count 0, count 1, count 2) = (3,0,0) ∨ (count 0, count 1, count 2) = (4,1,0)) →
            ∃ i, mark (q i) (ex' i))

/-- Excluding cycles of lengths 4, 8, 16 and 32 forces a marking of the finite layout.
The only rings to hit consist of three or five pieces. -/
def H2 : Prop :=
  ∀ (V Q : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Finite Q] [Nonempty Q],
    (∀ x,G.degree x=3) → (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) →
    (¬cycleGraph 16 ⊑ G) → (¬cycleGraph 32 ⊑ G) →
    ∀ (pent : Q → Bool) (port : Q → Fin 5 ↪ V) (piece : Q → Set V),
      ((∀ x, ∃ q, x ∈ piece q) ∧
       (∀ q r, q ≠ r → Disjoint (piece q) (piece r)) ∧
       (∀ q, pent q = true →
         ∃ c : (cycleGraph 5).Copy G, (∀ i, c i = port q i) ∧ piece q = Set.range c ∧
           ∀ c' : (cycleGraph 5).Copy G, Set.range c' ≠ Set.range c → Disjoint (Set.range c) (Set.range c')) ∧
       (∀ q, pent q = false → ∃ u v, u ≠ v ∧ u ∉ Set.range (port q) ∧ v ∉ Set.range (port q) ∧
         piece q = insert u (insert v (Set.range (port q))) ∧
         G.Adj u (port q 0) ∧ G.Adj v (port q 0) ∧
         G.Adj u (port q 1) ∧ G.Adj (port q 1) (port q 2) ∧ G.Adj (port q 2) v ∧
         G.Adj u (port q 3) ∧ G.Adj (port q 3) (port q 4) ∧ G.Adj (port q 4) v)) →
      ∃ mark : Q → Fin 5 → Prop,
        (∀ q i, mark q i → pent q = true) ∧ (∀ q i j, mark q i → mark q j → i = j) ∧
        ∀ (m : ℕ) (q : Fin (m+1) ↪ Q) (en ex' : Fin (m+1) → Fin 5),
          (∀ i, en i ≠ ex' i) →
          (∀ i, q i ≠ q (i+1) ∧ G.Adj (port (q i) (ex' i)) (port (q (i+1)) (en (i+1)))) →
          (∀ i, pent (q i) = false → en i = 0 ∨ ex' i = 0) →
          let turn := fun i => if pent (q i) then
            (if ex' i - en i = 1 ∨ ex' i - en i = 4 then (0 : Fin 3) else 1) else 2
          let count := fun t : Fin 3 => (Finset.univ.filter (fun i => turn i = t)).card
          ((count 0, count 1, count 2) = (0,2,1) ∨ (count 0, count 1, count 2) = (4,0,1) ∨
           (count 0, count 1, count 2) = (3,0,0) ∨ (count 0, count 1, count 2) = (4,1,0)) →
          ∃ i, mark (q i) (ex' i)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2.H3 := by
  intro routes matchings n G _ _ cubic _ _ _ _ _ _ _ large cover _
  classical
  suffices power : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G by
    obtain ⟨k,hk,copy⟩ := power
    have enough : 2 < 2^k := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v,w,h,len⟩ := (cycleGraph_isContained_iff enough).mp copy
    exact ⟨k,v,w,hk,h,len⟩
  by_contra avoid
  obtain ⟨Q,fq,nq,pent,port,piece,layout,miss⟩ := routes _ G ⟨⟨0,by omega⟩⟩ cubic cover avoid
  let _ : Finite Q := fq
  let _ : Nonempty Q := nq
  exact miss (matchings _ Q G cubic (fun h => avoid ⟨2,by decide,h⟩) (fun h => avoid ⟨3,by decide,h⟩)
    (fun h => avoid ⟨4,by decide,h⟩) (fun h => avoid ⟨5,by decide,h⟩) pent port piece layout)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2
