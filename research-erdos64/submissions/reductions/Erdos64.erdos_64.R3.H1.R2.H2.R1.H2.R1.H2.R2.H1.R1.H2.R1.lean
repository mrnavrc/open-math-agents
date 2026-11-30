import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1 of step Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @mrnavrc

/-! A near-covering hexagon packing forces a 32-cycle or one of two local degree-defect patterns, each producing a four-edge terminal path. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.HexagonNeighborhood

/-- On the bounded branch the only possible low-degree vertices are s,t.
The class-size bound or four-edge path alternative holds at every order. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (c : J.Coloring Bool) (n : ℕ) (P : Fin n × Fin 6 ↪ V) (s t : V),
    (∀ q i, J.Adj (P (q,i)) (P (q,i+1))) →
    (∀ v, 2≤J.degree v) → (∀ v, v≠s → v≠t → 3≤J.degree v) →
    (¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ J) →
    ∀ b : Bool, 3*n+2 ≤ (univ.filter (fun v => c v=b)).card ∨
      (J.degree t=2 ∧ ∃ p : J.Walk s t, p.IsPath ∧ p.length=4 ∧
        ∃ q r : Fin n, ∀ z ∈ p.support, ∃ i, z=P (q,i) ∨ z=P (r,i))

/-- For every near-covering packing, at most two of its hexagons contain
a simple four-edge terminal path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    Fintype.card V ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) → (J.induce {v | v ≠ s}).Connected →
    c s = c t → (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) →
    (∀ y, y ∉ Set.range f → ∀ i j, J.Adj y (f i) → J.Adj y (f j) → i = j) →
    (∃ r : J →g cycleGraph 6, (∀ i : Fin 6, r (f i) = i) ∧
      (∀ x, r x = 3 ↔ x = f 3) ∧ (∀ x, r x = 4 ↔ x = f 4)) →
    (let U : Set V := {x | ∃ i, ∃ p : J.Walk x (f i), p.length ≤ 3}
     ∃ r : J.induce U →g cycleGraph 6, (∀ i : Fin 6, r ⟨f i, ⟨i,Walk.nil,by simp⟩⟩ = i) ∧
       ∀ (x : U) i (p : J.Walk x.val (f i)),
         (∀ k (q : J.Walk x.val (f k)), p.length ≤ q.length) →
         r x = if Even p.length then i else if i.val % 2 = 0 then i+1 else i-1) →
    (∀ x d, d ≤ 3 → (∀ k (p : J.Walk x (f k)), d ≤ p.length) →
      ∀ i j (p : J.Walk x (f i)) (q : J.Walk x (f j)), p.length = d → q.length = d → i = j) →
    (∀ i j (p : J.Walk (f i) (f j)), p.IsPath →
      (∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) → p.length + (j-i).val ≠ 32) →
    ((univ.filter (fun v => c v = c s)).card < 32 ∨ (univ.filter (fun v => c v ≠ c s)).card < 32) →
    ∀ q (R : Fin q × Fin 6 ↪ V),
      (∀ j i, J.Adj (R (j,i)) (R (j,i+1))) →
      (∃ j, ∀ i, R (j,i)=f i) → (∃ x, x ∉ Set.range R) →
      (¬∃ g : Fin 6 ↪ V, (∀ i, J.Adj (g i) (g (i+1))) ∧ ∀ i, g i ∉ Set.range R) →
      (∀ U : Finset V, U.Nonempty → (∀ x ∈ U, x ∉ Set.range R) →
        ∃ x : U, (J.induce (U : Set V)).degree x ≤ 2) →
      (∀ n (P : Fin n × Fin 6 ↪ V),
        (∀ j i, J.Adj (P (j,i)) (P (j,i+1))) →
        ∀ b, 3*n+2 ≤ (univ.filter (fun v => c v=b)).card ∨
          (J.degree t=2 ∧ ∃ p : J.Walk s t, p.IsPath ∧ p.length=4 ∧
        ∃ q r, ∀ z ∈ p.support, ∃ i, z=P (q,i) ∨ z=P (r,i))) →
      cycleGraph 32 ⊑ J

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro growth remaining V fin J dec s t c f cap st ds dt degree conn same no4 no8 no16
    healthy attach retract localMap proj ear thin q R rings frame missed maximal degeneracy
  by_cases found : cycleGraph 32 ⊑ J
  · exact found
  have : Nonempty V := ⟨s⟩
  have floor (v : V) : 2 ≤ J.degree v := by
    by_cases vs : v=s
    · subst v; exact ds.ge
    by_cases vt : v=t
    · subst v; exact dt
    exact (by decide : 2≤3).trans (degree v vs vt)
  have bad : ¬∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ J := by
    rintro ⟨k,hk,cy⟩
    obtain ⟨g⟩ := cy
    have size := Fintype.card_le_of_injective g g.injective
    rw [Fintype.card_fin] at size
    have high : k≤6 := by
      by_contra! ge
      have wide : (2 : ℕ)^7 ≤ 2^k := Nat.pow_le_pow_right (by decide) ge
      omega
    have choices : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl
    · exact no4 ⟨g⟩
    · exact no8 ⟨g⟩
    · exact no16 ⟨g⟩
    · exact found ⟨g⟩
    · obtain ⟨left,right⟩ := balancedWhenSpanning c (c s) cap ⟨g⟩
      omega
  apply remaining V J s t c f cap st ds dt degree conn same no4 no8 no16 healthy attach
    retract localMap proj ear thin q R rings frame missed maximal degeneracy
  intro n P edges
  exact growth V J c n P s t edges floor degree bad

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1
