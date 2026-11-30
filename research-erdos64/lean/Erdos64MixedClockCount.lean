import Erdos64MixedClock
namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64MixedRings Erdos64MixedSpectrum Erdos64MixedCount
variable {Q V : Type*} {G : SimpleGraph V}

theorem clock_counts (p : ℕ → Bool) (c : ℕ → ℕ)
    (step : ∀ u,0<u → c (u+1)=c u+(if p u then 1 else 0)) (s n : ℕ) (pos : 0<s) :
    tally (fun i => p i && tick (c i)) s n+c s/4=(c s+tally p s n)/4 := by
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    have h := ih (s+1) (by omega)
    rw [step s pos] at h
    cases e : p s
    · simpa only [tally,e,Bool.false_and,Bool.false_eq_true,↓reduceIte,zero_add,add_zero] using h
    · simp only [e,↓reduceIte] at h
      simp only [tally,e,Bool.true_and,↓reduceIte]
      rw [Nat.add_assoc] at h
      unfold tick at h ⊢
      split <;> rename_i ht
      · have rem : c s%4=3 := by simpa using ht
        omega
      · have rem : c s%4≠3 := by simpa using ht
        omega

theorem count_distant {n : ℕ} (t : Fin n → Turn) (p : ℕ → Bool) (c : ℕ → ℕ)
    (s : ℕ) (h : ∀ i,t i=.distant ↔ p (s+i.val) && tick (c (s+i.val))) :
    count t .distant=tally (fun i => p i && tick (c i)) s n := by
  rw [count,card_filter,←sum_bits]
  apply sum_congr rfl
  intro i _;simp only [h]

/-- Rotation takes each pentagon in an independent cyclic set to a distinct dyad. -/
theorem cyclic_independent {n : ℕ} [NeZero n] (p : Fin n → Prop) [DecidablePred p]
    (h : ∀ i,p i → ¬p (i+1)) :
    2*(univ.filter p).card ≤ n := by
  classical
  let a := univ.filter p
  let b := univ.filter (fun i => ¬p i)
  have le : a.card ≤ b.card := by
    apply Finset.card_le_card_of_injOn (fun i => i+1)
    · intro i hi;simpa [a,b] using h i (by simpa [a] using hi)
    · intro i _ j _ eq;exact add_right_cancel eq
  have size : a.card+b.card=n := by
    rw [←card_union_of_disjoint (show Disjoint a b from disjoint_left.mpr (by simp [a,b]))]
    have cover : a∪b=univ := by ext i; simp [a,b];tauto
    simp [cover]
  change 2*a.card ≤ n
  omega

theorem Layout.cover_low (L : Layout Q G) [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj]
    (x y : {q // (L.tile q).isPent})
    (cover : ∀ u v,L.J.Adj u v → u=x ∨ u=y ∨ v=x ∨ v=y)
    {q : Q} (p : (L.tile q).isPent) (qx : q≠x.val) (qy : q≠y.val) :
    L.J.degree ⟨q,p⟩≤2 := by
  classical
  have sub : L.J.neighborFinset ⟨q,p⟩ ⊆ {x,y} := by
    intro v hv
    rcases cover ⟨q,p⟩ v ((L.J.mem_neighborFinset _ _).mp hv) with a|a|a|a
    · exact (qx (congrArg Subtype.val a)).elim
    · exact (qy (congrArg Subtype.val a)).elim
    · simp [a]
    · simp [a]
  exact (L.J.card_neighborFinset_eq_degree _ ▸ Finset.card_le_card sub).trans (card_le_two ..)

end Erdos64MixedNetwork
