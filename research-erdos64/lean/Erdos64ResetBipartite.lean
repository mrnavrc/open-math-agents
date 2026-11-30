import Erdos64ResetResult

namespace Erdos64ResetWalk
open SimpleGraph Erdos64MixedRings Erdos64MixedCount Erdos64MixedNetwork

/-- Any two-coloring of the pieces with every wire bichromatic precludes
both surviving odd rings. -/
theorem bipartite_layout {V Q : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Finite Q] [Nonempty Q] (L : Layout Q G) (cubic : ∀ x,G.degree x=3)
    (color : Q → Bool) (proper : ∀ q r,L.Joins q r → color q≠color r) :
    ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra avoid
  obtain ⟨W,pat,_⟩ := obstruction L cubic avoid (Classical.arbitrary Q)
  have total' := total W.turn
  have shape : W.m+1=3 ∨ W.m+1=5 := by
    rcases pat with ⟨a,b,d⟩|⟨a,b,d⟩ <;> omega
  let idx (i : ℕ) := Fin.ofNat (W.m+1) i
  let f (i : ℕ) := color (W.q (idx i))
  have step (i : ℕ) : idx (i+1)=idx i+1 := by
    change Fin.ofNat (W.m+1) (i+1) = Fin.ofNat (W.m+1) i + 1
    have h : (1 : Fin (W.m+1)).val=1 := by simp [Nat.mod_eq_of_lt (show 1 < W.m+1 by omega)]
    rw [Fin.ofNat_add i (1 : Fin (W.m+1)),h]
  have flip (i : ℕ) : f (i+1)=(!f i) := by
    have dif : f i ≠ f (i+1) := by
      dsimp only [f]
      rw [step]
      exact proper _ _ ⟨_,_,W.wire _⟩
    cases h : f i <;> cases h' : f (i+1) <;> simp_all
  have wrap : f (W.m+1)=f 0 := by
    have h : idx (W.m+1)=idx 0 := by apply Fin.ext;simp [idx,Fin.ofNat]
    dsimp only [f];rw [h]
  have every (i : ℕ) : f i=(if i%2=0 then f 0 else !f 0) := by
    induction i with
    | zero => simp
    | succ i h => rw [flip,h];split <;> rename_i rem
                  · simp [show (i+1)%2≠0 by omega]
                  · simp [show (i+1)%2=0 by omega]
  have neq : f 0≠(!f 0) := by cases f 0 <;> decide
  have eq := every (W.m+1)
  rw [wrap,if_neg (by omega)] at eq
  exact neq eq

end Erdos64ResetWalk
