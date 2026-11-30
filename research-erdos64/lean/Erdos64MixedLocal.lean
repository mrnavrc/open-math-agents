import Erdos64MixedPieces

/-! Graph and port facts used to choose the pentagon exits. -/
namespace Erdos64MixedLocal
open SimpleGraph Erdos64MixedSpectrum Erdos64MixedRings Erdos64MixedPieces

theorem closing_four_five (C : ClosingDyad) : C.cost 4 ∨ C.cost 5 := by
  cases C <;> simp [ClosingDyad.cost]

theorem two_pentagons {a b : Turn} (pa : a=.adjacent ∨ a=.distant)
    (pb : b=.adjacent ∨ b=.distant) :
    ∃ i j,a.cost i ∧ b.cost j ∧ (i+j=4 ∨ i+j=8) := by
  rcases pa with rfl|rfl <;> rcases pb with rfl|rfl
  exacts [⟨2,2,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩,
    ⟨5,3,Or.inr rfl,Or.inl rfl,Or.inr rfl⟩,⟨3,5,Or.inl rfl,Or.inr rfl,Or.inr rfl⟩,
    ⟨4,4,Or.inr rfl,Or.inr rfl,Or.inr rfl⟩]

/-- Among three different ports on a pentagon two are nonadjacent. -/
theorem nonadjacent_pair (i j k : Fin 5) (_ij : i≠j) (_ik : i≠k) (jk : j≠k) :
    pentKind i j=.distant ∨ pentKind i k=.distant ∨ pentKind j k=.distant := by
  by_contra! h
  have step (a b : Fin 5) (n : pentKind a b≠.distant) : b-a=1 ∨ b-a=4 := by
    by_contra! bad
    exact n (by simp [pentKind,bad])
  have left := step _ _ h.1
  have right := step _ _ h.2.1
  have cross := step _ _ h.2.2
  have id : (k-j)=(k-i)-(j-i) := by abel
  rcases left with l|l <;> rcases right with r|r
  all_goals rw [l,r] at id
  · exact jk (sub_eq_zero.mp (by simpa using id)).symm
  · rw [id] at cross;revert cross;decide
  · rw [id] at cross;revert cross;decide
  · exact jk (sub_eq_zero.mp (by simpa using id)).symm

theorem distant_makes_eight {cost : ℕ → Prop} (h : cost 4 ∨ cost 5) :
    ∃ i j,Turn.distant.cost i ∧ cost j ∧ i+j=8 := by
  rcases h with h|h
  exacts [⟨4,4,Or.inr rfl,h,rfl⟩,⟨3,5,Or.inl rfl,h,rfl⟩]

/-- A square of isolated pentagons forces an octagon or a 16-cycle for
every choice of its four turns, including an unscheduled closing turn. -/
theorem four_pentagons {a b : ℕ} (four : a+b=4) :
    Attain a b 0 8 ∨ Attain a b 0 16 := by
  by_cases allA : b=0
  · left;apply realize; dsimp [Fits,lo,hi];omega
  · right;apply realize; dsimp [Fits,lo,hi]
    by_cases units : 2 ≤ b
    · omega
    · have one : b=1 := by omega
      have three : a=3 := by omega
      subst a;subst b;decide

/-- Two candidate exits cannot both hit two different forbidden pentagons
which already share another pentagon neighbor. -/
theorem two_targets {Q : Type*} (N : Q → Q → Prop) (pent : Q → Prop)
    (square : ∀ {u v s t},pent u → pent v → pent s → pent t →
      u≠v → N u s → N v s → N u t → N v t → s=t)
    {cur mid s t x y : Q} (pc : pent cur) (pm : pent mid) (ps : pent s) (pt : pent t)
    (apart : cur≠mid) (ms : N mid s) (mt : N mid t)
    (cx : N cur x) (cy : N cur y) (different : pent x → pent y → x≠y) :
    (x≠s ∧ x≠t) ∨ (y≠s ∧ y≠t) := by
  by_contra! bad
  have hx : x=s ∨ x=t := by by_cases h : x=s <;> simp_all
  have hy : y=s ∨ y=t := by by_cases h : y=s <;> simp_all
  have px : pent x := hx.elim (fun e => e ▸ ps) (fun e => e ▸ pt)
  have py : pent y := hy.elim (fun e => e ▸ ps) (fun e => e ▸ pt)
  apply different px py
  exact square pc pm px py apart cx (hx.elim (fun e => e ▸ ms) (fun e => e ▸ mt))
    cy (hy.elim (fun e => e ▸ ms) (fun e => e ▸ mt))

end Erdos64MixedLocal
