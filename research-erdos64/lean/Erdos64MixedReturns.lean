import Erdos64MixedSpectrum

/-! First repeats with a prescribed starting edge in a finite network of paired ports. -/
namespace Erdos64MixedReturns
open Function Erdos64MixedSpectrum

private theorem first_collision {Q : Type*} [Finite Q] (r : ℕ → Q) :
    ∃ s t : ℕ, s < t ∧ r s=r t ∧ Set.InjOn r (Set.Iio t) := by
  classical
  have rep : ∃ t, ∃ s < t, r s=r t := by
    have h : ¬ Function.Injective r := not_injective_infinite_finite r
    simp only [Function.Injective,not_forall] at h
    obtain ⟨i,j,h⟩ := h
    have eq : r i=r j := by tauto
    have ne : i≠j := by tauto
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨j,i,l,eq⟩
    · exact ⟨i,j,l,eq.symm⟩
  obtain ⟨s,hs,eq⟩ := Nat.find_spec rep
  let t := Nat.find rep
  refine ⟨s,t,hs,eq,?_⟩
  intro i hi j hj e
  change i < t at hi
  change j < t at hj
  by_contra neq
  rcases lt_or_gt_of_ne neq with l|l
  · exact Nat.find_min rep hj ⟨i,l,e⟩
  · exact Nat.find_min rep hi ⟨j,l,e.symm⟩

/-- Close the first return at its actual entry port. All other ports are
inherited from the original walk. A return starting after the initial
edge avoids both endpoints of that edge. -/
theorem segment {Q P : Type*} [Finite Q] (z : ℕ → Q × P) (out : ℕ → P)
    (mate : Q × P → Q × P) (inv : Involutive mate)
    (step : ∀ i, z (i+1)=mate ((z i).1,out i))
    (cross : ∀ i, (z i).1≠(z (i+1)).1) (turn : ∀ i,0 < i → (z i).2≠out i) :
    ∃ (s m : ℕ) (piece : Fin (m+1) ↪ Q) (enter leave : Fin (m+1) → P),
      1 ≤ m ∧ (∀ i, piece i=(z (s+i.val)).1) ∧ (∀ i,leave i=out (s+i.val)) ∧
      (∀ i : Fin m,enter i.succ=(z (s+i.succ.val)).2) ∧
      (∀ i,enter i≠leave i) ∧ (∀ i,mate (piece i,leave i)=(piece (i+1),enter (i+1))) ∧
      (s ≤ 1 ∨ ∀ i,piece i≠(z 0).1 ∧ piece i≠(z 1).1) := by
  let r (i : ℕ) := (z i).1
  let en (i : ℕ) := (z i).2
  obtain ⟨s,t,lt,close,distinct⟩ := first_collision r
  have far : s+2 ≤ t := by
    by_contra! h
    have next : t=s+1 := by omega
    exact cross s (by simpa only [next] using close)
  have ends : en t≠out s := by
    intro same
    have back : z t=(r s,out s) := Prod.ext close.symm same
    let k := t-1
    have kt : k+1=t := by dsimp [k];omega
    have eq : z (s+1)=(r k,out k) := by
      change z (s+1)=((z k).1,out k)
      rw [step,←back,←kt,step,inv]
    have projects := congrArg (fun v : Q × P => v.1) eq
    have idx : s+1=k := distinct (show s+1 < t by omega) (show k < t by dsimp [k];omega) projects
    have ports := congrArg Prod.snd eq
    exact turn k (by omega) (idx ▸ ports)
  let m := t-s-1
  have stop : s+m+1=t := by dsimp [m];omega
  let idx (i : Fin (m+1)) := s+i.val
  have inside (i : Fin (m+1)) : idx i < t := by dsimp [idx];have := i.isLt;omega
  let label : Fin (m+1) ↪ Q := ⟨fun i => r (idx i),fun i j eq =>
    Fin.ext (Nat.add_left_cancel (distinct (inside i) (inside j) eq))⟩
  let entry (i : Fin (m+1)) := if i=0 then en t else en (idx i)
  refine ⟨s,m,label,entry,fun i => out (idx i),by dsimp [m];omega,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · intro i;simp [entry,idx,en]
  · intro i
    by_cases zero : i=0
    · subst i;simpa [entry,idx] using ends
    · have pos : 0 < idx i := by
        have := Fin.pos_iff_ne_zero.mpr zero
        dsimp [idx];omega
      simpa [entry,zero,en] using turn (idx i) pos
  · intro i
    change mate (r (idx i),out (idx i))=(r (idx (i+1)),entry (i+1))
    rw [show mate (r (idx i),out (idx i))=z (idx i+1) from (step _).symm]
    by_cases last : i.val=m
    · have wrap : i+1=0 := by apply Fin.ext;simp [Fin.val_add,last,Nat.add_mod_mod]
      have endEq : idx i+1=t := by simpa [idx,last] using stop
      apply Prod.ext
      · simpa [wrap,idx,endEq,r] using close.symm
      · simp [wrap,entry,endEq,en]
    · have next : (i+1 : Fin (m+1)).val=i.val+1 := by
        have l : i.val+1 < m+1 := by have := i.isLt;omega
        simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt l]
      have nz : i+1≠0 := by intro h;rw [h] at next;simp at next
      have inc : idx (i+1)=idx i+1 := by simp [idx,next,Nat.add_assoc]
      simp [entry,nz,inc,r,en]
  · by_cases small : s ≤ 1
    · exact .inl small
    · refine .inr (fun i => ⟨fun e => ?_,fun e => ?_⟩)
      · have h := distinct (inside i) (show 0 < t by omega) e
        dsimp [idx] at h;omega
      · have h := distinct (inside i) (show 1 < t by omega) e
        dsimp [idx] at h;omega

/-- The closing pentagon may turn either way. The chosen starting phase
rules out both exceptional signatures if the return begins at endpoint
zero or one of the initial edge. -/
theorem protected_pentagon {a b d earlier closing : ℕ}
    (few : earlier ≤ 1) (bit : closing ≤ 1)
    (schedule : b=(earlier+(a+b-1)+1)/4-(earlier+1)/4+closing) :
    ¬(a=0 ∧ b=2 ∧ d=1) ∧ ¬(a=4 ∧ b=0 ∧ d=1) := by omega

theorem protected_dyad {a b d earlier : ℕ} (few : earlier ≤ 1)
    (schedule : b=(earlier+(a+b)+1)/4-(earlier+1)/4) :
    ¬(a=3 ∧ b=0 ∧ d=0) := by omega

end Erdos64MixedReturns
