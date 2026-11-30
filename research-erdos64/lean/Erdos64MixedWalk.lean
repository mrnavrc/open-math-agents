import Erdos64MixedPolicy

namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum Erdos64MixedPieces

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
theorem first_ring {Q P : Type*} [Finite Q] (z : ℕ → Q × P) (out : ℕ → P)
    (mate : Q × P → Q × P) (inv : Involutive mate)
    (step : ∀ i, z (i+1)=mate ((z i).1,out i))
    (cross : ∀ i, (z i).1≠(z (i+1)).1) (turn : ∀ i,0 < i → (z i).2≠out i) :
    ∃ (s m : ℕ) (piece : Fin (m+1) ↪ Q) (enter leave : Fin (m+1) → P),
      1 ≤ m ∧ (∀ i, piece i=(z (s+i.val)).1) ∧ (∀ i,leave i=out (s+i.val)) ∧
      (∀ i : Fin m,enter i.succ=(z (s+i.succ.val)).2) ∧
      (∀ i,enter i≠leave i) ∧ (∀ i,mate (piece i,leave i)=(piece (i+1),enter (i+1))) ∧
      (s ≤ 1 ∨ ∀ i,piece i≠(z 0).1 ∧ piece i≠(z 1).1) ∧
      Set.InjOn (fun j => (z j).1) (Set.Iio (s+m+1)) ∧ (z (s+m+1)).1=(z s).1 := by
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
  refine ⟨s,m,label,entry,fun i => out (idx i),by dsimp [m];omega,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,by rwa [stop],by rw [stop];exact close.symm⟩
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

variable {Q V : Type*} {G : SimpleGraph V}

section
variable [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include cubic no4

theorem Layout.start_port (q : Q) : ∃ i,L.dest q i≠q := by
  by_cases p : (L.tile q).isPent
  · exact ⟨0,L.pent_cross cubic no4 p 0⟩
  · obtain ⟨j,_,hj⟩ := L.dyad_turn cubic no4 p 0
    exact ⟨j,hj⟩

include no8

/-- Choose an adjacent turn at each isolated pentagon and leave a pair of
consecutive pentagons immediately, except when at the specified root. -/
theorem Layout.sparse_exit [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj]
    (root : Q) (low : ∀ q (p : (L.tile q).isPent),q≠root → L.J.degree ⟨q,p⟩≤2)
    (q : Q) (i : Fin 5) : ∃ j, i≠j ∧ L.dest q j≠q ∧
      ((L.tile q).isPent → pentKind i j=.adjacent ∧ L.dest q j≠L.dest q i ∧
        (q≠root → (L.tile (L.dest q i)).isPent → ¬(L.tile (L.dest q j)).isPent)) ∧
      (¬(L.tile q).isPent → Regular (numbering i) (numbering j)) := by
  classical
  by_cases p : (L.tile q).isPent
  · by_cases h : q≠root ∧ (L.tile (L.dest q i)).isPent
    · obtain ⟨j,ij,kind,exitD⟩ := L.low_select_kind cubic no4 no8 p i false h.2 (low q p h.1)
      exact ⟨j,ij,L.pent_cross cubic no4 p j,fun _ => ⟨kind,fun e => exitD (e ▸ h.2),fun _ _ => exitD⟩,
        fun np => (np p).elim⟩
    · obtain ⟨j,ij,kind,avoid⟩ := L.pent_select cubic no4 no8 p i false (·=L.dest q i)
        (fun _ _ a b _ _ => a.trans b.symm) (fun _ a => Or.inr a.symm)
      exact ⟨j,ij,L.pent_cross cubic no4 p j,fun _ => ⟨kind,avoid,fun qr inc => (h ⟨qr,inc⟩).elim⟩,
        fun np => (np p).elim⟩
  · obtain ⟨j,h,out⟩ := L.dyad_turn cubic no4 p i
    have ij : i≠j := by rintro rfl;rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact b a
    exact ⟨j,ij,out,fun yes => (p yes).elim,fun _ => h⟩

/-- A paired-port walk and the local sparse policy along its entire history. -/
theorem Layout.sparse_walk [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj]
    (root : Q) (low : ∀ q (p : (L.tile q).isPent),q≠root → L.J.degree ⟨q,p⟩≤2) :
    ∃ (z : ℕ → Q × Fin 5) (out : ℕ → Fin 5), (z 0).1=root ∧
      (∀ t,z (t+1)=L.mate ((z t).1,out t)) ∧ (∀ t,(z t).1≠(z (t+1)).1) ∧
      (∀ t,0<t → (z t).2≠out t) ∧
      (∀ t,0<t → ¬(L.tile (z t).1).isPent → Regular (numbering (z t).2) (numbering (out t))) ∧
      ∀ t,(L.tile (z (t+1)).1).isPent →
        pentKind (z (t+1)).2 (out (t+1))=.adjacent ∧ (z (t+2)).1≠(z t).1 ∧
        ((z (t+1)).1≠root → (L.tile (z t).1).isPent → ¬(L.tile (z (t+2)).1).isPent) := by
  classical
  choose sel different cross pent dyad using L.sparse_exit cubic no4 no8 root low
  obtain ⟨seed,external⟩ := L.start_port cubic no4 root
  let f (v : Q × Fin 5) := L.mate (v.1,sel v.1 v.2)
  let z : ℕ → Q × Fin 5 := Nat.rec (root,seed) (fun t v => if t=0 then L.mate (root,seed) else f v)
  let out (t : ℕ) := if t=0 then seed else sel (z t).1 (z t).2
  have step (t : ℕ) : z (t+1)=L.mate ((z t).1,out t) := by
    cases t <;> rfl
  have prev (t : ℕ) : L.dest (z (t+1)).1 (z (t+1)).2=(z t).1 := by
    unfold Layout.dest
    rw [Prod.mk.eta,step,L.mate_involutive cubic]
  refine ⟨z,out,rfl,step,?_,?_,?_,?_⟩
  · intro t
    rw [step]
    cases t with
    | zero => exact external.symm
    | succ t => exact (cross _ _).symm
  · rintro (_|t) h
    · omega
    · exact different _ _
  · rintro (_|t) h
    · omega
    · exact dyad _ _
  · intro t p
    obtain ⟨kind,avoid,leave⟩ := pent _ _ p
    rw [prev] at avoid leave
    have next : L.dest (z (t+1)).1 (sel (z (t+1)).1 (z (t+1)).2)=(z (t+2)).1 :=
      congrArg Prod.fst (step (t+1)).symm
    rw [next] at avoid leave
    exact ⟨kind,avoid,leave⟩
end

end Erdos64MixedNetwork
