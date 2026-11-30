import Erdos64MixedBranch
import Erdos64ResetSpectrum

namespace Erdos64ResetWalk
open SimpleGraph Function Erdos64DyadFactor Erdos64MixedPieces Erdos64MixedNetwork Erdos64MixedRings
variable {Q V : Type*} {G : SimpleGraph V}

/-- Possible forbidden pentagon destinations share a neighbor three steps back.
Square-freeness then leaves at least one of the requested exits available. -/
theorem select_exit [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (q : Q) (i : Fin 5) (u v : Q) (far : Bool) :
    ∃ j,i≠j ∧ L.dest q j≠q ∧ (¬(L.tile q).isPent → Regular (numbering i) (numbering j)) ∧
      ((L.tile q).isPent → pentKind i j=pentTurn far ∧ L.dest q j≠L.dest q i ∧
      ((L.tile (L.dest q i)).isPent →
        ((L.tile u).isPent → L.dest q j≠u) ∧
        ((L.tile v).isPent → q≠v → L.Joins v u → (L.tile (L.dest q j)).isPent → ¬L.Joins v (L.dest q j)))) := by
  classical
  by_cases p : (L.tile q).isPent
  · by_cases inc : (L.tile (L.dest q i)).isPent
    · let use := (L.tile v).isPent ∧ q≠v ∧ L.Joins v u
      let ban (x : Q) := (L.tile x).isPent ∧ (if use then L.Joins v x else x=u)
      have small x y (bx : ban x) (by' : ban y) (ax : L.Joins q x) (ay : L.Joins q y) : x=y := by
        by_cases use' : use
        · have a : L.Joins v x := by simpa [use'] using bx.2
          have b : L.Joins v y := by simpa [use'] using by'.2
          exact L.square cubic no8 no16 p use'.1 bx.1 by'.1 use'.2.1 ax a ay b
        · have a : x=u := by simpa [use'] using bx.2
          have b : y=u := by simpa [use'] using by'.2
          exact a.trans b.symm
      obtain ⟨j,ij,kind,skip⟩ := L.pent_select cubic no4 no8 p i far ban small (fun _ b => Or.inl b.1)
      refine ⟨j,ij,L.pent_cross cubic no4 p j,fun np => (np p).elim,fun _ => ⟨kind,?_,fun _ => ⟨?_,?_⟩⟩⟩
      · exact fun e => ij (L.same_pent_dest cubic no4 no8 p inc e.symm)
      · intro pu e
        apply skip
        rw [e]
        exact ⟨pu,by split <;> rename_i h;exact h.2.2; rfl⟩
      · intro pv qv vu px vx
        exact skip ⟨px,by simp only [if_pos (show use from ⟨pv,qv,vu⟩),vx]⟩
    · obtain ⟨j,ij,kind,skip⟩ := L.pent_select cubic no4 no8 p i far (·=L.dest q i)
        (fun _ _ a b _ _ => a.trans b.symm) (fun _ a => Or.inr a.symm)
      exact ⟨j,ij,L.pent_cross cubic no4 p j,fun np => (np p).elim,fun _ => ⟨kind,skip,fun h => (inc h).elim⟩⟩
  · obtain ⟨j,h,out⟩ := L.dyad_turn cubic no4 p i
    have ij : i≠j := by rintro rfl;rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact b a
    exact ⟨j,ij,out,fun _ => h,fun hp => (p hp).elim⟩

structure History (Q : Type*) where
  cur : Q × Fin 5
  phase : Fin 4
  one : Q
  two : Q
  three : Q

open Classical in
theorem walk [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (root : Q) :
    ∃ (z : ℕ → Q × Fin 5) (out : ℕ → Fin 5) (c : ℕ → Fin 4), (z 0).1=root ∧
      (∀ t,z (t+1)=L.mate ((z t).1,out t)) ∧ (∀ t,(z t).1≠(z (t+1)).1) ∧
      (∀ t,0<t → (z t).2≠out t) ∧
      (∀ t,¬(L.tile (z t).1).isPent → c (t+1)=1) ∧
      (∀ t,0<t → (L.tile (z t).1).isPent → c (t+1)=c t+1) ∧
      (∀ t,0<t → ¬(L.tile (z t).1).isPent → Regular (numbering (z t).2) (numbering (out t))) ∧
      (∀ t,(L.tile (z (t+1)).1).isPent →
        pentKind (z (t+1)).2 (out (t+1))=pentTurn (decide (c (t+1)=3)) ∧ (z (t+2)).1≠(z t).1) ∧
      (∀ t,(L.tile (z (t+2)).1).isPent → (L.tile (z (t+1)).1).isPent → (L.tile (z t).1).isPent →
        (z (t+3)).1≠(z t).1) ∧
      (∀ t,(L.tile (z (t+3)).1).isPent → (L.tile (z (t+2)).1).isPent →
        (L.tile (z t).1).isPent → (z (t+3)).1≠(z t).1 → L.Joins (z t).1 (z (t+1)).1 →
        (L.tile (z (t+4)).1).isPent → ¬L.Joins (z t).1 (z (t+4)).1) := by
  classical
  choose sel diff cross dyad pent using select_exit L cubic no4 no8 no16
  obtain ⟨seed,external⟩ := L.start_port cubic no4 root
  let port (a : History Q) := sel a.cur.1 a.cur.2 a.two a.three (decide (a.phase=3))
  let next (t : ℕ) (a : History Q) : History Q :=
    ⟨L.mate (a.cur.1,if t=0 then seed else port a),
      if t=0 ∨ ¬(L.tile a.cur.1).isPent then 1 else a.phase+1,a.cur.1,a.one,a.two⟩
  let hist : ℕ → History Q := Nat.rec ⟨(root,seed),1,root,root,root⟩ next
  let z (t : ℕ) := (hist t).cur
  let c (t : ℕ) := (hist t).phase
  let o (t : ℕ) := if t=0 then seed else port (hist t)
  have step (t : ℕ) : z (t+1)=L.mate ((z t).1,o t) := rfl
  have prev (t : ℕ) : L.dest (z (t+1)).1 (z (t+1)).2=(z t).1 := by
    unfold Layout.dest;rw [Prod.mk.eta,step,L.mate_involutive cubic]
  have ahead (t : ℕ) : L.dest (z (t+1)).1 (port (hist (t+1)))=(z (t+2)).1 :=
    congrArg Prod.fst (step (t+1)).symm
  have localRule (t : ℕ) (p : (L.tile (z (t+1)).1).isPent) :
      pentKind (z (t+1)).2 (o (t+1))=pentTurn (decide (c (t+1)=3)) ∧ (z (t+2)).1≠(z t).1 ∧
      ((L.tile (z t).1).isPent →
        ((L.tile (hist (t+1)).two).isPent → (z (t+2)).1≠(hist (t+1)).two) ∧
        ((L.tile (hist (t+1)).three).isPent → (z (t+1)).1≠(hist (t+1)).three →
          L.Joins (hist (t+1)).three (hist (t+1)).two → (L.tile (z (t+2)).1).isPent →
          ¬L.Joins (hist (t+1)).three (z (t+2)).1)) := by
    have h := pent (z (t+1)).1 (z (t+1)).2 (hist (t+1)).two (hist (t+1)).three (decide (c (t+1)=3)) p
    change _ ∧ L.dest (z (t+1)).1 (port (hist (t+1)))≠L.dest (z (t+1)).1 (z (t+1)).2 ∧ _ at h
    rw [ahead,prev] at h
    exact h
  refine ⟨z,o,c,rfl,step,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|t)
    · exact external.symm
    · exact (cross _ _ _ _ _).symm
  · rintro (_|t) h
    · omega
    · exact diff _ _ _ _ _
  · intro t np
    change (if t=0 ∨ ¬(L.tile (z t).1).isPent then 1 else c t+1)=1
    simp [np]
  · intro t ht p
    change (if t=0 ∨ ¬(L.tile (z t).1).isPent then 1 else c t+1)=c t+1
    simp [p,show t≠0 by omega]
  · rintro (_|t) h
    · omega
    · exact dyad _ _ _ _ _
  · exact fun t p => ⟨(localRule t p).1,(localRule t p).2.1⟩
  · exact fun t a b => ((localRule (t+1) a).2.2 b).1
  · exact fun t a b => ((localRule (t+2) a).2.2 b).2

end Erdos64ResetWalk
