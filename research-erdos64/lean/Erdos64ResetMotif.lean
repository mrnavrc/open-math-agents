import Erdos64ResetWalk
import Erdos64ResetCounts

namespace Erdos64ResetWalk
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount Erdos64MixedNetwork Erdos64ResetSpectrum
variable {Q V : Type*} {G : SimpleGraph V}

/-- A ring records actual edges and ports in distinct pieces of G. All dyads
on this ring turn between a middle and a peripheral port. -/
structure Passage (L : Layout Q G) where
  m : ℕ
  q : Fin (m+1) ↪ Q
  en : Fin (m+1) → Fin 5
  ex' : Fin (m+1) → Fin 5
  ne : ∀ i,en i≠ex' i
  wire : ∀ i,L.Wired (q i,ex' i) (q (i+1),en (i+1))
  regular : ∀ i,¬(L.tile (q i)).isPent → Regular (numbering (en i)) (numbering (ex' i))

noncomputable def Passage.turn {L : Layout Q G} (W : Passage L) (i : Fin (W.m+1)) :=
  (L.tile (W.q i)).turn (W.en i) (W.ex' i)

def Passage.pattern {L : Layout Q G} (W : Passage L) (a b d : ℕ) :=
  count W.turn .adjacent=a ∧ count W.turn .distant=b ∧ count W.turn .central=d

theorem Passage.lift {L : Layout Q G} (W : Passage L) {a b d n : ℕ} (pattern : W.pattern a b d)
    (h : Attain a b d n) (size : 3 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨rfl,rfl,rfl⟩ := pattern
  obtain ⟨f,localCost,sum⟩ := weights W.turn h
  exact (L.ring W.q W.en W.ex' W.wire).lift f (fun i =>
    (L.tile (W.q i)).turn_path (W.ne i) (W.regular i) (localCost i)) sum size

set_option maxHeartbeats 900000 in
/-- From every starting piece a counterexample produces either RBB or RAAAA.
The unique dyad is different from the specified starting piece. -/
theorem obstruction [Finite Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) (root : Q) :
    ∃ W : Passage L,(W.pattern 0 2 1 ∨ W.pattern 4 0 1) ∧
      ∀ i,¬(L.tile (W.q i)).isPent → W.q i≠root := by
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  have no16 : ¬cycleGraph 16 ⊑ G := fun h => avoid ⟨4,by decide,h⟩
  obtain ⟨z,out,c,start,step,cross,neq,reset,advance,dyad,policy,skip3,skip5⟩ :=
    walk L cubic no4 no8 no16 root
  obtain ⟨s,m,q,en,ex',hm,piece,leave,enter,ports,mates,_,inj,endEq⟩ :=
    first_ring z out L.mate (L.mate_involutive cubic) step cross neq
  have wires := L.ring_wires hm q en ex' mates
  let R := L.ring q en ex' wires
  let P (i : Fin (m+1)) := (L.tile (q i)).isPent
  let p (i : ℕ) := decide (L.tile (z i).1).isPent
  let t (i : Fin m) := (L.tile (q i.succ)).turn (en i.succ) (ex' i.succ)
  let v := (L.tile (q 0)).turn (en 0) (ex' 0)
  let all (i : Fin (m+1)) := (L.tile (q i)).turn (en i) (ex' i)
  have consEq : all=Fin.cons v t := funext (fun i => Fin.cases rfl (fun j => rfl) i)
  have fp (u : ℕ) : p u=true ↔ (L.tile (z u).1).isPent := by simp [p]
  have translate (i : Fin m) : q i.succ=(z (s+i.val+1)).1 := by simpa [Nat.add_assoc] using piece i.succ
  have headP : q 0=(z s).1 := by simpa using piece 0
  have reg (i : Fin m) (h : ¬P i.succ) : Regular (numbering (en i.succ)) (numbering (ex' i.succ)) := by
    change ¬(L.tile (q i.succ)).isPent at h
    rw [enter,leave];rw [piece] at h;exact dyad _ (by simp) h
  have route (i : Fin m) (k : ℕ) (h : (t i).cost k) : R.path i.succ k :=
    (L.tile (q i.succ)).turn_path (ports _) (reg i) h
  have tailcount := pent_count t p (s+1) (fun i => by
    rw [add_right_comm s 1 i.val,fp,←translate];exact (L.tile (q i.succ)).turn_pent _ _)
  have distant : count t .distant=tally (marked p c) (s+1) m := by
    rw [count,card_filter,←sum_bits]
    apply sum_congr rfl
    intro i _
    rw [add_right_comm s 1 i.val]
    by_cases yes : P i.succ
    · have yes' : (L.tile (q i.succ)).isPent := yes
      have now := (translate i) ▸ yes'
      have h := (policy (s+i.val) now).1
      simp only [t,Tile.turn,if_pos yes',enter,leave,Fin.val_succ,←Nat.add_assoc,h,
        marked,(fp _).mpr now,Bool.true_and]
      by_cases e : c (s+i.val+1)=3 <;> simp [e,pentTurn]
    · have np : ¬(L.tile (q i.succ)).isPent := yes
      have miss : p (s+i.val+1)=false := by simp [p,←translate,np]
      simp [t,Tile.turn,np,marked,miss]
  have sched := bounds p c (fun j h => reset j (by simpa [p] using h))
    (fun j hj h => advance j hj ((fp _).mp h)) (s+1) m (by omega)
  dsimp only at sched
  rw [←distant,←tailcount] at sched
  have tailSize := total t
  have sum := total all
  have phase := (c (s+1)).isLt
  have link (j : ℕ) : L.Joins (z j).1 (z (j+1)).1 := by
    have hw := L.wire_of_cross (z:=((z j).1,out j)) (by simpa [←step] using cross j)
    exact ⟨out j,(z (j+1)).2,by simpa [←step] using hw⟩
  have power_large {k : ℕ} (hk : 2≤k) : 3≤2^k :=
    le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) hk)
  by_cases closeP : P 0
  · let W : Passage L := ⟨m,q,en,ex',ports,wires,Fin.cases (fun h => (h closeP).elim) reg⟩
    change ∃ W : Passage L,_ 
    refine ⟨W,?_,?_⟩
    · change (count all .adjacent=0 ∧ count all .distant=2 ∧ count all .central=1) ∨
          (count all .adjacent=4 ∧ count all .distant=0 ∧ count all .central=1)
      by_contra exs
      have triangle := fun h => exs (Or.inl h)
      have five := fun h => exs (Or.inr h)
      have notD : v≠.central := ((L.tile (q 0)).turn_pent _ _).mpr closeP
      have cent : count all .central=count t .central := by simp [consEq,count_cons,notD]
      let bit := if v=.distant then 1 else 0
      have how : count all .distant=bit+count t .distant := by rw [consEq,count_cons]
      have bitBound : bit≤1 := by dsimp [bit];split <;> omega
      have pure (empty : count all .central=0) : count all .adjacent+count all .distant≠3 ∧
          count all .adjacent+count all .distant≠5 := by
        have none : ∀ i,all i≠.central := by simpa [count] using empty
        have atP (j : ℕ) (hj : j < m+1) : (L.tile (z (s+j)).1).isPent := by
          have eq := piece (⟨j,hj⟩ : Fin (m+1))
          rw [←show q ⟨j,hj⟩=(z (s+j)).1 from eq]
          exact ((L.tile (q ⟨j,hj⟩)).turn_pent _ _).mp (none _)
        constructor
        · intro three
          have order : m=2 := by omega
          have h := skip3 s (atP 2 (by omega)) (atP 1 (by omega)) (by simpa using atP 0 (by omega))
          exact h (by simpa [order,Nat.add_assoc] using endEq)
        · intro five'
          have order : m=4 := by omega
          have neq' : (z (s+1+3)).1≠(z (s+1)).1 := by
            intro e;have := inj (show s+1+3 < s+m+1 by omega) (show s+1 < s+m+1 by omega) e;omega
          have h := skip5 (s+1) (by simpa [Nat.add_assoc] using atP 4 (by omega))
            (by simpa [Nat.add_assoc] using atP 3 (by omega)) (atP 1 (by omega)) neq' (link (s+1))
          have end' : (z (s+1+4)).1=(z s).1 := by simpa [order,Nat.add_assoc] using endEq
          rw [end'] at h
          exact h (by simpa using atP 0 (by omega)) (L.joins_symm (link s))
      obtain ⟨k,hk,hit⟩ := close_pent (a:=count all .adjacent) (b:=count all .distant) (d:=count all .central)
        (by omega) (by omega) (by omega) (by omega) (by omega) pure triangle five
      exact avoid ⟨k,hk,W.lift ⟨rfl,rfl,rfl⟩ hit (power_large hk)⟩
    · intro i nonpent equal
      change Fin (m+1) at i
      by_cases zero : i=0
      · subst i;exact nonpent closeP
      · have idx := inj (show s+i.val < s+m+1 by have := i.isLt;omega)
          (show 0 < s+m+1 by omega) ((piece i).symm.trans (equal.trans start.symm))
        have pos := Fin.pos_iff_ne_zero.mpr zero
        omega
  · have phaseOne := reset s (by rwa [←headP])
    have doubleLink (short : m=1) : count t .central=1 := by
      have allD : ∀ i,t i=.central := by
        intro i
        have zero : i.val=0 := by have := i.isLt;omega
        by_contra ne
        have yes := ((L.tile (q i.succ)).turn_pent _ _).mp ne
        rw [translate,zero,Nat.add_zero] at yes
        have h := (policy s yes).2
        rw [short] at endEq
        exact h endEq
      simp [count,allD,short]
    rw [phaseOne] at sched
    simp only [Fin.val_one] at sched
    let C := shape (numbering (en 0)) (numbering (ex' 0))
    obtain ⟨k,hk,cost,hc,l,hit,sizes⟩ := close_dyad (a:=count t .adjacent) (b:=count t .distant)
      (d:=count t .central) C (by omega) (by intro eq;apply doubleLink;omega) (by omega) (by omega)
    obtain ⟨f,ok,hs⟩ := weights t hit
    exfalso
    refine avoid ⟨k,hk,R.lift (Fin.cons cost f)
      (Fin.cases ((L.tile (q 0)).dyad_paths closeP (ports 0) hc) (fun i => route i _ (ok i))) ?_ (power_large hk)⟩
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hs,Nat.add_comm] using sizes

end Erdos64ResetWalk
