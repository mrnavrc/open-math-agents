import Erdos64ResetSplicing

namespace Erdos64ResetWalk
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedPieces Erdos64MixedSpectrum
open Erdos64MixedNetwork Erdos64MixedRings Erdos64MixedCount Erdos64ResetSpectrum
variable {Q V : Type*} {G : SimpleGraph V}

theorem close_unrestricted {a b d : ℕ} (pent : 1≤a+b) (size : 2≤a+b+d)
    (lower : a+b≤4*b+4+2*d) (upper : 4*b≤a+b+d+6) (space : 3*b≤a+b+4)
    (rbb : ¬(a=0 ∧ b=2 ∧ d=1)) (raaaa : ¬(a=4 ∧ b=0 ∧ d=1))
    (aaa : ¬(a=3 ∧ b=0 ∧ d=0)) (aaaab : ¬(a=4 ∧ b=1 ∧ d=0)) :
    ∃ k : ℕ, 2≤k ∧ Attain a b d (2^k) := by
  by_cases pure : d=0 → a+b≠3 ∧ a+b≠5
  · exact close_pent pent size lower upper space pure rbb raaaa
  push Not at pure
  obtain ⟨rfl,short⟩ := pure
  rcases pure_short (show a+b=3 ∨ a+b=5 by tauto) space with eight|sixteen|⟨pa,pb⟩|⟨pa,pb⟩
  exacts [⟨3,by decide,eight⟩,⟨4,by decide,sixteen⟩,
    (aaa ⟨pa,pb,rfl⟩).elim,(aaaab ⟨pa,pb,rfl⟩).elim]

/-- Starting with an allowed wire, these local choices suffice. The set of allowed
outgoing wires may depend on direction; it can encode a deleted matching and
the entry restrictions on parallel links. -/
structure LocalRule (L : Layout Q G) (allowed : Q × Fin 5 → Prop) where
  seed : Q × Fin 5
  seedAllowed : allowed seed
  seedCross : L.dest seed.1 seed.2 ≠ seed.1
  chooseExit : ∀ (prev : Q × Fin 5), allowed prev → L.dest prev.1 prev.2 ≠ prev.1 →
    ∀ far : Bool, let entry := L.mate prev
      ∃ j, allowed (entry.1,j) ∧ j≠entry.2 ∧ L.dest entry.1 j≠entry.1 ∧
        (¬(L.tile entry.1).isPent → Regular (numbering entry.2) (numbering j)) ∧
        ((L.tile entry.1).isPent → pentKind entry.2 j=pentTurn far ∧ L.dest entry.1 j≠prev.1)

set_option maxHeartbeats 900000 in
theorem surviving_ring [Finite Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (allowed : Q × Fin 5 → Prop)
    (z : ℕ → Q × Fin 5) (out : ℕ → Fin 5) (c : ℕ → Fin 4)
    (enabled : ∀ i,allowed ((z i).1,out i))
    (step : ∀ i,z (i+1)=L.mate ((z i).1,out i))
    (cross : ∀ i,(z i).1≠(z (i+1)).1)
    (neq : ∀ i : ℕ, 0 < i → (z i).2≠out i)
    (reset : ∀ i : ℕ, ¬(L.tile (z i).1).isPent → c (i+1)=1)
    (advance : ∀ i : ℕ, 0 < i → (L.tile (z i).1).isPent → c (i+1)=c i+1)
    (dyad : ∀ i : ℕ, 0 < i → ¬(L.tile (z i).1).isPent → Regular (numbering (z i).2) (numbering (out i)))
    (policy : ∀ i,(L.tile (z (i+1)).1).isPent →
      pentKind (z (i+1)).2 (out (i+1))=pentTurn (decide (c (i+1)=3)) ∧ (z (i+2)).1≠(z i).1) :
    ∃ W : Passage L, (W.pattern 0 2 1 ∨ W.pattern 4 0 1 ∨ W.pattern 3 0 0 ∨ W.pattern 4 1 0) ∧
      ∀ i,allowed (W.q i,W.ex' i) := by
  classical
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
  have power_large {k : ℕ} (hk : 2≤k) : 3≤2^k :=
    le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) hk)
  by_cases closeP : P 0
  · let W : Passage L := ⟨m,q,en,ex',ports,wires,Fin.cases (fun h => (h closeP).elim) reg⟩
    change ∃ W : Passage L,_ 
    refine ⟨W,?_,?_⟩
    · change (count all .adjacent=0 ∧ count all .distant=2 ∧ count all .central=1) ∨
          (count all .adjacent=4 ∧ count all .distant=0 ∧ count all .central=1) ∨
          (count all .adjacent=3 ∧ count all .distant=0 ∧ count all .central=0) ∨
          (count all .adjacent=4 ∧ count all .distant=1 ∧ count all .central=0)
      have notD : v≠.central := ((L.tile (q 0)).turn_pent _ _).mpr closeP
      have cent : count all .central=count t .central := by simp [consEq,count_cons,notD]
      let bit := if v=.distant then 1 else 0
      have how : count all .distant=bit+count t .distant := by rw [consEq,count_cons]
      have bitBound : bit≤1 := by dsimp [bit];split <;> omega
      have counts :
          1≤count all .adjacent+count all .distant ∧ 2≤count all .adjacent+count all .distant+count all .central ∧
          count all .adjacent+count all .distant≤4*count all .distant+4+2*count all .central ∧
          4*count all .distant≤count all .adjacent+count all .distant+count all .central+6 ∧
          3*count all .distant≤count all .adjacent+count all .distant+4 := by omega
      by_contra exs
      have triangle := fun h => exs (Or.inl h)
      have five := fun h => exs (Or.inr (Or.inl h))
      have aaa := fun h => exs (Or.inr (Or.inr (Or.inl h)))
      have aaaab := fun h => exs (Or.inr (Or.inr (Or.inr h)))
      obtain ⟨k,hk,hit⟩ := close_unrestricted (a:=count all .adjacent) (b:=count all .distant) (d:=count all .central)
        counts.1 counts.2.1 counts.2.2.1 counts.2.2.2.1 counts.2.2.2.2 triangle five aaa aaaab
      exact avoid ⟨k,hk,W.lift ⟨rfl,rfl,rfl⟩ hit (power_large hk)⟩
    · intro i
      change allowed (q i, ex' i)
      simpa only [piece,leave] using enabled (s+i.val)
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

/-- If an allowed-wire system locally supports every scheduled transition,
then a counterexample has one of the four short rings using its allowed wires. -/
theorem LocalRule.forces [Finite Q] [Fintype V] [DecidableRel G.Adj] {L : Layout Q G}
    {allowed : Q × Fin 5 → Prop} (rule : LocalRule L allowed) (cubic : ∀ x,G.degree x=3)
    (avoid : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ W : Passage L, (W.pattern 0 2 1 ∨ W.pattern 4 0 1 ∨ W.pattern 3 0 0 ∨ W.pattern 4 1 0) ∧
      ∀ i,allowed (W.q i,W.ex' i) := by
  classical
  let E := {e : Q × Fin 5 // allowed e ∧ L.dest e.1 e.2 ≠ e.1}
  let entry (e : E) := L.mate e.val
  let pick (e : E) (c : Fin 4) :=
    (rule.chooseExit e.val e.property.1 e.property.2 (decide (c=3))).choose
  have spec (e : E) (c : Fin 4) := (rule.chooseExit e.val e.property.1 e.property.2 (decide (c=3))).choose_spec
  let next (v : E × Fin 4) : E × Fin 4 :=
    (⟨((entry v.1).1,pick v.1 v.2),(spec v.1 v.2).1,(spec v.1 v.2).2.2.1⟩,
     if (L.tile (entry v.1).1).isPent then v.2+1 else 1)
  let h : ℕ → E × Fin 4 := Nat.rec (⟨rule.seed,rule.seedAllowed,rule.seedCross⟩,1) (fun _ => next)
  let z : ℕ → Q × Fin 5 := fun n => match n with | 0 => rule.seed | t+1 => entry (h t).1
  let c : ℕ → Fin 4 := fun n => match n with | 0 => 1 | t+1 => (h t).2
  let out (i : ℕ) := (h i).1.val.2
  have source (i : ℕ) : (z i).1=(h i).1.val.1 := by cases i <;> rfl
  have wire (i : ℕ) : ((z i).1,out i)=(h i).1.val := by rw [source]
  apply surviving_ring L cubic avoid allowed z out c
  · intro i;rw [wire];exact (h i).1.property.1
  · intro i;rw [wire]
  · intro i;rw [source i];exact (h i).1.property.2.symm
  · rintro (_|i) pos
    · omega
    · exact (spec (h i).1 (h i).2).2.1.symm
  · rintro (_|i) np
    · rfl
    · exact if_neg np
  · rintro (_|i) pos pp
    · omega
    · exact if_pos pp
  · rintro (_|i) pos np
    · omega
    · exact (spec (h i).1 (h i).2).2.2.2.1 np
  · intro i pp
    have both := (spec (h i).1 (h i).2).2.2.2.2 pp
    exact ⟨both.1,by rw [source i];exact both.2⟩

end Erdos64ResetWalk
