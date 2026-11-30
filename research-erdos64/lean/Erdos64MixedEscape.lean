import Erdos64MixedClockCount

namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount Erdos64MixedReturns
variable {Q V : Type*} {G : SimpleGraph V}

theorem Layout.escape [Finite Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj]
    (x y : {q // (L.tile q).isPent}) (xy : L.J.Adj x y) :
    ∃ u v,L.J.Adj u v ∧ u≠x ∧ u≠y ∧ v≠x ∧ v≠y := by
  classical
  by_contra missing
  have cover : ∀ u v,L.J.Adj u v → u=x ∨ u=y ∨ v=x ∨ v=y := by
    intro u v e
    by_contra! bad
    exact missing ⟨u,v,e,bad⟩
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  obtain ⟨z,out,c,start,second,step,cross,neq,dyad,one,increment,policy⟩ :=
    L.clock_walk cubic no4 no8 x y (fun _ => L.cover_low x y cover) xy
  obtain ⟨s,m,q,en,ex',hm,piece,leave,enter,ports,mates,whereAt,inj,endEq⟩ :=
    first_ring z out L.mate (L.mate_involutive cubic) step cross neq
  have wires := L.ring_wires hm q en ex' mates
  let R := L.ring q en ex' wires
  let P (i : Fin (m+1)) := (L.tile (q i)).isPent
  let p (i : ℕ) := decide (L.tile (z i).1).isPent
  let t (i : Fin m) := (L.tile (q i.succ)).turn (en i.succ) (ex' i.succ)
  let v := (L.tile (q 0)).turn (en 0) (ex' 0)
  let all : Fin (m+1) → Turn := Fin.cons v t
  have fp (u : ℕ) : p u=true ↔ (L.tile (z u).1).isPent := by simp [p]
  have translate (i : Fin m) : q i.succ=(z (s+i.val+1)).1 := by
    simpa [Nat.add_assoc] using piece i.succ
  have each (i : Fin (m+1)) : all i≠.central ↔ P i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (L.tile (q 0)).turn_pent _ _
    · exact (L.tile (q j.succ)).turn_pent _ _
  have headP : q 0=(z s).1 := by simpa using piece 0
  have ref (u : ℕ) (lt : u < m+1) : q ⟨u,lt⟩=(z (s+u)).1 := piece _
  have reg (i : Fin m) (h : ¬P i.succ) : Regular (numbering (en i.succ)) (numbering (ex' i.succ)) := by
    change ¬(L.tile (q i.succ)).isPent at h
    rw [enter,leave];rw [piece] at h;exact dyad _ (by simp) h
  have route (i : Fin m) (k : ℕ) (h : (t i).cost k) : R.path i.succ k :=
    (L.tile (q i.succ)).turn_path (ports _) (reg i) h
  have tailcount := pent_count t p (s+1) (fun i => by
    rw [add_right_comm s 1 i.val,fp,←translate];exact (L.tile (q i.succ)).turn_pent _ _)
  have distant := count_distant t p c (s+1) (fun i => by
    rw [add_right_comm s 1 i.val]
    by_cases yes : P i.succ
    · have yes' : (L.tile (q i.succ)).isPent := yes
      have now := (translate i) ▸ yes'
      have h := (policy (s+i.val) now).1
      simp only [t,Tile.turn,if_pos yes',enter,leave,Fin.val_succ,←Nat.add_assoc,h,
        (fp _).mpr now,Bool.true_and]
      cases tick (c (s+i.val+1)) <;> simp [pentTurn]
    · have np : ¬(L.tile (q i.succ)).isPent := yes
      have miss : p (s+i.val+1)=false := by simp [p,←translate,np]
      simp [t,Tile.turn,np,miss])
  have advance (u : ℕ) (pos : 0<u) : c (u+1)=c u+(if p u then 1 else 0) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
    simpa [p] using increment u
  have calcClock := clock_counts p c advance (s+1) m (by omega)
  rw [←distant,←tailcount] at calcClock
  have clockDiff : count t .distant=(c (s+1)+(count t .adjacent+count t .distant))/4-c (s+1)/4 := by omega
  have bounds := clock_bounds (c (s+1)) (count t .adjacent+count t .distant)
  have earlyClock (early : s≤1) : c (s+1)=1 ∨ c (s+1)=2 := by
    rcases (by omega : s=0 ∨ s=1) with rfl|rfl
    · exact .inl one
    · have inc := increment 0
      change c 2=c 1+_ at inc
      change c 2=1 ∨ c 2=2
      rw [one] at inc
      split at inc
      · exact .inr inc
      · exact .inl inc
  have earlyP (early : s≤1) : P 0 := by
    change (L.tile (q 0)).isPent;rw [headP]
    rcases (by omega : s=0 ∨ s=1) with rfl|rfl
    · rw [start];exact x.property
    · rw [second];exact y.property
  have countSize := total all
  have tailSize := total t
  have apart (u : ℕ) (lo : 2 ≤ u) (hi : u < s+m+1) : (z u).1≠x.val ∧ (z u).1≠y.val := by
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have := inj hi (show 0 < s+m+1 by omega) (e.trans start.symm);omega
    · have := inj hi (show 1 < s+m+1 by omega) (e.trans second.symm);omega
  have neverPure (whole : ∀ i,P i) (long : 2 ≤ m) : False := by
    obtain ⟨n,rfl⟩ : ∃ n,m=n+2 := ⟨m-2,by omega⟩
    have atP (u : ℕ) (hu : u < n+2+1) : (L.tile (z (s+u)).1).isPent := (ref u hu) ▸ whole ⟨u,hu⟩
    have mid := atP (n+2) (by omega)
    have prev := atP (n+1) (by omega)
    have rootP : (L.tile (z s).1).isPent := headP ▸ whole 0
    have last := (policy (s+n+1) (by simpa [Nat.add_assoc] using mid)).2.2
    have away := apart (s+n+2) (by omega) (by omega)
    have force := last away.1 away.2 (by simpa [Nat.add_assoc] using prev)
    exact force (by simpa [Nat.add_assoc] using (show (L.tile (z (s+(n+2)+1)).1).isPent from endEq ▸ rootP))
  have lateBound (late : ¬s≤1) : 2*(count all .adjacent+count all .distant) ≤ m+1 := by
    have outside := whereAt.resolve_left late
    have independent (i : Fin (m+1)) (pi : P i) (pn : P (i+1)) : False := by
      let u : {q // (L.tile q).isPent} := ⟨q i,pi⟩
      let v : {q // (L.tile q).isPent} := ⟨q (i+1),pn⟩
      have edge : L.J.Adj u v := ⟨_,_,wires i⟩
      have separate (j : Fin (m+1)) : q j≠x.val ∧ q j≠y.val := by
        simpa [start,second] using outside j
      rcases cover u v edge with e|e|e|e
      exacts [(separate i).1 (congrArg Subtype.val e),(separate i).2 (congrArg Subtype.val e),
        (separate (i+1)).1 (congrArg Subtype.val e),(separate (i+1)).2 (congrArg Subtype.val e)]
    have sum : (univ.filter P).card+count all .central=m+1 := by
      unfold count
      have dis : Disjoint (univ.filter P) (univ.filter (fun i => all i=.central)) :=
        disjoint_left.mpr (by intro i pi di;exact ((each i).mpr (mem_filter.mp pi).2) (mem_filter.mp di).2)
      rw [←card_union_of_disjoint dis]
      have un : (univ.filter P)∪(univ.filter (fun i => all i=.central))=univ := by
        ext i;simp [←each];tauto
      simp [un]
    have ineq := cyclic_independent P independent
    omega
  have doubleLink (short : m=1) : count t .central=1 := by
    have allD : ∀ i,t i=.central := by
      intro i
      have zero : i.val=0 := by have := i.isLt;omega
      by_contra ne
      have yes := ((L.tile (q i.succ)).turn_pent _ _).mp ne
      rw [translate,zero,Nat.add_zero] at yes
      have h := (policy s yes).2.1
      rw [short] at endEq
      exact h endEq
    simp [count,allD,short]
  by_cases closeP : P 0
  · have notD : v≠.central := ((L.tile (q 0)).turn_pent _ _).mpr closeP
    have cent : count all .central=count t .central := by simp [all,count_cons,notD]
    let bit := if v=.distant then 1 else 0
    have how : count all .distant=bit+count t .distant := count_cons v t _
    have bitBound : bit≤1 := by dsimp [bit];split <;> omega
    have cc : count t .adjacent+count t .distant=count all .adjacent+count all .distant-1 := by omega
    have pos : 1 ≤ count all .adjacent+count all .distant := by omega
    have pure (empty : count all .central=0) : count all .adjacent+count all .distant≠3 ∧
        count all .adjacent+count all .distant≠5 := by
      have none : ∀ i,all i≠.central := by simpa [count] using empty
      have small : ¬2 ≤ m := fun ge => neverPure (fun i => (each i).mp (none i)) ge
      omega
    have exs : ¬(count all .adjacent=0 ∧ count all .distant=2 ∧ count all .central=1) ∧
        ¬(count all .adjacent=4 ∧ count all .distant=0 ∧ count all .central=1) := by
      by_cases early : s≤1
      · have e := earlyClock early
        apply protected_pentagon (earlier:=c (s+1)-1) (closing:=bit) (by omega) bitBound
        omega
      · have h := lateBound early;omega
    apply avoid
    exact pentagon_closing_ring R all (Fin.cases
      (fun k h => (L.tile (q 0)).turn_path (ports 0) (fun np => (np closeP).elim) h)
      (fun i k h => route i k h)) _ _ _ ⟨rfl,rfl,rfl⟩ pos (by omega) (by omega) (by omega) pure exs.1 exs.2
  · have isD : v=.central := by
      dsimp [v,Tile.turn];rw [if_neg closeP]
    have ca : count all .adjacent=count t .adjacent := by simp [all,count_cons,isD]
    have cb : count all .distant=count t .distant := by simp [all,count_cons,isD]
    have late := lateBound (fun e => closeP (earlyP e))
    let C := shape (numbering (en 0)) (numbering (ex' 0))
    apply avoid
    exact dyad_closing_ring R t C route (fun k h => (L.tile (q 0)).dyad_paths closeP (ports 0) h)
      _ _ _ ⟨rfl,rfl,rfl⟩ (by omega) (by intro eq;apply doubleLink;omega) (by omega) (by omega) (by omega)

end Erdos64MixedNetwork
