import Erdos64MixedWalk
import Erdos64MixedCounts

namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount
variable {Q V : Type*} {G : SimpleGraph V}

noncomputable def Tile.turn (T : Tile G) (i j : Fin 5) : Turn := by
  classical
  exact if T.isPent then pentKind i j else .central

theorem Tile.turn_pent (T : Tile G) (i j : Fin 5) : T.turn i j≠.central ↔ T.isPent := by
  classical
  simp only [Tile.turn];split
  · unfold pentKind;split <;> simp_all
  · simp_all

theorem Tile.turn_path (T : Tile G) {i j : Fin 5} (ij : i≠j)
    (reg : ¬T.isPent → Regular (numbering i) (numbering j)) {k : ℕ}
    (h : (T.turn i j).cost k) : T.Path i j k := by
  classical
  unfold Tile.turn at h
  split at h
  · next p => exact T.pent_paths p ij h
  · next p => exact T.central_paths p (reg p) h

theorem count_cons {m : ℕ} (v : Turn) (t : Fin m → Turn) (k : Turn) :
    count (Fin.cons v t) k=(if v=k then 1 else 0)+count t k := by
  simp only [count,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

private theorem power_large {k : ℕ} (hk : 2 ≤ k) : 3 ≤ 2^k :=
  le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)

theorem Layout.ring_wires (L : Layout Q G) {m : ℕ} (hm : 1 ≤ m) (q : Fin (m+1) ↪ Q)
    (a b : Fin (m+1) → Fin 5) (w : ∀ i,L.mate (q i,b i)=(q (i+1),a (i+1))) :
    ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1)) := by
  intro i
  rw [←w]
  apply L.wire_of_cross
  rw [w]
  apply q.injective.ne
  intro h
  have z := add_left_cancel (show i+0=i+1 by simpa using h)
  have one : (1 : Fin (m+1)).val=1 := by
    simp [Nat.mod_eq_of_lt (show 1 < m+1 by omega)]
  have vals := congrArg Fin.val z
  rw [one] at vals
  exact Nat.zero_ne_one vals

theorem Layout.sparse_forces [Finite Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj] (root : Q)
    (low : ∀ q (p : (L.tile q).isPent),q≠root → L.J.degree ⟨q,p⟩ ≤ 2) :
    ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨z,out,start,step,cross,neq,dyad,policy⟩ := L.sparse_walk cubic no4 no8 root low
  obtain ⟨s,m,q,en,ex',hm,piece,leave,enter,ports,mates,_,inj,endEq⟩ :=
    first_ring z out L.mate (L.mate_involutive cubic) step cross neq
  let R := L.ring q en ex' (L.ring_wires hm q en ex' mates)
  let t (i : Fin m) := (L.tile (q i.succ)).turn (en i.succ) (ex' i.succ)
  let p (i : ℕ) := decide (L.tile (z i).1).isPent
  have fp (u : ℕ) : p u=true ↔ (L.tile (z u).1).isPent := by simp [p]
  have translate (i : Fin m) : q i.succ=(z (s+i.val+1)).1 := by
    simpa [Nat.add_assoc] using piece i.succ
  have gt (i : Fin m) : 0 < s+i.succ.val := by simp
  have reg (i : Fin m) (h : ¬(L.tile (q i.succ)).isPent) :
      Regular (numbering (en i.succ)) (numbering (ex' i.succ)) := by
    rw [enter,leave];rw [piece] at h;exact dyad _ (gt i) h
  have route (i : Fin m) (k : ℕ) (h : (t i).cost k) : R.path i.succ k :=
    (L.tile (q i.succ)).turn_path (ports _) (reg i) h
  have distant : count t .distant=0 := by
    simp only [count,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro i _
    by_cases yes : (L.tile (q i.succ)).isPent
    · have tr := (policy (s+i.val) ((translate i) ▸ yes)).1
      simp only [t,Tile.turn,if_pos yes,enter,leave,Fin.val_succ,←Nat.add_assoc,tr]
      decide
    · simp [t,Tile.turn,yes]
  have tailcount := pent_count t p (s+1) (fun i => by
    rw [add_right_comm s 1 i.val,fp,←translate]
    exact (L.tile (q i.succ)).turn_pent _ _)
  have size := total t
  have runs (u : ℕ) (su : s ≤ u) (last : u+2 ≤ s+m+1) (pu : p u=true) (pv : p (u+1)=true) :
      p (u+2)=false := by
    have apart : (z (u+1)).1≠root := by
      intro e
      have idx := inj (show u+1 < s+m+1 by omega) (show 0 < s+m+1 by omega) (e.trans start.symm)
      omega
    have next := (policy u ((fp _).mp pv)).2.2 apart ((fp _).mp pu)
    simpa [p] using next
  have closePiece : q 0=(z s).1 := by simpa using piece 0
  have orderTwo : m=1 → count t .central=1 := by
    intro one
    have allD : ∀ i,t i=.central := by
      intro i
      have zero : i.val=0 := by have := i.isLt;omega
      by_contra ne
      have yes := ((L.tile (q i.succ)).turn_pent _ _).mp ne
      rw [translate,zero,Nat.add_zero] at yes
      have h := (policy s yes).2.1
      rw [one] at endEq
      exact h endEq
    simp [count,allD,one]
  by_cases closeP : (L.tile (q 0)).isPent
  · let v := (L.tile (q 0)).turn (en 0) (ex' 0)
    let all : Fin (m+1) → Turn := Fin.cons v t
    have notD : v≠.central := ((L.tile (q 0)).turn_pent _ _).mpr closeP
    have cent : count all .central=count t .central := by simp [all,count_cons,notD]
    have bsmall : count all .distant ≤ 1 := by simp [all,count_cons,distant];split <;> omega
    have sum := total all
    have tail := total t
    have countP : count all .adjacent+count all .distant=1+tally p (s+1) m := by omega
    have first : p s=true := (fp _).mpr (closePiece ▸ closeP)
    have finalP : p (s+(m+1))=true := by rw [←Nat.add_assoc];exact (fp _).mpr (endEq ▸ (fp s).mp first)
    have bound := bounded_runs p s (m+2) (fun u lo hi => runs u lo (by omega))
    have word : tally p s (m+2)=1+tally p (s+1) m+1 := by
      rw [tally_last p s (m+1),finalP]
      simp [tally,first]
    rw [word] at bound
    obtain ⟨k,hk,hit⟩ := sparse_pentagon_closing (a:=count all .adjacent) (b:=count all .distant)
      (d:=count all .central) (by omega) (by omega) bsmall (by omega)
    obtain ⟨f,ok,sizes⟩ := weights all hit
    refine ⟨k,hk,R.lift f (Fin.cases ?_ (fun i => route i _ (by simpa [all] using ok i.succ))) sizes (power_large hk)⟩
    apply (L.tile (q 0)).turn_path (ports 0) (fun h => (h closeP).elim)
    simpa [all,v] using ok 0
  · let C := shape (numbering (en 0)) (numbering (ex' 0))
    have bound := bounded_runs p (s+1) m (fun u lo hi => runs u (by omega) (by omega))
    obtain ⟨k,hk,c,hc,l,hit,sizes⟩ := sparse_dyad_closing (a:=count t .adjacent) (d:=count t .central)
      C (by omega) (by intro eq;apply orderTwo;omega) (by omega)
    rw [←distant] at hit
    obtain ⟨f,ok,sum⟩ := weights t hit
    refine ⟨k,hk,R.lift (Fin.cons c f)
      (Fin.cases ((L.tile (q 0)).dyad_paths closeP (ports 0) hc) (fun i => route i _ (ok i))) ?_ (power_large hk)⟩
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum,Nat.add_comm] using sizes

/-- A dyadic-cycle-free layout has two distinct pentagons with at least
three different pentagon neighbors. -/
theorem Layout.two_high [Finite Q] [Nonempty Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj] :
    ∃ x y,x≠y ∧ 3 ≤ L.J.degree x ∧ 3 ≤ L.J.degree y := by
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  have another (r : Q) : ∃ x : {q // (L.tile q).isPent},x.val≠r ∧ 3 ≤ L.J.degree x := by
    by_contra none
    apply avoid (L.sparse_forces cubic no4 no8 r ?_)
    intro q pq qr
    by_contra! high
    exact none ⟨⟨q,pq⟩,qr,high⟩
  obtain ⟨x,_,hx⟩ := another (Classical.arbitrary Q)
  obtain ⟨y,yx,hy⟩ := another x.val
  exact ⟨x,y,fun e => yx (congrArg Subtype.val e.symm),hx,hy⟩

end Erdos64MixedNetwork
