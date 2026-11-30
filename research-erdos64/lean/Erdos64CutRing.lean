import Erdos64SingleSplice

/-! Remove one piece from a ring, retaining the actual two wires at the cut. -/
namespace Erdos64SingleSplice
open SimpleGraph Finset Erdos64MixedRings Erdos64MixedNetwork Erdos64ResetWalk Erdos64MixedSpectrum
variable {V Q : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Concatenate disjoint path blocks in linear order. Only the first and last
specified vertices remain as the endpoints. -/
theorem path_blocks {n : ℕ} [NeZero n] (A : Fin n → Set V) (entry ex' : Fin n → V) (f : Fin n → ℕ)
    (paths : ∀ i,InPiece G (A i) (entry i) (ex' i) (f i))
    (apart : ∀ i j,i≠j → Disjoint (A i) (A j))
    (link : ∀ (i : Fin n), i.val+1<n → G.Adj (ex' i) (entry (i+1))) :
    InPiece G (⋃ i,A i) (entry 0) (ex' ⟨n-1,by have := NeZero.pos n;omega⟩) (∑ i,f i) := by
  classical
  choose l len nd edges first last inside using paths
  have pos := NeZero.pos n
  have nz : n≠0 := NeZero.ne n
  have live (i) : l i≠[] := by intro eq;have h := first i;simp [eq] at h
  let ls := List.ofFn l
  have nonempty : ls≠[] := by simp [ls,nz]
  have good : []∉ls := by simpa [ls,List.mem_ofFn] using (show ∀ i,¬l i=[] from live)
  have h (j) : (l j).head (live j)=entry j := by
    simpa only [List.head?_eq_some_head (live j),Option.some.injEq] using first j
  have t (j) : (l j).getLast (live j)=ex' j := by
    simpa only [List.getLast?_eq_some_getLast (live j),Option.some.injEq] using last j
  let tail : Fin n := ⟨n-1,by omega⟩
  have he : ls.head nonempty=l 0 := by simp [ls,List.head_eq_getElem]
  have te : ls.getLast nonempty=l tail := by simp [ls,List.getLast_eq_getElem,tail]
  have flat : ls.flatten≠[] := by
    intro eq
    have allNil := List.flatten_eq_nil_iff.mp eq
    have mem : l 0∈ls := by exact List.mem_ofFn.mpr ⟨_,rfl⟩
    exact live 0 (allNil _ mem)
  refine ⟨ls.flatten,?_,?_,?_,?_,?_,?_⟩
  · simp [ls,List.length_flatten,List.sum_ofFn,Function.comp_def,len]
  · apply List.nodup_flatten.mpr
    refine ⟨by simpa [ls,List.mem_ofFn] using nd,List.pairwise_ofFn.mpr ?_⟩
    intro i j lt v vi vj
    exact Set.disjoint_left.mp (apart i j (ne_of_lt lt)) (inside i v vi) (inside j v vj)
  · apply (List.isChain_flatten good).mpr
    refine ⟨by simpa [ls,List.mem_ofFn] using edges,List.isChain_ofFn.mpr ?_⟩
    intro i hi x hx y hy
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,hi⟩
    have eq : a+1=b := Fin.ext (by simp [a,b,Fin.val_add,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show 1<n by omega)])
    change x∈(l a).getLast? at hx
    change y∈(l b).head? at hy
    simp only [List.getLast?_eq_some_getLast (live a),Option.mem_some_iff] at hx
    simp only [List.head?_eq_some_head (live b),Option.mem_some_iff] at hy
    subst x;subst y;rw [t,h]
    simpa [eq] using link a hi
  · rw [List.head?_eq_some_head flat,List.head_flatten_eq_head_head flat (he ▸ live 0)]
    simpa only [he] using congrArg some (h 0)
  · rw [List.getLast?_eq_some_getLast flat,List.getLast_flatten_eq_getLast_getLast flat (te ▸ live tail)]
    simpa only [te] using congrArg some (t tail)
  · intro v hv
    obtain ⟨b,bl,vb⟩ := List.mem_flatten.mp hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp bl
    exact Set.mem_iUnion.mpr ⟨i,inside i v vb⟩

def exterior (W : Passage L) : Set V := ⋃ i : Fin W.m, (L.tile (W.q i.succ)).carrier

/-- The tail turn spectrum is realized outside the distinguished tile, with
external wires meeting precisely its exit and its entry. -/
theorem cut (W : Passage L) (hm : 1≤W.m) (n : ℕ)
    (attain : Attain (count (fun i : Fin W.m => W.turn i.succ) .adjacent)
      (count (fun i : Fin W.m => W.turn i.succ) .distant)
      (count (fun i : Fin W.m => W.turn i.succ) .central) n) :
    Outside G (exterior W) ((L.tile (W.q 0)).point (W.ex' 0)) ((L.tile (W.q 0)).point (W.en 0)) n := by
  classical
  let _ : NeZero W.m := ⟨by omega⟩
  obtain ⟨f,local',sum⟩ := weights (fun i : Fin W.m => W.turn i.succ) attain
  let A (i : Fin W.m) := (L.tile (W.q i.succ)).carrier
  let a (i : Fin W.m) := (L.tile (W.q i.succ)).point (W.en i.succ)
  let b (i : Fin W.m) := (L.tile (W.q i.succ)).point (W.ex' i.succ)
  have paths (i) : InPiece G (A i) (a i) (b i) (f i) :=
    (L.tile (W.q i.succ)).turn_path (W.ne _) (W.regular _) (local' i)
  have apart (i j : Fin W.m) (ne : i≠j) : Disjoint (A i) (A j) :=
    L.apart _ _ (W.q.injective.ne (Fin.succ_injective W.m |>.ne ne))
  have link (i : Fin W.m) (next : i.val+1<W.m) : G.Adj (b i) (a (i+1)) := by
    have eq : i.succ+1=(i+1).succ := by
      apply Fin.ext
      have small : i.val+1+1<W.m+1 := by omega
      simp [Fin.val_add,Fin.val_succ,Nat.mod_eq_of_lt next,Nat.mod_eq_of_lt small,
        Nat.mod_eq_of_lt (show 1<W.m by omega),Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
    have w := (W.wire i.succ).2
    rw [eq] at w
    exact w
  let tail : Fin W.m := ⟨W.m-1,by omega⟩
  have one : (0 : Fin (W.m+1))+1=(0 : Fin W.m).succ := by
    apply Fin.ext;simp [Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
  have wrap : tail.succ+1=0 := by
    apply Fin.ext
    simp [tail,Fin.val_add,show W.m-1+1=W.m by omega,
      Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
  have first := (W.wire 0).2
  have last := (W.wire tail.succ).2
  rw [one] at first;rw [wrap] at last
  exact ⟨a 0,b tail,first,sum ▸ path_blocks A a b f paths apart link,last⟩

end Erdos64SingleSplice
