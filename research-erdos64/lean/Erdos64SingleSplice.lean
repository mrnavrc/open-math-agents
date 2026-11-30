import Erdos64CrownOverlap

/-! Reconnecting paths at a shared pentagon in the original graph. -/
namespace Erdos64SingleSplice
open SimpleGraph Finset Erdos64MixedRings
variable {V : Type*} {G : SimpleGraph V}

def Outside (G : SimpleGraph V) (S : Set V) (a b : V) (n : ℕ) :=
  ∃ u v, G.Adj a u ∧ InPiece G S u v n ∧ G.Adj v b

theorem reverse_path {S : Set V} {a b : V} {n : ℕ} (p : InPiece G S a b n) : InPiece G S b a n := by
  obtain ⟨l,len,nodup,chain,first,last,inside⟩ := p
  exact ⟨l.reverse,by simpa using len,List.nodup_reverse.mpr nodup,
    List.isChain_reverse.mpr (chain.imp (fun _ _ e => e.symm)),by simpa using last,by simpa using first,
    fun x h => inside x (by simpa using h)⟩

theorem Outside.symm {S : Set V} {a b : V} {n : ℕ} (p : Outside G S a b n) : Outside G S b a n := by
  obtain ⟨u,v,e,q,f⟩ := p
  exact ⟨v,u,f.symm,reverse_path q,e.symm⟩

/-- The two exterior arcs are joined by two vertex-disjoint paths in the junction.
Lengths count vertices; every connecting wire runs from one block to the next. -/
theorem splice {S T J K : Set V} {a b c d : V} {n r s t : ℕ}
    (ac : Outside G S a b n) (bd : Outside G T c d r)
    (first : InPiece G J b c s) (last : InPiece G K d a t)
    (st : Disjoint S T) (sj : Disjoint S J) (sk : Disjoint S K)
    (tj : Disjoint T J) (tk : Disjoint T K) (jk : Disjoint J K)
    (size : 3 ≤ n+r+s+t) : cycleGraph (n+r+s+t) ⊑ G := by
  classical
  obtain ⟨u,v,au,body,vb⟩ := ac
  obtain ⟨w,x,cw,body',xd⟩ := bd
  let blocks : Fin 4 → Set V := ![S,J,T,K]
  let en : Fin 4 → V := ![u,b,w,d]
  let ex' : Fin 4 → V := ![v,c,x,a]
  let ring : Ring G 4 := {
    piece := blocks, entry := en, exit := ex'
    apart := by
      intro i j ne
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (ne rfl).elim
        | exact st
        | exact st.symm
        | exact sj
        | exact sj.symm
        | exact sk
        | exact sk.symm
        | exact tj
        | exact tj.symm
        | exact tk
        | exact tk.symm
        | exact jk
        | exact jk.symm
    link := by intro i;fin_cases i;exacts [vb,cw,xd,au] }
  apply ring.lift ![n,s,r,t] _ _ size
  · intro i;fin_cases i;exacts [body,first,body',last]
  · simp [Fin.sum_univ_succ];omega

private theorem path_two {x y : V} (w : G.Adj x y) : InPiece G {x,y} x y 2 := by
  refine ⟨[x,y],rfl,by simp [w.ne],by simp [w],rfl,rfl,?_⟩
  simp

private theorem path_three {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) (xz : x≠z) :
    InPiece G {x,y,z} x z 3 := by
  refine ⟨[x,y,z],rfl,by simp [xy.ne,yz.ne,xz],by simp [xy,yz],rfl,rfl,?_⟩
  simp

/-- In cyclic order a,b,c,d,e, the exterior paths run from a to b and c to d.
Replacing the original adjacent pairs by b--c and d--e--a contributes five. -/
theorem adjacent_cross {S T : Set V} (f : Fin 5 ↪ V) (edge : ∀ i,G.Adj (f i) (f (i+1)))
    {n r : ℕ} (p : Outside G S (f 0) (f 1) n) (q : Outside G T (f 2) (f 3) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+5) ⊑ G := by
  let J : Set V := {f 1,f 2}
  let K : Set V := {f 3,f 4,f 0}
  have subJ : J⊆Set.range f := by rintro x (rfl|rfl);exacts [⟨1,rfl⟩,⟨2,rfl⟩]
  have subK : K⊆Set.range f := by rintro x (rfl|rfl|rfl);exacts [⟨3,rfl⟩,⟨4,rfl⟩,⟨0,rfl⟩]
  have apart : Disjoint J K := by
    apply Set.disjoint_left.mpr
    rintro x (rfl|rfl) (h|h|h) <;> have e := f.injective h <;> revert e <;> decide
  have short : InPiece G J (f 1) (f 2) 2 := path_two (edge 1)
  have long : InPiece G K (f 3) (f 0) 3 :=
    path_three (edge 3) (edge 4) (f.injective.ne (by decide))
  exact splice (s:=2) (t:=3) p q short long st (sf.mono_right subJ) (sf.mono_right subK)
    (tf.mono_right subJ) (tf.mono_right subK) apart (by omega)

/-- Alternating exterior pairs a--c and b--d can be joined by the two edges
a--b and c--d, contributing four vertices at the pentagon. -/
theorem alternating_cross {S T : Set V} (f : Fin 5 ↪ V) (edge : ∀ i,G.Adj (f i) (f (i+1)))
    {n r : ℕ} (p : Outside G S (f 0) (f 2) n) (q : Outside G T (f 1) (f 3) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+4) ⊑ G := by
  let J : Set V := {f 2,f 3}
  let K : Set V := {f 1,f 0}
  have subJ : J⊆Set.range f := by rintro x (rfl|rfl);exacts [⟨2,rfl⟩,⟨3,rfl⟩]
  have subK : K⊆Set.range f := by rintro x (rfl|rfl);exacts [⟨1,rfl⟩,⟨0,rfl⟩]
  have apart : Disjoint J K := by
    apply Set.disjoint_left.mpr
    rintro x (rfl|rfl) (h|h) <;> have e := f.injective h <;> revert e <;> decide
  exact splice (s:=2) (t:=2) p q.symm (path_two (edge 2)) (path_two (edge 0).symm) st
    (sf.mono_right subJ) (sf.mono_right subK) (tf.mono_right subJ) (tf.mono_right subK) apart (by omega)

end Erdos64SingleSplice
