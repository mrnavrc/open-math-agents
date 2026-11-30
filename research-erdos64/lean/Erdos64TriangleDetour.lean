import Erdos64OrdinaryJunction

/-! Replace the long way around a pentagon by a path that also visits an attached ring. -/
namespace Erdos64TriangleDetour
open SimpleGraph Function Finset Erdos64MixedRings Erdos64MixedPieces Erdos64SingleSplice
variable {V : Type*} {G : SimpleGraph V}

theorem extend_support {S T : Set V} {u v : V} {n : ℕ} (p : InPiece G S u v n) (st : S⊆T) :
    InPiece G T u v n := by
  obtain ⟨l,len,nd,chain,first,last,s⟩ := p
  exact ⟨l,len,nd,chain,first,last,fun x h => st (s x h)⟩

private theorem ordered_detour {S : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {n : ℕ} (p : Outside G S (f 2) (f 3) n) (sf : Disjoint S (Set.range f)) :
    InPiece G (S∪Set.range f) (f 0) (f 1) (n+5) := by
  classical
  obtain ⟨u,v,fu,path,vf⟩ := p
  let A : Set V := {f 1,f 2}
  let B : Set V := {f 3,f 4,f 0}
  have subA : A⊆Set.range f := by rintro x (rfl|rfl);exacts [⟨1,rfl⟩,⟨2,rfl⟩]
  have subB : B⊆Set.range f := by rintro x (rfl|rfl|rfl);exacts [⟨3,rfl⟩,⟨4,rfl⟩,⟨0,rfl⟩]
  have sep : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro x (rfl|rfl) (eq|eq|eq) <;> have e := f.injective eq <;> revert e <;> decide
  have short : InPiece G A (f 1) (f 2) 2 := by
    refine ⟨[f 1,f 2],rfl,?_,?_,rfl,rfl,?_⟩
    · simp [f.injective.eq_iff]
    · exact List.isChain_pair.mpr (edges 1)
    · simp [A]
  have long : InPiece G B (f 3) (f 0) 3 := by
    refine ⟨[f 3,f 4,f 0],rfl,?_,?_,rfl,rfl,?_⟩
    · simp [f.injective.eq_iff]
    · exact List.isChain_cons_cons.mpr ⟨edges 3,List.isChain_pair.mpr (edges 4)⟩
    · simp [B]
  let sets : Fin 3 → Set V := ![A,S,B]
  let en : Fin 3 → V := ![f 1,u,f 3]
  let ex' : Fin 3 → V := ![f 2,v,f 0]
  have paths (i : Fin 3) : InPiece G (sets i) (en i) (ex' i) (![2,n,3] i) := by
    fin_cases i;exacts [short,path,long]
  have dis (i j : Fin 3) (h : i≠j) : Disjoint (sets i) (sets j) := by
    have sa := sf.mono_right subA;have sb := sf.mono_right subB
    fin_cases i <;> fin_cases j
    exacts [(h rfl).elim,sa.symm,sep,sa,(h rfl).elim,sb,sep.symm,sb.symm,(h rfl).elim]
  have ws (i : Fin 3) (hi : i.val+1<3) : G.Adj (ex' i) (en (i+1)) := by
    fin_cases i;exact fu;exact vf;contradiction
  have h := path_blocks sets en ex' ![2,n,3] paths dis ws
  have sub : (⋃ i,sets i)⊆S∪Set.range f := by
    intro x hx;obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx;fin_cases i
    exacts [.inr (subA hi),.inl hi,.inr (subB hi)]
  apply reverse_path
  have sum : (∑ i : Fin 3,(![2,n,3] : Fin 3 → ℕ) i)=n+5 := by simp [Fin.sum_univ_succ];omega
  rw [sum] at h;exact extend_support h sub

/-- Two disjoint adjacent attachment pairs split a pentagon into two paths.
Inserting an exterior path between them visits every pentagon vertex once. -/
theorem ordinary_detour {S : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b k l : Fin 5} (ab : pentKind a b=.adjacent) (kl : pentKind k l=.adjacent) (ne : k≠l)
    (ka : k≠a) (kb : k≠b) (la : l≠a) (lb : l≠b) {n : ℕ}
    (p : Outside G S (f k) (f l) n) (sf : Disjoint S (Set.range f)) :
    InPiece G (S∪Set.range f) (f a) (f b) (n+5) := by
  obtain ⟨g,ed,sub,first,second⟩ := ordinary_pair_frame f edges ab kl ne ka kb la lb
  have pn : Outside G S (g 2) (g 3) n := by
    rcases second with ⟨u,v⟩|⟨u,v⟩
    · rwa [←u,←v]
    · rw [←u,←v];exact p.symm
  have result := extend_support (ordered_detour g ed pn (sf.mono_right sub)) (Set.union_subset_union_right S sub)
  rcases first with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v];exact result
  · rw [u,v];exact reverse_path result
end Erdos64TriangleDetour
