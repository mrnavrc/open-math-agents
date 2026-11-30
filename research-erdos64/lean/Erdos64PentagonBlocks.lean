import Erdos64HexagonFactor

/-! A seven-vertex subdivision of K₄ has three ports. A cycle visiting m
disjoint copies lifts to every integer length from 3m to 7m. -/
namespace Erdos64PentagonBlocks
open SimpleGraph Finset Erdos64HexagonFactor
variable {V : Type*} {G : SimpleGraph V}

/-- Vertex zero is the center, 1,2,3 are the ports, and 4,5,6 are the
vertices of the outer triangle, joined to their respective ports. -/
def Cell (G : SimpleGraph V) (v : Fin 7 ↪ V) : Prop :=
  G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2) ∧ G.Adj (v 0) (v 3) ∧
  G.Adj (v 1) (v 4) ∧ G.Adj (v 2) (v 5) ∧ G.Adj (v 3) (v 6) ∧
  G.Adj (v 4) (v 5) ∧ G.Adj (v 5) (v 6) ∧ G.Adj (v 6) (v 4)

private def route (v : Fin 7 ↪ V) (k : Fin 5) : List V :=
  ![[v 1,v 0,v 2], [v 1,v 4,v 5,v 2], [v 1,v 4,v 6,v 5,v 2],
    [v 1,v 0,v 3,v 6,v 5,v 2], [v 1,v 0,v 3,v 6,v 4,v 5,v 2]] k

private theorem route_spec {v : Fin 7 ↪ V} (h : Cell G v) (k : Fin 5) :
    (route v k).length=3+k.val ∧ (route v k).Nodup ∧ (route v k).IsChain G.Adj ∧
    (∀ hn, (route v k).head hn=v 1 ∧ (route v k).getLast hn=v 2) ∧
    ∀ x ∈ route v k, x ∈ Set.range v := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  fin_cases k <;> simp [route,a.symm,b,c,d,e.symm,f,g,i.symm,j,j.symm]

private theorem distribute (m n : ℕ) (hn : n≤4*m) :
    ∃ f : Fin m → Fin 5, ∑ i, (f i).val=n := by
  induction m generalizing n with
  | zero => exact ⟨Fin.elim0,by simp_all⟩
  | succ m ih =>
    let d : Fin 5 := ⟨min n 4,by omega⟩
    obtain ⟨f,hf⟩ := ih (n-d.val) (by dsimp [d]; omega)
    refine ⟨Fin.cons d f,?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf,d]

/-- A cyclic chain may have one or two blocks, allowing a loop or a pair
of parallel edges in the contracted multigraph. -/
def Necklace (G : SimpleGraph V) (m : ℕ) [NeZero m] : Prop :=
  ∃ v : Fin m → Fin 7 ↪ V, (∀ i, Cell G (v i)) ∧
    (∀ i j, i≠j → ∀ a b, v i a≠v j b) ∧ ∀ i, G.Adj (v i 2) (v (i+1) 1)

theorem necklace_lengths {m : ℕ} [NeZero m] (neck : Necklace G m) {n : ℕ}
    (lo : 3*m≤n) (hi : n≤7*m) : cycleGraph n ⊑ G := by
  classical
  obtain ⟨v,cells,apart,link⟩ := neck
  obtain ⟨f,total⟩ := distribute m (n-3*m) (by omega)
  let B (i : Fin m) := route (v i) (f i)
  have facts (i : Fin m) := route_spec (cells i) (f i)
  have nz (i : Fin m) : B i≠[] := fun eq => by
    have len := (facts i).1
    change (B i).length=_ at len
    rw [eq] at len; simp at len; omega
  have count : ∑ i, (B i).length=n := by
    simp only [B,fun i => (facts i).1,Finset.sum_add_distrib,total,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]; omega
  rw [←count]
  apply glue_blocks G B nz (fun i => (facts i).2.1) (fun i => (facts i).2.2.1)
  · intro i j ij x xi xj
    obtain ⟨a,rfl⟩ := (facts i).2.2.2.2 x xi
    obtain ⟨b,eq⟩ := (facts j).2.2.2.2 _ xj
    exact apart i j ij a b eq.symm
  · intro i
    simpa only [B,((facts i).2.2.2.1 (nz i)).2,((facts (i+1)).2.2.2.1 (nz (i+1))).1] using link i
  · rw [count]; have := NeZero.ne m; omega

theorem necklace_dyadic {m : ℕ} [NeZero m] (neck : Necklace G m) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  have pos := NeZero.ne m
  by_cases one : m=1
  · exact ⟨2,by decide,necklace_lengths neck (by norm_num [one]) (by norm_num [one])⟩
  let k := (3*m-1).log2
  have nz : 3*m-1≠0 := by omega
  have low : 2^k≤3*m-1 := (Nat.le_log2 nz).mp le_rfl
  have high : 3*m-1<2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self k)
  have one : 1≤k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  exact ⟨k+1,by omega,necklace_lengths neck (by omega) (by rw [pow_succ]; omega)⟩

end Erdos64PentagonBlocks
