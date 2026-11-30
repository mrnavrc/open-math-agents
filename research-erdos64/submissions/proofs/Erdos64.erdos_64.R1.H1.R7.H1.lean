import OMAReductions.R_Erdos64_erdos_64_R1_H1_R7
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Flatten
import Mathlib.Tactic

/-! Explicit paths through the seven-vertex subdivision realize all five
allowed lengths. Concatenate independent choices around the chain. -/
namespace Erdos64CubicPentagonInterval
open SimpleGraph Finset Function

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

theorem glue_blocks {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (block : Fin n → List V) (nonempty : ∀ i, block i ≠ [])
    (unique : ∀ i, (block i).Nodup) (within : ∀ i, (block i).IsChain G.Adj)
    (apart : ∀ i j, i≠j → (block i).Disjoint (block j))
    (link : ∀ i, G.Adj ((block i).getLast (nonempty i)) ((block (i+1)).head (nonempty _)))
    (large : 3 ≤ ∑ i, (block i).length) : cycleGraph (∑ i, (block i).length) ⊑ G := by
  classical
  let l := List.ofFn block
  have nz : n ≠ 0 := NeZero.ne n
  have hl : l ≠ [] := by simp [l,nz]
  have hn : [] ∉ l := by simpa [l,List.mem_ofFn] using (show ∀ i, ¬ block i=[] from nonempty)
  have len : l.flatten.length = ∑ i, (block i).length := by
    simp [l,List.length_flatten,List.sum_ofFn,Function.comp_def]
  rw [← len] at large ⊢
  apply cycle_of_ring G _ large
  · apply List.nodup_flatten.mpr
    refine ⟨?_,List.pairwise_ofFn.mpr (fun {_ _} h => apart _ _ (ne_of_lt h))⟩
    simpa [l,List.mem_ofFn] using unique
  · apply (List.isChain_flatten hn).mpr
    refine ⟨?_,List.isChain_ofFn.mpr ?_⟩
    · simpa [l,List.mem_ofFn] using within
    · intro i hi x hx y hy
      let a : Fin n := ⟨i,by omega⟩
      let b : Fin n := ⟨i+1,hi⟩
      have next : a+1=b := Fin.ext (by simp [a,b,Fin.val_add,Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show 1<n by omega)])
      change x ∈ (block a).getLast? at hx
      change y ∈ (block b).head? at hy
      simp only [List.getLast?_eq_some_getLast (nonempty a),Option.mem_some_iff] at hx
      simp only [List.head?_eq_some_head (nonempty b),Option.mem_some_iff] at hy
      subst x; subst y
      simpa [next] using link a
  · intro h
    let last : Fin n := ⟨n-1,by omega⟩
    have wrap : last+1=0 := by
      apply Fin.ext
      simp [last,Fin.val_add,Nat.add_mod_mod,show n-1+1=n by omega]
    have lastEq : l.getLast hl = block last := by simp [l,List.getLast_eq_getElem,last]
    have headEq : l.head hl = block 0 := by simp [l,List.head_eq_getElem]
    rw [List.head_flatten_eq_head_head h (headEq ▸ nonempty 0),List.getLast_flatten_eq_getLast_getLast h (lastEq ▸ nonempty last)]
    simpa [lastEq,headEq,wrap] using link last


open SimpleGraph Finset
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


end Erdos64CubicPentagonInterval

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R7.H1 := by
  intro V G m neck n lo hi
  exact Erdos64CubicPentagonInterval.necklace_lengths (G:=G) (m:=m+1) neck lo hi
