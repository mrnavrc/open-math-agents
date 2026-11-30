import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2
import Mathlib

/-! Separate the canonical opposite wires on pure five-rings from the three remaining short ring types. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1
open SimpleGraph

/-- Mark both directions of the wire opposite the unique distant turn in each pure five-ring. These wires form a matching. -/
def H1 : Prop :=
  ∀ (V Q : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Finite Q] [Nonempty Q],
    (∀ x,G.degree x=3) → (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) → (¬cycleGraph 16 ⊑ G) → (¬cycleGraph 32 ⊑ G) →
    ∀ (p : Q → Bool) (f : Q → Fin 5 ↪ V) (s : Q → Set V),
    (∀ x,∃ q,x∈s q) → (∀ q r,q≠r → Disjoint (s q) (s r)) →
    (∀ q,p q=true → ∃ c : (cycleGraph 5).Copy G,(∀ i,c i=f q i) ∧ s q=Set.range c ∧
      ∀ d : (cycleGraph 5).Copy G,Set.range d≠Set.range c → Disjoint (Set.range c) (Set.range d)) →
    (∀ q,p q=false → ∃ u v,u≠v ∧ u∉Set.range (f q) ∧ v∉Set.range (f q) ∧
      s q=insert u (insert v (Set.range (f q))) ∧ G.Adj u (f q 0) ∧ G.Adj v (f q 0) ∧
      G.Adj u (f q 1) ∧ G.Adj (f q 1) (f q 2) ∧ G.Adj (f q 2) v ∧
      G.Adj u (f q 3) ∧ G.Adj (f q 3) (f q 4) ∧ G.Adj (f q 4) v) →
    let marked (x : Q) (j : Fin 5) := ∃ (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5),
      (∀ i,p (q i)=true ∧ a i≠b i ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1))) ∧
        (i≠0 ↔ b i-a i=1 ∨ b i-a i=4)) ∧ ((q 2=x ∧ b 2=j) ∨ (q 3=x ∧ a 3=j))
    ∀ x i j, marked x i → marked x j → i=j

/-- Hit the two kinds of mixed rings and the ordinary triangles with a marking compatible with the opposite wires. -/
def H2 : Prop :=
  ∀ (V Q : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Finite Q] [Nonempty Q],
    (∀ x,G.degree x=3) → (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) → (¬cycleGraph 16 ⊑ G) → (¬cycleGraph 32 ⊑ G) →
    ∀ (p : Q → Bool) (f : Q → Fin 5 ↪ V) (s : Q → Set V),
    (∀ x,∃ q,x∈s q) → (∀ q r,q≠r → Disjoint (s q) (s r)) →
    (∀ q,p q=true → ∃ c : (cycleGraph 5).Copy G,(∀ i,c i=f q i) ∧ s q=Set.range c ∧
      ∀ d : (cycleGraph 5).Copy G,Set.range d≠Set.range c → Disjoint (Set.range c) (Set.range d)) →
    (∀ q,p q=false → ∃ u v,u≠v ∧ u∉Set.range (f q) ∧ v∉Set.range (f q) ∧
      s q=insert u (insert v (Set.range (f q))) ∧ G.Adj u (f q 0) ∧ G.Adj v (f q 0) ∧
      G.Adj u (f q 1) ∧ G.Adj (f q 1) (f q 2) ∧ G.Adj (f q 2) v ∧
      G.Adj u (f q 3) ∧ G.Adj (f q 3) (f q 4) ∧ G.Adj (f q 4) v) →
    let marked (x : Q) (j : Fin 5) := ∃ (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5),
      (∀ i,p (q i)=true ∧ a i≠b i ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1))) ∧
        (i≠0 ↔ b i-a i=1 ∨ b i-a i=4)) ∧ ((q 2=x ∧ b 2=j) ∨ (q 3=x ∧ a 3=j))
    ∃ M : Q → Fin 5 → Prop,(∀ x i,M x i → p x=true) ∧ (∀ x i j,M x i → M x j → i=j) ∧
      (∀ x i j,M x i → marked x j → i=j) ∧
      ∀ (m : ℕ) (q : Fin (m+1) ↪ Q) (a b : Fin (m+1) → Fin 5), (∀ i,a i≠b i) →
        (∀ i,q i≠q (i+1) ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))) →
        (∀ i,p (q i)=false → a i=0 ∨ b i=0) →
        let t := fun i => if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then (0 : Fin 3) else 1) else 2
        let n := fun k : Fin 3 => (Finset.univ.filter (fun i => t i=k)).card
        ((n 0,n 1,n 2)=(0,2,1) ∨ (n 0,n 1,n 2)=(4,0,1) ∨ (n 0,n 1,n 2)=(3,0,0)) → ∃ i,M (q i) (b i)

theorem three_counts {n : ℕ} (t : Fin n → Fin 3) :
    let c := fun j : Fin 3 => (Finset.univ.filter (fun i => t i=j)).card
    c 0+c 1+c 2=n := by
  dsimp only
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  have unit (i : Fin n) : (if t i=0 then 1 else 0)+(if t i=1 then 1 else 0)+(if t i=2 then 1 else 0)=1 := by
    generalize t i=k;fin_cases k <;> decide
  simp [unit]

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2.H2 := by
  intro packed others V Q G _ _ _ _ cubic no4 no8 no16 no32 p f s parts
  classical
  obtain ⟨cover,apart,ps,ds⟩ := parts
  let marked (x : Q) (j : Fin 5) := ∃ (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5),
    (∀ i,p (q i)=true ∧ a i≠b i ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1))) ∧
      (i≠0 ↔ b i-a i=1 ∨ b i-a i=4)) ∧ ((q 2=x ∧ b 2=j) ∨ (q 3=x ∧ a 3=j))
  have atMost : ∀ x i j, marked x i → marked x j → i=j :=
    packed V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  obtain ⟨M,pent,single,compat,remaining⟩ := others V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  have pflag (x : Q) (j : Fin 5) : marked x j → p x=true := by
    rintro ⟨q,a,b,h,⟨rfl,_⟩|⟨rfl,_⟩⟩;exacts [(h 2).1,(h 3).1]
  refine ⟨fun x j => M x j ∨ marked x j,fun x i h => h.elim (pent x i) (pflag x i),?_,?_⟩
  · intro x i j h k
    rcases h with h|h <;> rcases k with k|k
    exacts [single x i j h k,compat x i j h k,(compat x j i k h).symm,atMost x i j h k]
  intro m q a b distinct edge regular
  let t (i : Fin (m+1)) := if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then (0 : Fin 3) else 1) else 2
  let c (j : Fin 3) := (Finset.univ.filter (fun i => t i=j)).card
  change ((c 0,c 1,c 2)=(0,2,1) ∨ (c 0,c 1,c 2)=(4,0,1) ∨ (c 0,c 1,c 2)=(3,0,0) ∨ (c 0,c 1,c 2)=(4,1,0)) → _
  intro h
  by_cases other : (c 0,c 1,c 2)=(0,2,1) ∨ (c 0,c 1,c 2)=(4,0,1) ∨ (c 0,c 1,c 2)=(3,0,0)
  · obtain ⟨i,hi⟩ := remaining m q a b distinct edge regular other;exact ⟨i,.inl hi⟩
  have sig : (c 0,c 1,c 2)=(4,1,0) := by
    rcases h with h|h|h|h
    exacts [(other (.inl h)).elim,(other (.inr (.inl h))).elim,(other (.inr (.inr h))).elim,h]
  have h0 := congrArg Prod.fst sig
  have h1 := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) sig
  have h2 := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) sig
  change c 0=4 at h0;change c 1=1 at h1;change c 2=0 at h2
  have size : c 0+c 1+c 2=m+1 := three_counts t
  obtain rfl : m=4 := by omega
  obtain ⟨r,only⟩ := Finset.card_eq_one.mp h1
  have tip (i : Fin 5) : t i=1 ↔ i=r := by simpa using Finset.ext_iff.mp only i
  have never : ∀ i,t i≠2 := by simpa [c] using h2
  have flags (i : Fin 5) : p (q i)=true := by
    cases eq : p (q i);exact (never i (by simp [t,eq])).elim;rfl
  let z : Fin 5 ↪ Q := ⟨fun i => q (r+i),fun _ _ h => add_left_cancel (q.injective h)⟩
  refine ⟨r+2,.inr ⟨z,fun i => a (r+i),fun i => b (r+i),?_,.inl ⟨rfl,rfl⟩⟩⟩
  intro i
  refine ⟨flags _,distinct _,by
    change G.Adj (f (q (r+i)) (b (r+i))) (f (q (r+(i+1))) (a (r+(i+1))))
    simpa only [add_assoc] using (edge (r+i)).2,?_⟩
  have nr : r+i=r ↔ i=0 := by simp
  have turn := tip (r+i)
  simp only [t,flags,↓reduceIte] at turn
  rw [nr] at turn
  by_cases near : b (r+i)-a (r+i)=1 ∨ b (r+i)-a (r+i)=4
  · have nz : i≠0 := by simpa [near] using turn
    exact ⟨fun _ => near,fun _ => nz⟩
  · have iz : i=0 := by simpa [near] using turn
    exact ⟨fun nz => (nz iz).elim,fun h => (near h).elim⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1
