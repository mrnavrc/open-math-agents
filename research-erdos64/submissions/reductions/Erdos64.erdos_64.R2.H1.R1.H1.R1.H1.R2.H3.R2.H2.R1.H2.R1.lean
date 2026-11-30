import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1
import Mathlib

/-! Extend compatible marks on mixed rings across disjoint ordinary triangles. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1
open SimpleGraph

/-- Ordinary triangles admit compatible edge marks whenever two of their pentagons are free. -/
def H1 : Prop :=
  ∀ (V Q : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x,G.degree x=3) → (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) → (¬cycleGraph 16 ⊑ G) →
    ∀ (p : Q → Bool) (f : Q → Fin 5 ↪ V) (s : Q → Set V),
    (∀ x,∃ q,x∈s q) → (∀ q r,q≠r → Disjoint (s q) (s r)) →
    (∀ q,p q=true → ∃ c : (cycleGraph 5).Copy G,(∀ i,c i=f q i) ∧ s q=Set.range c ∧
      ∀ d : (cycleGraph 5).Copy G,Set.range d≠Set.range c → Disjoint (Set.range c) (Set.range d)) →
    (∀ q,p q=false → ∃ u v,u≠v ∧ u∉Set.range (f q) ∧ v∉Set.range (f q) ∧
      s q=insert u (insert v (Set.range (f q))) ∧ G.Adj u (f q 0) ∧ G.Adj v (f q 0) ∧
      G.Adj u (f q 1) ∧ G.Adj (f q 1) (f q 2) ∧ G.Adj (f q 2) v ∧
      G.Adj u (f q 3) ∧ G.Adj (f q 3) (f q 4) ∧ G.Adj (f q 4) v) →
    let tri (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) := ∀ i,p (q i)=true ∧ a i≠b i ∧ (b i-a i=1 ∨ b i-a i=4) ∧
      G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))
    ∀ U : Q → Prop,(∀ q a b,tri q a b → ∃ i j,i≠j ∧ ¬U (q i) ∧ ¬U (q j)) →
    ∃ A : Q → Fin 5 → Prop,(∀ x i,A x i → p x=true ∧ ¬U x) ∧ (∀ x i j,A x i → A x j → i=j) ∧
      ∀ q a b,tri q a b → ∃ i,A (q i) (b i)

/-- Choose mixed-ring marks compatible with the pure five-rings, leaving two free pentagons in every ordinary triangle. -/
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
    let tri (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) := ∀ i,p (q i)=true ∧ a i≠b i ∧ (b i-a i=1 ∨ b i-a i=4) ∧
      G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))
    ∃ M : Q → Fin 5 → Prop,(∀ x i,M x i → p x=true) ∧ (∀ x i j,M x i → M x j → i=j) ∧
      (∀ x i j,M x i → marked x j → i=j) ∧
      (∀ q a b, tri q a b → ∃ i j,i≠j ∧ ∀ k,(¬M (q i) k ∧ ¬marked (q i) k) ∧ (¬M (q j) k ∧ ¬marked (q j) k)) ∧
      ∀ (m : ℕ) (q : Fin (m+1) ↪ Q) (a b : Fin (m+1) → Fin 5), (∀ i,a i≠b i) →
        (∀ i,q i≠q (i+1) ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))) →
        (∀ i,p (q i)=false → a i=0 ∨ b i=0) →
        let t := fun i => if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then (0 : Fin 3) else 1) else 2
        let n := fun k : Fin 3 => (Finset.univ.filter (fun i => t i=k)).card
        ((n 0,n 1,n 2)=(0,2,1) ∨ (n 0,n 1,n 2)=(4,0,1)) → ∃ i,M (q i) (b i)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1.H2 := by
  intro triangles mixed V Q G _ _ _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds marked
  classical
  let tri (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) := ∀ i,p (q i)=true ∧ a i≠b i ∧ (b i-a i=1 ∨ b i-a i=4) ∧
    G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))
  obtain ⟨M,mp,mone,compat,room,mhit⟩ := mixed V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  let U (x : Q) := ∃ k,M x k ∨ marked x k
  have space (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) (tr : tri q a b) :
      ∃ i j,i≠j ∧ ¬U (q i) ∧ ¬U (q j) := by
    obtain ⟨i,j,ne,fresh⟩ := room q a b tr
    refine ⟨i,j,ne,?_,?_⟩
    · rintro ⟨k,old|used⟩
      exacts [(fresh k).1.1 old,(fresh k).1.2 used]
    · rintro ⟨k,old|used⟩
      exacts [(fresh k).2.1 old,(fresh k).2.2 used]
  obtain ⟨A,af,aone,ahit⟩ := triangles V Q G cubic no4 no8 no16 p f s cover apart ps ds U space
  refine ⟨fun x i => M x i ∨ A x i,fun x i h => h.elim (mp x i) (fun ha => (af x i ha).1),?_,?_,?_⟩
  · intro x i j h k;rcases h with h|h <;> rcases k with k|k
    exacts [mone x i j h k,((af x j k).2 ⟨i,.inl h⟩).elim,
      ((af x i h).2 ⟨j,.inl k⟩).elim,aone x i j h k]
  · intro x i j h k;rcases h with h|h
    exacts [compat x i j h k,((af x i h).2 ⟨j,.inr k⟩).elim]
  intro m q a b ne edge regular
  let t (i : Fin (m+1)) := if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then (0 : Fin 3) else 1) else 2
  let n (j : Fin 3) := (Finset.univ.filter (fun i => t i=j)).card
  change ((n 0,n 1,n 2)=(0,2,1) ∨ (n 0,n 1,n 2)=(4,0,1) ∨ (n 0,n 1,n 2)=(3,0,0)) → _
  intro h
  by_cases dyad : (n 0,n 1,n 2)=(0,2,1) ∨ (n 0,n 1,n 2)=(4,0,1)
  · obtain ⟨i,hi⟩ := mhit m q a b ne edge regular dyad;exact ⟨i,.inl hi⟩
  have allA : (n 0,n 1,n 2)=(3,0,0) := by
    rcases h with h|h|h;exacts [(dyad (.inl h)).elim,(dyad (.inr h)).elim,h]
  have h0 := congrArg Prod.fst allA
  have h1 := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) allA
  have h2 := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) allA
  change n 0=3 at h0;change n 1=0 at h1;change n 2=0 at h2
  have size : n 0+n 1+n 2=m+1 := OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1.three_counts t
  obtain rfl : m=2 := by omega
  have noB : ∀ i,t i≠1 := by simpa [n] using h1
  have noD : ∀ i,t i≠2 := by simpa [n] using h2
  have tr : tri q a b := by
    intro i
    have pent : p (q i)=true := by cases e : p (q i);exact (noD i (by simp [t,e])).elim;rfl
    refine ⟨pent,ne i,?_,(edge i).2⟩
    by_contra far;exact noB i (by simp [t,pent,far])
  obtain ⟨i,hi⟩ := ahit q a b tr
  exact ⟨i,.inr hi⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1
