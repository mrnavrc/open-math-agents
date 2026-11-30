import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1
import Mathlib

/-! Reserve the pentagon edges of regular mixed triangles. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1
open SimpleGraph

/-- The middle wires of mixed triangles form a matching disjoint from ordinary triangles and pure five-ring marks. -/
def H1 : Prop :=
  ∀ (V Q : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x,G.degree x=3) → (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) → (¬cycleGraph 16 ⊑ G) → (¬cycleGraph 32 ⊑ G) →
    ∀ (p : Q → Bool) (f : Q → Fin 5 ↪ V) (s : Q → Set V),
    (∀ x,∃ q,x∈s q) → (∀ q r,q≠r → Disjoint (s q) (s r)) →
    (∀ q,p q=true → ∃ c : (cycleGraph 5).Copy G,(∀ i,c i=f q i) ∧ s q=Set.range c ∧
      ∀ d : (cycleGraph 5).Copy G,Set.range d≠Set.range c → Disjoint (Set.range c) (Set.range d)) →
    (∀ q,p q=false → ∃ u v,u≠v ∧ u∉Set.range (f q) ∧ v∉Set.range (f q) ∧
      s q=insert u (insert v (Set.range (f q))) ∧ G.Adj u (f q 0) ∧ G.Adj v (f q 0) ∧
      G.Adj u (f q 1) ∧ G.Adj (f q 1) (f q 2) ∧ G.Adj (f q 2) v ∧
      G.Adj u (f q 3) ∧ G.Adj (f q 3) (f q 4) ∧ G.Adj (f q 4) v) →
    let R {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5) (w : Fin n → Fin 3) := ∀ i,
      (if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then 0 else 1) else 2)=w i ∧ a i≠b i ∧
      (p (q i)=false → a i=0 ∨ b i=0) ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))
    let S (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,1,1] ∧ (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
    let F (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![1,0,0,0,0] ∧ (q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j)
    ∀ x i,S x i → p x=true ∧ (∀ j,S x j → i=j) ∧ (∀ j,¬F x j) ∧
      ∀ q a b,R q a b ![0,0,0] → ∀ k,q k≠x

/-- Mark only the rings with one regular theta piece and four adjacent pentagon turns. -/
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
    let R {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5) (w : Fin n → Fin 3) := ∀ i,
      (if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then 0 else 1) else 2)=w i ∧ a i≠b i ∧
      (p (q i)=false → a i=0 ∨ b i=0) ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))
    let S (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,1,1] ∧ (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
    let F (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![1,0,0,0,0] ∧ (q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j)
    ∃ M : Q → Fin 5 → Prop,(∀ x i,M x i → p x=true) ∧ (∀ x i j,M x i → M x j → i=j) ∧
      (∀ x i j,M x i → S x j ∨ F x j → i=j) ∧
      (∀ q a b,R q a b ![0,0,0] → ∃ i j,i≠j ∧ ∀ k,(¬M (q i) k ∧ ¬F (q i) k) ∧ (¬M (q j) k ∧ ¬F (q j) k)) ∧
      ∀ q a b,R q a b ![2,0,0,0,0] → ∃ i,M (q i) (b i)

theorem center_word {n : ℕ} [NeZero n] (t : Fin n → Fin 3) (v w : Fin 3) (vw : v≠w) (v2 : v≠2) (w2 : w≠2)
    (none : (Finset.univ.filter (fun i => t i=w)).card=0) (one : (Finset.univ.filter (fun i => t i=2)).card=1) :
    ∃ k,∀ i,t (k+i)=if i=0 then 2 else v := by
  obtain ⟨k,single⟩ := Finset.card_eq_one.mp one
  have mid (i : Fin n) : t i=2 ↔ i=k := by simpa using Finset.ext_iff.mp single i
  have absent : ∀ i,t i≠w := by simpa using none
  refine ⟨k,fun i => ?_⟩
  split_ifs with z
  · rw [z,add_zero];exact (mid k).mpr rfl
  · have nt : t (k+i)≠2 := fun e => z (add_left_cancel (show k+i=k+0 by rw [add_zero];exact (mid _).mp e))
    have nw := absent (k+i)
    exact (by decide : ∀ a b t : Fin 3,a≠b → a≠2 → b≠2 → t≠b → t≠2 → t=a) v w _ vw v2 w2 nw nt

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro small large V Q G _ _ _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds old tri
  classical
  let R {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5) (w : Fin n → Fin 3) := ∀ i,
    (if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then 0 else 1) else 2)=w i ∧ a i≠b i ∧
    (p (q i)=false → a i=0 ∨ b i=0) ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))
  let S (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,1,1] ∧ (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
  let F (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![1,0,0,0,0] ∧ (q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j)
  have ss : ∀ x i,S x i → p x=true ∧ (∀ j,S x j → i=j) ∧ (∀ j,¬F x j) ∧
      ∀ q a b,R q a b ![0,0,0] → ∀ k,q k≠x := small V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  obtain ⟨M,mp,mu,mc,room,hit⟩ := large V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  have oldF {x : Q} {i : Fin 5} (h : old x i) : F x i := by
    obtain ⟨q,a,b,w,marked⟩ := h
    refine ⟨q,a,b,fun k => ⟨?_,(w k).2.1,by simp [(w k).1],(w k).2.2.1⟩,marked⟩
    rw [if_pos (w k).1]
    have form := (by decide : ∀ k : Fin 5,(if k≠0 then (0 : Fin 3) else 1)=![1,0,0,0,0] k) k
    by_cases z : k=0
    · have h := mt (w k).2.2.2.mpr (not_not_intro z)
      simpa only [if_neg h] using (show (1 : Fin 3)=![1,0,0,0,0] k by simpa only [if_neg (not_not_intro z)] using form)
    · rw [if_pos ((w k).2.2.2.mp z)];simpa only [if_pos z] using form
  have tr {q : Fin 3 ↪ Q} {a b} (h : tri q a b) : R q a b ![0,0,0] := by
    intro k;refine ⟨?_,(h k).2.1,by simp [(h k).1],(h k).2.2.2⟩
    rw [if_pos (h k).1,if_pos (h k).2.2.1]
    exact (by decide : ∀ k : Fin 3,(0 : Fin 3)=![0,0,0] k) k
  refine ⟨fun x i => S x i ∨ M x i,fun x i h => h.elim (fun e => (ss x i e).1) (mp x i),?_,?_,?_,?_⟩
  · intro x i j a b;rcases a with a|a <;> rcases b with b|b
    exacts [(ss x i a).2.1 j b,(mc x j i b (.inl a)).symm,mc x i j a (.inl b),mu x i j a b]
  · intro x i j h e;rcases h with h|h
    exacts [((ss x i h).2.2.1 j (oldF e)).elim,mc x i j h (.inr (oldF e))]
  · intro q a b h
    obtain ⟨i,j,ne,fresh⟩ := room q a b (tr h)
    have safe (u : Fin 3) (k : Fin 5) : ¬S (q u) k := fun e => (ss _ _ e).2.2.2 q a b (tr h) u rfl
    refine ⟨i,j,ne,fun k => ⟨⟨fun e => e.elim (safe i k) (fresh k).1.1,fun e => (fresh k).1.2 (oldF e)⟩,
      ⟨fun e => e.elim (safe j k) (fresh k).2.1,fun e => (fresh k).2.2 (oldF e)⟩⟩⟩
  intro m q a b ne wire reg
  let t (i : Fin (m+1)) := if p (q i) then (if b i-a i=1 ∨ b i-a i=4 then (0 : Fin 3) else 1) else 2
  let n (j : Fin 3) := (Finset.univ.filter (fun i => t i=j)).card
  change ((n 0,n 1,n 2)=(0,2,1) ∨ (n 0,n 1,n 2)=(4,0,1)) → _
  have size : n 0+n 1+n 2=m+1 := OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1.three_counts t
  let rotate (k : Fin (m+1)) : Fin (m+1) ↪ Q := ⟨fun i => q (k+i),fun _ _ h => add_left_cancel (q.injective h)⟩
  have read (k : Fin (m+1)) (w : Fin (m+1) → Fin 3) (eq : ∀ i,t (k+i)=w i) :
      R (rotate k) (fun i => a (k+i)) (fun i => b (k+i)) w := by
    intro i;refine ⟨eq i,ne _,reg _,?_⟩
    change G.Adj (f (q (k+i)) _) (f (q (k+(i+1))) (a (k+(i+1))))
    simpa only [add_assoc] using (wire (k+i)).2
  rintro (bb|big)
  · have ⟨c0,c1,c2⟩ : n 0=0 ∧ n 1=2 ∧ n 2=1 := by simpa using bb
    obtain rfl : m=2 := by omega
    obtain ⟨k,eq⟩ := center_word t 1 0 (by decide) (by decide) (by decide) c0 c2
    have rd := read k ![2,1,1] (fun i => (eq i).trans ((by decide : ∀ i : Fin 3,(if i=0 then (2:Fin 3) else 1)=![2,1,1] i) i))
    exact ⟨k+1,.inl ⟨_,_,_,rd,.inl ⟨rfl,rfl⟩⟩⟩
  · have ⟨c0,c1,c2⟩ : n 0=4 ∧ n 1=0 ∧ n 2=1 := by simpa using big
    obtain rfl : m=4 := by omega
    obtain ⟨k,eq⟩ := center_word t 0 1 (by decide) (by decide) (by decide) c1 c2
    have rd := read k ![2,0,0,0,0] (fun i => (eq i).trans ((by decide : ∀ i : Fin 5,(if i=0 then (2:Fin 3) else 0)=![2,0,0,0,0] i) i))
    obtain ⟨i,h⟩ := hit _ _ _ rd
    exact ⟨k+i,.inr h⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1
