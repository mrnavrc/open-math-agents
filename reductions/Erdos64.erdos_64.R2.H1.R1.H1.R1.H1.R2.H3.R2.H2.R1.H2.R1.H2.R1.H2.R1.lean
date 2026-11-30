import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Mark each four-pentagon chain at its first wire from the theta midpoint. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1
open SimpleGraph

/-- The midpoint edge and the four ordinary turns fix the marked pentagon wire at each theta piece. -/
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
    let T (d x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
      (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
    ∀ d x i j,T d x i → T d x j → i=j

/-- Different theta pieces have no common marked pentagon on their ordinary four-pentagon rings. -/
def H2 : Prop :=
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
    let T (d x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
      (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
    ∀ d e x i j,d≠e → T d x i → ¬T e x j

/-- The selected wires avoid every marked pentagon of a mixed triangle. -/
def H3 : Prop :=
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
    let T (d x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
      (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
    ∀ d x i j,T d x i → ¬S x j

/-- The selected wires avoid all opposite marks and leave two free pentagons in each ordinary triangle. -/
def H4 : Prop :=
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
    let F (x : Q) (j : Fin 5) := ∃ q a b,R q a b ![1,0,0,0,0] ∧ (q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j)
    let T (d x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
      (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
    (∀ d x i j,T d x i → ¬F x j) ∧
      ∀ q a b,R q a b ![0,0,0] → ∃ i j,i≠j ∧ ∀ k,
      ((∀ d,¬T d (q i) k) ∧ ¬F (q i) k) ∧ ((∀ d,¬T d (q j) k) ∧ ¬F (q j) k)

theorem neighbor_reverse (i j : Fin 5) : (i-j=1 ∨ i-j=4) ↔ (j-i=1 ∨ j-i=4) := by
  have neg : i-j= -(j-i) := by abel
  rw [neg];generalize j-i=t
  constructor <;> intro h
  · rcases h with h|h <;> have e := congrArg Neg.neg h <;> simp only [neg_neg] at e <;> rw [e] <;> decide
  · rcases h with rfl|rfl <;> decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro single disjoint outside room V Q G _ _ _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds R S F
  classical
  let T (d x : Q) (j : Fin 5) := ∃ q a b,R q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
      (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)
  have uniq : ∀ d x i j,T d x i → T d x j → i=j := single V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  have sep : ∀ d e x i j,d≠e → T d x i → ¬T e x j := disjoint V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  have avoid : ∀ d x i j,T d x i → ¬S x j := outside V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  obtain ⟨avoidF,space⟩ := room V Q G cubic no4 no8 no16 no32 p f s cover apart ps ds
  have first {q : Fin 5 ↪ Q} {a b : Fin 5 → Fin 5} (w : R q a b ![2,0,0,0,0]) {k : Fin 5} (kn : k≠0) : p (q k)=true := by
    have e := (w k).1
    have z := (by decide : ∀ k : Fin 5,k≠0 → (![2,0,0,0,0] : Fin 5 → Fin 3) k=0) k kn
    rw [z] at e
    cases t : p (q k);simp [t] at e;rfl
  refine ⟨fun x i => ∃ d,T d x i,?_,?_,?_,?_,?_⟩
  · rintro x i ⟨d,q,a,b,w,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> apply first w <;> decide
  · rintro x i j ⟨d,h⟩ ⟨e,g⟩
    by_cases eq : d=e
    · exact uniq _ _ _ _ h (eq ▸ g)
    · exact (sep _ _ _ _ _ eq h g).elim
  · rintro x i j ⟨d,h⟩ (g|g);exacts [(avoid _ _ _ _ h g).elim,(avoidF _ _ _ _ h g).elim]
  · intro q a b w
    obtain ⟨i,j,ne,h⟩ := space q a b w
    exact ⟨i,j,ne,fun k => ⟨⟨fun ⟨d,m⟩ => (h k).1.1 d m,(h k).1.2⟩,⟨fun ⟨d,m⟩ => (h k).2.1 d m,(h k).2.2⟩⟩⟩
  intro q a b w
  have pd : p (q 0)=false := by
    have e := (w 0).1
    change (if p (q 0) then (if b 0-a 0=1 ∨ b 0-a 0=4 then (0 : Fin 3) else 1) else 2)=2 at e
    cases z : p (q 0)
    · rfl
    · simp [z] at e;split at e <;> contradiction
  rcases (w 0).2.2.1 pd with en|ex
  · let rev : Fin 5 ↪ Q := ⟨fun i => q (-i),fun _ _ h => neg_injective (q.injective h)⟩
    let A (i : Fin 5) := b (-i)
    let B (i : Fin 5) := a (-i)
    have rwrd : R rev A B ![2,0,0,0,0] := by
      intro i
      have h := w (-i)
      have same := (by decide : ∀ i : Fin 5,(![2,0,0,0,0] : Fin 5 → Fin 3) (-i)=![2,0,0,0,0] i) i
      refine ⟨?_,Ne.symm h.2.1,fun v => (h.2.2.1 v).symm,?_⟩
      · change (if p (q (-i)) then (if a (-i)-b (-i)=1 ∨ a (-i)-b (-i)=4 then (0 : Fin 3) else 1) else 2)=_
        simp only [neighbor_reverse (a (-i)) (b (-i))]
        exact h.1.trans same
      · have edge := (w (-(i+1))).2.2.2.symm
        have shift : -(i+1)+1=-i := by abel
        rw [shift] at edge;exact edge
    exact ⟨3,q 0,rev,A,B,rwrd,by change a (-0)=0;simpa using en,by change q (-0)=q 0;simp,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨1,q 0,q,a,b,w,ex,rfl,.inl ⟨rfl,rfl⟩⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1
