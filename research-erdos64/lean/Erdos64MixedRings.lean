import Erdos64MixedSpectrum
import Erdos64HexagonFactor

/-! Independent paths inside disjoint pieces lift to cycles in an arbitrary simple graph. -/
namespace Erdos64MixedRings
open SimpleGraph Finset Erdos64MixedSpectrum

inductive Turn where
  | adjacent | distant | central
  deriving DecidableEq

open Turn

def Turn.cost : Turn → ℕ → Prop
  | .adjacent,n => n=2 ∨ n=5
  | .distant,n => n=3 ∨ n=4
  | .central,n => n=3 ∨ n=4 ∨ n=6 ∨ n=7

def count {I : Type*} [Fintype I] (turn : I → Turn) (t : Turn) :=
  (Finset.univ.filter (fun i => turn i=t)).card

/-- The three-edge and one-edge choices are independent even when they
are made in the same central turn. -/
theorem weights {I : Type*} [Fintype I] (turn : I → Turn) {n : ℕ}
    (h : Attain (count turn adjacent) (count turn distant) (count turn central) n) :
    ∃ f : I → ℕ, (∀ i,(turn i).cost (f i)) ∧ ∑ i, f i=n := by
  classical
  let A := univ.filter (fun i => turn i=adjacent)
  let B := univ.filter (fun i => turn i=distant)
  let D := univ.filter (fun i => turn i=central)
  have disA : Disjoint A D := Finset.disjoint_left.mpr (by
    intro i ha hd; simp [A,D] at ha hd;grind)
  have disB : Disjoint B D := Finset.disjoint_left.mpr (by
    intro i hb hd; simp [B,D] at hb hd;grind)
  obtain ⟨x,hx,y,hy,sum⟩ := h
  change x ≤ A.card+D.card at hx
  change y ≤ B.card+D.card at hy
  rw [←card_union_of_disjoint disA] at hx
  rw [←card_union_of_disjoint disB] at hy
  obtain ⟨X,subX,sizeX⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨Y,subY,sizeY⟩ := Finset.exists_subset_card_eq hy
  let unit (S : Finset I) (i : I) : ℕ := if i∈S then 1 else 0
  have total (S : Finset I) : ∑ i, unit S i=S.card := by simp [unit]
  let f (i : I) := 2*unit A i+3*unit B i+3*unit D i+3*unit X i+unit Y i
  refine ⟨f,?_,?_⟩
  · intro i
    have sx : i∈X → turn i=adjacent ∨ turn i=central := by
      intro ix; simpa [A,D] using subX ix
    have sy : i∈Y → turn i=distant ∨ turn i=central := by
      intro iy; simpa [B,D] using subY iy
    cases e : turn i <;> by_cases ix : i∈X <;> by_cases iy : i∈Y <;>
      simp_all [f,A,B,D,unit,Turn.cost]
  · simp only [f,sum_add_distrib,←mul_sum,total,sizeX,sizeY]
    exact sum

structure Ring {V : Type*} (G : SimpleGraph V) (n : ℕ) [NeZero n] where
  piece : Fin n → Set V
  entry : Fin n → V
  exit : Fin n → V
  apart : ∀ i j, i≠j → Disjoint (piece i) (piece j)
  link : ∀ i,G.Adj (exit i) (entry (i+1))

def InPiece {V : Type*} (G : SimpleGraph V) (S : Set V) (x y : V) (k : ℕ) :=
  ∃ l : List V, l.length=k ∧ l.Nodup ∧ l.IsChain G.Adj ∧
    l.head?=some x ∧ l.getLast?=some y ∧ ∀ v∈l,v∈S

def Ring.path {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (R : Ring G n) (i : Fin n) (k : ℕ) := InPiece G (R.piece i) (R.entry i) (R.exit i) k

theorem Ring.lift {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n] (R : Ring G n)
    (f : Fin n → ℕ) (paths : ∀ i,R.path i (f i)) {k : ℕ} (sum : ∑ i,f i=k) (large : 3 ≤ k) :
    cycleGraph k ⊑ G := by
  classical
  choose l len nd edges first last inside using paths
  have live (i) : l i≠[] := by intro eq;have h:=first i;simp [eq] at h
  have size : ∑ i, (l i).length = k := by simpa only [len] using sum
  rw [←size]
  apply Erdos64HexagonFactor.glue_blocks G l live nd edges
  · intro i j ne v hv hw
    exact Set.disjoint_left.mp (R.apart i j ne) (inside i v hv) (inside j v hw)
  · intro i
    have h (j) : (l j).head (live j)=R.entry j := by
      simpa only [List.head?_eq_some_head (live j),Option.some.injEq] using first j
    have t (j) : (l j).getLast (live j)=R.exit j := by
      simpa only [List.getLast?_eq_some_getLast (live j),Option.some.injEq] using last j
    rw [t,h]; exact R.link i
  · rwa [size]

private theorem power_size {k : ℕ} (hk : 2 ≤ k) : 3 ≤ 2^k :=
  le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)

/-- A ring whose closing piece is a pentagon. The counts include the closing turn. -/
theorem pentagon_closing_ring {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (R : Ring G n) (turn : Fin n → Turn) (routes : ∀ i k, (turn i).cost k → R.path i k)
    (a b d : ℕ) (counts : count turn adjacent=a ∧ count turn distant=b ∧ count turn central=d)
    (pent : 1 ≤ a+b) (length : 2 ≤ a+b+d) (clockLo : (a+b-1)/4 ≤ b) (clockHi : b ≤ (a+b+2)/4+1)
    (pure : d=0 → a+b≠3 ∧ a+b≠5) (triangle : ¬(a=0 ∧ b=2 ∧ d=1))
    (five : ¬(a=4 ∧ b=0 ∧ d=1)) : ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨rfl,rfl,rfl⟩ := counts
  obtain ⟨k,hk,hit⟩ := pentagon_closing pent length clockLo clockHi pure triangle five
  obtain ⟨f,ok,sum⟩ := weights turn hit
  exact ⟨k,hk,R.lift f (fun i => routes i _ (ok i)) sum (power_size hk)⟩

/-- A ring with an exceptional dyad at its closing position. -/
theorem dyad_closing_ring {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (R : Ring G (m+1)) (turn : Fin m → Turn) (C : ClosingDyad)
    (routes : ∀ i k,(turn i).cost k → R.path i.succ k) (close : ∀ k,C.cost k → R.path 0 k)
    (a b d : ℕ) (counts : count turn adjacent=a ∧ count turn distant=b ∧ count turn central=d)
    (length : 1 ≤ a+b+d) (doubleLink : a+b+d=1 → d=1)
    (clockLo : (a+b)/4 ≤ b) (clockHi : b ≤ (a+b+3)/4)
    (four : ¬(C = .samePole ∧ a=3 ∧ b=0 ∧ d=0)) :
    ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨rfl,rfl,rfl⟩ := counts
  obtain ⟨k,hk,c,hc,l,hit,size⟩ := dyad_closing C length doubleLink clockLo clockHi four
  obtain ⟨f,ok,sum⟩ := weights turn hit
  refine ⟨k,hk,R.lift (Fin.cons c f) (Fin.cases (close _ hc) (fun i => routes i _ (ok i))) ?_ (power_size hk)⟩
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum,Nat.add_comm] using size

end Erdos64MixedRings
