import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Power-of-two cycles in pentagon-covered cubic graphs

`Erdos64PentagonCovered.power_of_two_cycle` proves that every finite nonempty
cubic simple graph in which every vertex lies on a pentagon contains a simple
cycle of length `2 ^ k` for some `k ≥ 2`. The construction and the matching
argument below are self-contained over Mathlib.
-/

namespace Erdos64HexagonFactor
open SimpleGraph Finset Function

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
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

/-- Join pairwise vertex-disjoint paths around a cycle of blocks. The length
is the sum of the block vertex counts, including singleton closing blocks. -/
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

end Erdos64HexagonFactor

namespace Erdos64DyadFactor
open SimpleGraph Function Finset Erdos64HexagonFactor

inductive Node where
  | mid
  | pole (endBit : Bool)
  | side (wing endBit : Bool)
  deriving DecidableEq

open Node
abbrev Port := Option (Bool × Bool)

def port : Port → Node
  | none => mid
  | some (w,b) => side w b

/-- The two poles are joined by one two-edge arm and two three-edge arms. -/
def Edge : Node → Node → Prop
  | mid,pole _ | pole _,mid => True
  | pole a,side _ b | side _ b,pole a => a=b
  | side w a,side z b => w=z ∧ a≠b
  | _,_ => False

/-- Count the vertices of the internal path. This accounts for the edge
to the next piece when the paths are joined around a cycle. -/
def Route (a b : Port) (n : ℕ) :=
  ∃ l : List Node, l.length=n ∧ l.Nodup ∧ l.IsChain Edge ∧
    l.head?=some (port a) ∧ l.getLast?=some (port b)

def Regular (a b : Port) := a=none ∧ b≠none ∨ b=none ∧ a≠none

end Erdos64DyadFactor

namespace Erdos64MixedSpectrum

/-- a adjacent pentagon turns, b nonadjacent pentagon turns, d central dyad turns. -/
def lo (a b d : ℕ) := 2*a + 3*b + 3*d
def hi (a b d : ℕ) := 5*a + 4*b + 7*d

def Attain (a b d n : ℕ) : Prop :=
  ∃ x ≤ a+d, ∃ y ≤ b+d, lo a b d + 3*x + y = n

def Fits (a b d n : ℕ) : Prop :=
  lo a b d ≤ n ∧ n ≤ hi a b d ∧ (2 ≤ b+d ∨ (n-lo a b d)%3 ≤ b+d)

theorem realize {a b d n : ℕ} (fit : Fits a b d n) : Attain a b d n := by
  obtain ⟨lower,upper,unit⟩ := fit
  let z := n-lo a b d
  let x := min (a+d) (z/3)
  refine ⟨x,min_le_left ..,z-3*x,?_,?_⟩ <;>
    dsimp [x,z,lo,hi] at * <;> omega

private theorem dyadic_interval (l u : ℕ) (hl : 4 ≤ l) (wide : 2*l ≤ u) :
    ∃ k : ℕ,2 ≤ k ∧ l ≤ 2^k ∧ 2^k ≤ u := by
  let k := (l-1).log2
  have nz : l-1 ≠ 0 := by omega
  have lower : 2^k ≤ l-1 := (Nat.le_log2 nz).mp le_rfl
  have upper : l-1 < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have one : 1 ≤ k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  exact ⟨k+1,by omega,by omega,by rw [pow_succ]; omega⟩

/-- The clock ignores dyads. The closing pentagon, if present, can add
one distance-two turn to the scheduled count. -/
theorem clock_bounds (start p : ℕ) :
    p/4 ≤ (start+p)/4-start/4 ∧ (start+p)/4-start/4 ≤ (p+3)/4 := by omega

/-- The two obstructions with a pentagon as closing piece have exactly one dyad. -/
theorem pentagon_closing {a b d : ℕ} (pent : 1 ≤ a+b) (length : 2 ≤ a+b+d)
    (clockLo : (a+b-1)/4 ≤ b) (clockHi : b ≤ (a+b+2)/4+1)
    (pure : d=0 → a+b≠3 ∧ a+b≠5)
    (triangle : ¬(a=0 ∧ b=2 ∧ d=1)) (five : ¬(a=4 ∧ b=0 ∧ d=1)) :
    ∃ k : ℕ,2 ≤ k ∧ Attain a b d (2^k) := by
  by_cases wide : 2*lo a b d ≤ hi a b d ∧ 2 ≤ b+d
  · obtain ⟨k,hk,l,u⟩ := dyadic_interval _ _ (by dsimp [lo];omega) wide.1
    exact ⟨k,hk,realize ⟨l,u,.inl wide.2⟩⟩
  have near : Fits a b d 4 ∨ Fits a b d 8 ∨ Fits a b d 16 ∨
      Fits a b d 32 ∨ Fits a b d 64 := by
    dsimp [Fits,lo,hi] at *
    by_cases dense : 2 ≤ b+d
    · simp only [dense,true_or,and_true] at *
      omega
    · have small : b=0 ∨ b=1 := by omega
      have dw : d=0 ∨ d=1 := by omega
      rcases small with rfl|rfl <;> rcases dw with rfl|rfl <;> simp_all <;> omega
  rcases near with h|h|h|h|h
  exacts [⟨2,by decide,realize h⟩,⟨3,by decide,realize h⟩,⟨4,by decide,realize h⟩,
    ⟨5,by decide,realize h⟩,⟨6,by decide,realize h⟩]

inductive ClosingDyad where
  | middle | sameArm | samePole | diagonal
  deriving DecidableEq

/-- Contributions with explicit routes in the two arms and the central path. -/
def ClosingDyad.cost : ClosingDyad → ℕ → Prop
  | .middle,n => n=3 ∨ n=4 ∨ n=6 ∨ n=7
  | .sameArm,n => n=2 ∨ n=5 ∨ n=6
  | .samePole,n => n=3 ∨ n=5 ∨ n=6
  | .diagonal,n => n=4 ∨ n=5 ∨ n=7

private theorem closing_ends (C : ClosingDyad) : ∃ s t : ℕ,
    2 ≤ s ∧ s ≤ 4 ∧ C.cost s ∧ 6 ≤ t ∧ t ≤ 7 ∧ C.cost t := by
  cases C
  exacts [⟨3,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr (Or.inl rfl))⟩,
    ⟨2,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩,
    ⟨3,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩,
    ⟨4,7,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩]

def ShiftFits (a b d n c : ℕ) : Prop := c ≤ n ∧ Fits a b d (n-c)

theorem shift_realize {a b d n c : ℕ} (h : ShiftFits a b d n c) :
    ∃ l, Attain a b d l ∧ l+c=n := ⟨_,realize h.2,by have := h.1;omega⟩

private theorem glued_interval {a b d n : ℕ} (C : ClosingDyad) (dense : 2 ≤ b+d)
    (width : lo a b d + 4 ≤ hi a b d) (lower : lo a b d+4 ≤ n) (upper : n ≤ hi a b d+6) :
    ∃ c,C.cost c ∧ ShiftFits a b d n c := by
  obtain ⟨s,t,sl,sh,cs,tl,th,ct⟩ := closing_ends C
  by_cases left : n ≤ hi a b d+s
  · exact ⟨s,cs,by omega,by omega,by omega,.inl dense⟩
  · exact ⟨t,ct,by omega,by omega,by omega,.inl dense⟩

private def CanClose (a b d : ℕ) (C : ClosingDyad) (n : ℕ) : Prop :=
  ∃ c, C.cost c ∧ ShiftFits a b d n c

/-- For dense turns, the five candidate powers handle only the end of
the interval before its upper endpoint reaches twice its lower endpoint. -/
private theorem dense_closing {a b d : ℕ} (C : ClosingDyad) (dense : 2 ≤ b+d)
    (length : 5 ≤ a+b+d) (clockHi : b ≤ (a+b+3)/4) :
    ∃ k : ℕ,2 ≤ k ∧ CanClose a b d C (2^k) := by
  have wid : lo a b d+4 ≤ hi a b d := by dsimp [lo,hi];omega
  by_cases twice : 2*(lo a b d+4) ≤ hi a b d+6
  · obtain ⟨k,hk,l,u⟩ := dyadic_interval _ _ (by omega) twice
    exact ⟨k,hk,glued_interval C dense wid l u⟩
  have windows : (lo a b d+4 ≤ 16 ∧ 16 ≤ hi a b d+6) ∨
      (lo a b d+4 ≤ 32 ∧ 32 ≤ hi a b d+6) ∨
      (lo a b d+4 ≤ 64 ∧ 64 ≤ hi a b d+6) := by dsimp [lo,hi] at *;omega
  rcases windows with h|h|h
  exacts [⟨4,by decide,glued_interval C dense wid h.1 h.2⟩,
    ⟨5,by decide,glued_interval C dense wid h.1 h.2⟩,
    ⟨6,by decide,glued_interval C dense wid h.1 h.2⟩]

set_option maxHeartbeats 800000 in
/-- All remaining numerical cases use the displayed representative routes.
The only obstruction with a dyad closing the return is its same-pole
turn together with three adjacent-port pentagon turns. -/
theorem dyad_closing {a b d : ℕ} (C : ClosingDyad)
    (length : 1 ≤ a+b+d) (doubleLink : a+b+d=1 → d=1)
    (clockLo : (a+b)/4 ≤ b) (clockHi : b ≤ (a+b+3)/4)
    (four : ¬(C = .samePole ∧ a=3 ∧ b=0 ∧ d=0)) :
    ∃ k : ℕ,2 ≤ k ∧ ∃ c,C.cost c ∧ ∃ l,Attain a b d l ∧ l+c=2^k := by
  suffices result : ∃ k : ℕ,2 ≤ k ∧ CanClose a b d C (2^k) by
    obtain ⟨k,hk,c,hc,h⟩ := result
    exact ⟨k,hk,c,hc,shift_realize h⟩
  by_cases big : 5 ≤ a+b+d ∧ 2 ≤ b+d
  · exact dense_closing C big.2 big.1 clockHi
  have powers : CanClose a b d C 8 ∨ CanClose a b d C 16 ∨ CanClose a b d C 32 := by
    by_contra! none
    have no {c : ℕ} (hc : C.cost c) : ¬ShiftFits a b d 8 c ∧ ¬ShiftFits a b d 16 c ∧
        ¬ShiftFits a b d 32 c :=
      ⟨fun h => none.1 ⟨_,hc,h⟩,fun h => none.2.1 ⟨_,hc,h⟩,fun h => none.2.2 ⟨_,hc,h⟩⟩
    have valid {c : ℕ} (hc : C.cost c) : ¬Fits a b d (8-c) ∧ ¬Fits a b d (16-c) ∧
        ¬Fits a b d (32-c) := by
      have bound : c ≤ 7 := by cases C <;> simp [ClosingDyad.cost] at hc <;> omega
      exact ⟨fun h => (no hc).1 ⟨by omega,h⟩,fun h => (no hc).2.1 ⟨by omega,h⟩,
        fun h => (no hc).2.2 ⟨by omega,h⟩⟩
    have short : a+b+d ≤ 4 ∨ b+d ≤ 1 := by omega
    have bounds : a ≤ 7 ∧ b ≤ 1+2 ∧ d ≤ 4 := by omega
    cases C with
    | middle =>
      have h3 := valid (c:=3) (Or.inl rfl)
      have h4 := valid (c:=4) (Or.inr (Or.inl rfl))
      have h6 := valid (c:=6) (Or.inr (Or.inr (Or.inl rfl)))
      have h7 := valid (c:=7) (Or.inr (Or.inr (Or.inr rfl)))
      dsimp [Fits,lo,hi] at h3 h4 h6 h7
      by_cases units : 2 ≤ b+d
      · simp only [units,true_or,and_true] at h3 h4 h6 h7;omega
      · have cut : b=0 ∨ b=1 := by omega
        have de : d=0 ∨ d=1 := by omega
        rcases cut with rfl|rfl <;> rcases de with rfl|rfl <;> simp_all <;> omega
    | sameArm =>
      have h2 := valid (c:=2) (Or.inl rfl)
      have h5 := valid (c:=5) (Or.inr (Or.inl rfl))
      have h6 := valid (c:=6) (Or.inr (Or.inr rfl))
      dsimp [Fits,lo,hi] at h2 h5 h6
      by_cases units : 2 ≤ b+d
      · simp only [units,true_or,and_true] at h2 h5 h6;omega
      · have cut : b=0 ∨ b=1 := by omega
        have de : d=0 ∨ d=1 := by omega
        rcases cut with rfl|rfl <;> rcases de with rfl|rfl <;> simp_all <;> first | omega | (by_cases eq : a=2 <;> omega)
    | samePole =>
      have h3 := valid (c:=3) (Or.inl rfl)
      have h5 := valid (c:=5) (Or.inr (Or.inl rfl))
      have h6 := valid (c:=6) (Or.inr (Or.inr rfl))
      dsimp [Fits,lo,hi] at h3 h5 h6
      have ex : ¬(a=3 ∧ b=0 ∧ d=0) := fun h => four ⟨rfl,h⟩
      by_cases units : 2 ≤ b+d
      · simp only [units,true_or,and_true] at h3 h5 h6;omega
      · have cut : b=0 ∨ b=1 := by omega
        have de : d=0 ∨ d=1 := by omega
        rcases cut with rfl|rfl <;> rcases de with rfl|rfl <;> simp_all <;> omega
    | diagonal =>
      have h4 := valid (c:=4) (Or.inl rfl)
      have h5 := valid (c:=5) (Or.inr (Or.inl rfl))
      have h7 := valid (c:=7) (Or.inr (Or.inr rfl))
      dsimp [Fits,lo,hi] at h4 h5 h7
      by_cases units : 2 ≤ b+d
      · simp only [units,true_or,and_true] at h4 h5 h7;omega
      · have cut : b=0 ∨ b=1 := by omega
        have de : d=0 ∨ d=1 := by omega
        rcases cut with rfl|rfl <;> rcases de with rfl|rfl <;> simp_all <;> omega
  rcases powers with h|h|h
  exacts [⟨3,by decide,h⟩,⟨4,by decide,h⟩,⟨5,by decide,h⟩]


/-- Choosing the third visited pentagon for the first distant turn protects
each endpoint of the initial quotient edge. Before either of these
endpoints at most one pentagon has advanced the clock. -/
theorem opening_phase {earlier : ℕ} (few : earlier ≤ 1) :
    (earlier+1+1)/4 - (earlier+1)/4 = 0 ∧
    (earlier+3+1)/4 - (earlier+1)/4 = 1 := by omega

/-- Each of the three exceptional return signatures really misses every
power of two when only the indicated local routes are used. -/
theorem exceptional_spectra :
    (∀ k : ℕ, ¬Attain 0 2 1 (2^k)) ∧
    (∀ k : ℕ, ¬Attain 4 0 1 (2^k)) ∧
    (∀ k : ℕ, ∀ c, ClosingDyad.samePole.cost c → ¬∃ l, Attain 3 0 0 l ∧ l+c=2^k) := by
  have jump (k : ℕ) : 2^k ≤ 8 ∨ 2^k=16 ∨ 32 ≤ 2^k := by
    by_cases low : k ≤ 3
    · exact .inl (Nat.pow_le_pow_right (by decide : 0<2) low)
    by_cases high : 5 ≤ k
    · exact .inr (.inr (Nat.pow_le_pow_right (by decide : 0<2) high))
    · exact .inr (.inl (by rw [show k=4 by omega]; decide))
  constructor
  · rintro k ⟨x,hx,y,hy,eq⟩
    have h := jump k
    dsimp [lo] at eq; omega
  constructor
  · rintro k ⟨x,hx,y,hy,eq⟩
    have h := jump k
    dsimp [lo] at eq;omega
  · rintro k c hc ⟨l,⟨x,hx,y,hy,eq⟩,size⟩
    have h := jump k
    dsimp [lo,ClosingDyad.cost] at eq hc
    omega


/-- If at most one pentagon has three pentagon neighbors, begin at that
piece. All other pentagons entered from a pentagon can exit to a dyad.
A closed segment with one central dyad then has at most three pentagons. -/
theorem sparse_pentagon_closing {a b d : ℕ} (pent : 1 ≤ a+b) (nonempty : 1 ≤ d)
    (closingOnly : b ≤ 1) (short : d=1 → a+b ≤ 3) :
    ∃ k : ℕ,2 ≤ k ∧ Attain a b d (2^k) := by
  by_cases many : 2 ≤ d
  · have wide : 2*lo a b d ≤ hi a b d := by dsimp [lo,hi];omega
    obtain ⟨k,hk,l,u⟩ := dyadic_interval _ _ (by dsimp [lo];omega) wide
    exact ⟨k,hk,realize ⟨l,u,.inl (by omega)⟩⟩
  · have eq : d=1 := by omega
    have small := short eq
    exact pentagon_closing pent (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem sparse_dyad_closing {a d : ℕ} (C : ClosingDyad) (length : 1 ≤ a+d)
    (doubleLink : a+d=1 → d=1) (runs : a ≤ 2*(d+1)) :
    ∃ k : ℕ,2 ≤ k ∧ ∃ c,C.cost c ∧ ∃ l,Attain a 0 d l ∧ l+c=2^k := by
  by_cases many : 2 ≤ d
  · have wide : 2*(lo a 0 d+4) ≤ hi a 0 d+6 := by dsimp [lo,hi];omega
    obtain ⟨k,hk,l,u⟩ := dyadic_interval _ _ (by omega) wide
    obtain ⟨c,hc,fit⟩ := glued_interval C (by omega : 2 ≤ 0+d)
      (show lo a 0 d+4 ≤ hi a 0 d by dsimp [lo,hi];omega) l u
    exact ⟨k,hk,c,hc,shift_realize fit⟩
  · by_cases last : a=4
    · have one : d=1 := by omega
      subst a;subst d
      have mid : C.cost 4 ∨ C.cost 5 := by cases C <;> simp [ClosingDyad.cost]
      rcases mid with h|h
      · exact ⟨4,by decide,4,h,12,⟨0,by decide,1,by decide,rfl⟩,rfl⟩
      · exact ⟨4,by decide,5,h,11,⟨0,by decide,0,by decide,rfl⟩,rfl⟩
    · exact dyad_closing C (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos64MixedSpectrum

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

namespace Erdos64MixedPieces
open SimpleGraph Erdos64DyadFactor Erdos64DyadFactor.Node Erdos64MixedRings Erdos64MixedSpectrum
variable {V : Type*} {G : SimpleGraph V}

/-- Map any path of local coordinates into a piece of the ambient graph. -/
private theorem map_route {T : Type*} {E : T → T → Prop} {a b : T} {n : ℕ}
    (f : T ↪ V) (edges : ∀ i j,E i j → G.Adj (f i) (f j))
    (h : ∃ l : List T,l.length=n ∧ l.Nodup ∧ l.IsChain E ∧
      l.head?=some a ∧ l.getLast?=some b) :
    InPiece G (Set.range f) (f a) (f b) n := by
  obtain ⟨l,len,nd,chain,first,last⟩ := h
  refine ⟨l.map f,by simpa using len,nd.map f.injective,
    (List.isChain_map _).mpr (chain.imp (fun i j h => edges i j h)),?_,?_,?_⟩
  · simp [first]
  · simp [last]
  · intro x hx
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hx
    exact ⟨i,eq⟩

private theorem edge_symm {a b} (h : Edge a b) : Edge b a := by
  cases a <;> cases b <;> simp_all [Edge,eq_comm]

private theorem backwards {a b n} (r : Route a b n) : Route b a n := by
  obtain ⟨l,len,nd,ed,h,t⟩ := r
  refine ⟨l.reverse,by simpa using len,List.nodup_reverse.mpr nd,?_,by simpa using t,by simpa using h⟩
  exact (List.isChain_reverse.mpr (ed.imp (fun _ _ e => edge_symm e)))

private theorem middle_paths (w b : Bool) :
    Route none (some (w,b)) 3 ∧ Route none (some (w,b)) 4 ∧
    Route none (some (w,b)) 6 ∧ Route none (some (w,b)) 7 := by
  refine ⟨⟨[mid,pole b,side w b],?_⟩,
    ⟨[mid,pole (!b),side w (!b),side w b],?_⟩,
    ⟨[mid,pole (!b),side (!w) (!b),side (!w) b,pole b,side w b],?_⟩,
    ⟨[mid,pole b,side (!w) b,side (!w) (!b),pole (!b),side w (!b),side w b],?_⟩⟩
  all_goals simp [port,Edge]

private theorem regular_paths {a b} (reg : Regular a b) :
    Route a b 3 ∧ Route a b 4 ∧ Route a b 6 ∧ Route a b 7 := by
  rcases reg with ⟨rfl,nb⟩|⟨rfl,na⟩
  · obtain ⟨⟨w,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp nb
    exact middle_paths w b
  · obtain ⟨⟨w,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp na
    obtain ⟨h,j,k,l⟩ := middle_paths w b
    exact ⟨backwards h,backwards j,backwards k,backwards l⟩


/-- A central turn or a pair of peripheral ports of the three inequivalent kinds. -/
def shape : Port → Port → ClosingDyad
  | none,_ | _,none => .middle
  | some (w,i),some (z,j) =>
    if w=z then .sameArm else if i=j then .samePole else .diagonal

theorem dyad_routes {a b : Port} (ne : a≠b) : ∀ n,(shape a b).cost n → Route a b n := by
  by_cases regular : Regular a b
  · have id : shape a b=.middle := by
      rcases regular with ⟨rfl,_⟩|⟨rfl,_⟩
      · rfl
      · cases a <;> rfl
    rw [id]
    obtain ⟨h,j,k,l⟩ := regular_paths regular
    intro n hn
    rcases hn with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨⟨w,i⟩,rfl⟩ : ∃ v, a=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact regular (.inl ⟨rfl,Ne.symm ne⟩))
  obtain ⟨⟨z,j⟩,rfl⟩ : ∃ v, b=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact regular (.inr ⟨rfl,ne⟩))
  by_cases wing : w=z
  · subst z
    have opposite : j=(!i) := by cases i <;> cases j <;> simp_all
    subst j
    simp only [shape]
    intro n h
    rcases h with rfl|rfl|rfl
    · refine ⟨[side w i,side w (!i)],?_⟩; simp [port,Edge]
    · refine ⟨[side w i,pole i,mid,pole (!i),side w (!i)],?_⟩; simp [port,Edge]
    · refine ⟨[side w i,pole i,side (!w) i,side (!w) (!i),pole (!i),side w (!i)],?_⟩; simp [port,Edge]
  · have other : z=(!w) := by cases z <;> cases w <;> simp_all
    subst z
    by_cases same : i=j
    · subst j
      have neq : w≠(!w) := by cases w <;> decide
      simp only [shape,if_neg neq]
      intro n h
      rcases h with rfl|rfl|rfl
      · refine ⟨[side w i,pole i,side (!w) i],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,side w (!i),pole (!i),side (!w) (!i),side (!w) i],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,pole i,mid,pole (!i),side (!w) (!i),side (!w) i],?_⟩; simp [port,Edge]
    · have opposite : j=(!i) := by cases i <;> cases j <;> simp_all
      subst j
      have neq : w≠(!w) := by cases w <;> decide
      have ni : i≠(!i) := by cases i <;> decide
      simp only [shape,if_neg neq,if_neg ni]
      intro n h
      rcases h with rfl|rfl|rfl
      · refine ⟨[side w i,pole i,side (!w) i,side (!w) (!i)],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,pole i,mid,pole (!i),side (!w) (!i)],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,side w (!i),pole (!i),mid,pole i,side (!w) i,side (!w) (!i)],?_⟩
        simp [port,Edge]

theorem dyad_paths (f : Node ↪ V) (edge : ∀ i j, Edge i j → G.Adj (f i) (f j))
    (a b : Port) (ne : a≠b) (n : ℕ) (cost : (shape a b).cost n) :
    InPiece G (Set.range f) (f (port a)) (f (port b)) n :=
  map_route f edge (dyad_routes ne n cost)

theorem regular_dyad_paths (f : Node ↪ V) (edge : ∀ i j, Edge i j → G.Adj (f i) (f j))
    (a b : Port) (reg : Regular a b) (n : ℕ) (cost : Turn.central.cost n) :
    InPiece G (Set.range f) (f (port a)) (f (port b)) n := by
  obtain ⟨a1,a2,a3,a4⟩ := regular_paths reg
  apply map_route f edge
  rcases cost with rfl|rfl|rfl|rfl <;> assumption

def pentKind (i j : Fin 5) : Turn := if j-i=1 ∨ j-i=4 then .adjacent else .distant

/-- Rotate the pentagon so that the entry is coordinate zero. In each
direction the two arcs give the two costs for that pair of ports. -/
theorem pentagon_paths (f : Fin 5 ↪ V) (edge : ∀ i,G.Adj (f i) (f (i+1)))
    (i j : Fin 5) (ne : i≠j) (n : ℕ) (hn : (pentKind i j).cost n) :
    InPiece G (Set.range f) (f i) (f j) n := by
  let g : Fin 5 ↪ V := ⟨fun k => f (i+k),fun _ _ h => add_left_cancel (f.injective h)⟩
  have same : Set.range g=Set.range f := by
    ext x;constructor
    · rintro ⟨k,rfl⟩;exact ⟨_,rfl⟩
    · rintro ⟨k,rfl⟩;exact ⟨k-i,congrArg f (by abel)⟩
  have ge (k : Fin 5) : G.Adj (g k) (g (k+1)) := by
    change G.Adj (f (i+k)) (f (i+(k+1)))
    simpa only [add_assoc] using edge (i+k)
  have start : g 0=f i := congrArg f (add_zero _)
  have stop : g (j-i)=f j := congrArg f (by abel)
  rw [←same,←start,←stop]
  have graph (x y : Fin 5) (h : y=x+1 ∨ x=y+1) : G.Adj (g x) (g y) := by
    rcases h with rfl|rfl
    · exact ge _
    · exact (ge _).symm
  apply map_route g graph
  have nz : j-i≠0 := sub_ne_zero.mpr ne.symm
  unfold pentKind at hn
  generalize j-i=k at hn nz ⊢
  fin_cases k
  · exact (nz rfl).elim
  · change Turn.adjacent.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,1],by decide⟩
    · exact ⟨[0,4,3,2,1],by decide⟩
  · change Turn.distant.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,1,2],by decide⟩
    · exact ⟨[0,4,3,2],by decide⟩
  · change Turn.distant.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,4,3],by decide⟩
    · exact ⟨[0,1,2,3],by decide⟩
  · change Turn.adjacent.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,4],by decide⟩
    · exact ⟨[0,1,2,3,4],by decide⟩

end Erdos64MixedPieces

namespace Erdos64MixedLocal
open SimpleGraph Erdos64MixedSpectrum Erdos64MixedRings Erdos64MixedPieces

theorem closing_four_five (C : ClosingDyad) : C.cost 4 ∨ C.cost 5 := by
  cases C <;> simp [ClosingDyad.cost]

theorem two_pentagons {a b : Turn} (pa : a=.adjacent ∨ a=.distant)
    (pb : b=.adjacent ∨ b=.distant) :
    ∃ i j,a.cost i ∧ b.cost j ∧ (i+j=4 ∨ i+j=8) := by
  rcases pa with rfl|rfl <;> rcases pb with rfl|rfl
  exacts [⟨2,2,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩,
    ⟨5,3,Or.inr rfl,Or.inl rfl,Or.inr rfl⟩,⟨3,5,Or.inl rfl,Or.inr rfl,Or.inr rfl⟩,
    ⟨4,4,Or.inr rfl,Or.inr rfl,Or.inr rfl⟩]

/-- Among three different ports on a pentagon two are nonadjacent. -/
theorem nonadjacent_pair (i j k : Fin 5) (_ij : i≠j) (_ik : i≠k) (jk : j≠k) :
    pentKind i j=.distant ∨ pentKind i k=.distant ∨ pentKind j k=.distant := by
  by_contra! h
  have step (a b : Fin 5) (n : pentKind a b≠.distant) : b-a=1 ∨ b-a=4 := by
    by_contra! bad
    exact n (by simp [pentKind,bad])
  have left := step _ _ h.1
  have right := step _ _ h.2.1
  have cross := step _ _ h.2.2
  have id : (k-j)=(k-i)-(j-i) := by abel
  rcases left with l|l <;> rcases right with r|r
  all_goals rw [l,r] at id
  · exact jk (sub_eq_zero.mp (by simpa using id)).symm
  · rw [id] at cross;revert cross;decide
  · rw [id] at cross;revert cross;decide
  · exact jk (sub_eq_zero.mp (by simpa using id)).symm

theorem distant_makes_eight {cost : ℕ → Prop} (h : cost 4 ∨ cost 5) :
    ∃ i j,Turn.distant.cost i ∧ cost j ∧ i+j=8 := by
  rcases h with h|h
  exacts [⟨4,4,Or.inr rfl,h,rfl⟩,⟨3,5,Or.inl rfl,h,rfl⟩]

/-- A square of isolated pentagons forces an octagon or a 16-cycle for
every choice of its four turns, including an unscheduled closing turn. -/
theorem four_pentagons {a b : ℕ} (four : a+b=4) :
    Attain a b 0 8 ∨ Attain a b 0 16 := by
  by_cases allA : b=0
  · left;apply realize; dsimp [Fits,lo,hi];omega
  · right;apply realize; dsimp [Fits,lo,hi]
    by_cases units : 2 ≤ b
    · omega
    · have one : b=1 := by omega
      have three : a=3 := by omega
      subst a;subst b;decide

/-- Two candidate exits cannot both hit two different forbidden pentagons
which already share another pentagon neighbor. -/
theorem two_targets {Q : Type*} (N : Q → Q → Prop) (pent : Q → Prop)
    (square : ∀ {u v s t},pent u → pent v → pent s → pent t →
      u≠v → N u s → N v s → N u t → N v t → s=t)
    {cur mid s t x y : Q} (pc : pent cur) (pm : pent mid) (ps : pent s) (pt : pent t)
    (apart : cur≠mid) (ms : N mid s) (mt : N mid t)
    (cx : N cur x) (cy : N cur y) (different : pent x → pent y → x≠y) :
    (x≠s ∧ x≠t) ∨ (y≠s ∧ y≠t) := by
  by_contra! bad
  have hx : x=s ∨ x=t := by by_cases h : x=s <;> simp_all
  have hy : y=s ∨ y=t := by by_cases h : y=s <;> simp_all
  have px : pent x := hx.elim (fun e => e ▸ ps) (fun e => e ▸ pt)
  have py : pent y := hy.elim (fun e => e ▸ ps) (fun e => e ▸ pt)
  apply different px py
  exact square pc pm px py apart cx (hx.elim (fun e => e ▸ ms) (fun e => e ▸ mt))
    cy (hy.elim (fun e => e ▸ ms) (fun e => e ▸ mt))

end Erdos64MixedLocal

namespace Erdos64FourPaths
open SimpleGraph Erdos64HexagonFactor
variable {V : Type*} {G : SimpleGraph V} {s t : V}

/-- Internal vertices are ordered from the specified first endpoint. -/
structure FourPath (G : SimpleGraph V) (s t : V) where
  first : V
  middle : V
  last : V
  left : G.Adj s first
  leftMid : G.Adj first middle
  midRight : G.Adj middle last
  right : G.Adj last t
  distinct : [s,first,middle,last,t].Nodup

private theorem equal_coords (p q : FourPath G s t)
    (a : p.first=q.first) (b : p.middle=q.middle) (c : p.last=q.last) : p=q := by
  cases p; cases q; simp_all

def FourPath.reverse (p : FourPath G s t) : FourPath G t s :=
  ⟨p.last,p.middle,p.first,p.right.symm,p.midRight.symm,p.leftMid.symm,p.left.symm,
    by change [s,p.first,p.middle,p.last,t].reverse.Nodup; exact List.nodup_reverse.mpr p.distinct⟩

private theorem unique_middle (no4 : ¬cycleGraph 4 ⊑ G) {a b x y : V}
    (ab : a≠b) (ax : G.Adj a x) (xb : G.Adj x b) (ay : G.Adj a y) (yb : G.Adj y b) : x=y := by
  by_contra xy
  exact no4 (cycle_of_ring G [a,x,b,y] (by simp)
    (by simp [ab,xy,ax.ne,xb.ne,ay.ne,yb.ne.symm]) (by simp [ax,xb,yb.symm]) (by simpa using ay.symm))

theorem determined (no4 : ¬cycleGraph 4 ⊑ G) (p q : FourPath G s t)
    (x : p.first=q.first) (y : p.last=q.last) : p=q := by
  have nd := p.distinct
  have ne : p.first≠p.last := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd; exact nd.2.1.2.1
  apply equal_coords p q x _ y
  exact unique_middle no4 ne p.leftMid p.midRight (x ▸ q.leftMid) (y ▸ q.midRight)

private theorem last_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (p : FourPath G s t) : ¬G.Adj s p.last := by
  intro extra
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.1.2.1 (unique_middle no4 nd.2.1.2.1 p.left.symm extra p.leftMid p.midRight)

/-- Two paths with distinct first edges and distinct last edges would give
an octagon. Triangle-freeness is only needed at the two endpoints. -/
private theorem overlap_of_middle (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (avoidS : ∀ p : FourPath G s t, ¬G.Adj s p.middle)
    (avoidT : ∀ p : FourPath G s t, ¬G.Adj t p.middle)
    (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last := by
  by_contra! sep
  have nd := p.distinct
  have nq := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd nq
  have m : p.middle≠q.middle := by
    intro h
    exact sep.1 (unique_middle no4 nd.1.2.1 p.left p.leftMid q.left (h ▸ q.leftMid))
  have cross (a b : FourPath G s t) : a.first≠b.last :=
    fun h => last_not_neighbor no4 b (h ▸ a.left)
  have leftM (a b : FourPath G s t) : a.first≠b.middle :=
    fun h => avoidS b (h ▸ a.left)
  have lastM (a b : FourPath G s t) : a.last≠b.middle :=
    fun h => avoidT b (h ▸ a.right.symm)
  apply no8 (cycle_of_ring G [s,p.first,p.middle,p.last,t,q.last,q.middle,q.first] (by simp) ?_
    (by simp [p.left,p.leftMid,p.midRight,p.right,q.right.symm,q.midRight.symm,q.leftMid.symm])
    (by simpa using q.left.symm))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
  grind

/-- In a square-free graph all pentagons are induced. -/
private theorem middle_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t)
    (p : FourPath G s t) : ¬G.Adj s p.middle := by
  intro sm
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.2.2.1.2 (unique_middle no4 nd.1.2.2.1 sm p.midRight st p.right.symm)

/-- Two pentagons sharing an edge must share one of its adjacent edges.
There is no degree, girth, bipartition, finiteness or packing hypothesis. -/
theorem pentagon_overlap (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (st : G.Adj s t) (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last :=
  overlap_of_middle no4 no8 (middle_not_neighbor no4 st)
    (fun r => middle_not_neighbor no4 st.symm r.reverse) p q

end Erdos64FourPaths

namespace Erdos64PentagonBlocks
open SimpleGraph Finset Erdos64HexagonFactor
variable {V : Type*} {G : SimpleGraph V}

/-- Vertex zero is the center, 1,2,3 are the ports, and 4,5,6 are the
vertices of the outer triangle, joined to their respective ports. -/
def Cell (G : SimpleGraph V) (v : Fin 7 ↪ V) : Prop :=
  G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2) ∧ G.Adj (v 0) (v 3) ∧
  G.Adj (v 1) (v 4) ∧ G.Adj (v 2) (v 5) ∧ G.Adj (v 3) (v 6) ∧
  G.Adj (v 4) (v 5) ∧ G.Adj (v 5) (v 6) ∧ G.Adj (v 6) (v 4)

end Erdos64PentagonBlocks

namespace Erdos64PentagonClusters
open SimpleGraph Erdos64FourPaths
variable {V : Type*} {G : SimpleGraph V} {s t : V}

def vertices (p : FourPath G s t) : Set V := {s,p.first,p.middle,p.last,t}

/-- Read the same pentagon with the edge from s to its first path vertex
as the closing edge. -/
def shift (st : G.Adj s t) (p : FourPath G s t) : FourPath G s p.first :=
  ⟨t,p.last,p.middle,st,p.right.symm,p.midRight.symm,p.leftMid.symm,by
    have h := p.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind⟩

@[simp] theorem vertices_shift (st : G.Adj s t) (p : FourPath G s t) :
    vertices (shift st p)=vertices p := by ext; simp [vertices,shift]; tauto

@[simp] theorem vertices_reverse (p : FourPath G s t) : vertices p.reverse=vertices p := by
  ext; simp [vertices,FourPath.reverse]; tauto

private theorem three_neighbors [Fintype V] [DecidableRel G.Adj] {s a b c x : V}
    (degree : G.degree s≤3) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (sx : G.Adj s x) :
    x=a ∨ x=b ∨ x=c := by
  classical
  have eq : ({a,b,c} : Finset V) = G.neighborFinset s := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.insert_subset_iff,G.mem_neighborFinset] using And.intro sa (And.intro sb sc)
    · simpa [ab,ac,bc] using degree
  simpa [←eq] using ((G.mem_neighborFinset _ _).mpr sx)

private theorem unique_middle (no4 : ¬cycleGraph 4 ⊑ G) {a b x y : V}
    (ab : a≠b) (ax : G.Adj a x) (xb : G.Adj x b) (ay : G.Adj a y) (yb : G.Adj y b) : x=y := by
  by_contra xy
  exact no4 (Erdos64HexagonFactor.cycle_of_ring G [a,x,b,y] (by simp)
    (by simp [ab,xy,ax.ne,xb.ne,ay.ne,yb.ne.symm]) (by simp [ax,xb,yb.symm]) (by simpa using ay.symm))

/-- The two poles are o,z, with arms o-u-z, o-v-b-z and o-w-c-z. -/
structure Dyad (G : SimpleGraph V) where
  o : V
  u : V
  z : V
  v : V
  b : V
  w : V
  c : V
  ou : G.Adj o u
  uz : G.Adj u z
  ov : G.Adj o v
  vb : G.Adj v b
  bz : G.Adj b z
  ow : G.Adj o w
  wc : G.Adj w c
  cz : G.Adj c z
  separate : [o,u,z,v,b,w,c].Nodup

private theorem shift_cast {z : V} (st : G.Adj s t) (p : FourPath G s t) (h : p.first=z) :
    let q : FourPath G s z := h ▸ shift st p
    q.first=t ∧ q.last=p.middle := by subst z; exact ⟨rfl,rfl⟩

def Dyad.flip (D : Dyad G) : Dyad G :=
  ⟨D.z,D.u,D.o,D.b,D.v,D.c,D.w,D.uz.symm,D.ou.symm,D.bz.symm,D.vb.symm,D.ov.symm,
    D.cz.symm,D.wc.symm,D.ow.symm,by have hn := D.separate; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at hn ⊢; grind⟩

def Dyad.region (D : Dyad G) : Set V := {D.o,D.u,D.z,D.b,D.v}

theorem Dyad.flip_region (D : Dyad G) : D.flip.region=D.region := by
  ext; simp [Dyad.flip,Dyad.region]; tauto

/-- A pentagon through the edge ov is the displayed one unless the
opposite ends b,c of the long arms are joined. -/
theorem pole_edge [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : G.degree D.o≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (p : FourPath G D.o D.v) : vertices p=D.region ∨ G.Adj D.b D.c := by
  have separate := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at separate
  let A : FourPath G D.o D.v := ⟨D.u,D.z,D.b,D.ou,D.uz,D.bz.symm,D.vb.symm,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let B : FourPath G D.o D.u := ⟨D.w,D.c,D.z,D.ow,D.wc,D.cz,D.uz.symm,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let C : FourPath G D.o D.w := ⟨D.u,D.z,D.c,D.ou,D.uz,D.cz.symm,D.wc.symm,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  have pn := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at pn
  rcases three_neighbors cubic (by grind) (by grind) (by grind)
      D.ou D.ov D.ow p.left with h|h|h
  · let q : FourPath G D.o D.u := h ▸ shift D.ov p
    have props : q.first=D.v ∧ q.last=p.middle := shift_cast D.ov p h
    have middle := (pentagon_overlap no4 no8 D.ou q B).resolve_left (by
      change q.first≠D.w; rw [props.1]; grind)
    have eq : p.middle=D.z := props.2.symm.trans middle
    have last : p.last=D.b := unique_middle no4 (by grind : D.z≠D.v)
      (eq ▸ p.midRight) p.right D.bz.symm D.vb.symm
    have same := determined no4 p A h last
    exact .inl (by rw [same]; rfl)
  · exact (pn.2.1.2.2 h).elim
  · have last := (pentagon_overlap no4 no8 D.ov p A).resolve_left (by
      change p.first≠D.u; rw [h]; grind)
    let q : FourPath G D.o D.w := h ▸ shift D.ov p
    have props : q.first=D.v ∧ q.last=p.middle := shift_cast D.ov p h
    have middle := (pentagon_overlap no4 no8 D.ow q C).resolve_left (by
      change q.first≠D.u; rw [props.1]; grind)
    have mid : p.middle=D.c := props.2.symm.trans middle
    have last' : p.last=D.b := last
    exact .inr (by simpa only [mid,last'] using p.midRight.symm)

private def turn {w : V} (st : G.Adj s t) (p : FourPath G s t) (h : p.first=w) : FourPath G w s :=
  (h ▸ shift st p : FourPath G s w).reverse

private theorem turn_vertices {w : V} (st : G.Adj s t) (p : FourPath G s t) (h : p.first=w) :
    vertices (turn st p h)=vertices p := by subst w; simp [turn]

theorem long_edge [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (p : FourPath G D.v D.b) : vertices p=D.region ∨ G.Adj D.b D.c ∨ G.Adj D.v D.w := by
  let P : FourPath G D.v D.b := ⟨D.o,D.u,D.z,D.ov.symm,D.ou,D.uz,D.bz.symm,by
    have h := D.separate
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind⟩
  rcases pentagon_overlap no4 no8 D.vb p P with h|h
  · have eq : p.first=D.o := h
    rcases pole_edge D (cubic _) no4 no8 (turn D.vb p eq) with same|chord
    · exact .inl ((turn_vertices ..).symm.trans same)
    · exact .inr (.inl chord)
  · have eq : p.reverse.first=D.z := h
    rcases pole_edge D.flip (cubic _) no4 no8 (turn D.vb.symm p.reverse eq) with same|chord
    · exact .inl ((vertices_reverse p).symm.trans ((turn_vertices ..).symm.trans (same.trans D.flip_region)))
    · exact .inr (.inr chord)

/-- If neither triangle-closing chord exists, every pentagon containing
the interior vertex v of a long arm has the same vertex set. -/
theorem through_long_arm [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {t : V} (st : G.Adj D.v t) (p : FourPath G D.v t) :
    vertices p=D.region ∨ G.Adj D.b D.c ∨ G.Adj D.v D.w := by
  have atNeighbor {z : V} (r : FourPath G D.v z) (hz : z=D.o ∨ z=D.b) :
      vertices r=D.region ∨ G.Adj D.b D.c ∨ G.Adj D.v D.w := by
    rcases hz with rfl|rfl
    · rcases pole_edge D (cubic _) no4 no8 r.reverse with eq|chord
      · exact .inl ((vertices_reverse r).symm.trans eq)
      · exact .inr (.inl chord)
    · exact long_edge D cubic no4 no8 r
  by_cases atEnd : t=D.o ∨ t=D.b
  · exact atNeighbor p atEnd
  have h := D.separate
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h nd
  have first : p.first=D.o ∨ p.first=D.b := by
    have poss := three_neighbors (cubic _) (by grind) (by grind) (by grind)
      D.ov.symm D.vb st p.left
    grind
  simpa only [vertices_shift] using (atNeighbor (shift st p) first)

def Presented (G : SimpleGraph V) (x : V) (A : Set V) :=
  ∃ t, ∃ p : FourPath G x t, G.Adj x t ∧ vertices p=A

def Dyad.carrier (D : Dyad G) : Set V := {D.o,D.u,D.z,D.v,D.b,D.w,D.c}

theorem Dyad.flip_carrier (D : Dyad G) : D.flip.carrier=D.carrier := by
  ext; simp [Dyad.flip,Dyad.carrier]; tauto

private theorem no_center_edge (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t) (p : FourPath G s t) :
    ¬G.Adj t p.middle := by
  intro h
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.2.1.2.2 (unique_middle no4 nd.1.2.1 p.left p.leftMid st h)

private theorem dyad_of_first (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t)
    (p q : FourPath G s t) (first : p.first=q.first) (distinct : vertices p≠vertices q) :
    ∃ D : Dyad G, s∈D.carrier ∧ t∈D.carrier := by
  have nd := p.distinct
  have nq := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd nq
  have last : p.last≠q.last := fun eq => distinct (congrArg vertices (determined no4 p q first eq))
  have mid : p.middle≠q.middle := by
    intro eq
    exact last (unique_middle no4 nd.2.2.1.2 p.midRight p.right (eq ▸ q.midRight) q.right)
  have cross (a b : FourPath G s t) : a.middle≠b.last :=
    fun eq => no_center_edge no4 st a (eq ▸ b.right.symm)
  let D : Dyad G :=
    ⟨p.first,s,t,p.middle,p.last,q.middle,q.last,p.left.symm,st,p.leftMid,p.midRight,p.right,
      first ▸ q.leftMid,q.midRight,q.right,by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
        grind⟩
  exact ⟨D,by simp [D,Dyad.carrier],by simp [D,Dyad.carrier]⟩

private theorem dyad_of_edge (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (st : G.Adj s t) (p q : FourPath G s t) (distinct : vertices p≠vertices q) :
    ∃ D : Dyad G, s∈D.carrier := by
  rcases pentagon_overlap no4 no8 st p q with first|last
  · obtain ⟨D,h,_⟩ := dyad_of_first no4 st p q first distinct
    exact ⟨D,h⟩
  · obtain ⟨D,_,h⟩ := dyad_of_first no4 st.symm p.reverse q.reverse last (by simpa using distinct)
    exact ⟨D,h⟩

private theorem presented_common_edge [Fintype V] [DecidableRel G.Adj]
    (low : G.degree s≤3) {A B : Set V} (hp : Presented G s A) (hq : Presented G s B) :
    ∃ t, G.Adj s t ∧ ∃ p q : FourPath G s t, vertices p=A ∧ vertices q=B := by
  obtain ⟨t,p,st,rfl⟩ := hp
  obtain ⟨z,q,sz,rfl⟩ := hq
  by_cases tz : t=z
  · subst z; exact ⟨t,st,p,q,rfl,rfl⟩
  by_cases ft : q.first=t
  · exact ⟨t,st,p,ft ▸ shift sz q,rfl,by subst t; exact vertices_shift sz q⟩
  have pn := p.distinct
  have qn := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at pn qn
  have pos := three_neighbors low tz (Ne.symm ft) (Ne.symm qn.2.1.2.2) st sz q.left p.left
  rcases pos.resolve_left pn.2.1.2.2 with eq|eq
  · exact ⟨z,sz,eq ▸ shift st p,q,by subst z; exact vertices_shift st p,rfl⟩
  · have same {a b : V} (e : a=b) (r : FourPath G s a) :
        vertices (e ▸ r : FourPath G s b)=vertices r := by subst b; rfl
    exact ⟨q.first,q.left,eq ▸ shift st p,shift sz q,(same eq _).trans (vertices_shift st p),vertices_shift sz q⟩

/-- Any two distinct pentagons meeting at a subcubic vertex give a dyad
through that vertex once squares and octagons have been excluded. -/
theorem dyad_at [Fintype V] [DecidableRel G.Adj] (s : V) (low : G.degree s≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (two : ∃ A B : Set V, A≠B ∧ Presented G s A ∧ Presented G s B) :
    ∃ D : Dyad G, s∈D.carrier := by
  obtain ⟨A,B,ne,hp,hq⟩ := two
  obtain ⟨t,st,p,q,eq,eq'⟩ := presented_common_edge low hp hq
  exact dyad_of_edge no4 no8 st p q (fun h => ne (eq.symm.trans (h.trans eq')))

/-- Rotate a copy of the five-cycle to start at a specified vertex. -/
theorem present_copy (c : (cycleGraph 5).Copy G) {x : V} (hx : x∈Set.range c) :
    Presented G x (Set.range c) := by
  obtain ⟨i,rfl⟩ := hx
  let f : Fin 5 ↪ V := ⟨fun j => c (i+j),fun _ _ h => add_left_cancel (c.injective h)⟩
  have edge (j : Fin 5) : G.Adj (f j) (f (j+1)) := by
    apply c.toHom.map_adj
    apply cycleGraph_adj.mpr
    right; abel
  let p : FourPath G (f 0) (f 4) := ⟨f 1,f 2,f 3,edge 0,edge 1,edge 2,edge 3,by simp⟩
  have start : f 0=c i := congrArg c (add_zero _)
  rw [←start]
  refine ⟨f 4,p,(edge 4).symm,?_⟩
  ext x
  change x∈({f 0,f 1,f 2,f 3,f 4} : Set V) ↔ x∈Set.range c
  constructor
  · intro hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩
    have eq : f (j-i)=c j := congrArg c (by abel)
    rw [←eq]
    generalize j-i=k
    fin_cases k <;> simp

private def Trapped (G : SimpleGraph V) (S : Set V) (s t : V) :=
  ∀ p : FourPath G s t, vertices p⊆S

private theorem Trapped.symm {S : Set V} (h : Trapped G S s t) : Trapped G S t s :=
  fun p => by simpa using h p.reverse

private theorem trapped_by_pair [Fintype V] [DecidableRel G.Adj] {S : Set V}
    (low : G.degree s≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (st : G.Adj s t)
    (p q : FourPath G s t) (sep : p.first≠q.first) (pin : vertices p⊆S) (qin : vertices q⊆S) :
    Trapped G S s t := by
  intro r
  have nd (w : FourPath G s t) : w.first≠t := by
    have hn := w.distinct; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    exact hn.2.1.2.2
  have same := (pentagon_overlap no4 no8 st p q).resolve_left sep
  rcases (three_neighbors low sep (nd p) (nd q) p.left q.left st r.left) with h|h|h
  · have last := (pentagon_overlap no4 no8 st r q).resolve_left (fun e => sep (h.symm.trans e))
    exact determined no4 r p h (last.trans same.symm) ▸ pin
  · have last := (pentagon_overlap no4 no8 st r p).resolve_left (fun e => sep (e.symm.trans h))
    exact determined no4 r q h (last.trans same) ▸ qin
  · exact (nd r h).elim

private theorem trapped_between_two [Fintype V] [DecidableRel G.Adj] {S : Set V} {a b : V}
    (low : G.degree s≤3) (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b)
    (first : Trapped G S s a) (second : Trapped G S s b) (st : G.Adj s t) (p : FourPath G s t) :
    vertices p⊆S := by
  by_cases ta : t=a
  · subst t; exact first p
  by_cases tb : t=b
  · subst t; exact second p
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  rcases three_neighbors low ab (Ne.symm ta) (Ne.symm tb) sa sb st p.left with h|h|h
  · exact (turn_vertices st p h) ▸ first.symm (turn st p h)
  · exact (turn_vertices st p h) ▸ second.symm (turn st p h)
  · exact (nd.2.1.2.2 h).elim

private theorem trapped_triangle [Fintype V] [DecidableRel G.Adj] {S : Set V} {a b c : V}
    (low : G.degree s≤3) (no4 : ¬cycleGraph 4 ⊑ G) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (link : G.Adj b c)
    (safe : Trapped G S s a) (st : G.Adj s t) (p : FourPath G s t) : vertices p⊆S := by
  by_cases ta : t=a
  · subst t; exact safe p
  by_cases fa : p.first=a
  · exact (turn_vertices st p fa) ▸ safe.symm (turn st p fa)
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have exclude : ¬G.Adj p.first t := by
    intro chord
    exact nd.2.2.1.2 (unique_middle no4 nd.2.1.2.1 p.leftMid p.midRight chord p.right.symm)
  have x := (three_neighbors low ab ac bc sa sb sc st).resolve_left ta
  have y := (three_neighbors low ab ac bc sa sb sc p.left).resolve_left fa
  grind [SimpleGraph.Adj.symm]

/-- An embedded seven-vertex piece contains every pentagon touching it. -/
theorem trapped_cell [Fintype V] [DecidableRel G.Adj] (f : Fin 7 ↪ V) (cell : Erdos64PentagonBlocks.Cell G f)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (x : V) (hx : x∈Set.range f) {A : Set V} (pent : Presented G x A) : A⊆Set.range f := by
  obtain ⟨e01,e02,e03,e14,e25,e36,e45,e56,e64⟩ := cell
  have build {i j a b c d e z : Fin 7} (edge : G.Adj (f i) (f j)) (distinct : a≠d)
      (P : FourPath G (f i) (f j)) (Pcoords : P.first=f a ∧ P.middle=f b ∧ P.last=f c)
      (Q : FourPath G (f i) (f j)) (Qcoords : Q.first=f d ∧ Q.middle=f e ∧ Q.last=f z) :
      Trapped G (Set.range f) (f i) (f j) := by
    refine trapped_by_pair (low _) no4 no8 edge P Q (by rw [Pcoords.1,Qcoords.1]; simpa) ?_ ?_
    · simp [vertices,Pcoords.1,Pcoords.2.1,Pcoords.2.2,Set.insert_subset_iff]
    · simp [vertices,Qcoords.1,Qcoords.2.1,Qcoords.2.2,Set.insert_subset_iff]
  have h01 : Trapped G (Set.range f) (f 0) (f 1) :=
    build (a:=2) (b:=5) (c:=4) (d:=3) (e:=6) (z:=4) e01 (by decide)
      ⟨f 2,f 5,f 4,e02,e25,e45.symm,e14.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 3,f 6,f 4,e03,e36,e64,e14.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h41 : Trapped G (Set.range f) (f 4) (f 1) :=
    build (a:=5) (b:=2) (c:=0) (d:=6) (e:=3) (z:=0) e14.symm (by decide)
      ⟨f 5,f 2,f 0,e45,e25.symm,e02.symm,e01,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 6,f 3,f 0,e64.symm,e36.symm,e03.symm,e01,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h02 : Trapped G (Set.range f) (f 0) (f 2) :=
    build (a:=1) (b:=4) (c:=5) (d:=3) (e:=6) (z:=5) e02 (by decide)
      ⟨f 1,f 4,f 5,e01,e14,e45,e25.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 3,f 6,f 5,e03,e36,e56.symm,e25.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h52 : Trapped G (Set.range f) (f 5) (f 2) :=
    build (a:=4) (b:=1) (c:=0) (d:=6) (e:=3) (z:=0) e25.symm (by decide)
      ⟨f 4,f 1,f 0,e45.symm,e14.symm,e01.symm,e02,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 6,f 3,f 0,e56,e36.symm,e03.symm,e02,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h03 : Trapped G (Set.range f) (f 0) (f 3) :=
    build (a:=1) (b:=4) (c:=6) (d:=2) (e:=5) (z:=6) e03 (by decide)
      ⟨f 1,f 4,f 6,e01,e14,e64.symm,e36.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 2,f 5,f 6,e02,e25,e56,e36.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h63 : Trapped G (Set.range f) (f 6) (f 3) :=
    build (a:=4) (b:=1) (c:=0) (d:=5) (e:=2) (z:=0) e36.symm (by decide)
      ⟨f 4,f 1,f 0,e64,e14.symm,e01.symm,e03,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 5,f 2,f 0,e56.symm,e25.symm,e02.symm,e03,by simp⟩ ⟨rfl,rfl,rfl⟩
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨t,p,st,rfl⟩ := pent
  fin_cases i
  · exact trapped_between_two (low _) (by simp) e01 e02 h01 h02 st p
  · exact trapped_between_two (low _) (by simp) e01.symm e14 h01.symm h41.symm st p
  · exact trapped_between_two (low _) (by simp) e02.symm e25 h02.symm h52.symm st p
  · exact trapped_between_two (low _) (by simp) e03.symm e36 h03.symm h63.symm st p
  · exact trapped_triangle (low _) no4 (by simp) (by simp) (by simp) e14.symm e45 e64.symm e56 h41 st p
  · exact trapped_triangle (low _) no4 (by simp) (by simp) (by simp) e25.symm e45.symm e56 e64.symm h52 st p
  · exact trapped_triangle (low _) no4 (by simp) (by simp) (by simp) e36.symm e64 e56.symm e45 h63 st p

end Erdos64PentagonClusters

namespace Erdos64DyadCover
open SimpleGraph Erdos64PentagonClusters Erdos64FourPaths Erdos64DyadFactor
variable {V : Type*} {G : SimpleGraph V} {s t : V}

private theorem three_neighbors [Fintype V] [DecidableRel G.Adj] {s a b c x : V}
    (degree : G.degree s≤3) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (sx : G.Adj s x) :
    x=a ∨ x=b ∨ x=c := by
  classical
  have eq : ({a,b,c} : Finset V) = G.neighborFinset s := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.insert_subset_iff,G.mem_neighborFinset] using And.intro sa (And.intro sb sc)
    · simpa [ab,ac,bc] using degree
  simpa [←eq] using ((G.mem_neighborFinset _ _).mpr sx)

private theorem cell_of_chord (D : Dyad G) (chord : G.Adj D.b D.c) :
    ∃ f : Fin 7 ↪ V, Erdos64PentagonBlocks.Cell G f ∧ Set.range f=D.carrier := by
  let L := [D.o,D.u,D.v,D.w,D.z,D.b,D.c]
  have hn : L.Nodup := by
    have h := D.separate
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind
  let f : Fin 7 ↪ V := ⟨L.get,hn.injective_get⟩
  refine ⟨f,⟨D.ou,D.ov,D.ow,D.uz,D.vb,D.wc,D.bz.symm,chord,D.cz⟩,?_⟩
  ext x
  change (∃ i : Fin L.length, L.get i=x) ↔ _
  rw [←List.mem_iff_get (l := L)]
  simp [L,Dyad.carrier]; tauto

private theorem copy_of_pentagon (st : G.Adj s t) (p : FourPath G s t) :
    ∃ c : (cycleGraph 5).Copy G, Set.range c=vertices p := by
  let L := [s,p.first,p.middle,p.last,t]
  let f : Fin 5 ↪ V := ⟨L.get,p.distinct.injective_get⟩
  have next (i : Fin 5) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact p.left | exact p.leftMid | exact p.midRight | exact p.right | exact st.symm
  let c : (cycleGraph 5).Copy G := ⟨⟨f,by
    intro i j h
    rcases cycleGraph_adj.mp h with h|h
    · have eq : i=j+1 := by rw [←h]; abel
      exact eq ▸ (next j).symm
    · have eq : j=i+1 := by rw [←h]; abel
      exact eq ▸ next i⟩,f.injective⟩
  refine ⟨c,?_⟩; ext x
  change (∃ i : Fin L.length, L.get i=x) ↔ _
  rw [←List.mem_iff_get (l:=L)]; simp [L,vertices]

def swapArms (D : Dyad G) : Dyad G :=
  ⟨D.o,D.u,D.z,D.w,D.c,D.v,D.b,D.ou,D.uz,D.ow,D.wc,D.cz,D.ov,D.vb,D.bz,by
    have h := D.separate
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind⟩

theorem swap_carrier (D : Dyad G) : (swapArms D).carrier=D.carrier := by
  ext; simp [swapArms,Dyad.carrier]; tauto

private theorem region_sub (D : Dyad G) : D.region⊆D.carrier := by
  intro x hx; simp [Dyad.region,Dyad.carrier] at hx ⊢; tauto

private theorem touches [Fintype V] [DecidableRel G.Adj] (low : G.degree s≤3)
    {a b : V} (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b)
    (C : (cycleGraph 5).Copy G) (hs : s∈Set.range C) :
    a∈Set.range C ∨ b∈Set.range C := by
  obtain ⟨t,p,st,eq⟩ := present_copy C hs
  have mt : t∈Set.range C := by rw [←eq]; simp [vertices]
  have mf : p.first∈Set.range C := by rw [←eq]; simp [vertices]
  by_cases ta : t=a
  · exact .inl (ta ▸ mt)
  by_cases tb : t=b
  · exact .inr (tb ▸ mt)
  have hn := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  rcases three_neighbors low ab (Ne.symm ta) (Ne.symm tb) sa sb st p.left with h|h|h
  · exact .inl (h ▸ mf)
  · exact .inr (h ▸ mf)
  · exact (hn.2.1.2.2 h).elim

/-- Every pentagon that meets a dyad is contained in its seven vertices. -/
theorem trapped_dyad [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (C : (cycleGraph 5).Copy G) {x : V} (hx : x∈D.carrier) (hc : x∈Set.range C) :
    Set.range C⊆D.carrier := by
  have closed (E : Dyad G) (same : E.carrier=D.carrier) (chord : G.Adj E.b E.c) :
      Set.range C⊆D.carrier := by
    obtain ⟨f,cell,eq⟩ := cell_of_chord E chord
    rw [←same,←eq] at hx ⊢
    exact trapped_cell f cell low no4 no8 x hx (present_copy C hc)
  by_cases bc : G.Adj D.b D.c
  · exact closed D rfl bc
  by_cases vw : G.Adj D.v D.w
  · exact closed D.flip D.flip_carrier vw
  have atTip (E : Dyad G) (same : E.carrier=D.carrier)
      (absent : ¬(G.Adj E.b E.c ∨ G.Adj E.v E.w)) (he : E.v∈Set.range C) :
      Set.range C⊆D.carrier := by
    obtain ⟨t,p,st,eq⟩ := present_copy C he
    rw [←eq,(through_long_arm E low no4 no8 st p).resolve_right absent,←same]
    exact region_sub E
  have v := atTip D rfl (not_or_intro bc vw)
  have b := atTip D.flip D.flip_carrier (not_or_intro vw bc)
  have w := atTip (swapArms D) (swap_carrier D)
    (not_or_intro (fun a => bc a.symm) (fun a => vw a.symm))
  have c := atTip (swapArms D).flip ((swapArms D).flip_carrier.trans (swap_carrier D))
    (not_or_intro (fun a => vw a.symm) (fun a => bc a.symm))
  have sep := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at sep
  have o (h : D.o∈Set.range C) := (touches (low _) (by grind) D.ov D.ow C h).elim v w
  have z (h : D.z∈Set.range C) := (touches (low _) (by grind) D.bz.symm D.cz.symm C h).elim b c
  have u (h : D.u∈Set.range C) := (touches (low _) (by grind) D.ou.symm D.uz C h).elim o z
  simp only [Dyad.carrier,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [o hc,u hc,z hc,v hc,b hc,w hc,c hc]

private theorem with_pole (D : Dyad G) {x : V} (hx : x∈D.carrier) :
    ∃ C : (cycleGraph 5).Copy G,D.o∈Set.range C ∧ x∈Set.range C := by
  have sep := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at sep
  let p : FourPath G D.o D.v := ⟨D.u,D.z,D.b,D.ou,D.uz,D.bz.symm,D.vb.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let q : FourPath G D.o D.w := ⟨D.u,D.z,D.c,D.ou,D.uz,D.cz.symm,D.wc.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  obtain ⟨P,hp⟩ := copy_of_pentagon D.ov p
  obtain ⟨Q,hq⟩ := copy_of_pentagon D.ow q
  have either : x∈Set.range P ∨ x∈Set.range Q := by
    simp [hp,hq,vertices,p,q,Dyad.carrier] at hx ⊢
    tauto
  exact either.elim (fun h => ⟨P,by simp [hp,vertices,p],h⟩)
    (fun h => ⟨Q,by simp [hq,vertices,q],h⟩)

theorem dyads_equal [Fintype V] [DecidableRel G.Adj] (D E : Dyad G)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {x : V} (hd : x∈D.carrier) (he : x∈E.carrier) : D.carrier=E.carrier := by
  have sub {A B : Dyad G} (xa : x∈A.carrier) (xb : x∈B.carrier) : A.carrier⊆B.carrier := by
    obtain ⟨p,root,through⟩ := with_pole A xa
    have placed := trapped_dyad B low no4 no8 p xb through root
    intro y hy
    obtain ⟨q,root',through'⟩ := with_pole A hy
    exact trapped_dyad B low no4 no8 q placed root' through'
  exact Set.Subset.antisymm (sub hd he) (sub he hd)

end Erdos64DyadCover

namespace Erdos64MixedPartition
open SimpleGraph Erdos64PentagonClusters Erdos64FourPaths Erdos64DyadCover
variable {V : Type*} {G : SimpleGraph V} {s t : V}

private theorem copy_of_pentagon (st : G.Adj s t) (p : FourPath G s t) :
    ∃ c : (cycleGraph 5).Copy G, Set.range c=vertices p := by
  let L := [s,p.first,p.middle,p.last,t]
  let f : Fin 5 ↪ V := ⟨L.get,p.distinct.injective_get⟩
  have next (i : Fin 5) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact p.left | exact p.leftMid | exact p.midRight | exact p.right | exact st.symm
  let c : (cycleGraph 5).Copy G := ⟨⟨f,by
    intro i j h
    rcases cycleGraph_adj.mp h with h|h
    · have eq : i=j+1 := by rw [←h]; abel
      exact eq ▸ (next j).symm
    · have eq : j=i+1 := by rw [←h]; abel
      exact eq ▸ next i⟩,f.injective⟩
  refine ⟨c,?_⟩; ext x
  change (∃ i : Fin L.length, L.get i=x) ↔ _
  rw [←List.mem_iff_get (l:=L)]; simp [L,vertices]


def Isolated (c : (cycleGraph 5).Copy G) : Prop :=
  ∀ q : (cycleGraph 5).Copy G,Set.range q≠Set.range c →
    Disjoint (Set.range c) (Set.range q)

theorem dyad_pentagons (D : Dyad G) : ∃ P Q : (cycleGraph 5).Copy G,
    Set.range P ≠ Set.range Q ∧ D.o∈Set.range P ∧ D.o∈Set.range Q ∧
    D.carrier=Set.range P ∪ Set.range Q := by
  have sep := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at sep
  let p : FourPath G D.o D.v := ⟨D.u,D.z,D.b,D.ou,D.uz,D.bz.symm,D.vb.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let q : FourPath G D.o D.w := ⟨D.u,D.z,D.c,D.ou,D.uz,D.cz.symm,D.wc.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  obtain ⟨P,hp⟩ := copy_of_pentagon D.ov p
  obtain ⟨Q,hq⟩ := copy_of_pentagon D.ow q
  have different : Set.range P≠Set.range Q := by
    intro h
    have left : D.v∈Set.range P := by simp [hp,vertices,p]
    have right : D.v∈Set.range Q := h ▸ left
    simp [hq,vertices,q] at right
    grind
  refine ⟨P,Q,different,by simp [hp,vertices,p],by simp [hq,vertices,q],?_⟩
  ext x
  simp [hp,hq,vertices,p,q,Dyad.carrier]
  tauto

private theorem isolated_eq {p q : (cycleGraph 5).Copy G} (iso : Isolated p) {x : V}
    (hp : x∈Set.range p) (hq : x∈Set.range q) : Set.range p=Set.range q := by
  by_contra h
  exact Set.disjoint_left.mp (iso q (Ne.symm h)) hp hq

theorem separate (D : Dyad G) (p : (cycleGraph 5).Copy G) (iso : Isolated p) :
    Disjoint D.carrier (Set.range p) := by
  apply Set.disjoint_left.mpr
  intro x hd hx
  obtain ⟨a,b,ne,oa,ob,cover⟩ := dyad_pentagons D
  rw [cover] at hd
  have root : D.o∈Set.range p := by
    rcases hd with ha|hb
    · rw [isolated_eq iso hx ha];exact oa
    · rw [isolated_eq iso hx hb];exact ob
  exact ne ((isolated_eq iso root oa).symm.trans (isolated_eq iso root ob))

def Piece (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ D : Dyad G,D.carrier=S) ∨
    ∃ p : (cycleGraph 5).Copy G,Isolated p ∧ Set.range p=S

theorem exists_piece [Fintype V] [DecidableRel G.Adj] (low : ∀ x,G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x,∃ p : (cycleGraph 5).Copy G,x∈Set.range p) (x : V) :
    ∃ S : Set V,Piece G S ∧ x∈S := by
  classical
  obtain ⟨p,hx⟩ := cover x
  by_cases iso : Isolated p
  · exact ⟨_,.inr ⟨p,iso,rfl⟩,hx⟩
  unfold Isolated at iso
  push Not at iso
  obtain ⟨q,ne,touch⟩ := iso
  rw [Set.disjoint_left] at touch
  push Not at touch
  obtain ⟨y,hp,hq⟩ := touch
  obtain ⟨D,hy⟩ := dyad_at y (low _) no4 no8
    ⟨_,_,Ne.symm ne,present_copy p hp,present_copy q hq⟩
  exact ⟨_,.inl ⟨D,rfl⟩,trapped_dyad D low no4 no8 p hy hp hx⟩

/-- Even when isolated pentagons and dyads coexist, each vertex has a
unique piece carrier. -/
theorem partition [Fintype V] [DecidableRel G.Adj] (low : ∀ x,G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x,∃ p : (cycleGraph 5).Copy G,x∈Set.range p) (x : V) :
    ∃! S : Set V,Piece G S ∧ x∈S := by
  obtain ⟨S,pS,hx⟩ := exists_piece low no4 no8 cover x
  refine ⟨S,⟨pS,hx⟩,?_⟩
  rintro T ⟨pt,ht⟩
  rcases pt with ⟨D,rfl⟩|⟨p,ip,rfl⟩ <;>
    rcases pS with ⟨E,rfl⟩|⟨q,iq,rfl⟩
  · exact dyads_equal D E low no4 no8 ht hx
  · exact (Set.disjoint_left.mp (separate D q iq) ht hx).elim
  · exact (Set.disjoint_left.mp (separate E p ip) hx ht).elim
  · exact isolated_eq ip ht hx

end Erdos64MixedPartition

/- Extract the physical wires of the mixed pentagon/dyad partition in a cubic graph. -/
namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64DyadFactor.Node
open Erdos64PentagonClusters Erdos64MixedPartition Erdos64MixedRings Erdos64MixedPieces
open Erdos64MixedSpectrum Erdos64MixedLocal
variable {V : Type*} {G : SimpleGraph V}

private def coord : Node → Fin 7
  | pole false => 0
  | mid => 1
  | pole true => 2
  | side false false => 3
  | side false true => 4
  | side true false => 5
  | side true true => 6

private def decode : Fin 7 → Node :=
  ![pole false,mid,pole true,side false false,side false true,side true false,side true true]

private def coords : Node ≃ Fin 7 where
  toFun := coord
  invFun := decode
  left_inv n := by
    cases n with
    | mid => rfl
    | pole b => cases b <;> rfl
    | side w b => cases w <;> cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def label (D : Dyad G) : Node ↪ V :=
  coords.toEmbedding.trans
    (show Fin 7 ↪ V from ⟨[D.o,D.u,D.z,D.v,D.b,D.w,D.c].get,D.separate.injective_get⟩)

private theorem label_range (D : Dyad G) : Set.range (label D)=D.carrier := by
  let L := [D.o,D.u,D.z,D.v,D.b,D.w,D.c]
  ext x
  change (∃ n, L.get (coords n)=x) ↔ _
  calc
    _ ↔ ∃ i : Fin L.length,L.get i=x := by
      constructor
      · rintro ⟨n,h⟩; exact ⟨coords n,h⟩
      · rintro ⟨i,h⟩; exact ⟨coords.symm i,by simpa using h⟩
    _ ↔ _ := by rw [←List.mem_iff_get (l:=L)]; simp [L,Dyad.carrier]

private theorem label_edges (D : Dyad G) (a b : Node) (h : Edge a b) :
    G.Adj (label D a) (label D b) := by
  have short (i : Bool) : G.Adj (label D mid) (label D (pole i)) := by
    cases i; exact D.ou.symm; exact D.uz
  have tip (w i : Bool) : G.Adj (label D (pole i)) (label D (side w i)) := by
    cases w <;> cases i
    exacts [D.ov,D.bz.symm,D.ow,D.cz.symm]
  have arm (w i j : Bool) (ne : i≠j) : G.Adj (label D (side w i)) (label D (side w j)) := by
    cases i <;> cases j <;> try contradiction
    · cases w; exact D.vb; exact D.wc
    · cases w; exact D.vb.symm; exact D.wc.symm
  cases a <;> cases b <;> simp only [Edge] at h <;> try contradiction
  · exact short _
  · exact (short _).symm
  · cases h; exact tip _ _
  · cases h; exact (tip _ _).symm
  · obtain ⟨rfl,ne⟩ := h; exact arm _ _ _ ne

private theorem three_neighbors [Fintype V] [DecidableRel G.Adj] {s a b c x : V}
    (degree : G.degree s≤3) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (sx : G.Adj s x) :
    x=a ∨ x=b ∨ x=c := by
  classical
  have eq : ({a,b,c} : Finset V) = G.neighborFinset s := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.insert_subset_iff,G.mem_neighborFinset] using And.intro sa (And.intro sb sc)
    · simpa [ab,ac,bc] using degree
  simpa [←eq] using ((G.mem_neighborFinset _ _).mpr sx)

private theorem remaining_neighbor [Fintype V] [DecidableRel G.Adj] {s a b : V}
    (deg : G.degree s=3) (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b) :
    ∃! x, G.Adj s x ∧ x≠a ∧ x≠b := by
  classical
  have ex : ∃ x, G.Adj s x ∧ x≠a ∧ x≠b := by
    by_contra none
    have sub : G.neighborFinset s ⊆ {a,b} := by
      intro x hx
      have adj := (G.mem_neighborFinset _ _).mp hx
      by_contra h; simp only [mem_insert,mem_singleton,not_or] at h
      exact none ⟨x,adj,h⟩
    have h := (card_le_card sub).trans (card_le_two (a:=a) (b:=b))
    rw [G.card_neighborFinset_eq_degree,deg] at h; omega
  obtain ⟨x,sx,xa,xb⟩ := ex
  refine ⟨x,⟨sx,xa,xb⟩,?_⟩
  rintro y ⟨sy,ya,yb⟩
  exact ((three_neighbors deg.le ab xa.symm xb.symm sa sb sx sy).resolve_left ya).resolve_left yb

private def n1 : Port → Node
  | none => pole false
  | some (_,b) => pole b

private def n2 : Port → Node
  | none => pole true
  | some (w,b) => side w (!b)

private theorem inner (p : Port) (x : Node) : Edge (port p) x ↔ x=n1 p ∨ x=n2 p := by
  cases p with
  | none => cases x with
            | pole b => cases b <;> simp [port,Edge,n1,n2]
            | _ => simp [port,Edge,n1,n2]
  | some z =>
    obtain ⟨w,b⟩ := z
    cases x with
    | mid => simp [port,Edge,n1,n2]
    | pole i => simp [port,Edge,n1,n2]
    | side t i => cases b <;> cases i <;> simp [port,Edge,n1,n2,eq_comm]

private theorem internal_ne (p : Port) : n1 p≠n2 p := by
  rcases p with _|⟨w,b⟩ <;> simp [n1,n2]

private theorem port_inj : Injective port := by
  rintro (_|⟨w,b⟩) (_|⟨v,c⟩) h <;> simp_all [port]


def portIndex : Port → Fin 5
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def numbering : Fin 5 ≃ Port where
  toFun := ![none,some (false,false),some (false,true),some (true,false),some (true,true)]
  invFun := portIndex
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by
    obtain _|⟨w,b⟩ := j
    · rfl
    · cases w <;> cases b <;> rfl

inductive Tile (G : SimpleGraph V) where
  | pent (c : (cycleGraph 5).Copy G) (isolated : Isolated c)
  | theta (f : Node ↪ V) (edges : ∀ x y,Edge x y → G.Adj (f x) (f y))

def Tile.carrier : Tile G → Set V
  | .pent c _ => Set.range c
  | .theta f _ => Set.range f

def Tile.point : Tile G → Fin 5 ↪ V
  | .pent c _ => ⟨c,c.injective⟩
  | .theta f _ => (numbering.toEmbedding.trans ⟨port,port_inj⟩).trans f

def Tile.isPent : Tile G → Prop
  | .pent .. => True
  | .theta .. => False

theorem Tile.mem (T : Tile G) (i : Fin 5) : T.point i∈T.carrier := by
  cases T <;> exact ⟨_,rfl⟩

private theorem pent_edges (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i+1)) := c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))

private theorem pent_prev (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i-1)) := by simpa using (pent_edges c (i-1)).symm

private theorem distinct_neighbors (i : Fin 5) : i+1≠i-1 := by fin_cases i <;> decide

/-- A port has two distinct prescribed neighbors, both inside its own piece. -/
theorem Tile.neighbors (T : Tile G) (i : Fin 5) :
    ∃ a b : V,a∈T.carrier ∧ b∈T.carrier ∧ a≠b ∧ G.Adj (T.point i) a ∧ G.Adj (T.point i) b := by
  cases T with
  | pent c iso =>
    exact ⟨_,_,⟨i+1,rfl⟩,⟨i-1,rfl⟩,c.injective.ne (distinct_neighbors i),pent_edges c i,pent_prev c i⟩
  | theta f edge =>
    let p := numbering i
    exact ⟨_,_,⟨n1 p,rfl⟩,⟨n2 p,rfl⟩,f.injective.ne (internal_ne p),
      edge _ _ ((inner p _).mpr (.inl rfl)),edge _ _ ((inner p _).mpr (.inr rfl))⟩

theorem Tile.outside_unique [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (T : Tile G) (i : Fin 5) {x y : V} (hx : x∉T.carrier) (hy : y∉T.carrier)
    (ax : G.Adj (T.point i) x) (ay : G.Adj (T.point i) y) : x=y := by
  obtain ⟨a,b,ha,hb,ab,sa,sb⟩ := T.neighbors i
  have xa : x≠a := fun e => hx (e ▸ ha)
  have xb : x≠b := fun e => hx (e ▸ hb)
  have ya : y≠a := fun e => hy (e ▸ ha)
  have yb : y≠b := fun e => hy (e ▸ hb)
  exact (((three_neighbors (cubic _).le ab xa.symm xb.symm sa sb ax ay).resolve_left ya).resolve_left yb).symm

private theorem pole_neighbors [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (f : Node ↪ V) (edges : ∀ a b, Edge a b → G.Adj (f a) (f b))
    {i : Bool} {v : V} (h : G.Adj (f (pole i)) v) :
    v=f mid ∨ v=f (side false i) ∨ v=f (side true i) :=
  three_neighbors (cubic _).le (by simp) (by simp) (by simp)
    (edges _ _ (show Edge (pole i) mid from trivial))
    (edges _ _ (show Edge (pole i) (side false i) from rfl))
    (edges _ _ (show Edge (pole i) (side true i) from rfl)) h

/-- An edge leaving a piece cannot start at a degree-three pole. -/
theorem Tile.boundary [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (T : Tile G) {x y : V} (hx : x∈T.carrier) (hy : y∉T.carrier) (xy : G.Adj x y) :
    ∃ i,x=T.point i := by
  cases T with
  | pent c iso => obtain ⟨i,rfl⟩ := hx;exact ⟨i,rfl⟩
  | theta f edges =>
    obtain ⟨n,rfl⟩ := hx
    cases n with
    | mid => exact ⟨0,rfl⟩
    | side w b => refine ⟨portIndex (some (w,b)),?_⟩;cases w <;> cases b <;> rfl
    | pole i =>
      rcases pole_neighbors cubic f edges xy with h|h|h <;> exact (hy ⟨_,h.symm⟩).elim

structure Layout (Q : Type*) (G : SimpleGraph V) where
  tile : Q → Tile G
  apart : ∀ q r, q≠r → Disjoint (tile q).carrier (tile r).carrier
  cover : ∀ x, ∃ q,x∈(tile q).carrier

/-- Produce an actual labeled, disjoint layout from vertexwise pentagon coverage. -/
theorem layout_exists {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (low : ∀ x,G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x,∃ c : (cycleGraph 5).Copy G,x∈Set.range c) :
    ∃ (Q : Type) (_ : Fintype Q), Nonempty (Layout Q G) := by
  classical
  let Q := {S : Set V // Piece G S}
  have represent (q : Q) : ∃ T : Tile G,T.carrier=q.val := by
    rcases q.property with ⟨D,h⟩|⟨c,iso,h⟩
    · exact ⟨.theta (label D) (label_edges D),(label_range D).trans h⟩
    · exact ⟨.pent c iso,h⟩
  choose T spec using represent
  refine ⟨Q,inferInstance,⟨T,?_,?_⟩⟩
  · intro q r ne
    rw [spec,spec]
    apply Set.disjoint_left.mpr
    intro x hq hr
    obtain ⟨S,_,uniq⟩ := partition low no4 no8 cover x
    exact ne (Subtype.ext ((uniq q.val ⟨q.property,hq⟩).trans (uniq r.val ⟨r.property,hr⟩).symm))
  · intro x
    obtain ⟨S,hS,hx⟩ := exists_piece low no4 no8 cover x
    let q : Q := ⟨S,hS⟩
    exact ⟨q,by rw [spec];exact hx⟩

variable {Q : Type*}

def Layout.loc (L : Layout Q G) (z : Q × Fin 5) := (L.tile z.1).point z.2

theorem Layout.loc_inj (L : Layout Q G) : Injective L.loc := by
  rintro ⟨q,i⟩ ⟨r,j⟩ eq
  have qr : q=r := by
    by_contra ne
    exact Set.disjoint_left.mp (L.apart q r ne) ((L.tile q).mem i)
      (show L.loc (q,i)∈(L.tile r).carrier by rw [eq];exact (L.tile r).mem j)
  subst r
  exact Prod.ext rfl ((L.tile q).point.injective eq)

def Layout.Wired (L : Layout Q G) (z w : Q × Fin 5) := z.1≠w.1 ∧ G.Adj (L.loc z) (L.loc w)

theorem Layout.wired_symm (L : Layout Q G) {z w} (h : L.Wired z w) : L.Wired w z :=
  ⟨h.1.symm,h.2.symm⟩

theorem Layout.wired_unique [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {z u v} (hu : L.Wired z u) (hv : L.Wired z v) : u=v := by
  have outside {w} (h : L.Wired z w) : L.loc w∉(L.tile z.1).carrier :=
    fun k => Set.disjoint_left.mp (L.apart _ _ h.1) k ((L.tile w.1).mem w.2)
  exact L.loc_inj ((L.tile z.1).outside_unique cubic z.2 (outside hu) (outside hv) hu.2 hv.2)

noncomputable def Layout.mate (L : Layout Q G) (z : Q × Fin 5) : Q × Fin 5 := by
  classical
  exact if h : ∃ w,L.Wired z w then h.choose else z

theorem Layout.mate_of_wire [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {z w} (h : L.Wired z w) : L.mate z=w := by
  classical
  rw [Layout.mate,dif_pos (show ∃ w,L.Wired z w from ⟨w,h⟩)]
  exact L.wired_unique cubic (Exists.choose_spec _) h

theorem Layout.mate_involutive [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) : Involutive L.mate := by
  classical
  intro z
  by_cases h : ∃ w,L.Wired z w
  · obtain ⟨w,hw⟩ := h
    rw [L.mate_of_wire cubic hw,L.mate_of_wire cubic (L.wired_symm hw)]
  · have fix : L.mate z=z := by rw [Layout.mate,dif_neg h]
    rw [fix,fix]

theorem Layout.wire_of_cross (L : Layout Q G) {z : Q × Fin 5}
    (h : z.1≠(L.mate z).1) : L.Wired z (L.mate z) := by
  classical
  by_cases ex : ∃ w,L.Wired z w
  · rw [Layout.mate,dif_pos ex];exact ex.choose_spec
  · have fix : L.mate z=z := by rw [Layout.mate,dif_neg ex]
    exact (h (congrArg Prod.fst fix.symm)).elim

theorem Layout.wire_of_outside [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {z : Q × Fin 5} {v : V} (adj : G.Adj (L.loc z) v)
    (out : v∉(L.tile z.1).carrier) : ∃ w, L.Wired z w ∧ L.loc w=v := by
  obtain ⟨r,hr⟩ := L.cover v
  have ne : z.1≠r := by rintro e;exact out (e ▸ hr)
  have miss : L.loc z∉(L.tile r).carrier :=
    fun h => Set.disjoint_left.mp (L.apart _ _ ne) ((L.tile z.1).mem z.2) h
  obtain ⟨i,hi⟩ := (L.tile r).boundary cubic hr miss adj.symm
  exact ⟨(r,i),⟨ne,by simpa only [←hi,Layout.loc] using adj⟩,hi.symm⟩


theorem close_path {S : Set V} {x y : V} {n : ℕ} (r : InPiece G S x y n)
    (edge : G.Adj y x) (large : 3 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨l,len,nd,chain,h,t,_⟩ := r
  rw [←len]
  apply Erdos64HexagonFactor.cycle_of_ring G l (by omega) nd chain
  intro live
  have he : l.head live=x := by simpa [List.head?_eq_some_head live] using h
  have te : l.getLast live=y := by simpa [List.getLast?_eq_some_getLast live] using t
  rwa [he,te]

abbrev Tile.Path (T : Tile G) (i j : Fin 5) (n : ℕ) :=
  InPiece G T.carrier (T.point i) (T.point j) n

theorem Tile.pent_paths (T : Tile G) (p : T.isPent) {i j : Fin 5} (ne : i≠j)
    {n : ℕ} (cost : (pentKind i j).cost n) : T.Path i j n := by
  cases T with
  | pent c iso => exact pentagon_paths (show Fin 5 ↪ V from ⟨c,c.injective⟩) (pent_edges c) i j ne n cost
  | theta f edges => exact p.elim

theorem Tile.dyad_paths (T : Tile G) (p : ¬T.isPent) {i j : Fin 5} (ne : i≠j)
    {n : ℕ} (cost : (shape (numbering i) (numbering j)).cost n) : T.Path i j n := by
  cases T with
  | pent c iso => exact (p trivial).elim
  | theta f edges => exact Erdos64MixedPieces.dyad_paths f edges _ _ (numbering.injective.ne ne) n cost

theorem Tile.central_paths (T : Tile G) (p : ¬T.isPent) {i j : Fin 5}
    (reg : Regular (numbering i) (numbering j)) {n : ℕ} (cost : Turn.central.cost n) : T.Path i j n := by
  cases T with
  | pent c iso => exact (p trivial).elim
  | theta f edges => exact regular_dyad_paths f edges _ _ reg n cost

theorem Tile.four_or_five (T : Tile G) {i j : Fin 5} (ne : i≠j) :
    T.Path i j 4 ∨ T.Path i j 5 := by
  by_cases p : T.isPent
  · by_cases far : j-i=1 ∨ j-i=4
    · right;apply T.pent_paths p ne;rw [pentKind,if_pos far];exact Or.inr rfl
    · left;apply T.pent_paths p ne;rw [pentKind,if_neg far];exact Or.inr rfl
  · rcases closing_four_five (shape (numbering i) (numbering j)) with h|h
    · exact Or.inl (T.dyad_paths p ne h)
    · exact Or.inr (T.dyad_paths p ne h)

private theorem pent_exit [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    ∃ v,G.Adj (c i) v ∧ v∉Set.range c := by
  obtain ⟨v,⟨cv,forward,back⟩,_⟩ := remaining_neighbor (cubic _) (c.injective.ne (distinct_neighbors i))
    (pent_edges c i) (pent_prev c i)
  refine ⟨v,cv,?_⟩
  rintro ⟨j,rfl⟩
  have ne : i≠j := fun eq => cv.ne (eq ▸ rfl)
  have far : ¬(j-i=1 ∨ j-i=4) := by
    rintro (h|h)
    · apply forward;exact congrArg c ((sub_eq_iff_eq_add.mp h).trans (add_comm ..))
    · apply back;apply congrArg c
      have minus : (4 : Fin 5)= -1 := rfl
      rw [minus] at h
      rw [sub_eq_iff_eq_add.mp h];abel
  have cost : (pentKind i j).cost 4 := by rw [pentKind,if_neg far];exact Or.inr rfl
  exact no4 (close_path (pentagon_paths (show Fin 5 ↪ V from ⟨c,c.injective⟩) (pent_edges c) i j ne 4 cost)
    cv.symm (by decide))

noncomputable def Layout.dest (L : Layout Q G) (q : Q) (i : Fin 5) := (L.mate (q,i)).1

theorem Layout.pent_cross [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) {q} (p : (L.tile q).isPent)
    (i : Fin 5) : L.dest q i≠q := by
  have ex : ∃ v,G.Adj (L.loc (q,i)) v ∧ v∉(L.tile q).carrier := by
    change ∃ v,G.Adj ((L.tile q).point i) v ∧ v∉(L.tile q).carrier
    cases h : L.tile q with
    | pent c iso => exact pent_exit cubic no4 c i
    | theta f edges => rw [h] at p;exact p.elim
  obtain ⟨v,adj,out⟩ := ex
  obtain ⟨w,h,_⟩ := L.wire_of_outside cubic adj out
  change (L.mate (q,i)).1≠q
  rw [L.mate_of_wire cubic h];exact h.1.symm

private theorem dyad_spare [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (f : Node ↪ V) (edges : ∀ a b,Edge a b → G.Adj (f a) (f b))
    (p : Port) : (∃ v,G.Adj (f (port p)) v ∧ v∉Set.range f) ∨
      ∃ w b, p=some (w,b) ∧ G.Adj (f (side w b)) (f (side (!w) b)) := by
  obtain ⟨v,⟨adj,na,nb⟩,_⟩ := remaining_neighbor (cubic _) (f.injective.ne (internal_ne p))
    (edges _ _ ((inner p _).mpr (.inl rfl))) (edges _ _ ((inner p _).mpr (.inr rfl)))
  by_cases outside : v∉Set.range f
  · exact .inl ⟨v,adj,outside⟩
  push Not at outside
  obtain ⟨a,rfl⟩ := outside
  have extra : ¬Edge (port p) a := by
    rw [inner];rintro (rfl|rfl)
    exacts [na rfl,nb rfl]
  have represented : ∃ r : Port,a=port r := by
    cases a with
    | mid => exact ⟨none,rfl⟩
    | side w b => exact ⟨some (w,b),rfl⟩
    | pole b =>
      rcases pole_neighbors cubic f edges adj.symm with h|h|h
      all_goals rw [f.injective h] at extra;exact (extra (by trivial)).elim
  obtain ⟨r,rfl⟩ := represented
  have ne : p≠r := fun e => adj.ne (e ▸ rfl)
  have avoid {n : ℕ} (size : n=4) (path : InPiece G (Set.range f) (f (port p)) (f (port r)) n) :
      False := by subst n;exact no4 (close_path path adj.symm (by decide))
  have apart : ¬Regular p r := fun reg => avoid rfl
    (regular_dyad_paths f edges p r reg 4 (Or.inr (Or.inl rfl)))
  obtain ⟨⟨w,i⟩,rfl⟩ : ∃ z,p=some z := Option.ne_none_iff_exists'.mp (by
    rintro rfl;exact apart (.inl ⟨rfl,ne.symm⟩))
  obtain ⟨⟨z,j⟩,rfl⟩ : ∃ k,r=some k := Option.ne_none_iff_exists'.mp (by
    rintro rfl;exact apart (.inr ⟨rfl,ne⟩))
  have wing : w≠z := by
    rintro rfl
    have diff : i≠j := by rintro rfl;exact ne rfl
    exact extra ⟨rfl,diff⟩
  have align : i=j := by
    by_contra ij
    exact avoid rfl (Erdos64MixedPieces.dyad_paths f edges _ _ ne 4
      (by simp [shape,wing,ij,ClosingDyad.cost]))
  have opp : z=(!w) := by cases z <;> cases w <;> simp_all
  subst z;subst j
  exact .inr ⟨w,i,rfl,adj⟩

private theorem dyad_exits [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (f : Node ↪ V) (edges : ∀ a b,Edge a b → G.Adj (f a) (f b)) :
    (∃ v,G.Adj (f mid) v ∧ v∉Set.range f) ∧
    ∃ p : Port,p≠none ∧ ∃ v,G.Adj (f (port p)) v ∧ v∉Set.range f := by
  constructor
  · rcases dyad_spare cubic no4 f edges none with h|⟨_,_,eq,_⟩
    · exact h
    · cases eq
  · by_contra missing
    have chord (b : Bool) : G.Adj (f (side false b)) (f (side true b)) := by
      rcases dyad_spare cubic no4 f edges (some (false,b)) with h|⟨w,j,eq,adj⟩
      · exact (missing ⟨_,by simp,h⟩).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact adj
    have limb (w : Bool) : G.Adj (f (side w false)) (f (side w true)) :=
      edges _ _ (show Edge _ _ from ⟨rfl,by decide⟩)
    exact no4 (Erdos64HexagonFactor.cycle_of_ring G
      [f (side false false),f (side false true),f (side true true),f (side true false)]
      (by simp) (by simp) (by simp [limb false,chord true,(limb true).symm])
      (by simpa using (chord false).symm))

theorem Layout.dyad_turn [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) {q} (kind : ¬(L.tile q).isPent)
    (i : Fin 5) : ∃ j,Regular (numbering i) (numbering j) ∧ L.dest q j≠q := by
  have choose : ∃ j,Regular (numbering i) (numbering j) ∧
      ∃ v,G.Adj (L.loc (q,j)) v ∧ v∉(L.tile q).carrier := by
    change ∃ j,Regular (numbering i) (numbering j) ∧
      ∃ v,G.Adj ((L.tile q).point j) v ∧ v∉(L.tile q).carrier
    cases h : L.tile q with
    | pent c iso => rw [h] at kind;exact (kind trivial).elim
    | theta f edges =>
      obtain ⟨central,p,hp,free⟩ := dyad_exits cubic no4 f edges
      by_cases mid : numbering i=none
      · exact ⟨numbering.symm p,Or.inl ⟨mid,by simpa using hp⟩,
          by change ∃ v,G.Adj (f (port (numbering (numbering.symm p)))) v ∧ v∉Set.range f;simpa using free⟩
      · exact ⟨0,Or.inr ⟨rfl,mid⟩,central⟩
  obtain ⟨j,reg,v,hv,out⟩ := choose
  obtain ⟨w,wire,_⟩ := L.wire_of_outside cubic hv out
  refine ⟨j,reg,?_⟩
  change (L.mate (q,j)).1≠q
  rw [L.mate_of_wire cubic wire];exact wire.1.symm

end Erdos64MixedNetwork

/- The simple graph of isolated pentagons in a mixed cubic layout. -/
namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64MixedRings Erdos64MixedSpectrum Erdos64MixedPieces
open Erdos64MixedLocal Erdos64MixedPartition

variable {Q V : Type*} {G : SimpleGraph V}

def Layout.Joins (L : Layout Q G) (q r : Q) := ∃ i j : Fin 5,L.Wired (q,i) (r,j)

theorem Layout.joins_symm (L : Layout Q G) {q r} (h : L.Joins q r) : L.Joins r q := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,L.wired_symm h⟩

theorem Layout.joins_ne (L : Layout Q G) {q r} (h : L.Joins q r) : q≠r := by
  obtain ⟨i,j,h⟩ := h
  exact h.1

def Layout.J (L : Layout Q G) : SimpleGraph {q // (L.tile q).isPent} where
  Adj q r := L.Joins q.val r.val
  symm := ⟨fun _ _ h => L.joins_symm h⟩
  loopless := ⟨fun _ h => L.joins_ne h rfl⟩

/-- Orient each piece from its incoming port to its outgoing port. -/
def Layout.ring (L : Layout Q G) {n : ℕ} [NeZero n] (q : Fin n ↪ Q)
    (en ex' : Fin n → Fin 5) (w : ∀ i,L.Wired (q i,ex' i) (q (i+1),en (i+1))) : Ring G n where
  piece i := (L.tile (q i)).carrier
  entry i := (L.tile (q i)).point (en i)
  exit i := (L.tile (q i)).point (ex' i)
  apart i j h := L.apart (q i) (q j) (q.injective.ne h)
  link i := (w i).2

/-- Two distinct external links close any pair of compatible internal paths. -/
theorem Layout.two_lift (L : Layout Q G) {q r : Q} {i j k l : Fin 5}
    (w : L.Wired (q,i) (r,j)) (w' : L.Wired (q,k) (r,l)) {a b : ℕ}
    (p : (L.tile q).Path i k a) (p' : (L.tile r).Path l j b) (large : 3≤a+b) :
    cycleGraph (a+b) ⊑ G := by
  let f : Fin 2 ↪ Q := ⟨![q,r],by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (w.1 h).elim
    · exact (w.1 h.symm).elim
    · rfl⟩
  let e : Fin 2 → Fin 5 := ![i,l]
  let o : Fin 2 → Fin 5 := ![k,j]
  have hw (s : Fin 2) : L.Wired (f s,o s) (f (s+1),e (s+1)) := by
    fin_cases s
    exacts [w',L.wired_symm w]
  apply (L.ring f e o hw).lift ![a,b] _ (by simp [Fin.sum_univ_two]) large
  intro s;fin_cases s
  exacts [p,p']

private theorem kinds (i j : Fin 5) : pentKind i j=.adjacent ∨ pentKind i j=.distant := by
  unfold pentKind;split <;> simp

theorem Layout.other_ports [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {q r : Q} {i j k l : Fin 5}
    (w : L.Wired (q,i) (r,j)) (w' : L.Wired (q,k) (r,l)) (ne : i≠k) : l≠j := by
  rintro rfl
  exact ne (congrArg Prod.snd (L.wired_unique cubic (L.wired_symm w) (L.wired_symm w')))

theorem Layout.pent_simple [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {q r : Q} (pq : (L.tile q).isPent) (pr : (L.tile r).isPent) {i j k l : Fin 5}
    (w : L.Wired (q,i) (r,j)) (w' : L.Wired (q,k) (r,l)) : i=k := by
  by_contra ne
  obtain ⟨a,b,ha,hb,h|h⟩ := two_pentagons (kinds i k) (kinds l j)
  all_goals
    have orig := L.two_lift w w' ((L.tile q).pent_paths pq ne ha)
      ((L.tile r).pent_paths pr (L.other_ports cubic w w' ne) hb) (by omega)
    rw [h] at orig
  exacts [no4 orig,no8 orig]

theorem Layout.no_triple [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no8 : ¬cycleGraph 8 ⊑ G)
    {q r : Q} (pq : (L.tile q).isPent) {i j k i' j' k' : Fin 5}
    (wi : L.Wired (q,i) (r,i')) (wj : L.Wired (q,j) (r,j')) (wk : L.Wired (q,k) (r,k'))
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : False := by
  have avoid {u v u' v' : Fin 5} (ne : u≠v) (a : L.Wired (q,u) (r,u'))
      (b : L.Wired (q,v) (r,v')) (far : pentKind u v=.distant) : False := by
    obtain ⟨s,t,hs,ht,sum⟩ := distant_makes_eight
      ((L.tile r).four_or_five (L.other_ports cubic a b ne))
    rw [←far] at hs
    have orig := L.two_lift a b ((L.tile q).pent_paths pq ne hs) ht (by omega)
    exact no8 (sum ▸ orig)
  rcases nonadjacent_pair i j k ij ik jk with h|h|h
  exacts [avoid ij wi wj h,avoid ik wi wk h,avoid jk wj wk h]

/-- Choose the incident pair of physical wires along a circuit in the quotient. -/
theorem Layout.assign_ports [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {n : ℕ} [NeZero n] (q : Fin n ↪ Q)
    (distinct : ∀ i : Fin n,i-1≠i+1) (edges : ∀ i,L.Joins (q i) (q (i+1))) :
    ∃ en ex' : Fin n → Fin 5,(∀ i,en i≠ex' i) ∧
      ∀ i,L.Wired (q i,ex' i) (q (i+1),en (i+1)) := by
  choose x y w using edges
  refine ⟨fun i => y (i-1),x,?_,fun i => by simpa using w i⟩
  intro i eq
  have prev : L.Wired (q i,y (i-1)) (q (i-1),x (i-1)) := by simpa using L.wired_symm (w (i-1))
  change y (i-1)=x i at eq
  rw [eq] at prev
  exact distinct i (q.injective (congrArg Prod.fst (L.wired_unique cubic prev (w i))))

/-- Every four-cycle of pentagons lifts to an octagon or a sixteen-cycle. -/
theorem Layout.lift_square [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (q : Fin 4 ↪ Q)
    (pent : ∀ i,(L.tile (q i)).isPent) (edges : ∀ i,L.Joins (q i) (q (i+1))) :
    cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  classical
  obtain ⟨a,b,ab,w⟩ := L.assign_ports cubic q (by intro i;fin_cases i <;> decide) edges
  let turn (i : Fin 4) := pentKind (a i) (b i)
  have cover : (univ.filter (fun i => turn i=.adjacent)) ∪
      (univ.filter (fun i => turn i=.distant))=univ := by
    ext i;simp [turn,kinds]
  have dis : Disjoint (univ.filter (fun i => turn i=.adjacent))
      (univ.filter (fun i => turn i=.distant)) := Finset.disjoint_left.mpr (by simp +contextual)
  have size : count turn .adjacent+count turn .distant=4 := by
    unfold count;rw [←card_union_of_disjoint dis,cover];simp
  have zero : count turn .central=0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff]
    intro i _;rcases kinds (a i) (b i) with h|h <;> simp [turn,h]
  have lift {n : ℕ} (hn : 3≤n) (h : Attain (count turn .adjacent) (count turn .distant) 0 n) :
      cycleGraph n ⊑ G := by
    rw [←zero] at h
    obtain ⟨f,hf,sum⟩ := weights turn h
    exact (L.ring q a b w).lift f (fun i => (L.tile (q i)).pent_paths (pent i) (ab i) (hf i)) sum hn
  rcases four_pentagons size with h|h
  exacts [.inl (lift (by decide) h),.inr (lift (by decide) h)]

theorem Layout.square [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    {a b s t : Q} (pa : (L.tile a).isPent) (pb : (L.tile b).isPent)
    (ps : (L.tile s).isPent) (pt : (L.tile t).isPent) (ab : a≠b)
    (as' : L.Joins a s) (bs : L.Joins b s) (at' : L.Joins a t) (bt : L.Joins b t) : s=t := by
  by_contra st
  let l := [a,s,b,t]
  have nd : l.Nodup := by
    simp [l,ab,st,L.joins_ne as',(L.joins_ne bs).symm,L.joins_ne at',L.joins_ne bt]
  let f : Fin 4 ↪ Q := ⟨l.get,nd.injective_get⟩
  have pent (i : Fin 4) : (L.tile (f i)).isPent := by
    fin_cases i
    exacts [pa,ps,pb,pt]
  have links (i : Fin 4) : L.Joins (f i) (f (i+1)) := by
    fin_cases i
    exacts [as',L.joins_symm bs,bt,L.joins_symm at']
  exact (L.lift_square cubic f pent links).elim no8 no16

theorem Layout.J_square [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    {a b s t} (ab : a≠b) (h₁ : L.J.Adj a s) (h₂ : L.J.Adj b s)
    (h₃ : L.J.Adj a t) (h₄ : L.J.Adj b t) : s=t :=
  Subtype.ext (L.square cubic no8 no16 a.property b.property s.property t.property
    (fun e => ab (Subtype.ext e)) h₁ h₂ h₃ h₄)

theorem Tile.represents (T : Tile G) (p : T.isPent) :
    ∃ c : (cycleGraph 5).Copy G,Set.range c=T.carrier ∧ Isolated c := by
  cases T with
  | pent c iso => exact ⟨c,rfl,iso⟩
  | theta f h => exact p.elim

theorem Layout.labels (L : Layout Q G) :
    ∃ c : {q // (L.tile q).isPent} → (cycleGraph 5).Copy G,
      Injective (fun i => Set.range (c i)) ∧ ∀ i,Isolated (c i) := by
  choose c spec iso using fun q : {q // (L.tile q).isPent} => (L.tile q.val).represents q.property
  refine ⟨c,?_,iso⟩
  intro q r eq
  apply Subtype.ext
  by_contra ne
  change Set.range (c q)=Set.range (c r) at eq
  rw [spec,spec] at eq
  exact Set.disjoint_left.mp (L.apart _ _ ne) ((L.tile q.val).mem 0) (eq ▸ (L.tile q.val).mem 0)

end Erdos64MixedNetwork

/- Choose the exits used in the first-return argument. -/
namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64MixedRings Erdos64MixedPieces Erdos64DyadFactor

variable {Q V : Type*} {G : SimpleGraph V}

def pentTurn (far : Bool) : Turn := if far then .distant else .adjacent

private theorem choices (i : Fin 5) (far : Bool) :
    ∃ j k : Fin 5,i≠j ∧ i≠k ∧ j≠k ∧ pentKind i j=pentTurn far ∧ pentKind i k=pentTurn far := by
  cases far
  · exact ⟨i+1,i+4,by simp,by simp,fun h => (by decide : (1 : Fin 5)≠4) (add_left_cancel h),
      by simp [pentKind,pentTurn],by simp [pentKind,pentTurn]⟩
  · exact ⟨i+2,i+3,by simp,by simp,fun h => (by decide : (2 : Fin 5)≠3) (add_left_cancel h),
      by simp [pentKind,pentTurn],by simp [pentKind,pentTurn]⟩

theorem Layout.dest_wire (L : Layout Q G) {q i} (h : L.dest q i≠q) :
    L.Wired (q,i) (L.dest q i,(L.mate (q,i)).2) := L.wire_of_cross h.symm

theorem Layout.joins_dest (L : Layout Q G) {q i} (h : L.dest q i≠q) : L.Joins q (L.dest q i) :=
  ⟨_,_,L.dest_wire h⟩

section
variable [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)

include cubic no4 no8

theorem Layout.same_pent_dest {q : Q} (pq : (L.tile q).isPent) {i j : Fin 5}
    (p : (L.tile (L.dest q i)).isPent) (h : L.dest q i=L.dest q j) : i=j := by
  have wi := L.dest_wire (L.pent_cross cubic no4 pq i)
  have wj := L.dest_wire (L.pent_cross cubic no4 pq j)
  rw [←h] at wj
  exact L.pent_simple cubic no4 no8 pq p wi wj

/-- Choose the requested pentagon turn while avoiding an incoming piece with
two links, or a forbidden set containing at most one accessible pentagon. -/
theorem Layout.pent_select {q : Q} (pq : (L.tile q).isPent) (i : Fin 5)
    (far : Bool) (ban : Q → Prop)
    (small : ∀ x y,ban x → ban y → L.Joins q x → L.Joins q y → x=y)
    (type : ∀ x,ban x → (L.tile x).isPent ∨ L.dest q i=x) :
    ∃ j,i≠j ∧ pentKind i j=pentTurn far ∧ ¬ban (L.dest q j) := by
  obtain ⟨j,k,ij,ik,jk,hj,hk⟩ := choices i far
  by_cases bj : ban (L.dest q j)
  · refine ⟨k,ik,hk,?_⟩
    intro bk
    have wi := L.dest_wire (L.pent_cross cubic no4 pq i)
    have wj := L.dest_wire (L.pent_cross cubic no4 pq j)
    have wk := L.dest_wire (L.pent_cross cubic no4 pq k)
    have eq := small _ _ bj bk (L.joins_dest wj.1.symm) (L.joins_dest wk.1.symm)
    rcases type _ bj with pent|same
    · exact jk (L.same_pent_dest cubic no4 no8 pq pent eq)
    · rw [←eq] at wk
      rw [same] at wi
      exact L.no_triple cubic no8 pq wi wj wk ij ik jk
  · exact ⟨j,ij,hj,bj⟩

end
end Erdos64MixedNetwork

namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum Erdos64MixedPieces

private theorem first_collision {Q : Type*} [Finite Q] (r : ℕ → Q) :
    ∃ s t : ℕ, s < t ∧ r s=r t ∧ Set.InjOn r (Set.Iio t) := by
  classical
  have rep : ∃ t, ∃ s < t, r s=r t := by
    have h : ¬ Function.Injective r := not_injective_infinite_finite r
    simp only [Function.Injective,not_forall] at h
    obtain ⟨i,j,h⟩ := h
    have eq : r i=r j := by tauto
    have ne : i≠j := by tauto
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨j,i,l,eq⟩
    · exact ⟨i,j,l,eq.symm⟩
  obtain ⟨s,hs,eq⟩ := Nat.find_spec rep
  let t := Nat.find rep
  refine ⟨s,t,hs,eq,?_⟩
  intro i hi j hj e
  change i < t at hi
  change j < t at hj
  by_contra neq
  rcases lt_or_gt_of_ne neq with l|l
  · exact Nat.find_min rep hj ⟨i,l,e⟩
  · exact Nat.find_min rep hi ⟨j,l,e.symm⟩

/-- Close the first return at its actual entry port. All other ports are
inherited from the original walk. A return starting after the initial
edge avoids both endpoints of that edge. -/
theorem first_ring {Q P : Type*} [Finite Q] (z : ℕ → Q × P) (out : ℕ → P)
    (mate : Q × P → Q × P) (inv : Involutive mate)
    (step : ∀ i, z (i+1)=mate ((z i).1,out i))
    (cross : ∀ i, (z i).1≠(z (i+1)).1) (turn : ∀ i,0 < i → (z i).2≠out i) :
    ∃ (s m : ℕ) (piece : Fin (m+1) ↪ Q) (enter leave : Fin (m+1) → P),
      1 ≤ m ∧ (∀ i, piece i=(z (s+i.val)).1) ∧ (∀ i,leave i=out (s+i.val)) ∧
      (∀ i : Fin m,enter i.succ=(z (s+i.succ.val)).2) ∧
      (∀ i,enter i≠leave i) ∧ (∀ i,mate (piece i,leave i)=(piece (i+1),enter (i+1))) ∧
      (s ≤ 1 ∨ ∀ i,piece i≠(z 0).1 ∧ piece i≠(z 1).1) ∧
      Set.InjOn (fun j => (z j).1) (Set.Iio (s+m+1)) ∧ (z (s+m+1)).1=(z s).1 := by
  let r (i : ℕ) := (z i).1
  let en (i : ℕ) := (z i).2
  obtain ⟨s,t,lt,close,distinct⟩ := first_collision r
  have far : s+2 ≤ t := by
    by_contra! h
    have next : t=s+1 := by omega
    exact cross s (by simpa only [next] using close)
  have ends : en t≠out s := by
    intro same
    have back : z t=(r s,out s) := Prod.ext close.symm same
    let k := t-1
    have kt : k+1=t := by dsimp [k];omega
    have eq : z (s+1)=(r k,out k) := by
      change z (s+1)=((z k).1,out k)
      rw [step,←back,←kt,step,inv]
    have projects := congrArg (fun v : Q × P => v.1) eq
    have idx : s+1=k := distinct (show s+1 < t by omega) (show k < t by dsimp [k];omega) projects
    have ports := congrArg Prod.snd eq
    exact turn k (by omega) (idx ▸ ports)
  let m := t-s-1
  have stop : s+m+1=t := by dsimp [m];omega
  let idx (i : Fin (m+1)) := s+i.val
  have inside (i : Fin (m+1)) : idx i < t := by dsimp [idx];have := i.isLt;omega
  let label : Fin (m+1) ↪ Q := ⟨fun i => r (idx i),fun i j eq =>
    Fin.ext (Nat.add_left_cancel (distinct (inside i) (inside j) eq))⟩
  let entry (i : Fin (m+1)) := if i=0 then en t else en (idx i)
  refine ⟨s,m,label,entry,fun i => out (idx i),by dsimp [m];omega,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,by rwa [stop],by rw [stop];exact close.symm⟩
  · intro i;simp [entry,idx,en]
  · intro i
    by_cases zero : i=0
    · subst i;simpa [entry,idx] using ends
    · have pos : 0 < idx i := by
        have := Fin.pos_iff_ne_zero.mpr zero
        dsimp [idx];omega
      simpa [entry,zero,en] using turn (idx i) pos
  · intro i
    change mate (r (idx i),out (idx i))=(r (idx (i+1)),entry (i+1))
    rw [show mate (r (idx i),out (idx i))=z (idx i+1) from (step _).symm]
    by_cases last : i.val=m
    · have wrap : i+1=0 := by apply Fin.ext;simp [Fin.val_add,last,Nat.add_mod_mod]
      have endEq : idx i+1=t := by simpa [idx,last] using stop
      apply Prod.ext
      · simpa [wrap,idx,endEq,r] using close.symm
      · simp [wrap,entry,endEq,en]
    · have next : (i+1 : Fin (m+1)).val=i.val+1 := by
        have l : i.val+1 < m+1 := by have := i.isLt;omega
        simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt l]
      have nz : i+1≠0 := by intro h;rw [h] at next;simp at next
      have inc : idx (i+1)=idx i+1 := by simp [idx,next,Nat.add_assoc]
      simp [entry,nz,inc,r,en]
  · by_cases small : s ≤ 1
    · exact .inl small
    · refine .inr (fun i => ⟨fun e => ?_,fun e => ?_⟩)
      · have h := distinct (inside i) (show 0 < t by omega) e
        dsimp [idx] at h;omega
      · have h := distinct (inside i) (show 1 < t by omega) e
        dsimp [idx] at h;omega

variable {Q V : Type*} {G : SimpleGraph V}

section
variable [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include cubic no4

theorem Layout.start_port (q : Q) : ∃ i,L.dest q i≠q := by
  by_cases p : (L.tile q).isPent
  · exact ⟨0,L.pent_cross cubic no4 p 0⟩
  · obtain ⟨j,_,hj⟩ := L.dyad_turn cubic no4 p 0
    exact ⟨j,hj⟩

end
end Erdos64MixedNetwork

/- Counting consecutive pentagons along a first-return segment. -/
namespace Erdos64MixedCount
open Erdos64MixedRings Finset

def tally (p : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if p s then 1 else 0)+tally p (s+1) n

theorem tally_le (p : ℕ → Bool) (s n : ℕ) : tally p s n≤n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := ih (s+1)
    unfold tally;split <;> omega

theorem tally_last (p : ℕ → Bool) (s n : ℕ) :
    tally p s (n+1)=tally p s n + (if p (s+n) then 1 else 0) := by
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    change _+tally p (s+1) (n+1)=_+tally p (s+1) n+_
    rw [ih]
    simp [Nat.add_left_comm,Nat.add_comm]

/-- Each occurrence of a nonpentagon separates two runs of at most two pentagons. -/
theorem bounded_runs (p : ℕ → Bool) (s n : ℕ)
    (runs : ∀ u,s≤u → u+2<s+n → p u=true → p (u+1)=true → p (u+2)=false) :
    tally p s n≤2*(n-tally p s n+1) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have le := tally_le p s n
    by_cases small : n≤2
    · omega
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    have tail (d m : ℕ) (de : 1≤d) (eq : d+m=k+3) :
        tally p (s+d) m≤2*(m-tally p (s+d) m+1) :=
      ih m (by omega) (s+d) (fun u hu he => runs u (by omega) (by omega))
    cases a : p s with
    | false =>
      have h := tail 1 (k+2) (by decide) (by omega)
      simpa only [tally,a,Bool.false_eq_true,↓reduceIte,zero_add] using
        (show tally p (s+1) (k+2) ≤ 2*(k+3-tally p (s+1) (k+2)+1) by omega)
    | true =>
      cases b : p (s+1) with
      | false =>
        have h := tail 2 (k+1) (by decide) (by omega)
        have bound := tally_le p (s+2) (k+1)
        change (if p s then 1 else 0)+((if p (s+1) then 1 else 0)+tally p (s+2) (k+1))≤_
        change _≤2*(k+3-((if p s then 1 else 0)+((if p (s+1) then 1 else 0)+tally p (s+2) (k+1)))+1)
        simp only [a,b,↓reduceIte,Bool.false_eq_true,zero_add]
        omega
      | true =>
        have c := runs s le_rfl (by omega) a b
        have h := tail 3 k (by decide) (by omega)
        have bound := tally_le p (s+3) k
        change (if p s then 1 else 0)+((if p (s+1) then 1 else 0)+((if p (s+2) then 1 else 0)+tally p (s+3) k))≤_
        change _≤2*(k+3-((if p s then 1 else 0)+((if p (s+1) then 1 else 0)+((if p (s+2) then 1 else 0)+tally p (s+3) k)))+1)
        simp only [a,b,c,↓reduceIte,Bool.false_eq_true,zero_add]
        omega

theorem sum_bits (p : ℕ → Bool) (s n : ℕ) :
    (∑ i : Fin n,if p (s+i.val) then 1 else 0)=tally p s n := by
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simpa [tally,Fin.val_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      congrArg (fun x : ℕ => (if p s then 1 else 0)+x) (ih (s+1))

theorem total {n : ℕ} (t : Fin n → Turn) :
    count t .adjacent+count t .distant+count t .central=n := by
  unfold count
  simp only [card_filter,←sum_add_distrib]
  have h (i : Fin n) : (if t i=.adjacent then 1 else 0)+(if t i=.distant then 1 else 0)+
      (if t i=.central then 1 else 0)=1 := by cases e : t i <;> simp
  simp [h]

theorem pent_count {n : ℕ} (t : Fin n → Turn) (p : ℕ → Bool) (s : ℕ)
    (spec : ∀ i,t i≠.central ↔ p (s+i.val)=true) :
    count t .adjacent+count t .distant=tally p s n := by
  unfold count;rw [←sum_bits];simp only [card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := spec i
  cases eq : t i <;> simp_all

end Erdos64MixedCount

namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount
variable {Q V : Type*} {G : SimpleGraph V}

noncomputable def Tile.turn (T : Tile G) (i j : Fin 5) : Turn := by
  classical
  exact if T.isPent then pentKind i j else .central

theorem Tile.turn_pent (T : Tile G) (i j : Fin 5) : T.turn i j≠.central ↔ T.isPent := by
  classical
  simp only [Tile.turn];split
  · unfold pentKind;split <;> simp_all
  · simp_all

theorem Tile.turn_path (T : Tile G) {i j : Fin 5} (ij : i≠j)
    (reg : ¬T.isPent → Regular (numbering i) (numbering j)) {k : ℕ}
    (h : (T.turn i j).cost k) : T.Path i j k := by
  classical
  unfold Tile.turn at h
  split at h
  · next p => exact T.pent_paths p ij h
  · next p => exact T.central_paths p (reg p) h

theorem count_cons {m : ℕ} (v : Turn) (t : Fin m → Turn) (k : Turn) :
    count (Fin.cons v t) k=(if v=k then 1 else 0)+count t k := by
  simp only [count,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

private theorem power_large {k : ℕ} (hk : 2 ≤ k) : 3 ≤ 2^k :=
  le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)

theorem Layout.ring_wires (L : Layout Q G) {m : ℕ} (hm : 1 ≤ m) (q : Fin (m+1) ↪ Q)
    (a b : Fin (m+1) → Fin 5) (w : ∀ i,L.mate (q i,b i)=(q (i+1),a (i+1))) :
    ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1)) := by
  intro i
  rw [←w]
  apply L.wire_of_cross
  rw [w]
  apply q.injective.ne
  intro h
  have z := add_left_cancel (show i+0=i+1 by simpa using h)
  have one : (1 : Fin (m+1)).val=1 := by
    simp [Nat.mod_eq_of_lt (show 1 < m+1 by omega)]
  have vals := congrArg Fin.val z
  rw [one] at vals
  exact Nat.zero_ne_one vals

end Erdos64MixedNetwork

/- The distant turn is scheduled on the third pentagon of each run, then every fourth. -/
namespace Erdos64ResetSpectrum
open Erdos64MixedSpectrum

private theorem dyadic_between (l u : ℕ) (hl : 4 ≤ l) (wide : 2*(l-1) ≤ u) :
    ∃ k : ℕ,2 ≤ k ∧ l ≤ 2^k ∧ 2^k ≤ u := by
  let k := (l-1).log2
  have nz : l-1 ≠ 0 := by omega
  have lower : 2^k ≤ l-1 := (Nat.le_log2 nz).mp le_rfl
  have upper : l-1 < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have one : 1 ≤ k := (Nat.le_log2 nz).mpr (by norm_num; omega)
  exact ⟨k+1,by omega,by omega,by rw [pow_succ]; omega⟩

theorem close_pent {a b d : ℕ} (pent : 1 ≤ a+b) (length : 2 ≤ a+b+d)
    (lower : a+b ≤ 4*b+4+2*d) (upper : 4*b ≤ a+b+d+6) (spacing : 3*b ≤ a+b+4)
    (pure : d=0 → a+b≠3 ∧ a+b≠5)
    (triangle : ¬(a=0 ∧ b=2 ∧ d=1)) (five : ¬(a=4 ∧ b=0 ∧ d=1)) :
    ∃ k : ℕ,2 ≤ k ∧ Attain a b d (2^k) := by
  by_cases wide : 2*(lo a b d-1) ≤ hi a b d ∧ 2 ≤ b+d
  · obtain ⟨k,hk,l,u⟩ := dyadic_between _ _ (by dsimp [lo];omega) wide.1
    exact ⟨k,hk,realize ⟨l,u,.inl wide.2⟩⟩
  have near : Fits a b d 4 ∨ Fits a b d 8 ∨ Fits a b d 16 ∨ Fits a b d 32 ∨ Fits a b d 64 := by
    dsimp [Fits,lo,hi] at *
    by_cases dense : 2 ≤ b+d
    · simp only [dense,true_or,and_true] at *
      omega
    · have sb : b=0 ∨ b=1 := by omega
      have sd : d=0 ∨ d=1 := by omega
      rcases sb with rfl|rfl <;> rcases sd with rfl|rfl <;> simp_all <;> omega
  rcases near with h|h|h|h|h
  exacts [⟨2,by decide,realize h⟩,⟨3,by decide,realize h⟩,⟨4,by decide,realize h⟩,
    ⟨5,by decide,realize h⟩,⟨6,by decide,realize h⟩]

theorem close_dyad {a b d : ℕ} (C : ClosingDyad)
    (length : 1 ≤ a+b+d) (doubleLink : a+b+d=1 → d=1)
    (lower : a+b ≤ 4*b+2+2*d) (upper : 4*b ≤ a+b+d+1) :
    ∃ k : ℕ,2 ≤ k ∧ ∃ c,C.cost c ∧ ∃ l,Attain a b d l ∧ l+c=2^k := by
  by_cases dense : 2 ≤ b+d
  · have width : lo a b d+4 ≤ hi a b d := by dsimp [lo,hi];omega
    have twice : 2*(lo a b d+4-1) ≤ hi a b d+6 := by dsimp [lo,hi];omega
    obtain ⟨k,hk,l,u⟩ := dyadic_between _ _ (by omega : 4 ≤ lo a b d+4) twice
    have ends : ∃ s t,2 ≤ s ∧ s ≤ 4 ∧ C.cost s ∧ 6 ≤ t ∧ t ≤ 7 ∧ C.cost t := by
      cases C
      exacts [⟨3,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr (Or.inl rfl))⟩,
        ⟨2,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩,
        ⟨3,6,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩,
        ⟨4,7,by decide,by decide,Or.inl rfl,by decide,by decide,Or.inr (Or.inr rfl)⟩]
    obtain ⟨s,t,hs,hs',cs,ht,ht',ct⟩ := ends
    by_cases left : 2^k ≤ hi a b d+s
    · exact ⟨k,hk,s,cs,shift_realize ⟨by omega,by omega,by omega,.inl dense⟩⟩
    · exact ⟨k,hk,t,ct,shift_realize ⟨by omega,by omega,by omega,.inl dense⟩⟩
  · by_cases zero : b=0
    · subst b
      exact sparse_dyad_closing C (by omega) (by omega) (by omega)
    · exact dyad_closing C length doubleLink (by omega) (by omega) (by omega)

end Erdos64ResetSpectrum

namespace Erdos64ResetWalk
open SimpleGraph Function Erdos64DyadFactor Erdos64MixedPieces Erdos64MixedNetwork Erdos64MixedRings
variable {Q V : Type*} {G : SimpleGraph V}

/-- Possible forbidden pentagon destinations share a neighbor three steps back.
Square-freeness then leaves at least one of the requested exits available. -/
theorem select_exit [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (q : Q) (i : Fin 5) (u v : Q) (far : Bool) :
    ∃ j,i≠j ∧ L.dest q j≠q ∧ (¬(L.tile q).isPent → Regular (numbering i) (numbering j)) ∧
      ((L.tile q).isPent → pentKind i j=pentTurn far ∧ L.dest q j≠L.dest q i ∧
      ((L.tile (L.dest q i)).isPent →
        ((L.tile u).isPent → L.dest q j≠u) ∧
        ((L.tile v).isPent → q≠v → L.Joins v u → (L.tile (L.dest q j)).isPent → ¬L.Joins v (L.dest q j)))) := by
  classical
  by_cases p : (L.tile q).isPent
  · by_cases inc : (L.tile (L.dest q i)).isPent
    · let use := (L.tile v).isPent ∧ q≠v ∧ L.Joins v u
      let ban (x : Q) := (L.tile x).isPent ∧ (if use then L.Joins v x else x=u)
      have small x y (bx : ban x) (by' : ban y) (ax : L.Joins q x) (ay : L.Joins q y) : x=y := by
        by_cases use' : use
        · have a : L.Joins v x := by simpa [use'] using bx.2
          have b : L.Joins v y := by simpa [use'] using by'.2
          exact L.square cubic no8 no16 p use'.1 bx.1 by'.1 use'.2.1 ax a ay b
        · have a : x=u := by simpa [use'] using bx.2
          have b : y=u := by simpa [use'] using by'.2
          exact a.trans b.symm
      obtain ⟨j,ij,kind,skip⟩ := L.pent_select cubic no4 no8 p i far ban small (fun _ b => Or.inl b.1)
      refine ⟨j,ij,L.pent_cross cubic no4 p j,fun np => (np p).elim,fun _ => ⟨kind,?_,fun _ => ⟨?_,?_⟩⟩⟩
      · exact fun e => ij (L.same_pent_dest cubic no4 no8 p inc e.symm)
      · intro pu e
        apply skip
        rw [e]
        exact ⟨pu,by split <;> rename_i h;exact h.2.2; rfl⟩
      · intro pv qv vu px vx
        exact skip ⟨px,by simp only [if_pos (show use from ⟨pv,qv,vu⟩),vx]⟩
    · obtain ⟨j,ij,kind,skip⟩ := L.pent_select cubic no4 no8 p i far (·=L.dest q i)
        (fun _ _ a b _ _ => a.trans b.symm) (fun _ a => Or.inr a.symm)
      exact ⟨j,ij,L.pent_cross cubic no4 p j,fun np => (np p).elim,fun _ => ⟨kind,skip,fun h => (inc h).elim⟩⟩
  · obtain ⟨j,h,out⟩ := L.dyad_turn cubic no4 p i
    have ij : i≠j := by rintro rfl;rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact b a
    exact ⟨j,ij,out,fun _ => h,fun hp => (p hp).elim⟩

structure History (Q : Type*) where
  cur : Q × Fin 5
  phase : Fin 4
  one : Q
  two : Q
  three : Q

open Classical in
theorem walk [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (root : Q) :
    ∃ (z : ℕ → Q × Fin 5) (out : ℕ → Fin 5) (c : ℕ → Fin 4), (z 0).1=root ∧
      (∀ t,z (t+1)=L.mate ((z t).1,out t)) ∧ (∀ t,(z t).1≠(z (t+1)).1) ∧
      (∀ t,0<t → (z t).2≠out t) ∧
      (∀ t,¬(L.tile (z t).1).isPent → c (t+1)=1) ∧
      (∀ t,0<t → (L.tile (z t).1).isPent → c (t+1)=c t+1) ∧
      (∀ t,0<t → ¬(L.tile (z t).1).isPent → Regular (numbering (z t).2) (numbering (out t))) ∧
      (∀ t,(L.tile (z (t+1)).1).isPent →
        pentKind (z (t+1)).2 (out (t+1))=pentTurn (decide (c (t+1)=3)) ∧ (z (t+2)).1≠(z t).1) ∧
      (∀ t,(L.tile (z (t+2)).1).isPent → (L.tile (z (t+1)).1).isPent → (L.tile (z t).1).isPent →
        (z (t+3)).1≠(z t).1) ∧
      (∀ t,(L.tile (z (t+3)).1).isPent → (L.tile (z (t+2)).1).isPent →
        (L.tile (z t).1).isPent → (z (t+3)).1≠(z t).1 → L.Joins (z t).1 (z (t+1)).1 →
        (L.tile (z (t+4)).1).isPent → ¬L.Joins (z t).1 (z (t+4)).1) := by
  classical
  choose sel diff cross dyad pent using select_exit L cubic no4 no8 no16
  obtain ⟨seed,external⟩ := L.start_port cubic no4 root
  let port (a : History Q) := sel a.cur.1 a.cur.2 a.two a.three (decide (a.phase=3))
  let next (t : ℕ) (a : History Q) : History Q :=
    ⟨L.mate (a.cur.1,if t=0 then seed else port a),
      if t=0 ∨ ¬(L.tile a.cur.1).isPent then 1 else a.phase+1,a.cur.1,a.one,a.two⟩
  let hist : ℕ → History Q := Nat.rec ⟨(root,seed),1,root,root,root⟩ next
  let z (t : ℕ) := (hist t).cur
  let c (t : ℕ) := (hist t).phase
  let o (t : ℕ) := if t=0 then seed else port (hist t)
  have step (t : ℕ) : z (t+1)=L.mate ((z t).1,o t) := rfl
  have prev (t : ℕ) : L.dest (z (t+1)).1 (z (t+1)).2=(z t).1 := by
    unfold Layout.dest;rw [Prod.mk.eta,step,L.mate_involutive cubic]
  have ahead (t : ℕ) : L.dest (z (t+1)).1 (port (hist (t+1)))=(z (t+2)).1 :=
    congrArg Prod.fst (step (t+1)).symm
  have localRule (t : ℕ) (p : (L.tile (z (t+1)).1).isPent) :
      pentKind (z (t+1)).2 (o (t+1))=pentTurn (decide (c (t+1)=3)) ∧ (z (t+2)).1≠(z t).1 ∧
      ((L.tile (z t).1).isPent →
        ((L.tile (hist (t+1)).two).isPent → (z (t+2)).1≠(hist (t+1)).two) ∧
        ((L.tile (hist (t+1)).three).isPent → (z (t+1)).1≠(hist (t+1)).three →
          L.Joins (hist (t+1)).three (hist (t+1)).two → (L.tile (z (t+2)).1).isPent →
          ¬L.Joins (hist (t+1)).three (z (t+2)).1)) := by
    have h := pent (z (t+1)).1 (z (t+1)).2 (hist (t+1)).two (hist (t+1)).three (decide (c (t+1)=3)) p
    change _ ∧ L.dest (z (t+1)).1 (port (hist (t+1)))≠L.dest (z (t+1)).1 (z (t+1)).2 ∧ _ at h
    rw [ahead,prev] at h
    exact h
  refine ⟨z,o,c,rfl,step,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|t)
    · exact external.symm
    · exact (cross _ _ _ _ _).symm
  · rintro (_|t) h
    · omega
    · exact diff _ _ _ _ _
  · intro t np
    change (if t=0 ∨ ¬(L.tile (z t).1).isPent then 1 else c t+1)=1
    simp [np]
  · intro t ht p
    change (if t=0 ∨ ¬(L.tile (z t).1).isPent then 1 else c t+1)=c t+1
    simp [p,show t≠0 by omega]
  · rintro (_|t) h
    · omega
    · exact dyad _ _ _ _ _
  · exact fun t p => ⟨(localRule t p).1,(localRule t p).2.1⟩
  · exact fun t a b => ((localRule (t+1) a).2.2 b).1
  · exact fun t a b => ((localRule (t+2) a).2.2 b).2

end Erdos64ResetWalk

namespace Erdos64ResetWalk
open Erdos64MixedCount

def marked (p : ℕ → Bool) (c : ℕ → Fin 4) (t : ℕ) := p t && decide (c t=3)

private def credit (c : Fin 4) := c.val-1

private theorem phase_step (c : Fin 4) :
    4*(if c=3 then 1 else 0)+(c+1).val=c.val+1 ∧
    3*(if c=3 then 1 else 0)+credit (c+1) ≤ 1+credit c := by
  fin_cases c <;> decide

/-- The phase change telescopes at each pentagon. Resetting the phase to
one costs at most one in the first inequality and two in the second. -/
private theorem telescope (p : ℕ → Bool) (c : ℕ → Fin 4)
    (reset : ∀ t,p t=false → c (t+1)=1) (advance : ∀ t,0<t → p t=true → c (t+1)=c t+1)
    (s n : ℕ) (pos : 0<s) :
    let P := tally p s n
    let B := tally (marked p c) s n
    let d := n-P
    4*B+(c (s+n)).val ≤ P+(c s).val+d ∧ P+(c s).val ≤ 4*B+(c (s+n)).val+2*d ∧
      3*B+credit (c (s+n)) ≤ P+credit (c s) := by
  dsimp only
  induction n generalizing s with
  | zero => simp [tally]
  | succ n ih =>
    have h := ih (s+1) (by omega)
    rw [show s+1+n=s+(n+1) by omega] at h
    have bd := tally_le p (s+1) n
    have phase := phase_step (c s)
    have size := (c s).isLt
    cases bit : p s with
    | false =>
      have r := reset s bit
      rw [r] at h
      simp only [tally,marked,bit,Bool.false_and,Bool.false_eq_true,↓reduceIte,zero_add]
      change _ ∧ _ ∧ _ at h
      simp only [credit,Fin.val_one] at *
      omega
    | true =>
      have r := advance s pos bit
      rw [r] at h
      simp only [tally,marked,bit,Bool.true_and,decide_eq_true_eq,↓reduceIte]
      change _ ∧ _ ∧ _ at h
      omega

theorem bounds (p : ℕ → Bool) (c : ℕ → Fin 4)
    (reset : ∀ t,p t=false → c (t+1)=1) (advance : ∀ t,0<t → p t=true → c (t+1)=c t+1)
    (s n : ℕ) (pos : 0<s) :
    let P := tally p s n
    let B := tally (marked p c) s n
    let d := n-P
    4*B ≤ P+(c s).val+d ∧ P+(c s).val ≤ 4*B+3+2*d ∧ 3*B ≤ P+2 := by
  dsimp only
  have h := telescope p c reset advance s n pos
  have e := (c (s+n)).isLt
  have a := (c s).isLt
  dsimp [credit] at h
  omega

end Erdos64ResetWalk

namespace Erdos64ResetWalk
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount Erdos64MixedNetwork Erdos64ResetSpectrum
variable {Q V : Type*} {G : SimpleGraph V}

/-- A ring records actual edges and ports in distinct pieces of G. All dyads
on this ring turn between a middle and a peripheral port. -/
structure Passage (L : Layout Q G) where
  m : ℕ
  q : Fin (m+1) ↪ Q
  en : Fin (m+1) → Fin 5
  ex' : Fin (m+1) → Fin 5
  ne : ∀ i,en i≠ex' i
  wire : ∀ i,L.Wired (q i,ex' i) (q (i+1),en (i+1))
  regular : ∀ i,¬(L.tile (q i)).isPent → Regular (numbering (en i)) (numbering (ex' i))

noncomputable def Passage.turn {L : Layout Q G} (W : Passage L) (i : Fin (W.m+1)) :=
  (L.tile (W.q i)).turn (W.en i) (W.ex' i)

def Passage.pattern {L : Layout Q G} (W : Passage L) (a b d : ℕ) :=
  count W.turn .adjacent=a ∧ count W.turn .distant=b ∧ count W.turn .central=d

theorem Passage.lift {L : Layout Q G} (W : Passage L) {a b d n : ℕ} (pattern : W.pattern a b d)
    (h : Attain a b d n) (size : 3 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨rfl,rfl,rfl⟩ := pattern
  obtain ⟨f,localCost,sum⟩ := weights W.turn h
  exact (L.ring W.q W.en W.ex' W.wire).lift f (fun i =>
    (L.tile (W.q i)).turn_path (W.ne i) (W.regular i) (localCost i)) sum size

set_option maxHeartbeats 900000 in
/-- From every starting piece a counterexample produces either RBB or RAAAA.
The unique dyad is different from the specified starting piece. -/
theorem obstruction [Finite Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) (root : Q) :
    ∃ W : Passage L,(W.pattern 0 2 1 ∨ W.pattern 4 0 1) ∧
      ∀ i,¬(L.tile (W.q i)).isPent → W.q i≠root := by
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  have no16 : ¬cycleGraph 16 ⊑ G := fun h => avoid ⟨4,by decide,h⟩
  obtain ⟨z,out,c,start,step,cross,neq,reset,advance,dyad,policy,skip3,skip5⟩ :=
    walk L cubic no4 no8 no16 root
  obtain ⟨s,m,q,en,ex',hm,piece,leave,enter,ports,mates,_,inj,endEq⟩ :=
    first_ring z out L.mate (L.mate_involutive cubic) step cross neq
  have wires := L.ring_wires hm q en ex' mates
  let R := L.ring q en ex' wires
  let P (i : Fin (m+1)) := (L.tile (q i)).isPent
  let p (i : ℕ) := decide (L.tile (z i).1).isPent
  let t (i : Fin m) := (L.tile (q i.succ)).turn (en i.succ) (ex' i.succ)
  let v := (L.tile (q 0)).turn (en 0) (ex' 0)
  let all (i : Fin (m+1)) := (L.tile (q i)).turn (en i) (ex' i)
  have consEq : all=Fin.cons v t := funext (fun i => Fin.cases rfl (fun j => rfl) i)
  have fp (u : ℕ) : p u=true ↔ (L.tile (z u).1).isPent := by simp [p]
  have translate (i : Fin m) : q i.succ=(z (s+i.val+1)).1 := by simpa [Nat.add_assoc] using piece i.succ
  have headP : q 0=(z s).1 := by simpa using piece 0
  have reg (i : Fin m) (h : ¬P i.succ) : Regular (numbering (en i.succ)) (numbering (ex' i.succ)) := by
    change ¬(L.tile (q i.succ)).isPent at h
    rw [enter,leave];rw [piece] at h;exact dyad _ (by simp) h
  have route (i : Fin m) (k : ℕ) (h : (t i).cost k) : R.path i.succ k :=
    (L.tile (q i.succ)).turn_path (ports _) (reg i) h
  have tailcount := pent_count t p (s+1) (fun i => by
    rw [add_right_comm s 1 i.val,fp,←translate];exact (L.tile (q i.succ)).turn_pent _ _)
  have distant : count t .distant=tally (marked p c) (s+1) m := by
    rw [count,card_filter,←sum_bits]
    apply sum_congr rfl
    intro i _
    rw [add_right_comm s 1 i.val]
    by_cases yes : P i.succ
    · have yes' : (L.tile (q i.succ)).isPent := yes
      have now := (translate i) ▸ yes'
      have h := (policy (s+i.val) now).1
      simp only [t,Tile.turn,if_pos yes',enter,leave,Fin.val_succ,←Nat.add_assoc,h,
        marked,(fp _).mpr now,Bool.true_and]
      by_cases e : c (s+i.val+1)=3 <;> simp [e,pentTurn]
    · have np : ¬(L.tile (q i.succ)).isPent := yes
      have miss : p (s+i.val+1)=false := by simp [p,←translate,np]
      simp [t,Tile.turn,np,marked,miss]
  have sched := bounds p c (fun j h => reset j (by simpa [p] using h))
    (fun j hj h => advance j hj ((fp _).mp h)) (s+1) m (by omega)
  dsimp only at sched
  rw [←distant,←tailcount] at sched
  have tailSize := total t
  have sum := total all
  have phase := (c (s+1)).isLt
  have link (j : ℕ) : L.Joins (z j).1 (z (j+1)).1 := by
    have hw := L.wire_of_cross (z:=((z j).1,out j)) (by simpa [←step] using cross j)
    exact ⟨out j,(z (j+1)).2,by simpa [←step] using hw⟩
  have power_large {k : ℕ} (hk : 2≤k) : 3≤2^k :=
    le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) hk)
  by_cases closeP : P 0
  · let W : Passage L := ⟨m,q,en,ex',ports,wires,Fin.cases (fun h => (h closeP).elim) reg⟩
    change ∃ W : Passage L,_ 
    refine ⟨W,?_,?_⟩
    · change (count all .adjacent=0 ∧ count all .distant=2 ∧ count all .central=1) ∨
          (count all .adjacent=4 ∧ count all .distant=0 ∧ count all .central=1)
      by_contra exs
      have triangle := fun h => exs (Or.inl h)
      have five := fun h => exs (Or.inr h)
      have notD : v≠.central := ((L.tile (q 0)).turn_pent _ _).mpr closeP
      have cent : count all .central=count t .central := by simp [consEq,count_cons,notD]
      let bit := if v=.distant then 1 else 0
      have how : count all .distant=bit+count t .distant := by rw [consEq,count_cons]
      have bitBound : bit≤1 := by dsimp [bit];split <;> omega
      have pure (empty : count all .central=0) : count all .adjacent+count all .distant≠3 ∧
          count all .adjacent+count all .distant≠5 := by
        have none : ∀ i,all i≠.central := by simpa [count] using empty
        have atP (j : ℕ) (hj : j < m+1) : (L.tile (z (s+j)).1).isPent := by
          have eq := piece (⟨j,hj⟩ : Fin (m+1))
          rw [←show q ⟨j,hj⟩=(z (s+j)).1 from eq]
          exact ((L.tile (q ⟨j,hj⟩)).turn_pent _ _).mp (none _)
        constructor
        · intro three
          have order : m=2 := by omega
          have h := skip3 s (atP 2 (by omega)) (atP 1 (by omega)) (by simpa using atP 0 (by omega))
          exact h (by simpa [order,Nat.add_assoc] using endEq)
        · intro five'
          have order : m=4 := by omega
          have neq' : (z (s+1+3)).1≠(z (s+1)).1 := by
            intro e;have := inj (show s+1+3 < s+m+1 by omega) (show s+1 < s+m+1 by omega) e;omega
          have h := skip5 (s+1) (by simpa [Nat.add_assoc] using atP 4 (by omega))
            (by simpa [Nat.add_assoc] using atP 3 (by omega)) (atP 1 (by omega)) neq' (link (s+1))
          have end' : (z (s+1+4)).1=(z s).1 := by simpa [order,Nat.add_assoc] using endEq
          rw [end'] at h
          exact h (by simpa using atP 0 (by omega)) (L.joins_symm (link s))
      obtain ⟨k,hk,hit⟩ := close_pent (a:=count all .adjacent) (b:=count all .distant) (d:=count all .central)
        (by omega) (by omega) (by omega) (by omega) (by omega) pure triangle five
      exact avoid ⟨k,hk,W.lift ⟨rfl,rfl,rfl⟩ hit (power_large hk)⟩
    · intro i nonpent equal
      change Fin (m+1) at i
      by_cases zero : i=0
      · subst i;exact nonpent closeP
      · have idx := inj (show s+i.val < s+m+1 by have := i.isLt;omega)
          (show 0 < s+m+1 by omega) ((piece i).symm.trans (equal.trans start.symm))
        have pos := Fin.pos_iff_ne_zero.mpr zero
        omega
  · have phaseOne := reset s (by rwa [←headP])
    have doubleLink (short : m=1) : count t .central=1 := by
      have allD : ∀ i,t i=.central := by
        intro i
        have zero : i.val=0 := by have := i.isLt;omega
        by_contra ne
        have yes := ((L.tile (q i.succ)).turn_pent _ _).mp ne
        rw [translate,zero,Nat.add_zero] at yes
        have h := (policy s yes).2
        rw [short] at endEq
        exact h endEq
      simp [count,allD,short]
    rw [phaseOne] at sched
    simp only [Fin.val_one] at sched
    let C := shape (numbering (en 0)) (numbering (ex' 0))
    obtain ⟨k,hk,cost,hc,l,hit,sizes⟩ := close_dyad (a:=count t .adjacent) (b:=count t .distant)
      (d:=count t .central) C (by omega) (by intro eq;apply doubleLink;omega) (by omega) (by omega)
    obtain ⟨f,ok,hs⟩ := weights t hit
    exfalso
    refine avoid ⟨k,hk,R.lift (Fin.cons cost f)
      (Fin.cases ((L.tile (q 0)).dyad_paths closeP (ports 0) hc) (fun i => route i _ (ok i))) ?_ (power_large hk)⟩
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hs,Nat.add_comm] using sizes

end Erdos64ResetWalk

namespace Erdos64ResetWalk
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount Erdos64MixedNetwork
variable {Q V : Type*} {G : SimpleGraph V}

def Passage.support {L : Layout Q G} (W : Passage L) : Set V :=
  {v | ∃ i,v∈(L.tile (W.q i)).carrier}

private def nodes : Node ≃ Option (Bool ⊕ Bool × Bool) where
  toFun
    | .mid => none
    | .pole s => some (.inl s)
    | .side w s => some (.inr (w,s))
  invFun
    | none => .mid
    | some (.inl s) => .pole s
    | some (.inr (w,s)) => .side w s
  left_inv n := by cases n <;> rfl
  right_inv n := by rcases n with _|(_|⟨_,_⟩) <;> rfl

theorem tile_size (T : Tile G) (i j : Fin 5) :
    T.carrier.ncard=5+2*(if T.turn i j=.central then 1 else 0) := by
  classical
  cases T with
  | pent c iso =>
    change (Set.range c).ncard=_
    rw [Set.ncard_range_of_injective (f:=⇑c) c.injective]
    have h := ((Tile.pent c iso).turn_pent i j).mpr trivial
    simp [h]
  | theta f edges =>
    change (Set.range f).ncard=_
    rw [Set.ncard_range_of_injective f.injective,Nat.card_congr nodes]
    simp [Tile.turn,Tile.isPent,Nat.card_eq_fintype_card]

theorem Passage.support_size [Fintype V] {L : Layout Q G} (W : Passage L) :
    W.support.ncard=5*(W.m+1)+2*count W.turn .central := by
  classical
  let block (i : Fin (W.m+1)) := (L.tile (W.q i)).carrier.toFinset
  have support : W.support=↑(univ.biUnion block) := by ext v;simp [Passage.support,block]
  have apart : (↑(univ : Finset (Fin (W.m+1))) : Set _).PairwiseDisjoint block := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun {v} hv hw => Set.disjoint_left.mp
      (L.apart _ _ (W.q.injective.ne ne)) (by simpa [block] using hv) (by simpa [block] using hw))
  have size (i : Fin (W.m+1)) :
      (block i).card=5+2*(if W.turn i=.central then 1 else 0) := by
    have eq : (↑(block i) : Set V)=(L.tile (W.q i)).carrier := by simp [block]
    rw [←Set.ncard_coe_finset,eq]
    exact tile_size (L.tile (W.q i)) (W.en i) (W.ex' i)
  rw [support,Set.ncard_coe_finset,card_biUnion apart]
  simp only [size,sum_add_distrib,←mul_sum,count,card_filter,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

private theorem restrict_path {S A : Set V} (sub : A⊆S) {x y : S} {n : ℕ}
    (h : InPiece G A x.val y.val n) : InPiece (G.induce S) (Subtype.val ⁻¹' A) x y n := by
  obtain ⟨l,len,nd,chain,first,last,inside⟩ := h
  let w := l.attachWith (·∈S) (fun v hv => sub (inside v hv))
  have eq : w.map Subtype.val=l := List.attachWith_map_subtype_val _
  refine ⟨w,by simpa using (congrArg List.length eq).trans len,List.Nodup.of_map _ (eq ▸ nd),
    (List.isChain_map (R:=G.Adj) Subtype.val).mp (eq ▸ chain),?_,?_,?_⟩
  · apply Option.map_injective Subtype.val_injective
    rw [←List.head?_map,eq];exact first
  · apply Option.map_injective Subtype.val_injective
    rw [←List.getLast?_map,eq];exact last
  · intro v hv
    exact inside _ (eq ▸ List.mem_map_of_mem (f:=Subtype.val) hv)

theorem Passage.support_lift {L : Layout Q G} (W : Passage L) {a b d n : ℕ}
    (pattern : W.pattern a b d) (h : Attain a b d n) (size : 3 ≤ n) :
    cycleGraph n ⊑ G.induce W.support := by
  let tile (i : Fin (W.m+1)) := L.tile (W.q i)
  let point (i : Fin (W.m+1)) (j : Fin 5) : W.support := ⟨(tile i).point j,i,(tile i).mem j⟩
  let R : Ring (G.induce W.support) (W.m+1) := {
    piece := fun i => Subtype.val ⁻¹' (tile i).carrier
    entry := fun i => point i (W.en i)
    exit := fun i => point i (W.ex' i)
    apart := fun i j ne => Set.disjoint_left.mpr (fun {v} hx hy =>
      Set.disjoint_left.mp (L.apart _ _ (W.q.injective.ne ne)) hx hy)
    link := fun i => (W.wire i).2 }
  obtain ⟨rfl,rfl,rfl⟩ := pattern
  obtain ⟨f,cost,sum⟩ := weights W.turn h
  apply R.lift f _ sum size
  intro i
  exact restrict_path (fun v hv => (show v∈W.support from ⟨i,hv⟩))
    ((tile i).turn_path (W.ne i) (W.regular i) (cost i))

/-- One local region contains all the displayed lengths simultaneously. -/
theorem Passage.spectra [Fintype V] {L : Layout Q G} (W : Passage L)
    (pat : W.pattern 0 2 1 ∨ W.pattern 4 0 1) :
    (W.support.ncard=17 ∧ ∀ n : ℕ,9 ≤ n → n ≤ 15 → cycleGraph n ⊑ G.induce W.support) ∨
    (W.support.ncard=27 ∧ ∀ x y : ℕ,x ≤ 5 → y ≤ 1 → cycleGraph (11+3*x+y) ⊑ G.induce W.support) := by
  have all := total W.turn
  have size := W.support_size
  rcases pat with tri|pent
  · obtain ⟨a,b,d⟩ := tri
    refine .inl ⟨by omega,?_⟩
    intro n lo' hi'
    exact W.support_lift (a:=0) (b:=2) (d:=1) ⟨a,b,d⟩ (realize (by simp only [Fits,lo,hi];omega)) (by omega)
  · obtain ⟨a,b,d⟩ := pent
    refine .inr ⟨by omega,?_⟩
    intro x y hx hy
    exact W.support_lift (a:=4) (b:=0) (d:=1) ⟨a,b,d⟩ ⟨x,by omega,y,by omega,by simp [lo]⟩ (by omega)

end Erdos64ResetWalk

namespace Erdos64ResetWalk
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64MixedPieces Erdos64MixedCount Erdos64MixedNetwork
variable {Q V : Type*} {G : SimpleGraph V}

theorem Passage.unique_dyad {L : Layout Q G} (W : Passage L)
    (pattern : W.pattern 0 2 1 ∨ W.pattern 4 0 1) : ∃! i,¬(L.tile (W.q i)).isPent := by
  classical
  have one : count W.turn .central=1 := pattern.elim (fun h => h.2.2) (fun h => h.2.2)
  obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
  have loc (j : Fin (W.m+1)) : ¬(L.tile (W.q j)).isPent ↔ j=i := by
    have h := Finset.ext_iff.mp eq j
    simp only [mem_filter,mem_univ,true_and,mem_singleton] at h
    have kind := (L.tile (W.q j)).turn_pent (W.en j) (W.ex' j)
    change W.turn j≠.central ↔ _ at kind
    tauto
  exact ⟨i,(loc i).mpr rfl,fun j hj => (loc j).mp hj⟩

theorem two_passages [Finite Q] [Nonempty Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ W Z : Passage L,(W.pattern 0 2 1 ∨ W.pattern 4 0 1) ∧ (Z.pattern 0 2 1 ∨ Z.pattern 4 0 1) ∧
      ∃ i j,¬(L.tile (W.q i)).isPent ∧ ¬(L.tile (Z.q j)).isPent ∧
        (∀ k,W.q i≠Z.q k) ∧ (∀ k,Z.q j≠W.q k) := by
  obtain ⟨W,pW,_⟩ := obstruction L cubic avoid (Classical.arbitrary Q)
  obtain ⟨i,di,only⟩ := W.unique_dyad pW
  obtain ⟨Z,pZ,miss⟩ := obstruction L cubic avoid (W.q i)
  obtain ⟨j,dj,_⟩ := Z.unique_dyad pZ
  refine ⟨W,Z,pW,pZ,i,j,di,dj,?_,?_⟩
  · intro k e
    exact miss k (e ▸ di) e.symm
  · intro k e
    have dk : ¬(L.tile (W.q k)).isPent := by rwa [←e]
    have h := only k dk
    exact miss j dj (e.trans (congrArg W.q h))

/-- The two spectra are alternatives, each belonging to one induced subgraph. -/
def Rich (G : SimpleGraph V) (S : Set V) : Prop :=
  (S.ncard=17 ∧ ∀ n : ℕ,9 ≤ n → n ≤ 15 → cycleGraph n ⊑ G.induce S) ∨
  (S.ncard=27 ∧ ∀ x y : ℕ,x ≤ 5 → y ≤ 1 → cycleGraph (11+3*x+y) ⊑ G.induce S)

theorem rich_regions {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (nonempty : Nonempty V) (cubic : ∀ x,G.degree x=3)
    (covered : ∀ x,∃ c : (cycleGraph 5).Copy G,x∈Set.range c)
    (avoid : ¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ S T : Set V,Rich G S ∧ Rich G T ∧ 7 ≤ (S\T).ncard ∧ 7 ≤ (T\S).ncard := by
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  obtain ⟨Q,fq,⟨L⟩⟩ := layout_exists G (fun v => (cubic v).le) no4 no8 covered
  obtain ⟨v⟩ := nonempty
  obtain ⟨q,_⟩ := L.cover v
  let _ : Nonempty Q := ⟨q⟩
  obtain ⟨W,Z,pW,pZ,i,j,di,dj,missW,missZ⟩ := two_passages L cubic avoid
  have privateSize (A B : Passage L) (k : Fin (A.m+1)) (dk : ¬(L.tile (A.q k)).isPent)
      (skip : ∀ l,A.q k≠B.q l) : 7 ≤ (A.support\B.support).ncard := by
    have sub : (L.tile (A.q k)).carrier⊆A.support\B.support := by
      intro x hx
      refine ⟨⟨k,hx⟩,?_⟩
      rintro ⟨l,hl⟩
      exact Set.disjoint_left.mp (L.apart _ _ (skip l)) hx hl
    have h := Set.ncard_mono sub
    have size := tile_size (L.tile (A.q k)) (A.en k) (A.ex' k)
    have typ := (L.tile (A.q k)).turn_pent (A.en k) (A.ex' k)
    have central : (L.tile (A.q k)).turn (A.en k) (A.ex' k)=.central := by tauto
    simp [central] at size
    omega
  exact ⟨W.support,Z.support,W.spectra pW,Z.spectra pZ,privateSize W Z i di missW,privateSize Z W j dj missZ⟩

end Erdos64ResetWalk


namespace Erdos64ResetWalk
open SimpleGraph Erdos64MixedRings Erdos64MixedCount Erdos64MixedNetwork

/-- Any two-coloring of the pieces with every wire bichromatic precludes
both surviving odd rings. -/
theorem bipartite_layout {V Q : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Finite Q] [Nonempty Q] (L : Layout Q G) (cubic : ∀ x,G.degree x=3)
    (color : Q → Bool) (proper : ∀ q r,L.Joins q r → color q≠color r) :
    ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra avoid
  obtain ⟨W,pat,_⟩ := obstruction L cubic avoid (Classical.arbitrary Q)
  have total' := total W.turn
  have shape : W.m+1=3 ∨ W.m+1=5 := by
    rcases pat with ⟨a,b,d⟩|⟨a,b,d⟩ <;> omega
  let idx (i : ℕ) := Fin.ofNat (W.m+1) i
  let f (i : ℕ) := color (W.q (idx i))
  have step (i : ℕ) : idx (i+1)=idx i+1 := by
    change Fin.ofNat (W.m+1) (i+1) = Fin.ofNat (W.m+1) i + 1
    have h : (1 : Fin (W.m+1)).val=1 := by simp [Nat.mod_eq_of_lt (show 1 < W.m+1 by omega)]
    rw [Fin.ofNat_add i (1 : Fin (W.m+1)),h]
  have flip (i : ℕ) : f (i+1)=(!f i) := by
    have dif : f i ≠ f (i+1) := by
      dsimp only [f]
      rw [step]
      exact proper _ _ ⟨_,_,W.wire _⟩
    cases h : f i <;> cases h' : f (i+1) <;> simp_all
  have wrap : f (W.m+1)=f 0 := by
    have h : idx (W.m+1)=idx 0 := by apply Fin.ext;simp [idx,Fin.ofNat]
    dsimp only [f];rw [h]
  have every (i : ℕ) : f i=(if i%2=0 then f 0 else !f 0) := by
    induction i with
    | zero => simp
    | succ i h => rw [flip,h];split <;> rename_i rem
                  · simp [show (i+1)%2≠0 by omega]
                  · simp [show (i+1)%2=0 by omega]
  have neq : f 0≠(!f 0) := by cases f 0 <;> decide
  have eq := every (W.m+1)
  rw [wrap,if_neg (by omega)] at eq
  exact neq eq

end Erdos64ResetWalk


/- Length tests for splicing rings and for deleting a matching of pentagon wires. -/
namespace Erdos64ResetWalk
open SimpleGraph Erdos64MixedCount Erdos64MixedPieces Erdos64MixedSpectrum Erdos64MixedNetwork Erdos64MixedRings

theorem Passage.two_dyads {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G} (W : Passage L)
    {a b : ℕ} (shape : W.pattern a b 2) (lower : 2 ≤ a+b) (upper : a+b ≤ 6) (distant : b ≤ 2) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  by_cases small : a+b ≤ 4
  · exact .inl (W.lift shape (realize (by unfold Fits lo hi; omega)) (by decide))
  · exact .inr (W.lift shape (realize (by unfold Fits lo hi; omega)) (by decide))

/-- First-intersection possibilities along the two routes from the midpoint's neighboring pentagon. -/
theorem first_meeting {a b : ℕ} (lower : 3 ≤ a+b) (upper : a+b ≤ 6) (someB : 1 ≤ b)
    (fewB : b ≤ 2) : Attain a b 0 8 ∨ Attain a b 0 16 ∨ (a=4 ∧ b=1) := by
  have h : Fits a b 0 8 ∨ Fits a b 0 16 ∨ (a=4 ∧ b=1) := by unfold Fits lo hi;omega
  exact h.imp realize (fun h => h.imp_left realize)

/-- A pure three- or five-piece return allowed by the phase rule has only two possible obstructions. -/
theorem pure_short {a b : ℕ} (short : a+b=3 ∨ a+b=5) (spacing : 3*b ≤ a+b+4) :
    Attain a b 0 8 ∨ Attain a b 0 16 ∨ (a=3 ∧ b=0) ∨ (a=4 ∧ b=1) := by
  have h : Fits a b 0 8 ∨ Fits a b 0 16 ∨ (a=3 ∧ b=0) ∨ (a=4 ∧ b=1) := by
    unfold Fits lo hi; omega
  exact h.imp realize (fun h => h.imp_left realize)

/-- All the arbitrary dyad turns used in the single-dyad splices. The pairs (a,b) list
the numbers of adjacent and distant pentagon turns on the new ring. -/
theorem anchor_splice (C : ClosingDyad) {a b : ℕ}
    (cases' : (a=2 ∧ b=0) ∨ (a=1 ∧ b=1) ∨ (a=1 ∧ b=2) ∨
      (a=6 ∧ b=1) ∨ (a=4 ∧ b=1) ∨ (a=3 ∧ b=2)) :
    ∃ c, C.cost c ∧ (ShiftFits a b 0 8 c ∨ ShiftFits a b 0 16 c ∨ ShiftFits a b 0 32 c) := by
  let usable c := C.cost c ∧ (ShiftFits a b 0 8 c ∨ ShiftFits a b 0 16 c ∨ ShiftFits a b 0 32 c)
  have h : usable 2 ∨ usable 3 ∨ usable 4 ∨ usable 5 ∨ usable 6 ∨ usable 7 := by
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals cases C <;> norm_num [usable,ClosingDyad.cost,ShiftFits,Fits,lo,hi]
  rcases h with h|h|h|h|h|h
  exacts [⟨2,h⟩,⟨3,h⟩,⟨4,h⟩,⟨5,h⟩,⟨6,h⟩,⟨7,h⟩]

/-- If one wire is deleted from a pentagon, at most one port in a double link
can be unable to take a requested turn. A double link uses adjacent ports. -/
theorem parallel_pair (u v r : Fin 5) (uv : pentKind u v=.adjacent) :
    (pentKind u r≠.adjacent ∨ pentKind v r≠.adjacent) := by
  have diff (i j : Fin 5) (h : pentKind i j=.adjacent) : j-i=1 ∨ j-i=4 := by
    by_contra missing
    simp [pentKind,missing] at h
  by_contra! both
  have eq : r-u=(r-v)+(v-u) := by abel
  rcases diff u r both.1 with a|a <;> rcases diff v r both.2 with b|b <;>
    rcases diff u v uv with c|c <;> rw [a,b,c] at eq <;> exact absurd eq (by decide)

/-- Replacing a common triangle edge by its other two edges (or bypassing the
middle of a three-pentagon overlap) produces these lengths. -/
theorem triangle_detour {a b : ℕ} (pieces : a+b=3 ∨ a+b=5) (few : b ≤ 2) :
    Attain a b 1 16 := realize (by unfold Fits lo hi; omega)

/-- Splicing an all-adjacent pentagon triangle into two disjoint RAAAA
rings at two different vertices contributes five vertices at each junction. -/
theorem two_triangle_splices : Attain 7 0 2 (32-10) := by
  exact ⟨0,by decide,2,by decide,rfl⟩

theorem Passage.pure_five_spectrum {Q V : Type*} {G : SimpleGraph V} [Fintype V]
    {L : Layout Q G} (W : Passage L) (shape : W.pattern 4 1 0) :
    W.support.ncard=25 ∧ ∀ x y : ℕ, x≤4 → y≤1 → cycleGraph (11+3*x+y) ⊑ G.induce W.support := by
  obtain ⟨a,b,d⟩ := shape
  have total' := total W.turn
  have size := W.support_size
  refine ⟨by omega,?_⟩
  intro x y hx hy
  exact W.support_lift (a:=4) (b:=1) (d:=0) ⟨a,b,d⟩
    ⟨x,by omega,y,by omega,by simp [lo]⟩ (by omega)

end Erdos64ResetWalk


namespace Erdos64ResetWalk
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64MixedPieces Erdos64MixedSpectrum
open Erdos64MixedNetwork Erdos64MixedRings Erdos64MixedCount Erdos64ResetSpectrum
variable {Q V : Type*} {G : SimpleGraph V}

theorem close_unrestricted {a b d : ℕ} (pent : 1≤a+b) (size : 2≤a+b+d)
    (lower : a+b≤4*b+4+2*d) (upper : 4*b≤a+b+d+6) (space : 3*b≤a+b+4)
    (rbb : ¬(a=0 ∧ b=2 ∧ d=1)) (raaaa : ¬(a=4 ∧ b=0 ∧ d=1))
    (aaa : ¬(a=3 ∧ b=0 ∧ d=0)) (aaaab : ¬(a=4 ∧ b=1 ∧ d=0)) :
    ∃ k : ℕ, 2≤k ∧ Attain a b d (2^k) := by
  by_cases pure : d=0 → a+b≠3 ∧ a+b≠5
  · exact close_pent pent size lower upper space pure rbb raaaa
  push Not at pure
  obtain ⟨rfl,short⟩ := pure
  rcases pure_short (show a+b=3 ∨ a+b=5 by tauto) space with eight|sixteen|⟨pa,pb⟩|⟨pa,pb⟩
  exacts [⟨3,by decide,eight⟩,⟨4,by decide,sixteen⟩,
    (aaa ⟨pa,pb,rfl⟩).elim,(aaaab ⟨pa,pb,rfl⟩).elim]

/-- Starting with an allowed wire, these local choices suffice. The set of allowed
outgoing wires may depend on direction; it can encode a deleted matching and
the entry restrictions on parallel links. -/
structure LocalRule (L : Layout Q G) (allowed : Q × Fin 5 → Prop) where
  seed : Q × Fin 5
  seedAllowed : allowed seed
  seedCross : L.dest seed.1 seed.2 ≠ seed.1
  chooseExit : ∀ (prev : Q × Fin 5), allowed prev → L.dest prev.1 prev.2 ≠ prev.1 →
    ∀ far : Bool, let entry := L.mate prev
      ∃ j, allowed (entry.1,j) ∧ j≠entry.2 ∧ L.dest entry.1 j≠entry.1 ∧
        (¬(L.tile entry.1).isPent → Regular (numbering entry.2) (numbering j)) ∧
        ((L.tile entry.1).isPent → pentKind entry.2 j=pentTurn far ∧ L.dest entry.1 j≠prev.1)

set_option maxHeartbeats 900000 in
theorem surviving_ring [Finite Q] [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (avoid : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (allowed : Q × Fin 5 → Prop)
    (z : ℕ → Q × Fin 5) (out : ℕ → Fin 5) (c : ℕ → Fin 4)
    (enabled : ∀ i,allowed ((z i).1,out i))
    (step : ∀ i,z (i+1)=L.mate ((z i).1,out i))
    (cross : ∀ i,(z i).1≠(z (i+1)).1)
    (neq : ∀ i : ℕ, 0 < i → (z i).2≠out i)
    (reset : ∀ i : ℕ, ¬(L.tile (z i).1).isPent → c (i+1)=1)
    (advance : ∀ i : ℕ, 0 < i → (L.tile (z i).1).isPent → c (i+1)=c i+1)
    (dyad : ∀ i : ℕ, 0 < i → ¬(L.tile (z i).1).isPent → Regular (numbering (z i).2) (numbering (out i)))
    (policy : ∀ i,(L.tile (z (i+1)).1).isPent →
      pentKind (z (i+1)).2 (out (i+1))=pentTurn (decide (c (i+1)=3)) ∧ (z (i+2)).1≠(z i).1) :
    ∃ W : Passage L, (W.pattern 0 2 1 ∨ W.pattern 4 0 1 ∨ W.pattern 3 0 0 ∨ W.pattern 4 1 0) ∧
      ∀ i,allowed (W.q i,W.ex' i) := by
  classical
  obtain ⟨s,m,q,en,ex',hm,piece,leave,enter,ports,mates,_,inj,endEq⟩ :=
    first_ring z out L.mate (L.mate_involutive cubic) step cross neq
  have wires := L.ring_wires hm q en ex' mates
  let R := L.ring q en ex' wires
  let P (i : Fin (m+1)) := (L.tile (q i)).isPent
  let p (i : ℕ) := decide (L.tile (z i).1).isPent
  let t (i : Fin m) := (L.tile (q i.succ)).turn (en i.succ) (ex' i.succ)
  let v := (L.tile (q 0)).turn (en 0) (ex' 0)
  let all (i : Fin (m+1)) := (L.tile (q i)).turn (en i) (ex' i)
  have consEq : all=Fin.cons v t := funext (fun i => Fin.cases rfl (fun j => rfl) i)
  have fp (u : ℕ) : p u=true ↔ (L.tile (z u).1).isPent := by simp [p]
  have translate (i : Fin m) : q i.succ=(z (s+i.val+1)).1 := by simpa [Nat.add_assoc] using piece i.succ
  have headP : q 0=(z s).1 := by simpa using piece 0
  have reg (i : Fin m) (h : ¬P i.succ) : Regular (numbering (en i.succ)) (numbering (ex' i.succ)) := by
    change ¬(L.tile (q i.succ)).isPent at h
    rw [enter,leave];rw [piece] at h;exact dyad _ (by simp) h
  have route (i : Fin m) (k : ℕ) (h : (t i).cost k) : R.path i.succ k :=
    (L.tile (q i.succ)).turn_path (ports _) (reg i) h
  have tailcount := pent_count t p (s+1) (fun i => by
    rw [add_right_comm s 1 i.val,fp,←translate];exact (L.tile (q i.succ)).turn_pent _ _)
  have distant : count t .distant=tally (marked p c) (s+1) m := by
    rw [count,card_filter,←sum_bits]
    apply sum_congr rfl
    intro i _
    rw [add_right_comm s 1 i.val]
    by_cases yes : P i.succ
    · have yes' : (L.tile (q i.succ)).isPent := yes
      have now := (translate i) ▸ yes'
      have h := (policy (s+i.val) now).1
      simp only [t,Tile.turn,if_pos yes',enter,leave,Fin.val_succ,←Nat.add_assoc,h,
        marked,(fp _).mpr now,Bool.true_and]
      by_cases e : c (s+i.val+1)=3 <;> simp [e,pentTurn]
    · have np : ¬(L.tile (q i.succ)).isPent := yes
      have miss : p (s+i.val+1)=false := by simp [p,←translate,np]
      simp [t,Tile.turn,np,marked,miss]
  have sched := bounds p c (fun j h => reset j (by simpa [p] using h))
    (fun j hj h => advance j hj ((fp _).mp h)) (s+1) m (by omega)
  dsimp only at sched
  rw [←distant,←tailcount] at sched
  have tailSize := total t
  have sum := total all
  have phase := (c (s+1)).isLt
  have power_large {k : ℕ} (hk : 2≤k) : 3≤2^k :=
    le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) hk)
  by_cases closeP : P 0
  · let W : Passage L := ⟨m,q,en,ex',ports,wires,Fin.cases (fun h => (h closeP).elim) reg⟩
    change ∃ W : Passage L,_ 
    refine ⟨W,?_,?_⟩
    · change (count all .adjacent=0 ∧ count all .distant=2 ∧ count all .central=1) ∨
          (count all .adjacent=4 ∧ count all .distant=0 ∧ count all .central=1) ∨
          (count all .adjacent=3 ∧ count all .distant=0 ∧ count all .central=0) ∨
          (count all .adjacent=4 ∧ count all .distant=1 ∧ count all .central=0)
      have notD : v≠.central := ((L.tile (q 0)).turn_pent _ _).mpr closeP
      have cent : count all .central=count t .central := by simp [consEq,count_cons,notD]
      let bit := if v=.distant then 1 else 0
      have how : count all .distant=bit+count t .distant := by rw [consEq,count_cons]
      have bitBound : bit≤1 := by dsimp [bit];split <;> omega
      have counts :
          1≤count all .adjacent+count all .distant ∧ 2≤count all .adjacent+count all .distant+count all .central ∧
          count all .adjacent+count all .distant≤4*count all .distant+4+2*count all .central ∧
          4*count all .distant≤count all .adjacent+count all .distant+count all .central+6 ∧
          3*count all .distant≤count all .adjacent+count all .distant+4 := by omega
      by_contra exs
      have triangle := fun h => exs (Or.inl h)
      have five := fun h => exs (Or.inr (Or.inl h))
      have aaa := fun h => exs (Or.inr (Or.inr (Or.inl h)))
      have aaaab := fun h => exs (Or.inr (Or.inr (Or.inr h)))
      obtain ⟨k,hk,hit⟩ := close_unrestricted (a:=count all .adjacent) (b:=count all .distant) (d:=count all .central)
        counts.1 counts.2.1 counts.2.2.1 counts.2.2.2.1 counts.2.2.2.2 triangle five aaa aaaab
      exact avoid ⟨k,hk,W.lift ⟨rfl,rfl,rfl⟩ hit (power_large hk)⟩
    · intro i
      change allowed (q i, ex' i)
      simpa only [piece,leave] using enabled (s+i.val)
  · have phaseOne := reset s (by rwa [←headP])
    have doubleLink (short : m=1) : count t .central=1 := by
      have allD : ∀ i,t i=.central := by
        intro i
        have zero : i.val=0 := by have := i.isLt;omega
        by_contra ne
        have yes := ((L.tile (q i.succ)).turn_pent _ _).mp ne
        rw [translate,zero,Nat.add_zero] at yes
        have h := (policy s yes).2
        rw [short] at endEq
        exact h endEq
      simp [count,allD,short]
    rw [phaseOne] at sched
    simp only [Fin.val_one] at sched
    let C := shape (numbering (en 0)) (numbering (ex' 0))
    obtain ⟨k,hk,cost,hc,l,hit,sizes⟩ := close_dyad (a:=count t .adjacent) (b:=count t .distant)
      (d:=count t .central) C (by omega) (by intro eq;apply doubleLink;omega) (by omega) (by omega)
    obtain ⟨f,ok,hs⟩ := weights t hit
    exfalso
    refine avoid ⟨k,hk,R.lift (Fin.cons cost f)
      (Fin.cases ((L.tile (q 0)).dyad_paths closeP (ports 0) hc) (fun i => route i _ (ok i))) ?_ (power_large hk)⟩
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hs,Nat.add_comm] using sizes

/-- If an allowed-wire system locally supports every scheduled transition,
then a counterexample has one of the four short rings using its allowed wires. -/
theorem LocalRule.forces [Finite Q] [Fintype V] [DecidableRel G.Adj] {L : Layout Q G}
    {allowed : Q × Fin 5 → Prop} (rule : LocalRule L allowed) (cubic : ∀ x,G.degree x=3)
    (avoid : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ W : Passage L, (W.pattern 0 2 1 ∨ W.pattern 4 0 1 ∨ W.pattern 3 0 0 ∨ W.pattern 4 1 0) ∧
      ∀ i,allowed (W.q i,W.ex' i) := by
  classical
  let E := {e : Q × Fin 5 // allowed e ∧ L.dest e.1 e.2 ≠ e.1}
  let entry (e : E) := L.mate e.val
  let pick (e : E) (c : Fin 4) :=
    (rule.chooseExit e.val e.property.1 e.property.2 (decide (c=3))).choose
  have spec (e : E) (c : Fin 4) := (rule.chooseExit e.val e.property.1 e.property.2 (decide (c=3))).choose_spec
  let next (v : E × Fin 4) : E × Fin 4 :=
    (⟨((entry v.1).1,pick v.1 v.2),(spec v.1 v.2).1,(spec v.1 v.2).2.2.1⟩,
     if (L.tile (entry v.1).1).isPent then v.2+1 else 1)
  let h : ℕ → E × Fin 4 := Nat.rec (⟨rule.seed,rule.seedAllowed,rule.seedCross⟩,1) (fun _ => next)
  let z : ℕ → Q × Fin 5 := fun n => match n with | 0 => rule.seed | t+1 => entry (h t).1
  let c : ℕ → Fin 4 := fun n => match n with | 0 => 1 | t+1 => (h t).2
  let out (i : ℕ) := (h i).1.val.2
  have source (i : ℕ) : (z i).1=(h i).1.val.1 := by cases i <;> rfl
  have wire (i : ℕ) : ((z i).1,out i)=(h i).1.val := by rw [source]
  apply surviving_ring L cubic avoid allowed z out c
  · intro i;rw [wire];exact (h i).1.property.1
  · intro i;rw [wire]
  · intro i;rw [source i];exact (h i).1.property.2.symm
  · rintro (_|i) pos
    · omega
    · exact (spec (h i).1 (h i).2).2.1.symm
  · rintro (_|i) np
    · rfl
    · exact if_neg np
  · rintro (_|i) pos pp
    · omega
    · exact if_pos pp
  · rintro (_|i) pos np
    · omega
    · exact (spec (h i).1 (h i).2).2.2.2.1 np
  · intro i pp
    have both := (spec (h i).1 (h i).2).2.2.2.2 pp
    exact ⟨both.1,by rw [source i];exact both.2⟩

end Erdos64ResetWalk



/- Avoiding one deleted port at each pentagon of a cubic layout. -/
namespace Erdos64PentagonMatching
open SimpleGraph Function Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedLocal
open Erdos64DyadFactor Erdos64ResetWalk Erdos64MixedSpectrum

variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- We only need a bound on the number of deleted ports at the *source* of an edge. -/
structure Mask (L : Layout Q G) where
  deleted : Q × Fin 5 → Prop
  pent : ∀ z, deleted z → (L.tile z.1).isPent
  unique : ∀ q i j, deleted (q,i) → deleted (q,j) → i=j

/-- An incoming port is restricted only on a double link. -/
def Mask.bad (M : Mask L) (z : Q × Fin 5) : Prop :=
  (L.tile z.1).isPent ∧ ∃ j r, z.2≠j ∧ L.dest z.1 z.2=L.dest z.1 j ∧
    pentKind z.2 j=.adjacent ∧ M.deleted (z.1,r) ∧ pentKind z.2 r=.adjacent

def Mask.allowed (M : Mask L) (e : Q × Fin 5) := ¬M.deleted e ∧ ¬M.bad (L.mate e)

private theorem choices (i : Fin 5) (far : Bool) :
    ∃ j k : Fin 5,i≠j ∧ i≠k ∧ j≠k ∧ pentKind i j=pentTurn far ∧ pentKind i k=pentTurn far := by
  cases far
  · exact ⟨i+1,i+4,by simp,by simp,fun h => (by decide : (1 : Fin 5)≠4) (add_left_cancel h),
      by simp [pentKind,pentTurn],by simp [pentKind,pentTurn]⟩
  · exact ⟨i+2,i+3,by simp,by simp,fun h => (by decide : (2 : Fin 5)≠3) (add_left_cancel h),
      by simp [pentKind,pentTurn],by simp [pentKind,pentTurn]⟩

section
variable [Fintype V] [DecidableRel G.Adj] (L) (cubic : ∀ x,G.degree x=3)
  (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)

include cubic no8

/-- The two ports of any double link at a pentagon must be adjacent. -/
theorem double_adj {q d : Q} (pq : (L.tile q).isPent) {i j u v : Fin 5}
    (w : L.Wired (q,i) (d,u)) (w' : L.Wired (q,j) (d,v)) (ne : i≠j) :
    pentKind i j=.adjacent := by
  by_contra n
  have far : pentKind i j=.distant := by unfold pentKind at *;split at * <;> simp_all
  obtain ⟨a,b,ha,hb,sum⟩ := distant_makes_eight ((L.tile d).four_or_five (L.other_ports cubic w w' ne))
  rw [←far] at ha
  exact no8 (sum ▸ L.two_lift w w' ((L.tile q).pent_paths pq ne ha) hb (by omega))

theorem double_peripheral {q d : Q} (pq : (L.tile q).isPent) (dd : ¬(L.tile d).isPent)
    {i j u v : Fin 5} (w : L.Wired (q,i) (d,u)) (w' : L.Wired (q,j) (d,v)) (ne : i≠j) :
    numbering u≠none ∧ numbering v≠none := by
  have uv : v≠u := L.other_ports cubic w w' ne
  have kind := double_adj L cubic no8 pq w w' ne
  have impossible (r : Regular (numbering v) (numbering u)) : False := by
    have left : (L.tile q).Path i j 2 := (L.tile q).pent_paths pq ne (by rw [kind];exact Or.inl rfl)
    have right : (L.tile d).Path v u 6 := (L.tile d).central_paths dd r (Or.inr (Or.inr (Or.inl rfl)))
    exact no8 (L.two_lift (a:=2) (b:=6) w w' left right (by decide))
  have distinct := numbering.injective.ne uv
  constructor
  · intro hu;exact impossible (.inr ⟨hu,fun hv => distinct (hv.trans hu.symm)⟩)
  · intro hv;exact impossible (.inl ⟨hv,fun hu => distinct (hv.trans hu.symm)⟩)

include no4

theorem Mask.pent_exit_allowed (M : Mask L) {q : Q} (p : (L.tile q).isPent) (j : Fin 5)
    (keep : ¬M.deleted (q,j)) : M.allowed (q,j) := by
  refine ⟨keep,?_⟩
  let z := L.mate (q,j)
  have back : L.dest z.1 z.2=q := congrArg Prod.fst (L.mate_involutive cubic (q,j))
  rintro ⟨pent,k,r,ne,eq,_,_,_⟩
  change z.2≠k at ne
  exact ne (L.same_pent_dest cubic no4 no8 pent (by change (L.tile (L.dest z.1 z.2)).isPent;rw [back];exact p) eq)

/-- On a double link whose first port is restricted, the other is always permitted. -/
theorem Mask.partner (M : Mask L) {q : Q} {i j : Fin 5}
    (p : (L.tile q).isPent) (ne : i≠j) (same : L.dest q i=L.dest q j)
    (bad : M.bad (q,i)) : ¬M.bad (q,j) := by
  obtain ⟨_,k,r,ik,eq,_,mr,ar⟩ := bad
  rintro ⟨_,h,s,jh,eq',_,ms,as'⟩
  have wi := L.dest_wire (L.pent_cross cubic no4 p i)
  have wj := L.dest_wire (L.pent_cross cubic no4 p j)
  rw [←same] at wj
  have adj := double_adj L cubic no8 p wi wj ne
  obtain rfl := M.unique q r s mr ms
  exact (parallel_pair i j r adj).elim (fun n => n ar) (fun n => n as')

theorem Mask.pent_continue (M : Mask L) {q : Q} (p : (L.tile q).isPent) (i : Fin 5)
    (good : ¬M.bad (q,i)) (far : Bool) :
    ∃ j, M.allowed (q,j) ∧ j≠i ∧ pentKind i j=pentTurn far ∧ L.dest q j≠L.dest q i := by
  classical
  obtain ⟨j,k,ij,ik,jk,hj,hk⟩ := choices i far
  have wi := L.dest_wire (L.pent_cross cubic no4 p i)
  have no_two_back (ja : L.dest q j=L.dest q i) (ka : L.dest q k=L.dest q i) : False := by
    have wj := L.dest_wire (L.pent_cross cubic no4 p j)
    have wk := L.dest_wire (L.pent_cross cubic no4 p k)
    rw [ja] at wj;rw [ka] at wk
    exact L.no_triple cubic no8 p wi wj wk ij ik jk
  have mixed (u r : Fin 5) (iu : i≠u) (ku : pentKind i u=pentTurn far) (kr : pentKind i r=pentTurn far)
      (back : L.dest q u=L.dest q i) (removed : M.deleted (q,r)) : False := by
    have wu := L.dest_wire (L.pent_cross cubic no4 p u)
    rw [back] at wu
    have adj := double_adj L cubic no8 p wi wu iu
    exact good ⟨p,u,r,iu,back.symm,adj,removed,kr.trans (ku.symm.trans adj)⟩
  have pick : (¬M.deleted (q,j) ∧ L.dest q j≠L.dest q i) ∨ (¬M.deleted (q,k) ∧ L.dest q k≠L.dest q i) := by
    by_contra! h
    by_cases dj : M.deleted (q,j)
    · have dk := fun d => jk (M.unique _ _ _ dj d)
      exact mixed k j ik hk hj (h.2 dk) dj
    · have jb := h.1 dj
      by_cases dk : M.deleted (q,k)
      · exact mixed j k ij hj hk jb dk
      · exact no_two_back jb (h.2 dk)
  rcases pick with s|s
  exacts [⟨j,M.pent_exit_allowed L cubic no4 no8 p j s.1,ij.symm,hj,s.2⟩,
    ⟨k,M.pent_exit_allowed L cubic no4 no8 p k s.1,ik.symm,hk,s.2⟩]

theorem Mask.dyad_continue (M : Mask L) {d : Q} (dd : ¬(L.tile d).isPent) (i : Fin 5) :
    ∃ j, M.allowed (d,j) ∧ Regular (numbering i) (numbering j) ∧ L.dest d j≠d := by
  classical
  obtain ⟨j,reg,cross⟩ := L.dyad_turn cubic no4 dd i
  have keep (v : Fin 5) : ¬M.deleted (d,v) := fun h => dd (M.pent _ h)
  by_cases bad : M.bad (L.mate (d,j))
  · let z := L.mate (d,j)
    have back : L.dest z.1 z.2=d := congrArg Prod.fst (L.mate_involutive cubic (d,j))
    have incoming : M.bad (z.1,z.2) := bad
    obtain ⟨p,k,r,ne,same,_,_,_⟩ := bad
    change (L.tile z.1).isPent at p
    change z.2≠k at ne
    change L.dest z.1 z.2=L.dest z.1 k at same
    have next : L.dest z.1 k=d := same.symm.trans back
    let v := (L.mate (z.1,k)).2
    have w : L.Wired (z.1,z.2) (d,j) := L.wired_symm (L.wire_of_cross cross.symm)
    have wk : L.Wired (z.1,k) (d,v) := by
      have h := L.dest_wire (L.pent_cross cubic no4 p k)
      rwa [next] at h
    have ends := double_peripheral L cubic no8 p dd w wk ne
    have mid : numbering i=none := reg.elim And.left (fun h => (ends.1 h.1).elim)
    have pair := L.mate_of_wire cubic (L.wired_symm wk)
    have good : ¬M.bad (z.1,k) := M.partner L cubic no4 no8 p ne same incoming
    refine ⟨v,⟨keep _,by rwa [pair]⟩,.inl ⟨mid,ends.2⟩,?_⟩
    change (L.mate (d,v)).1≠d
    rw [pair];exact wk.1
  · exact ⟨j,⟨keep j,bad⟩,reg,cross⟩

theorem Mask.local_rule [Nonempty Q] (M : Mask L) : Nonempty (LocalRule L M.allowed) := by
  classical
  have initial : ∃ z,M.allowed z ∧ L.dest z.1 z.2≠z.1 := by
    let q := Classical.arbitrary Q
    by_cases p : (L.tile q).isPent
    · have free : ∃ i,¬M.deleted (q,i) := by
        by_cases m : M.deleted (q,0)
        · exact ⟨1,fun n => (by decide : (0 : Fin 5)≠1) (M.unique _ _ _ m n)⟩
        · exact ⟨0,m⟩
      obtain ⟨i,hi⟩ := free
      exact ⟨(q,i),M.pent_exit_allowed L cubic no4 no8 p _ hi,L.pent_cross cubic no4 p i⟩
    · obtain ⟨j,ok,_,wire⟩ := M.dyad_continue L cubic no4 no8 p 0
      exact ⟨(q,j),ok,wire⟩
  obtain ⟨z,valid,out⟩ := initial
  refine ⟨⟨z,valid,out,?_⟩⟩
  intro prev ok _ far
  let e := L.mate prev
  have back : L.dest e.1 e.2=prev.1 := congrArg Prod.fst (L.mate_involutive cubic prev)
  by_cases p : (L.tile e.1).isPent
  · obtain ⟨j,aj,ne,kind,avoid⟩ := M.pent_continue L cubic no4 no8 p e.2 ok.2 far
    exact ⟨j,aj,ne,L.pent_cross cubic no4 p j,fun n => (n p).elim,fun _ => ⟨kind,back ▸ avoid⟩⟩
  · obtain ⟨j,aj,reg,out⟩ := M.dyad_continue L cubic no4 no8 p e.2
    have ne : j≠e.2 := by rintro rfl;rcases reg with ⟨a,b⟩|⟨a,b⟩ <;> exact b a
    exact ⟨j,aj,ne,out,fun _ => reg,fun yes => (p yes).elim⟩

end

def Exceptional (W : Passage L) := W.pattern 0 2 1 ∨ W.pattern 4 0 1 ∨ W.pattern 3 0 0 ∨ W.pattern 4 1 0

/-- A transversal with at most one deleted outgoing wire per pentagon is sufficient. -/
theorem Mask.forces [Finite Q] [Nonempty Q] [Fintype V] [DecidableRel G.Adj]
    (M : Mask L) (cubic : ∀ x,G.degree x=3)
    (hits : ∀ W : Passage L,Exceptional W → ∃ i,M.deleted (W.q i,W.ex' i)) :
    ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra avoid
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  obtain ⟨rule⟩ := M.local_rule L cubic no4 no8
  obtain ⟨W,pat,valid⟩ := rule.forces cubic avoid
  obtain ⟨i,removed⟩ := hits W pat
  exact (valid i).1 removed

end Erdos64PentagonMatching


namespace Erdos64CrownOverlap
open SimpleGraph Function Erdos64MixedNetwork Erdos64MixedRings Erdos64MixedSpectrum Erdos64ResetWalk

/-- Three numerical tests for the complementary arcs. -/
theorem pure_six {a b : ℕ} (n : a+b=6) (few : b≤4) (someB : b≠0) : Attain a b 0 16 :=
  realize (by unfold Fits lo hi;omega)

theorem pure_eight {a b : ℕ} (n : a+b=8) (few : b≤4) : Attain a b 0 16 ∨ Attain a b 0 32 := by
  have h : Fits a b 0 16 ∨ Fits a b 0 32 := by unfold Fits lo hi;omega
  exact h.imp realize realize

theorem odd_mixed {a b : ℕ} (n : a+b=3 ∨ a+b=5 ∨ a+b=7) (few : b≤3) :
    Attain a b 1 16 ∨ Attain a b 1 32 := by
  have h : Fits a b 1 16 ∨ Fits a b 1 32 := by unfold Fits lo hi;omega
  exact h.imp realize realize

/-- With a nonempty overlap at two or more pentagons, one of the two ways
to join the ends through the pure crown has an odd number of pentagons. -/
theorem two_arc_sizes {s r : ℕ} (gap : 1 ≤ s ∧ s ≤ 3) (arc : 1 ≤ r ∧ r ≤ 4) :
    let p := 4-s+r
    let q := 4-s+(5-r)
    (p=3 ∨ p=5 ∨ p=7) ∨ (q=3 ∨ q=5 ∨ q=7) := by dsimp;omega

/-- Outside a single shared ordinary-ordinary or distinguished-distinguished pentagon,
the physical junction contributes the indicated four or five vertices. -/
theorem ordinary_junction : Attain 6 2 0 (32-5) := ⟨3,by decide,0,by decide,rfl⟩
theorem distinguished_junction : Attain 8 0 0 (32-4) := ⟨4,by decide,0,by decide,rfl⟩
theorem mixed_ordinary_junction : Attain 6 1 1 (32-5) := ⟨3,by decide,0,by decide,rfl⟩
theorem triangle_with_two_crowns (d b : ℕ) (sum : d+b=2) : Attain 7 b d (32-10) :=
  ⟨0,by omega,2,by omega,by unfold lo;omega⟩

/-- Five adjacent quotient pieces, with index zero reserved for the distinguished turn. -/
structure Crown {P : Type*} (J : SimpleGraph P) where
  q : Fin 5 ↪ P
  next : ∀ i,J.Adj (q i) (q (i+1))

abbrev SquareFree {P : Type*} (J : SimpleGraph P) :=
  ∀ ⦃x y u v⦄, x≠y → J.Adj x u → J.Adj y u → J.Adj x v → J.Adj y v → u=v

namespace Crown
variable {P : Type*} {J : SimpleGraph P} (C : Crown J)

private theorem ne_offset (i a b : Fin 5) (h : a≠b) : i+a≠i+b :=
  fun eq => h (add_left_cancel eq)

/-- Every quotient five-cycle is induced in a square-free graph. -/
theorem no_chord (sq : SquareFree J) (i : Fin 5) : ¬J.Adj (C.q i) (C.q (i+2)) := by
  intro chord
  have e23 : J.Adj (C.q (i+2)) (C.q (i+3)) := by simpa only [add_assoc,show (1:Fin 5)+1=2 by decide,show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide] using C.next (i+2)
  have e34 : J.Adj (C.q (i+3)) (C.q (i+4)) := by simpa only [add_assoc,show (1:Fin 5)+1=2 by decide,show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide] using C.next (i+3)
  have e40 : J.Adj (C.q i) (C.q (i+4)) := by simpa [add_assoc] using (C.next (i+4)).symm
  have ne : C.q i ≠ C.q (i+3) := C.q.injective.ne (by intro h;exact (by decide : (0 : Fin 5)≠3) (add_left_cancel (show i+0=i+3 by rw [add_zero];exact h)))
  exact C.q.injective.ne (ne_offset i 2 4 (by decide)) (sq ne chord e23.symm e40 e34)

private theorem offsets (i j : Fin 5) : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by
  have eq : j=i+(j-i) := by abel
  generalize h : j-i=k at eq
  fin_cases k <;> simp_all

/-- In a five-cycle, every two distinct nonadjacent vertices have a common
neighbor on the cycle. Its uniqueness comes from the ambient square-free graph. -/
theorem middle {x y : P} (hx : x∈Set.range C.q) (hy : y∈Set.range C.q)
    (diff : x≠y) (far : ¬J.Adj x y) : ∃ z∈Set.range C.q,J.Adj x z ∧ J.Adj y z := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  rcases offsets i j with rfl|rfl|rfl|rfl|rfl
  · exact (diff rfl).elim
  · exact (far (C.next i)).elim
  · exact ⟨_,⟨i+1,rfl⟩,C.next i,by simpa only [add_assoc,show (1:Fin 5)+1=2 by decide,show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide] using (C.next (i+1)).symm⟩
  · exact ⟨_,⟨i+4,rfl⟩,by simpa [add_assoc] using (C.next (i+4)).symm,by simpa only [add_assoc,show (1:Fin 5)+1=2 by decide,show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide] using C.next (i+3)⟩
  · exact (far (by simpa [add_assoc] using (C.next (i+4)).symm)).elim

theorem shared_middle (D : Crown J) (sq : SquareFree J) (i : Fin 5)
    (hi : C.q i∈Set.range D.q) (hj : C.q (i+2)∈Set.range D.q) : C.q (i+1)∈Set.range D.q := by
  have diff : C.q i≠C.q (i+2) := C.q.injective.ne (by intro h;exact (by decide : (0 : Fin 5)≠2) (add_left_cancel (show i+0=i+2 by rw [add_zero];exact h)))
  obtain ⟨v,hv,a,b⟩ := D.middle hi hj diff (C.no_chord sq i)
  have eq := sq diff (C.next i) (by simpa only [add_assoc,show (1:Fin 5)+1=2 by decide,show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide] using (C.next (i+1)).symm) a b
  exact eq.symm ▸ hv

/-- If one vertex is absent, the intersection is contained in three consecutive vertices.
The middle is forced whenever the two ends occur. -/
theorem common_arc (D : Crown J) (sq : SquareFree J) {i : Fin 5}
    (missing : C.q i∉Set.range D.q) :
    ∃ t : Fin 5, (∀ j,C.q j∈Set.range D.q → j=t ∨ j=t+1 ∨ j=t+2) ∧
      (C.q t∈Set.range D.q → C.q (t+2)∈Set.range D.q → C.q (t+1)∈Set.range D.q) := by
  have gap : ¬(C.q (i+4)∈Set.range D.q ∧ C.q (i+1)∈Set.range D.q) := by
    intro h
    have right : C.q (i+4+2)∈Set.range D.q := by
      simpa only [add_assoc,show (4:Fin 5)+2=1 by decide] using h.2
    have fill := C.shared_middle D sq (i+4) h.1 right
    exact missing (by simpa [add_assoc] using fill)
  by_cases fourth : C.q (i+4)∈Set.range D.q
  · refine ⟨i+2,?_,C.shared_middle D sq _⟩
    intro j hj
    rcases offsets i j with rfl|rfl|rfl|rfl|rfl
    · exact (missing hj).elim
    · exact (gap ⟨fourth,hj⟩).elim
    · exact .inl rfl
    · exact .inr (.inl (by rw [add_assoc,show (2:Fin 5)+1=3 by decide]))
    · exact .inr (.inr (by rw [add_assoc,show (2:Fin 5)+2=4 by decide]))
  · refine ⟨i+1,?_,C.shared_middle D sq _⟩
    intro j hj
    rcases offsets i j with rfl|rfl|rfl|rfl|rfl
    · exact (missing hj).elim
    · exact .inl rfl
    · exact .inr (.inl (by rw [add_assoc,show (1:Fin 5)+1=2 by decide]))
    · exact .inr (.inr (by rw [add_assoc,show (1:Fin 5)+2=3 by decide]))
    · exact (fourth hj).elim

def opposite : Set P := {C.q 2,C.q 3}

theorem opposite_far (sq : SquareFree J) {x : P} (hx : x∈C.opposite) :
    x≠C.q 0 ∧ ¬J.Adj (C.q 0) x := by
  rcases (show x=C.q 2 ∨ x=C.q 3 from hx) with rfl|rfl
  · exact ⟨C.q.injective.ne (by decide),by simpa using C.no_chord sq 0⟩
  · refine ⟨C.q.injective.ne (by decide),?_⟩
    intro h
    exact C.no_chord sq 3 (by simpa only [show (3:Fin 5)+2=0 by decide] using h.symm)

/-- The intersection of two separate crowns is contained in their distinguished
vertices, possibly together with the common midpoint adjacent to both. -/
def Separated (D : Crown J) := ∀ x, x∈Set.range C.q → x∈Set.range D.q →
  x=C.q 0 ∨ x=D.q 0 ∨ (J.Adj (C.q 0) x ∧ J.Adj (D.q 0) x)

theorem opposite_disjoint (D : Crown J) (sq : SquareFree J) (h : C.Separated D) :
    Disjoint C.opposite D.opposite := by
  apply Set.disjoint_left.mpr
  intro x c d
  have mem (A : Crown J) (u : x∈A.opposite) : x∈Set.range A.q := by
    rcases (show x=A.q 2 ∨ x=A.q 3 from u) with rfl|rfl
    exacts [⟨2,rfl⟩,⟨3,rfl⟩]
  have hc := C.opposite_far sq c
  have hd := D.opposite_far sq d
  exact (h x (mem C c) (mem D d)).elim hc.1 (fun e => e.elim hd.1 (fun f => hc.2 f.1))

end Crown
end Erdos64CrownOverlap


/- Reconnecting paths at a shared pentagon in the original graph. -/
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


/- Remove one piece from a ring, retaining the actual two wires at the cut. -/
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


/- A single shared ordinary pentagon can be spliced for any labeling or orientation. -/


/- A single shared ordinary pentagon can be spliced for any labeling or orientation. -/
namespace Erdos64SingleSplice
open SimpleGraph Function Erdos64MixedSpectrum Erdos64MixedPieces Erdos64MixedRings Erdos64MixedNetwork Erdos64ResetWalk
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def SamePair {X : Type*} (a b x y : X) := a=x ∧ b=y ∨ a=y ∧ b=x

private theorem shift3 (a x : Fin 5) (p : x≠a) (q : x≠a+1) :
    x=a+2 ∨ x=a+3 ∨ x=a+4 := by
  have e : x=a+(x-a) := by abel
  generalize h : x-a=k at e
  fin_cases k <;> simp_all

/-- In the four vertices left by omitting one point of a pentagon there is a
unique perfect matching of adjacent ports. Normalize the first pair to a,a+1. -/
private theorem other_edge (a k l : Fin 5) (ak : k≠a) (al : l≠a) (bk : k≠a+1) (bl : l≠a+1)
    (kl : k≠l) (near : pentKind k l=.adjacent) :
    SamePair k l (a+2) (a+3) ∨ SamePair k l (a+3) (a+4) := by
  rcases shift3 a k ak bk with rfl|rfl|rfl <;> rcases shift3 a l al bl with rfl|rfl|rfl <;>
    simp_all [SamePair,pentKind,add_sub_add_left_eq_sub]

private def frame (a : Fin 5) (forward : Bool) : Fin 5 ↪ Fin 5 where
  toFun i := if forward then a+i else a-i
  inj' := by cases forward <;> intro x y h <;> simp_all

private theorem frame_step (f : Fin 5 ↪ V) (edge : ∀ i,G.Adj (f i) (f (i+1)))
    (a : Fin 5) (fw : Bool) (i : Fin 5) :
    G.Adj ((frame a fw).trans f i) ((frame a fw).trans f (i+1)) := by
  cases fw
  · change G.Adj (f (a-i)) (f (a-(i+1)))
    have h := (edge (a-(i+1))).symm
    rwa [show a-(i+1)+1=a-i by abel] at h
  · change G.Adj (f (a+i)) (f (a+(i+1)))
    simpa [add_assoc] using edge (a+i)

private theorem Outside.ordered {S : Set V} (f : Fin 5 ↪ V) {a b u v : Fin 5} {n : ℕ}
    (p : Outside G S (f a) (f b) n) (same : SamePair a b u v) : Outside G S (f u) (f v) n := by
  rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [p,p.symm]

private theorem ordered_cross {S T : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    (a k l : Fin 5) (ak : k≠a) (al : l≠a) (bk : k≠a+1) (bl : l≠a+1)
    (kl : k≠l) (near : pentKind k l=.adjacent) {n r : ℕ}
    (p : Outside G S (f a) (f (a+1)) n) (q : Outside G T (f k) (f l) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+5) ⊑ G := by
  have restrict {U : Set V} (dis : Disjoint U (Set.range f)) (e : Fin 5 ↪ Fin 5) :
      Disjoint U (Set.range (e.trans f)) := dis.mono_right (by rintro x ⟨i,rfl⟩;exact ⟨_,rfl⟩)
  rcases other_edge a k l ak al bk bl kl near with h|h
  · let e := frame a true
    have op : Outside G S ((e.trans f) 0) ((e.trans f) 1) n := by simpa [e,frame] using p
    exact adjacent_cross (e.trans f) (frame_step f edges _ _) op (q.ordered f h) st (restrict sf e) (restrict tf e)
  · let e := frame (a+1) false
    have op : Outside G S ((e.trans f) 0) ((e.trans f) 1) n := by simpa [e,frame] using p.symm
    have oq := (q.ordered f h).symm
    have left : a+1-2=a+4 := by
      calc a+1-2=a+((1:Fin 5)-2) := by abel
           _ = _ := congrArg (fun t : Fin 5 => a+t) (by decide : (1:Fin 5)-2=4)
    have right : a+1-3=a+3 := by
      calc a+1-3=a+((1:Fin 5)-3) := by abel
           _ = _ := congrArg (fun t : Fin 5 => a+t) (by decide : (1:Fin 5)-3=3)
    have ok : Outside G T ((e.trans f) 2) ((e.trans f) 3) r := by simpa [e,frame,left,right] using oq
    exact adjacent_cross (e.trans f) (frame_step f edges _ _) op ok st (restrict sf e) (restrict tf e)

/-- The ordinary-ordinary splice increases the exterior vertex count by precisely five. -/
theorem ordinary_cross {S T : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b k l : Fin 5} (ab : pentKind a b=.adjacent) (kl : pentKind k l=.adjacent) (ne : k≠l)
    (ka : k≠a) (kb : k≠b) (la : l≠a) (lb : l≠b) {n r : ℕ}
    (p : Outside G S (f a) (f b) n) (q : Outside G T (f k) (f l) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+5) ⊑ G := by
  have d : b-a=1 ∨ b-a=4 := by by_contra no;simp [pentKind,no] at ab
  rcases d with d|d
  · have eq : b=a+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp d
    subst b;exact ordered_cross f edges a k l ka la kb lb ne kl p q st sf tf
  · have eq : a=b+1 := by
      calc a=b-(b-a) := by abel
           _ = b+1 := by rw [d,sub_eq_add_neg,show -(4:Fin 5)=1 by decide]
    subst a;exact ordered_cross f edges b k l kb lb ka la ne kl p.symm q st sf tf

theorem exteriors_disjoint (W Z : Passage L) (disjoint : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ) :
    Disjoint (exterior W) (exterior Z) := by
  apply Set.disjoint_left.mpr
  intro x w z
  obtain ⟨i,wi⟩ := Set.mem_iUnion.mp w
  obtain ⟨j,zj⟩ := Set.mem_iUnion.mp z
  exact Set.disjoint_left.mp (L.apart _ _ (disjoint i j)) wi zj

theorem exterior_disjoint_gate (W : Passage L) :
    Disjoint (exterior W) (Set.range (L.tile (W.q 0)).point) := by
  apply Set.disjoint_left.mpr
  rintro x wx ⟨k,rfl⟩
  obtain ⟨i,wi⟩ := Set.mem_iUnion.mp wx
  exact Set.disjoint_left.mp (L.apart _ _ (W.q.injective.ne (Fin.succ_ne_zero i))) wi ((L.tile (W.q 0)).mem k)

theorem gate_neighbor [Fintype V] [DecidableRel G.Adj] (W : Passage L) (cubic : ∀ x,G.degree x=3)
    (hm : 1≤W.m) (u : Fin 5) (side : u=W.en 0 ∨ u=W.ex' 0) :
    ∃ i : Fin W.m, L.dest (W.q 0) u=W.q i.succ := by
  let _ : NeZero W.m := ⟨by omega⟩
  let tail : Fin W.m := ⟨W.m-1,by omega⟩
  have one : (0 : Fin (W.m+1))+1=(0 : Fin W.m).succ := by
    apply Fin.ext;simp [Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
  have wrap : tail.succ+1=0 := by
    apply Fin.ext;simp [tail,Fin.val_add,show W.m-1+1=W.m by omega,Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
  rcases side with rfl|rfl
  · have h := W.wire tail.succ
    rw [wrap] at h
    exact ⟨tail,congrArg Prod.fst (L.mate_of_wire cubic (L.wired_symm h))⟩
  · have h := W.wire 0
    rw [one] at h
    exact ⟨0,congrArg Prod.fst (L.mate_of_wire cubic h)⟩

private theorem pair_costs (W : Passage L) (five : W.pattern 4 1 0 ∨ W.pattern 4 0 1)
    (ordinary : W.turn 0=.adjacent) :
    let t := fun i : Fin W.m => W.turn i.succ
    1≤W.m ∧ Attain (count t .adjacent) (count t .distant) (count t .central) 12 ∧
      Attain (count t .adjacent) (count t .distant) (count t .central) 15 := by
  dsimp only
  let t := fun i : Fin W.m => W.turn i.succ
  have decomp : W.turn=Fin.cons .adjacent t := by
    funext i;exact Fin.cases ordinary (fun _ => rfl) i
  have size := Erdos64MixedCount.total W.turn
  rcases five with ⟨a,b,d⟩|⟨a,b,d⟩
  all_goals
    constructor
    · omega
    · rw [decomp,Erdos64MixedNetwork.count_cons] at a b d
      simp only [↓reduceIte,reduceCtorEq,zero_add] at a b d
      constructor <;> apply realize <;> change Fits (count t _) (count t _) (count t _) _
      all_goals unfold Fits lo hi;omega

/-- Cutting two passages at an ordinary shared pentagon and connecting their
external paths through its five vertices realizes the sum of the two exterior
costs plus five. -/
theorem ordinary_splice_of_costs [Fintype V] [DecidableRel G.Adj]
    (W Z : Passage L) (cubic : ∀ x,G.degree x=3) {n r : ℕ} (wm : 1≤W.m) (zm : 1≤Z.m)
    (ow : W.turn 0=.adjacent) (oz : Z.turn 0=.adjacent)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ)
    (wn : let t := fun i : Fin W.m => W.turn i.succ
          Attain (count t .adjacent) (count t .distant) (count t .central) n)
    (zr : let t := fun i : Fin Z.m => Z.turn i.succ
          Attain (count t .adjacent) (count t .distant) (count t .central) r) :
    cycleGraph (n+r+5) ⊑ G := by
  have p : (L.tile (W.q 0)).isPent := ((L.tile _).turn_pent _ _).mp
    (show W.turn 0≠.central from fun h => by rw [ow] at h;cases h)
  have pz : (L.tile (Z.q 0)).isPent := same ▸ p
  have wa : pentKind (W.en 0) (W.ex' 0)=.adjacent := by simpa [Passage.turn,Tile.turn,p] using ow
  have za : pentKind (Z.en 0) (Z.ex' 0)=.adjacent := by simpa [Passage.turn,Tile.turn,pz] using oz
  have edges (i) : G.Adj ((L.tile (W.q 0)).point i) ((L.tile (W.q 0)).point (i+1)) := by
    cases h : L.tile (W.q 0) with
    | pent c iso => exact c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))
    | theta f e => rw [h] at p;exact p.elim
  have diff (k u : Fin 5) (kZ : k=Z.en 0 ∨ k=Z.ex' 0) (uW : u=W.en 0 ∨ u=W.ex' 0) : k≠u := by
    rintro rfl
    obtain ⟨i,a⟩ := gate_neighbor W cubic wm k uW
    obtain ⟨j,b⟩ := gate_neighbor Z cubic zm k kZ
    rw [←same] at b
    exact apart i j (a.symm.trans b)
  have q := (cut Z zm r zr).symm
  have tf := exterior_disjoint_gate Z
  rw [←same] at q tf
  exact ordinary_cross _ edges wa za (Z.ne 0) (diff _ _ (.inl rfl) (.inl rfl))
    (diff _ _ (.inl rfl) (.inr rfl)) (diff _ _ (.inr rfl) (.inl rfl)) (diff _ _ (.inr rfl) (.inr rfl))
    (cut W wm n wn).symm q (exteriors_disjoint W Z apart) (exterior_disjoint_gate W) tf

/-- Two exceptional five-rings sharing just their index-zero pentagon at ordinary
turns force an actual 32-cycle, for both the pure and mixed five-ring. -/
theorem shared_ordinary_forces_32 [Fintype V] [DecidableRel G.Adj]
    (W Z : Passage L) (cubic : ∀ x,G.degree x=3)
    (fw : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (fz : Z.pattern 4 1 0 ∨ Z.pattern 4 0 1)
    (ow : W.turn 0=.adjacent) (oz : Z.turn 0=.adjacent)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ) : cycleGraph 32 ⊑ G := by
  obtain ⟨wm,w12,_⟩ := pair_costs W fw ow
  obtain ⟨zm,_,z15⟩ := pair_costs Z fz oz
  exact ordinary_splice_of_costs W Z cubic wm zm ow oz same apart w12 z15

/-- Two disjoint edges on a pentagon can be read as positions 0--1 and
2--3 in cyclic order, up to reversing either designated pair. -/
theorem ordinary_pair_frame (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b k l : Fin 5} (ab : pentKind a b=.adjacent) (kl : pentKind k l=.adjacent) (ne : k≠l)
    (ka : k≠a) (kb : k≠b) (la : l≠a) (lb : l≠b) :
    ∃ g : Fin 5 ↪ V,(∀ i,G.Adj (g i) (g (i+1))) ∧ Set.range g⊆Set.range f ∧
      SamePair (f a) (f b) (g 0) (g 1) ∧ SamePair (f k) (f l) (g 2) (g 3) := by
  have oriented (x : Fin 5) (kx : k≠x) (lx : l≠x) (ky : k≠x+1) (ly : l≠x+1) :
      ∃ g : Fin 5 ↪ V,(∀ i,G.Adj (g i) (g (i+1))) ∧ Set.range g⊆Set.range f ∧
        SamePair (f x) (f (x+1)) (g 0) (g 1) ∧ SamePair (f k) (f l) (g 2) (g 3) := by
    rcases other_edge x k l kx lx ky ly ne kl with h|h
    · let g := (frame x true).trans f
      refine ⟨g,frame_step f edges x true,?_,?_,?_⟩
      · rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩
      · exact .inl ⟨by change f x=f (x+0);simp,rfl⟩
      · rcases h with ⟨u,v⟩|⟨u,v⟩;exact .inl ⟨congrArg f u,congrArg f v⟩;exact .inr ⟨congrArg f u,congrArg f v⟩
    · let g := (frame (x+1) false).trans f
      have lft : x+1-2=x+4 := by
        calc x+1-2=x+((1:Fin 5)-2) := by abel
             _ = _ := congrArg (x+·) (by decide : (1:Fin 5)-2=4)
      have rgt : x+1-3=x+3 := by
        calc x+1-3=x+((1:Fin 5)-3) := by abel
             _ = _ := congrArg (x+·) (by decide : (1:Fin 5)-3=3)
      refine ⟨g,frame_step f edges (x+1) false,?_,?_,?_⟩
      · rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩
      · exact .inr ⟨by change f x=f (x+1-1);simp,by change f (x+1)=f (x+1-0);simp⟩
      · change SamePair (f k) (f l) (f (x+1-2)) (f (x+1-3));rw [lft,rgt]
        rcases h with ⟨u,v⟩|⟨u,v⟩;exact .inr ⟨congrArg f u,congrArg f v⟩;exact .inl ⟨congrArg f u,congrArg f v⟩
  have d : b-a=1 ∨ b-a=4 := by by_contra no;simp [pentKind,no] at ab
  rcases d with d|d
  · have eq : b=a+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp d
    subst b;exact oriented _ ka la kb lb
  · have eq : a=b+1 := by
      calc a=b-(b-a) := by abel
           _ = b+1 := by rw [d,sub_eq_add_neg,show -(4:Fin 5)=1 by decide]
    subst a;obtain ⟨g,edges,sub,pair,last⟩ := oriented _ kb lb ka la
    refine ⟨g,edges,sub,?_,last⟩
    rcases pair with ⟨h,j⟩|⟨h,j⟩;exact .inr ⟨j,h⟩;exact .inl ⟨j,h⟩

end Erdos64SingleSplice


/- Quotient pentagon cycles with their canonical ports and actual cycle lifts. -/
namespace Erdos64PentagonPolygons
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64MixedCount Erdos64ResetWalk Erdos64CrownOverlap

variable {Q V : Type*} {G : SimpleGraph V} (L : Layout Q G)
abbrev P := {q : Q // (L.tile q).isPent}

noncomputable def portTo (v w : P L) : Fin 5 := by
  classical
  exact if h : ∃ i,L.dest v.1 i=w.1 then h.choose else 0

noncomputable def turnAt (u v w : P L) := pentKind (portTo L v u) (portTo L v w)

section
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include cubic no4 no8

theorem port_exact {v w : P L} {i j : Fin 5} (h : L.Wired (v.1,i) (w.1,j)) : portTo L v w=i := by
  classical
  have eq : L.dest v.1 i=w.1 := congrArg Prod.fst (L.mate_of_wire cubic h)
  let yes : ∃ k,L.dest v.1 k=w.1 := ⟨i,eq⟩
  rw [portTo,dif_pos yes]
  exact L.same_pent_dest cubic no4 no8 v.2 (by rw [yes.choose_spec];exact w.2)
    (yes.choose_spec.trans eq.symm)

theorem port_wire {v w : P L} (h : L.J.Adj v w) :
    L.Wired (v.1,portTo L v w) (w.1,portTo L w v) := by
  obtain ⟨i,j,e⟩ := h
  rw [port_exact L cubic no4 no8 e,port_exact L cubic no4 no8 (L.wired_symm e)]
  exact e

theorem distinct_ports {u v w : P L} (vu : L.J.Adj v u) (vw : L.J.Adj v w) (uw : u≠w) :
    portTo L v u≠portTo L v w := by
  intro eq
  have e := port_wire L cubic no4 no8 vu
  rw [eq] at e
  exact uw (Subtype.ext (congrArg Prod.fst (L.wired_unique cubic e (port_wire L cubic no4 no8 vw))))

end

/-- This avoids choosing new wires when splicing pure rings: a pair of adjacent
pentagons has exactly one connecting wire. -/
structure Polygon (m : ℕ) where
  q : Fin (m+1) ↪ P L
  edge : ∀ i,L.J.Adj (q i) (q (i+1))

namespace Polygon
variable {m : ℕ} (C : Polygon L m)
noncomputable def turn (i : Fin (m+1)) := turnAt L (C.q (i-1)) (C.q i) (C.q (i+1))

theorem prev (i : Fin (m+1)) : L.J.Adj (C.q i) (C.q (i-1)) := by simpa using (C.edge (i-1)).symm

private theorem indices (large : 2 ≤ m) (i : Fin (m+1)) : i-1≠i+1 := by
  intro eq
  have two : (0 : Fin (m+1))=1+1 := by
    have e := congrArg (fun t => t-i+1) eq
    convert e using 1 <;> abel
  have ar := congrArg Fin.val two
  simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < m+1 by omega),Nat.mod_eq_of_lt (show 2 < m+1 by omega)] at ar

theorem realize [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (large : 2 ≤ m) {k : ℕ}
    (attain : Erdos64MixedSpectrum.Attain (count (C.turn L) .adjacent) (count (C.turn L) .distant) 0 k)
    (size : 3 ≤ k) : cycleGraph k ⊑ G := by
  let W : Passage L := {
    m := m
    q := C.q.trans (Function.Embedding.subtype _)
    en := fun i => portTo L (C.q i) (C.q (i-1))
    ex' := fun i => portTo L (C.q i) (C.q (i+1))
    ne := fun i => distinct_ports L cubic no4 no8 (C.prev L i) (C.edge i) (C.q.injective.ne (indices large i))
    wire := fun i => by simpa using port_wire L cubic no4 no8 (C.edge i)
    regular := fun i no => (no (C.q i).2).elim }
  have eq : W.turn=C.turn L := by
    funext i
    change (L.tile (C.q i).1).turn _ _=_
    simp only [Tile.turn,if_pos (C.q i).2]
    rfl
  have none : count (C.turn L) .central=0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff]
    intro i _
    unfold turn turnAt pentKind;split <;> decide
  exact W.lift ⟨by rw [eq],by rw [eq],by rw [eq,none]⟩ attain size

theorem possible (i : Fin (m+1)) : C.turn L i=.adjacent ∨ C.turn L i=.distant := by
  unfold turn turnAt pentKind;split <;> simp

theorem counts : count (C.turn L) .adjacent+count (C.turn L) .distant=m+1 := by
  have n : count (C.turn L) .central=0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff]
    intro i _;rcases C.possible L i with a|b <;> simp_all
  have total' := total (C.turn L)
  omega

theorem six_rigid [Fintype V] [DecidableRel G.Adj] {D : Polygon L 5}
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G) (few : count (D.turn L) .distant≤4) :
    ∀ i,D.turn L i=.adjacent := by
  have zero : count (D.turn L) .distant=0 := by
    by_contra someB
    exact no16 (D.realize L cubic no4 no8 (by decide) (pure_six (D.counts L) few someB) (by decide))
  have miss : ∀ i,D.turn L i≠.distant := by simpa [count] using zero
  intro i;exact (D.possible L i).resolve_right (miss i)

theorem no_eight [Fintype V] [DecidableRel G.Adj] {D : Polygon L 7}
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (few : count (D.turn L) .distant≤4) : False := by
  rcases pure_eight (D.counts L) few with a|b
  exacts [no16 (D.realize L cubic no4 no8 (by decide) a (by decide)),
    no32 (D.realize L cubic no4 no8 (by decide) b (by decide))]

end Polygon

theorem square_free [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) : SquareFree L.J := by
  intro a b s t ne as' bs at' bt
  exact Subtype.ext (L.square cubic no8 no16 a.2 b.2 s.2 t.2 (fun h => ne (Subtype.ext h)) as' bs at' bt)

end Erdos64PentagonPolygons


/- Ordinary triangles of isolated pentagons and compatible outgoing wire marks. -/
namespace Erdos64TriangleRouting
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64MixedSpectrum Erdos64ResetWalk Erdos64CrownOverlap Erdos64PentagonPolygons
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Three distinct pentagons connected in a triangle, with adjacent ports at each. -/
structure Triangle (L : Layout Q G) extends Polygon L 2 where
  ordinary : ∀ i,toPolygon.turn L i=.adjacent

namespace Triangle
variable (T : Triangle L)
def vertices : Set (P L) := Set.range T.q

private theorem neighbor (i j : Fin 3) (neq : i≠j) : L.J.Adj (T.q i) (T.q j) := by
  have directions : ∀ a b : Fin 3,a≠b → b=a+1 ∨ a=b+1 := by decide
  rcases directions i j neq with rfl|rfl;exacts [T.edge i,(T.edge j).symm]

theorem adjacent {x y : P L} (hx : x∈T.vertices) (hy : y∈T.vertices) (ne : x≠y) : L.J.Adj x y := by
  obtain ⟨i,rfl⟩ := hx;obtain ⟨j,rfl⟩ := hy
  exact T.neighbor i j (fun e => ne (congrArg T.q e))

theorem third_vertex {x y : P L} (hx : x∈T.vertices) (hy : y∈T.vertices) :
    ∃ z∈T.vertices,z≠x ∧ z≠y := by
  obtain ⟨i,rfl⟩ := hx;obtain ⟨j,rfl⟩ := hy
  have free : ∀ i j : Fin 3,∃ k : Fin 3,k≠i ∧ k≠j := by decide
  obtain ⟨k,ki,kj⟩ := free i j
  exact ⟨_,⟨k,rfl⟩,T.q.injective.ne ki,T.q.injective.ne kj⟩

/-- In a square-free graph two triangles sharing an edge have the same third vertex. -/
theorem two_shared (S : Triangle L) (sq : SquareFree L.J) {x y : P L} (ne : x≠y)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (sx : x∈S.vertices) (sy : y∈S.vertices) :
    T.vertices=S.vertices := by
  have subset (A B : Triangle L) (ax : x∈A.vertices) (ay : y∈A.vertices)
      (bx : x∈B.vertices) (by' : y∈B.vertices) : A.vertices⊆B.vertices := by
    intro z az
    by_cases zx : z=x
    · exact zx ▸ bx
    by_cases zy : z=y
    · exact zy ▸ by'
    obtain ⟨w,bw,wx,wy⟩ := B.third_vertex bx by'
    have eq := sq ne (A.adjacent ax az (Ne.symm zx)) (A.adjacent ay az (Ne.symm zy))
      (B.adjacent bx bw wx.symm) (B.adjacent by' bw wy.symm)
    exact eq ▸ bw
  exact Set.Subset.antisymm (subset T S tx ty sx sy) (subset S T sx sy tx ty)

section
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)

include cubic no4 no8 in
noncomputable def passage (r : Fin 3) : Passage L where
  m := 2
  q := ⟨fun i => (T.q (r+i)).1,fun i j e => add_left_cancel (T.q.injective (Subtype.ext e))⟩
  en i := portTo L (T.q (r+i)) (T.q (r+i-1))
  ex' i := portTo L (T.q (r+i)) (T.q (r+i+1))
  ne i := distinct_ports L cubic no4 no8 (T.toPolygon.prev L _) (T.edge _) (T.q.injective.ne
    (by
      have neq : ∀ k : Fin 3,k-1≠k+1 := by decide
      exact neq (r+i)))
  wire i := by
    have e := port_wire L cubic no4 no8 (T.edge (r+i))
    change L.Wired ((T.q (r+i)).1,portTo L (T.q (r+i)) (T.q (r+i+1)))
      ((T.q (r+(i+1))).1,portTo L (T.q (r+(i+1))) (T.q (r+(i+1)-1)))
    simpa only [←add_assoc,add_sub_cancel_right] using e
  regular i h := (h (T.q (r+i)).2).elim

theorem passage_turn (r i : Fin 3) : (T.passage cubic no4 no8 r).turn i=.adjacent := by
  change (L.tile (T.q (r+i)).1).turn _ _=_
  simp only [Tile.turn,if_pos (T.q (r+i)).2]
  exact T.ordinary (r+i)

include cubic no4 no8 in
/-- A single shared pentagon gives an actual sixteen-cycle. Cut the two
triangles there, take four exterior vertices on one side and seven on the
other, and use all five vertices of the shared pentagon. -/
theorem singleton_cycle (S : Triangle L) {x : P L} (tx : x∈T.vertices) (sx : x∈S.vertices)
    (only : ∀ y,y∈T.vertices → y∈S.vertices → y=x) : cycleGraph 16 ⊑ G := by
  obtain ⟨r,rx⟩ := tx;obtain ⟨s,sx⟩ := sx
  let W := T.passage cubic no4 no8 r;let Z := S.passage cubic no4 no8 s
  have gate : W.q 0=Z.q 0 := by
    change (T.q (r+0)).1=(S.q (s+0)).1;rw [add_zero,add_zero,rx,sx]
  have apart (i : Fin 2) (j : Fin 2) : W.q i.succ≠Z.q j.succ := by
    intro e
    have eq : T.q (r+i.succ)=S.q (s+j.succ) := Subtype.ext e
    have back := only _ ⟨r+i.succ,rfl⟩ ⟨s+j.succ,eq.symm⟩
    have impossible := T.q.injective (back.trans rx.symm)
    exact Fin.succ_ne_zero i (add_left_cancel (show r+i.succ=r+0 by rw [add_zero];exact impossible))
  have tail (A : Triangle L) (t : Fin 3) :
      (fun i : Fin 2 => (A.passage cubic no4 no8 t).turn i.succ)=fun _ => .adjacent := by
    funext i;exact A.passage_turn cubic no4 no8 t i.succ
  have costs (A : Triangle L) (u : Fin 3) (k : ℕ) (ok : Attain 2 0 0 k) :
      let t := fun i : Fin 2 => (A.passage cubic no4 no8 u).turn i.succ
      Attain (count t .adjacent) (count t .distant) (count t .central) k := by
    dsimp only;rw [tail];simpa [count] using ok
  exact Erdos64SingleSplice.ordinary_splice_of_costs (n:=4) (r:=7) W Z cubic
    (by change 1≤2;decide) (by change 1≤2;decide) (T.passage_turn cubic no4 no8 r 0)
    (S.passage_turn cubic no4 no8 s 0) gate apart (costs T r 4 ⟨0,by decide,0,by decide,rfl⟩)
    (costs S s 7 ⟨1,by decide,0,by decide,rfl⟩)

include cubic no4 no8 in
/-- Ordinary triangles are vertex-disjoint unless their supports coincide. -/
theorem supports_disjoint (S : Triangle L) (no16 : ¬cycleGraph 16 ⊑ G) (different : T.vertices≠S.vertices) :
    Disjoint T.vertices S.vertices := by
  apply Set.disjoint_left.mpr;intro x tx sx
  apply no16 (T.singleton_cycle cubic no4 no8 S tx sx ?_)
  intro y ty sy;by_contra ne
  exact different (T.two_shared S (square_free L cubic no8 no16) (Ne.symm ne) tx ty sx sy)

end
end Triangle

/-- A support has room for a new edge when two of its vertices are free. -/
def Room (U : Q → Prop) (T : Triangle L) :=
  ∃ x∈T.vertices,∃ y∈T.vertices,x≠y ∧ ¬U x.1 ∧ ¬U y.1

/-- Pick an unordered edge once per triangle support. Different cyclic
parameterizations therefore remove the same port pair. -/
theorem triangle_mask [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (U : Q → Prop) (room : ∀ T : Triangle L, Room U T) :
    ∃ M : Erdos64PentagonMatching.Mask L, (∀ q i, M.deleted (q,i) → ¬U q) ∧
      ∀ T : Triangle L,∃ i : Fin 3,M.deleted ((T.q i).1,portTo L (T.q i) (T.q (i+1))) := by
  classical
  let I := {v : Set (P L) // ∃ T : Triangle L,T.vertices=v}
  have pick (v : I) : ∃ x∈v.1,∃ y∈v.1,x≠y ∧ ¬U x.1 ∧ ¬U y.1 := by
    obtain ⟨T,eq⟩ := v.2;rw [←eq];exact room T
  choose a ha b hb diff fa fb using pick
  have same {v w : I} {x : P L} (vx : x∈v.1) (wx : x∈w.1) : v=w := by
    obtain ⟨T,te⟩ := v.2;obtain ⟨S,se⟩ := w.2
    apply Subtype.ext;by_contra ne
    have different : T.vertices≠S.vertices := by simpa only [te,se] using ne
    exact Set.disjoint_left.mp (T.supports_disjoint cubic no4 no8 S no16 different)
      (te ▸ vx) (se ▸ wx)
  let removed (q : Q) (p : Fin 5) := ∃ v : I, ∃ x y : P L,
    ((x=a v ∧ y=b v) ∨ (x=b v ∧ y=a v)) ∧ x.1=q ∧ portTo L x y=p
  have free {q p} (h : removed q p) : ¬U q := by
    obtain ⟨v,x,y,⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl,_⟩ := h;exacts [fa v,fb v]
  let M : Erdos64PentagonMatching.Mask L := {
    deleted := fun z => removed z.1 z.2
    pent := by rintro z ⟨v,x,y,_,eq,_⟩;rw [←eq];exact x.2
    unique := by
      rintro q i j ⟨v,x,y,e,hx,wi⟩ ⟨w,z,t,h,hz,wj⟩
      obtain rfl : x=z := Subtype.ext (hx.trans hz.symm)
      have mem (s : I) (k l : P L) (hl : k=a s ∧ l=b s ∨ k=b s ∧ l=a s) : k∈s.1 :=
        hl.elim (fun h => h.1 ▸ ha s) (fun h => h.1 ▸ hb s)
      obtain rfl := same (mem v x y e) (mem w x t h)
      have eq : y=t := by rcases e with e|e <;> rcases h with h|h <;> have n:=diff v <;> grind
      subst t;exact wi.symm.trans wj }
  refine ⟨M,fun _ _ h => free h,?_⟩
  intro T
  let v : I := ⟨T.vertices,T,rfl⟩
  obtain ⟨i,ei⟩ := (show a v∈T.vertices from ha v)
  obtain ⟨j,ej⟩ := (show b v∈T.vertices from hb v)
  have ne : i≠j := fun e => diff v (ei.symm.trans ((congrArg T.q e).trans ej))
  have order : ∀ i j : Fin 3,i≠j → j=i+1 ∨ i=j+1 := by decide
  rcases order i j ne with rfl|rfl
  · exact ⟨i,v,T.q i,T.q (i+1),.inl ⟨ei,ej⟩,rfl,rfl⟩
  · exact ⟨j,v,T.q j,T.q (j+1),.inr ⟨ej,ei⟩,rfl,rfl⟩

end Erdos64TriangleRouting


/- Four-vertex splices at a common pentagon with at least one distant turn. -/
namespace Erdos64SingleSplice
open SimpleGraph Function Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum Erdos64ResetWalk
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

private def NextTo (i j : Fin 5) := j=i+1 ∨ i=j+1
private theorem flip {i j : Fin 5} (h : NextTo i j) : NextTo j i := h.symm

private theorem nonneighbors {i j : Fin 5} (ne : j≠i) (far : ¬NextTo i j) : j=i+2 ∨ j=i+3 := by
  have eq : j=i+(j-i) := by abel
  generalize j-i=t at eq
  have steps : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases steps with rfl|rfl|rfl|rfl|rfl
  · simp_all
  · exact (far (.inl eq)).elim
  · exact .inl eq
  · exact .inr eq
  · exact (far (.inr (by rw [eq,add_assoc];simp))).elim

/-- The nonneighbors of a pentagon vertex, other than the vertex itself,
form an adjacent pair. -/
private theorem opposite_pair {i a b : Fin 5} (ai : a≠i) (bi : b≠i) (ab : a≠b)
    (na : ¬NextTo i a) (nb : ¬NextTo i b) : NextTo a b := by
  rcases nonneighbors ai na with rfl|rfl <;> rcases nonneighbors bi nb with rfl|rfl
  · exact (ab rfl).elim
  · exact .inl (by rw [add_assoc];rfl)
  · exact .inr (by rw [add_assoc];rfl)
  · exact (ab rfl).elim

private theorem distant_far {i j : Fin 5} (d : pentKind i j=.distant) : ¬NextTo i j := by
  rintro (rfl|rfl)
  · simp [pentKind] at d
  · simp [pentKind,show -(1:Fin 5)=4 by decide] at d

/-- For a distant pair and any two remaining ports, the bipartite graph
of adjacent pairs has a perfect matching. Each of the four ports has a
neighbor on the other side. -/
private theorem match_distant {a b c d : Fin 5} (ab : a≠b) (cd : c≠d)
    (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) (far : ¬NextTo a b) :
    (NextTo b c ∧ NextTo d a) ∨ (NextTo b d ∧ NextTo c a) := by
  have right (x : Fin 5) (xa : x≠a) (xb : x≠b) : NextTo x a ∨ NextTo x b := by
    by_contra! h;exact far (opposite_pair xa.symm xb.symm ab h.1 h.2)
  have left (i j : Fin 5) (ji : j≠i) (nj : ¬NextTo i j) (ci : c≠i) (di : d≠i)
      (cj : c≠j) (dj : d≠j) : NextTo i c ∨ NextTo i d := by
    by_contra! miss
    have jn := nonneighbors ji nj;have cn := nonneighbors ci miss.1;have dn := nonneighbors di miss.2
    rcases jn with h|h <;> rcases cn with h'|h' <;> rcases dn with h''|h'' <;> grind
  have ac := left a b ab.symm far ca da cb db
  have bc := left b a ab (fun h => far (flip h)) cb db ca da
  have c' := right c ca cb;have d' := right d da db
  by_cases e : NextTo b c
  · by_cases f : NextTo d a
    · exact .inl ⟨e,f⟩
    · exact .inr ⟨flip (d'.resolve_left f),flip (ac.resolve_right (fun v => f (flip v)))⟩
  · exact .inr ⟨bc.resolve_left e,c'.resolve_right (fun h => e (flip h))⟩

private theorem two_vertices {x y : V} (e : G.Adj x y) : InPiece G {x,y} x y 2 := by
  refine ⟨[x,y],rfl,by simp [e.ne],by simp [e],rfl,rfl,?_⟩;simp

private theorem cross_four_edges {S T : Set V} {a b c d : V} {n r : ℕ}
    (p : Outside G S a b n) (q : Outside G T c d r)
    (bc : G.Adj b c) (da : G.Adj d a) (st : Disjoint S T)
    (sf : Disjoint S {a,b,c,d}) (tf : Disjoint T {a,b,c,d})
    (ab : a≠b) (cd : c≠d) (ca : c≠a) (db : d≠b) : cycleGraph (n+r+4) ⊑ G := by
  have incJ : ({b,c} : Set V)⊆{a,b,c,d} := by rintro x (rfl|rfl) <;> simp
  have incK : ({d,a} : Set V)⊆{a,b,c,d} := by rintro x (rfl|rfl) <;> simp
  have apart : Disjoint ({b,c} : Set V) {d,a} := by
    apply Set.disjoint_left.mpr;rintro x (rfl|rfl) (e|e)
    exacts [db e.symm,ab e.symm,cd e,ca e]
  exact splice (s:=2) (t:=2) p q (two_vertices bc) (two_vertices da) st
    (sf.mono_right incJ) (sf.mono_right incK) (tf.mono_right incJ) (tf.mono_right incK) apart (by omega)

/-- A distant original pair makes the crossing that uses four vertices
available for any positions of the other two ports. -/
theorem distant_cross {S T : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b c d : Fin 5} (far : pentKind a b=.distant ∨ pentKind c d=.distant)
    (ab : a≠b) (cd : c≠d) (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) {n r : ℕ}
    (p : Outside G S (f a) (f b) n) (q : Outside G T (f c) (f d) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+4) ⊑ G := by
  have edge {i j : Fin 5} (h : NextTo i j) : G.Adj (f i) (f j) := by
    rcases h with rfl|rfl;exacts [edges i,(edges j).symm]
  have cross : (NextTo b c ∧ NextTo d a) ∨ (NextTo b d ∧ NextTo c a) := by
    rcases far with far|far
    · exact match_distant ab cd ca cb da db (distant_far far)
    · rcases match_distant cd ab ca.symm da.symm cb.symm db.symm (distant_far far) with h|h
      exacts [.inl ⟨h.2,h.1⟩,.inr ⟨flip h.1,flip h.2⟩]
  have subset (u v w z : Fin 5) : ({f u,f v,f w,f z} : Set V)⊆Set.range f := by
    rintro x (rfl|rfl|rfl|rfl);exacts [⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨z,rfl⟩]
  rcases cross with ⟨h,k⟩|⟨h,k⟩
  · exact cross_four_edges p q (edge h) (edge k) st (sf.mono_right (subset _ _ _ _))
      (tf.mono_right (subset _ _ _ _)) (f.injective.ne ab) (f.injective.ne cd) (f.injective.ne ca) (f.injective.ne db)
  · exact cross_four_edges p q.symm (edge h) (edge k) st (sf.mono_right (subset _ _ _ _))
      (tf.mono_right (subset _ _ _ _)) (f.injective.ne ab) (f.injective.ne cd.symm) (f.injective.ne da) (f.injective.ne cb)

/-- Contributions outside the selected first tile of a passage. -/
abbrev TailCost (W : Passage L) (n : ℕ) :=
  let t := fun i : Fin W.m => W.turn i.succ
  Attain (count t .adjacent) (count t .distant) (count t .central) n

private theorem cut_counts (W : Passage L) {a b d : ℕ} (h : W.pattern a b d) {g : Turn} (e : W.turn 0=g) :
    let t := fun i : Fin W.m => W.turn i.succ
    count t .adjacent=a-(if g=.adjacent then 1 else 0) ∧
    count t .distant=b-(if g=.distant then 1 else 0) ∧
    count t .central=d-(if g=.central then 1 else 0) := by
  let t := fun i : Fin W.m => W.turn i.succ
  have eq : W.turn=Fin.cons g t := funext (fun i => Fin.cases e (fun _ => rfl) i)
  obtain ⟨ca,cb,cd⟩ := h
  rw [eq,Erdos64MixedNetwork.count_cons] at ca cb cd
  dsimp only;change count t _=_ ∧ count t _=_ ∧ count t _=_
  omega

theorem tail_realizes (W : Passage L) {a b d k : ℕ} (h : W.pattern a b d) {g : Turn} (e : W.turn 0=g)
    (ok : Fits (a-(if g=.adjacent then 1 else 0)) (b-(if g=.distant then 1 else 0))
      (d-(if g=.central then 1 else 0)) k) : TailCost W k := by
  obtain ⟨x,y,z⟩ := cut_counts W h e;unfold TailCost;dsimp only;rw [x,y,z];exact realize ok

/-- The four-vertex crossing lifts to the original graph from any ordinary
or distant turn on the other passage. -/
theorem distant_splice_of_costs [Fintype V] [DecidableRel G.Adj]
    (W Z : Passage L) (cubic : ∀ x,G.degree x=3) {n r : ℕ} (wm : 1≤W.m) (zm : 1≤Z.m)
    (far : W.turn 0=.distant ∨ Z.turn 0=.distant)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ)
    (wn : TailCost W n) (zr : TailCost Z r) : cycleGraph (n+r+4) ⊑ G := by
  have isPent (A : Passage L) (h : A.turn 0=.distant) := ((L.tile _).turn_pent (A.en 0) (A.ex' 0)).mp
    (show A.turn 0≠.central from fun e => by rw [h] at e;cases e)
  have p : (L.tile (W.q 0)).isPent := far.elim (isPent W) (fun h => same ▸ isPent Z h)
  have pz : (L.tile (Z.q 0)).isPent := same ▸ p
  have phys : pentKind (W.en 0) (W.ex' 0)=.distant ∨ pentKind (Z.en 0) (Z.ex' 0)=.distant := by
    simpa [Passage.turn,Tile.turn,p,pz] using far
  have edges (i) : G.Adj ((L.tile (W.q 0)).point i) ((L.tile (W.q 0)).point (i+1)) := by
    cases h : L.tile (W.q 0) with
    | pent c iso => exact c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))
    | theta f e => rw [h] at p;exact p.elim
  have diff (k u : Fin 5) (kZ : k=Z.en 0 ∨ k=Z.ex' 0) (uW : u=W.en 0 ∨ u=W.ex' 0) : k≠u := by
    rintro rfl
    obtain ⟨i,a⟩ := gate_neighbor W cubic wm k uW
    obtain ⟨j,b⟩ := gate_neighbor Z cubic zm k kZ
    rw [←same] at b;exact apart i j (a.symm.trans b)
  have q := (cut Z zm r zr).symm
  have tf := exterior_disjoint_gate Z
  rw [←same] at q tf
  exact distant_cross _ edges phys (W.ne 0) (Z.ne 0) (diff _ _ (.inl rfl) (.inl rfl))
    (diff _ _ (.inl rfl) (.inr rfl)) (diff _ _ (.inr rfl) (.inl rfl)) (diff _ _ (.inr rfl) (.inr rfl))
    (cut W wm n wn).symm q (exteriors_disjoint W Z apart) (exterior_disjoint_gate W) tf

/-- An RBB triangle sharing a single pentagon with any of the four exceptional
rings forces a sixteen- or thirty-two-cycle. The index zero is the shared pentagon. -/
theorem rbb_singleton [Fintype V] [DecidableRel G.Adj] (W Z : Passage L) (cubic : ∀ x,G.degree x=3)
    (bb : W.pattern 0 2 1) (pent : (L.tile (W.q 0)).isPent) (other : Erdos64PentagonMatching.Exceptional Z)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  have noncentral (A : Passage L) (h : (L.tile (A.q 0)).isPent) : A.turn 0≠.central :=
    ((L.tile _).turn_pent _ _).mpr h
  have nonzero (A : Passage L) (t : Turn) (h : count A.turn t=0) : A.turn 0≠t := by
    have no : ∀ i,A.turn i≠t := by simpa [count] using h
    exact no 0
  have wf : W.turn 0=.distant := by
    have n := noncentral W pent;have na := nonzero W .adjacent bb.1
    cases e : W.turn 0 <;> simp_all
  have nz := noncentral Z (same ▸ pent)
  have enough (A : Passage L) {a b d : ℕ} (h : A.pattern a b d) (big : 2≤a+b+d) : 1≤A.m := by
    have size := Erdos64MixedCount.total A.turn
    obtain ⟨x,y,z⟩ := h;omega
  have use {n r : ℕ} (hm : 1≤Z.m) (u : TailCost W n) (v : TailCost Z r) :=
    distant_splice_of_costs W Z cubic (enough W bb (by decide)) hm (.inl wf) same apart u v
  have w6 : TailCost W 6 := tail_realizes W bb wf (by unfold Fits lo hi;decide)
  have w8 : TailCost W 8 := tail_realizes W bb wf (by unfold Fits lo hi;decide)
  have w9 : TailCost W 9 := tail_realizes W bb wf (by unfold Fits lo hi;decide)
  rcases other with s|s|s|s
  · have no := nonzero Z .adjacent s.1
    have g : Z.turn 0=.distant := by cases e : Z.turn 0 <;> simp_all
    exact .inl (use (enough Z s (by decide)) w6 (tail_realizes (k:=6) Z s g (by unfold Fits lo hi;decide)))
  · have no := nonzero Z .distant s.2.1
    have g : Z.turn 0=.adjacent := by cases e : Z.turn 0 <;> simp_all
    exact .inr (use (enough Z s (by decide)) w9 (tail_realizes (k:=19) Z s g (by unfold Fits lo hi;decide)))
  · have no := nonzero Z .distant s.2.1
    have g : Z.turn 0=.adjacent := by cases e : Z.turn 0 <;> simp_all
    exact .inl (use (enough Z s (by decide)) w8 (tail_realizes (k:=4) Z s g (by unfold Fits lo hi;decide)))
  · cases e : Z.turn 0 with
    | adjacent => exact .inr (use (enough Z s (by decide)) w9 (tail_realizes (k:=19) Z s e (by unfold Fits lo hi;decide)))
    | distant => exact .inr (use (enough Z s (by decide)) w8 (tail_realizes (k:=20) Z s e (by unfold Fits lo hi;decide)))
    | central => exact (nz e).elim

end Erdos64SingleSplice


/- A regular dyad shortcut and the exclusion of contacts between RBB and AAA triangles. -/
namespace Erdos64MixedTriangleContact
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64DyadFactor Erdos64ResetWalk Erdos64PentagonPolygons Erdos64TriangleRouting
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Read a cyclic passage starting at any prescribed piece, keeping its orientation. -/
def startAt (W : Passage L) (r : Fin (W.m+1)) : Passage L where
  m := W.m
  q := ⟨fun i => W.q (r+i),fun _ _ h => add_left_cancel (W.q.injective h)⟩
  en i := W.en (r+i)
  ex' i := W.ex' (r+i)
  ne i := W.ne _
  wire i := by
    change L.Wired (W.q (r+i),W.ex' (r+i)) (W.q (r+(i+1)),W.en (r+(i+1)))
    simpa only [add_assoc] using W.wire (r+i)
  regular i h := W.regular _ h

theorem start_pattern (W : Passage L) (r : Fin (W.m+1)) {a b d : ℕ} (h : W.pattern a b d) :
    (startAt W r).pattern a b d := by
  let e : Fin (W.m+1) ≃ Fin (W.m+1) := ⟨fun i => r+i,fun j => j-r,by intro i;simp,by intro j;simp⟩
  have keep (v : Turn) : count (startAt W r).turn v=count W.turn v := by
    simp only [count,card_filter];exact e.sum_comp (fun i => if W.turn i=v then 1 else 0)
  exact ⟨(keep _).trans h.1,(keep _).trans h.2.1,(keep _).trans h.2.2⟩

/-- Three pentagons and one regular dyad always realize length sixteen, for
every choice of the three pentagon turns. -/
theorem four_regular (W : Passage L) (size : W.m=3) (one : count W.turn .central=1) : cycleGraph 16 ⊑ G := by
  have t := Erdos64MixedCount.total W.turn
  have ok : Attain (count W.turn .adjacent) (count W.turn .distant) 1 16 :=
    realize (by unfold Fits lo hi;omega)
  exact W.lift ⟨rfl,rfl,one⟩ ok (by decide)

/-- If regular ports of a dyad lead to different pentagons, a two-edge
pentagon path between those pentagons gives an actual sixteen-cycle. -/
theorem dyad_shortcut [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    {d : Q} (dyad : ¬(L.tile d).isPent) (x z y : P L) (xy : x≠y)
    (xz : L.J.Adj x z) (zy : L.J.Adj z y)
    {u v i j : Fin 5} (dx : L.Wired (d,u) (x.1,i)) (yd : L.Wired (y.1,j) (d,v))
    (regular : Regular (numbering v) (numbering u)) : cycleGraph 16 ⊑ G := by
  obtain ⟨ax,az,e⟩ := xz;obtain ⟨bz,by',h⟩ := zy
  have neq (p : P L) : d≠p.1 := fun eq => dyad (eq ▸ p.2)
  have nexy : x.1≠y.1 := fun eq => xy (Subtype.ext eq)
  let l := [d,x.1,z.1,y.1]
  have nd : l.Nodup := by simp [l,neq,e.1,h.1,nexy]
  let q : Fin 4 ↪ Q := ⟨l.get,nd.injective_get⟩
  let depart : Fin 4 → Fin 5 := ![u,ax,bz,j]
  let arrive : Fin 4 → Fin 5 := ![i,az,by',v]
  have wire (k : Fin 4) : L.Wired (q k,depart k) (q (k+1),arrive k) := by
    fin_cases k;exacts [dx,e,h,yd]
  let W : Passage L := {
    m := 3
    q := q
    en := fun k => arrive (k-1)
    ex' := depart
    ne := by
      intro k eq
      have prev := L.wired_symm (wire (k-1));rw [sub_add_cancel,eq] at prev
      have bad := q.injective (congrArg Prod.fst (L.wired_unique cubic prev (wire k)))
      exact (by decide : ∀ k : Fin 4,k-1≠k+1) k bad
    wire := fun k => by simpa using wire k
    regular := by
      intro k hk;fin_cases k
      exacts [regular,(hk x.2).elim,(hk z.2).elim,(hk y.2).elim] }
  apply four_regular W rfl
  have c0 : W.turn 0=.central := by
    change (L.tile d).turn _ _=_;simp [Tile.turn,dyad]
  have c1 : W.turn 1≠.central := ((L.tile x.1).turn_pent _ _).mpr x.2
  have c2 : W.turn 2≠.central := ((L.tile z.1).turn_pent _ _).mpr z.2
  have c3 : W.turn 3≠.central := ((L.tile y.1).turn_pent _ _).mpr y.2
  apply Finset.card_eq_one.mpr;refine ⟨0,?_⟩
  ext k;change (k∈Finset.univ.filter (fun k : Fin 4 => W.turn k=.central)) ↔ k∈({0}:Finset (Fin 4))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  fin_cases k
  · exact ⟨fun _ => rfl,fun _ => c0⟩
  · exact iff_of_false c1 (by decide : (1:Fin 4)≠0)
  · exact iff_of_false c2 (by decide : (2:Fin 4)≠0)
  · exact iff_of_false c3 (by decide : (3:Fin 4)≠0)

/-- The two pentagons of an RBB triangle are both disjoint, as quotient
vertices, from every ordinary triangle. This uses only 4, 8 and 16. -/
theorem rbb_avoids_ordinary_triangle [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (W : Passage L) (bb : W.pattern 0 2 1) (T : Triangle L) :
    ∀ (i : Fin (W.m+1)) (j : Fin 3),W.q i≠(T.q j).1 := by
  obtain ⟨m,q,a,b,ne,wire,regular⟩ := W
  let W : Passage L := ⟨m,q,a,b,ne,wire,regular⟩
  change W.pattern 0 2 1 at bb
  have sz := Erdos64MixedCount.total W.turn
  rw [bb.1,bb.2.1,bb.2.2] at sz
  change 0+2+1=m+1 at sz
  obtain rfl : m=2 := by omega
  obtain ⟨k,only⟩ := Finset.card_eq_one.mp bb.2.2
  have centre (i : Fin 3) : W.turn i=.central ↔ i=k := by
    simpa using Finset.ext_iff.mp only i
  have piece (i : Fin 3) : (L.tile (W.q i)).isPent ↔ i≠k :=
    ((L.tile _).turn_pent (W.en i) (W.ex' i)).symm.trans (not_congr (centre i))
  have dyad : ¬(L.tile (W.q k)).isPent := fun h => (piece k).mp h rfl
  have sides : ∀ v w : Fin 3,v≠w → v=w+1 ∨ v=w-1 := by decide
  let x : P L := ⟨W.q (k+1),(piece _).mpr (by simp)⟩
  let y : P L := ⟨W.q (k-1),(piece _).mpr (by simp)⟩
  have xy : x≠y := by
    intro eq
    have no := W.q.injective (congrArg Subtype.val eq)
    exact (by decide : ∀ k : Fin 3,k+1≠k-1) k no
  have not_both : ¬(x∈T.vertices ∧ y∈T.vertices) := by
    rintro ⟨tx,ty⟩
    obtain ⟨z,tz,zx,zy⟩ := T.third_vertex tx ty
    have prev := W.wire (k-1);rw [sub_add_cancel] at prev
    exact no16 (dyad_shortcut cubic dyad x z y xy (T.adjacent tx tz zx.symm)
      (T.adjacent tz ty zy) (W.wire k) prev (W.regular k dyad))
  have allowed (u v : Fin 3) (eq : W.q u=(T.q v).1) : T.q v=x ∨ T.q v=y := by
    have pu := (piece u).mp (eq ▸ (T.q v).2)
    rcases sides u k pu with eu|eu
    · exact .inl (Subtype.ext (eq.symm.trans (congrArg W.q eu)))
    · exact .inr (Subtype.ext (eq.symm.trans (congrArg W.q eu)))
  intro i j contact
  have unique (u v : Fin 3) (e : W.q u=(T.q v).1) : T.q v=T.q j := by
    have mem (t : Fin 3) : T.q t∈T.vertices := ⟨t,rfl⟩
    rcases allowed u v e with h|h <;> rcases allowed i j contact with g|g
    · exact h.trans g.symm
    · exact (not_both ⟨h ▸ mem v,g ▸ mem j⟩).elim
    · exact (not_both ⟨g ▸ mem j,h ▸ mem v⟩).elim
    · exact h.trans g.symm
  let R := startAt W i;let A := T.passage cubic no4 no8 j
  have same : R.q 0=A.q 0 := by
    change W.q (i+0)=(T.q (j+0)).1;simpa using contact
  have apart (u v : Fin 2) : R.q u.succ≠A.q v.succ := by
    intro e
    have back := T.q.injective (unique (i+u.succ) (j+v.succ) e)
    exact Fin.succ_ne_zero v (add_left_cancel (show j+v.succ=j+0 by rw [add_zero];exact back))
  have pat : R.pattern 0 2 1 := start_pattern W i bb
  have miss : ∀ s,R.turn s≠.adjacent := by simpa [count] using pat.1
  have not_c := ((L.tile _).turn_pent (R.en 0) (R.ex' 0)).mpr
    (show (L.tile (R.q 0)).isPent by rw [same];exact (T.q (j+0)).2)
  have far : R.turn 0=.distant := by
    change R.turn 0≠.central at not_c
    cases e : R.turn 0 <;> first | rfl | exact ((miss 0) e).elim | exact (not_c e).elim
  have allA : A.turn=fun _ => .adjacent := by
    funext z;exact T.passage_turn cubic no4 no8 j z
  have pa : A.pattern 3 0 0 := by
    unfold Passage.pattern;rw [allA];simp [count];rfl
  exact no16 (Erdos64SingleSplice.distant_splice_of_costs (n:=8) (r:=4) R A cubic
    (by change 1≤2;decide) (by change 1≤2;decide) (.inl far) same apart
    (Erdos64SingleSplice.tail_realizes R pat far (by unfold Fits lo hi;decide))
    (Erdos64SingleSplice.tail_realizes A pa (congrFun allA 0) (by unfold Fits lo hi;decide)))

/-- A local forbidden subgraph for the unrestricted conjecture. The dyad is
a theta(2,3,3) traversed from its midpoint to a peripheral vertex. The other
three pieces are disjoint pentagons, with arbitrary distinct entry and exit
ports. No degree bound, global partition, or finiteness of G is needed. -/
theorem dyad_three_pentagons_spectrum {X : Type*} (H : SimpleGraph X) (d : Node ↪ X)
    (theta : ∀ u v,Edge u v → H.Adj (d u) (d v)) (p : Fin 3 → Fin 5 ↪ X)
    (pent : ∀ i k,H.Adj (p i k) (p i (k+1)))
    (dp : ∀ i,Disjoint (Set.range d) (Set.range (p i)))
    (pp : ∀ i j,i≠j → Disjoint (Set.range (p i)) (Set.range (p j)))
    (a b : Fin 3 → Fin 5) (distinct : ∀ i,a i≠b i)
    (first : H.Adj (d (.side false false)) (p 0 (a 0)))
    (h01 : H.Adj (p 0 (b 0)) (p 1 (a 1))) (h12 : H.Adj (p 1 (b 1)) (p 2 (a 2)))
    (last : H.Adj (p 2 (b 2)) (d .mid)) {n : ℕ}
    (lower : 12≤n) (upper : n≤19) (residue : n%3≠2) : cycleGraph n ⊑ H := by
  let piece : Fin 4 → Set X := Fin.cons (Set.range d) (fun i => Set.range (p i))
  let enter : Fin 4 → X := Fin.cons (d .mid) (fun i => p i (a i))
  let leave : Fin 4 → X := Fin.cons (d (.side false false)) (fun i => p i (b i))
  let R : Ring H 4 := {
    piece := piece,entry := enter,exit := leave
    apart := by
      intro i j ne
      refine Fin.cases ?_ (fun u => ?_) i j ne
      · intro t h;refine Fin.cases (fun n => (n rfl).elim) (fun v _ => dp v) t h
      · intro t h;refine Fin.cases (fun _ => (dp u).symm) (fun v n => pp u v (fun eq => n (congrArg Fin.succ eq))) t h
    link := by intro i;fin_cases i;exacts [first,h01,h12,last] }
  let t (i : Fin 3) := pentKind (a i) (b i)
  let all : Fin 4 → Turn := Fin.cons .central t
  have none : count t .central=0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff];intro i _;unfold t pentKind;split <;> decide
  have central : count all .central=1 := by rw [Erdos64MixedNetwork.count_cons,none];rfl
  have size := Erdos64MixedCount.total all
  have att : Attain (count all .adjacent) (count all .distant) (count all .central) n := by
    rw [central];apply realize;unfold Fits lo hi
    by_cases zero : count all .distant=0 <;> omega
  obtain ⟨weights',cost,total⟩ := weights all att
  apply R.lift weights' _ total (by omega)
  intro i;refine Fin.cases ?_ (fun k => ?_) i
  · let D : Tile H := .theta d theta
    have ok : (D.turn 0 1).cost (weights' 0) := by
      change ((Tile.theta d theta).turn 0 1).cost _
      have c : Turn.central.cost (weights' 0) := cost 0
      simpa [Tile.turn,Tile.isPent] using c
    exact D.turn_path (by decide : (0:Fin 5)≠1) (fun _ => .inl ⟨rfl,by decide⟩) ok
  · exact pentagon_paths (p k) (pent k) (a k) (b k) (distinct k) _ (cost k.succ)

end Erdos64MixedTriangleContact



/- Opposite edges of exceptional pure five-rings in the pentagon adjacency graph. -/
namespace Erdos64CrownMatching
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64CrownOverlap Erdos64PentagonPolygons
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

theorem kind_symm (i j : Fin 5) : pentKind i j=pentKind j i := by
  have neg : i-j= -(j-i) := by abel
  have swap : (j-i=1 ∨ j-i=4) ↔ (i-j=1 ∨ i-j=4) := by
    rw [neg];generalize j-i=t
    constructor <;> intro h
    · rcases h with rfl|rfl <;> decide
    · rcases h with h|h <;> have e := congrArg Neg.neg h <;> simp only [neg_neg] at e <;> rw [e] <;> decide
  simp only [pentKind,swap]

theorem turn_symm (a b c : P L) : turnAt L a b c=turnAt L c b a := kind_symm _ _

abbrev Five := Polygon L 4

def crown (C : Five (L:=L)) : Crown L.J := ⟨C.q,C.edge⟩

private theorem chord (C : Five (L:=L)) (sq : SquareFree L.J) (i : Fin 5) :
    ¬L.J.Adj (C.q i) (C.q (i+2)) := (crown C).no_chord sq i

def Near (i j : Fin 5) := j=i+1 ∨ i=j+1

private theorem neighbors_iff (C : Five (L:=L)) (sq : SquareFree L.J) (i j : Fin 5) :
    L.J.Adj (C.q i) (C.q j) ↔ Near i j := by
  constructor
  · intro h
    have e : j=i+(j-i) := by abel
    generalize j-i=k at e
    have offsets : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases offsets with rfl|rfl|rfl|rfl|rfl
    · simp_all
    · exact .inl e
    · exact (chord C sq i (e ▸ h)).elim
    · exact (chord C sq j (by rw [show j+2=i by rw [e,add_assoc];simp];exact h.symm)).elim
    · exact .inr (by rw [e,add_assoc];simp)
  · rintro (rfl|rfl)
    exacts [C.edge i,(C.edge j).symm]

/-- The two endpoints of any edge distinguish all five vertices by equality
and adjacency. Thus aligned five-cycles can meet only at corresponding indices. -/
private theorem aligned (C D : Five (L:=L)) (sq : SquareFree L.J)
    (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1) {i j : Fin 5} (h : C.q i=D.q j) : i=j := by
  have id (k : Fin 5) (hk : C.q k=D.q k) : (i=k ↔ j=k) ∧ (Near k i ↔ Near k j) := by
    constructor
    · rw [←C.q.injective.eq_iff,←D.q.injective.eq_iff,h,hk]
    · rw [←neighbors_iff C sq,←neighbors_iff D sq,h,hk]
  obtain ⟨a,b⟩ := id 0 h0
  obtain ⟨d,e⟩ := id 1 h1
  have distinguish : ∀ i j : Fin 5, (i=0 ↔ j=0) → (i=1 ↔ j=1) →
      (Near 0 i ↔ Near 0 j) → (Near 1 i ↔ Near 1 j) → i=j := by
    unfold Near;decide
  exact distinguish i j a d b e

/-- Concatenating the long arcs retains simplicity exactly when their
interior pieces on the second arc are missing from the first cycle. -/
private theorem arc_nodup (C D : Five (L:=L)) (left right : List (Fin 5))
    (lc : left.Nodup) (rd : right.Nodup)
    (apart : ∀ j∈right, D.q j∉Set.range C.q) :
    (left.map C.q ++ right.map D.q).Nodup := by
  rw [List.nodup_append']
  refine ⟨lc.map C.q.injective,rd.map D.q.injective,?_⟩
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hy
  exact apart j hj ⟨i,eq.symm⟩

private def bit (t : Turn) := if t=.distant then 1 else 0
private theorem bit_le (t : Turn) : bit t≤1 := by unfold bit;split <;> decide
private theorem sum_bit {n : ℕ} (f : Fin n → Turn) : count f .distant=∑ i, bit (f i) := by
  simp only [count,card_filter,bit]

private theorem arc_bound (A : Five (L:=L)) (h : count (A.turn L) .distant≤1) :
    bit (A.turn L 2)+bit (A.turn L 3)+bit (A.turn L 4)≤1 := by
  rw [sum_bit] at h
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  change bit (A.turn L 0)+(bit (A.turn L 1)+(bit (A.turn L 2)+(bit (A.turn L 3)+bit (A.turn L 4))))≤1 at h
  omega

/-- Rotation and reversal preserve both the chosen wires and each actual turn. -/
private def frame (a : Fin 5) (forward : Bool) : Fin 5 ≃ Fin 5 where
  toFun i := if forward then a+i else a-i
  invFun j := if forward then j-a else a-j
  left_inv i := by cases forward <;> simp
  right_inv i := by cases forward <;> simp

private def walkFrom (C : Five (L:=L)) (a : Fin 5) (f : Bool) : Five (L:=L) where
  q := (frame a f).toEmbedding.trans C.q
  edge i := by
    cases f
    · change L.J.Adj (C.q (a-i)) (C.q (a-(i+1)))
      simpa only [show a-(i+1)+1=a-i by abel] using (C.edge (a-(i+1))).symm
    · change L.J.Adj (C.q (a+i)) (C.q (a+(i+1)))
      simpa [add_assoc] using C.edge (a+i)

private theorem frame_turn (C : Five (L:=L)) (a : Fin 5) (f : Bool) (i : Fin 5) :
    (walkFrom C a f).turn L i=C.turn L (frame a f i) := by
  cases f
  · change turnAt L (C.q (a-(i-1))) (C.q (a-i)) (C.q (a-(i+1)))=turnAt L (C.q (a-i-1)) _ (C.q (a-i+1))
    rw [show a-(i-1)=a-i+1 by abel,show a-(i+1)=a-i-1 by abel,turn_symm];rfl
  · change turnAt L (C.q (a+(i-1))) (C.q (a+i)) (C.q (a+(i+1)))=turnAt L (C.q (a+i-1)) _ (C.q (a+i+1))
    rw [show a+(i-1)=a+i-1 by abel,add_assoc];rfl

private theorem frame_count (C : Five (L:=L)) (a : Fin 5) (f : Bool) :
    count ((walkFrom C a f).turn L) .distant=count (C.turn L) .distant := by
  simp only [sum_bit,frame_turn]
  exact (frame a f).sum_comp (fun i => bit (C.turn L i))

private theorem frame_range (C : Five (L:=L)) (a : Fin 5) (f : Bool) :
    Set.range (walkFrom C a f).q=Set.range C.q := by
  ext x;constructor
  · rintro ⟨i,rfl⟩;exact ⟨frame a f i,rfl⟩
  · rintro ⟨j,rfl⟩;obtain ⟨i,rfl⟩ := (frame a f).surjective j;exact ⟨i,rfl⟩

/-- The selected opposite edge consists of vertices at which the turn and
both neighboring turns are ordinary. This description is invariant under relabeling. -/
def Deep (C : Five (L:=L)) (x : P L) :=
  ∀ i, C.q i=x ∨ L.J.Adj x (C.q i) → C.turn L i=.adjacent

private theorem frame_deep (C : Five (L:=L)) (a : Fin 5) (f : Bool) {x : P L} (d : Deep C x) :
    Deep (walkFrom C a f) x := fun i h => (frame_turn C a f i).trans (d _ h)

private theorem middle_eq (C D : Five (L:=L)) (sq : SquareFree L.J) (i : Fin 5)
    (hi : C.q i=D.q i) (hj : C.q (i+2)=D.q (i+2)) : C.q (i+1)=D.q (i+1) := by
  have edge (A : Five (L:=L)) : L.J.Adj (A.q (i+2)) (A.q (i+1)) := by
    simpa only [add_assoc,show (1:Fin 5)+1=2 by decide] using (A.edge (i+1)).symm
  have neq : C.q i≠C.q (i+2) := C.q.injective.ne (by
    intro eq;exact (by decide : (0:Fin 5)≠2) (add_left_cancel (show i+0=i+2 by rw [add_zero];exact eq)))
  exact sq neq (C.edge i) (edge C) (hi ▸ D.edge i) (hj ▸ edge D)

section
variable [Fintype V] [DecidableRel G.Adj]
variable (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
variable (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no4 no8 no16 no32 in
/-- The complementary arcs to a single common edge form an eight-cycle.
At most four turns are distant: the two joins and one on each inherited arc. -/
theorem edge_only (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    (apart : ∀ j : Fin 5, 2≤j.val → D.q j∉Set.range C.q) : False := by
  let l : List (P L) := ([1,2,3,4,0] : List (Fin 5)).map C.q ++ ([4,3,2] : List (Fin 5)).map D.q
  have nd : l.Nodup := arc_nodup C D _ _ (by decide) (by decide) (by
    intro j hj;apply apart;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> decide)
  let q : Fin 8 ↪ P L := ⟨l.get,nd.injective_get⟩
  let E : Polygon L 7 := ⟨q,by
    intro i;fin_cases i
    · exact C.edge 1
    · exact C.edge 2
    · exact C.edge 3
    · exact C.edge 4
    · exact h0 ▸ (D.edge 4).symm
    · exact (D.edge 3).symm
    · exact (D.edge 2).symm
    · exact h1 ▸ (D.edge 1).symm⟩
  have t1 : E.turn L 1=C.turn L 2 := rfl
  have t2 : E.turn L 2=C.turn L 3 := rfl
  have t3 : E.turn L 3=C.turn L 4 := rfl
  have t5 : E.turn L 5=D.turn L 4 := by
    change turnAt L (C.q 0) (D.q 4) (D.q 3)=turnAt L (D.q 3) (D.q 4) (D.q 0)
    rw [h0,turn_symm]
  have t6 : E.turn L 6=D.turn L 3 := turn_symm _ _ _
  have t7 : E.turn L 7=D.turn L 2 := by
    change turnAt L (D.q 3) (D.q 2) (C.q 1)=turnAt L (D.q 1) (D.q 2) (D.q 3)
    rw [h1,turn_symm]
  apply Polygon.no_eight L (D:=E) cubic no4 no8 no16 no32
  rw [sum_bit]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change bit (E.turn L 0)+(bit (E.turn L 1)+(bit (E.turn L 2)+(bit (E.turn L 3)+(bit (E.turn L 4)+(bit (E.turn L 5)+(bit (E.turn L 6)+bit (E.turn L 7)))))))≤4
  rw [t1,t2,t3,t5,t6,t7]
  have bc' := arc_bound C bC;have bd' := arc_bound D bD
  have e0 := bit_le (E.turn L 0);have e4 := bit_le (E.turn L 4)
  omega

include cubic no4 no8 no16 in
/-- A common two-edge path leaves a six-cycle on the complementary arcs.
All its turns must be adjacent. At each end of the common path this is
incompatible with both original turns being adjacent. -/
theorem path_ends (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    (h2 : C.q 2=D.q 2) (apart : ∀ j : Fin 5, 3≤j.val → D.q j∉Set.range C.q) :
    (C.turn L 0≠.adjacent ∨ D.turn L 0≠.adjacent) ∧
    (C.turn L 2≠.adjacent ∨ D.turn L 2≠.adjacent) := by
  let l : List (P L) := ([2,3,4,0] : List (Fin 5)).map C.q ++ ([4,3] : List (Fin 5)).map D.q
  have nd : l.Nodup := arc_nodup C D _ _ (by decide) (by decide) (by
    intro j hj;apply apart;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl <;> decide)
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let E : Polygon L 5 := ⟨q,by
    intro i;fin_cases i
    · exact C.edge 2
    · exact C.edge 3
    · exact C.edge 4
    · exact h0 ▸ (D.edge 4).symm
    · exact (D.edge 3).symm
    · exact h2 ▸ (D.edge 2).symm⟩
  have t1 : E.turn L 1=C.turn L 3 := rfl
  have t2 : E.turn L 2=C.turn L 4 := rfl
  have t4 : E.turn L 4=D.turn L 4 := by
    change turnAt L (C.q 0) (D.q 4) (D.q 3)=turnAt L (D.q 3) (D.q 4) (D.q 0)
    rw [h0,turn_symm]
  have t5 : E.turn L 5=D.turn L 3 := by
    change turnAt L (D.q 4) (D.q 3) (C.q 2)=turnAt L (D.q 2) (D.q 3) (D.q 4)
    rw [h2,turn_symm]
  have rigid := Polygon.six_rigid L (D:=E) cubic no4 no8 no16 (by
    rw [sum_bit];simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change bit (E.turn L 0)+(bit (E.turn L 1)+(bit (E.turn L 2)+(bit (E.turn L 3)+(bit (E.turn L 4)+bit (E.turn L 5)))))≤4
    rw [t1,t2,t4,t5]
    have c := arc_bound C bC;have d := arc_bound D bD
    have e0 := bit_le (E.turn L 0);have e3 := bit_le (E.turn L 3)
    omega)
  have fork {v x y z : P L} (xy : turnAt L x v y=.adjacent) :
      turnAt L x v z≠.adjacent ∨ turnAt L y v z≠.adjacent := parallel_pair _ _ _ xy
  constructor
  · have j : turnAt L (C.q 4) (C.q 0) (D.q 4)=.adjacent := rigid 3
    have f := fork (z:=C.q 1) j
    change turnAt L (C.q 4) (C.q 0) (C.q 1)≠_ ∨ turnAt L (D.q 4) (D.q 0) (D.q 1)≠_
    rwa [←h0,←h1]
  · have j : turnAt L (D.q 3) (C.q 2) (C.q 3)=.adjacent := rigid 0
    have f := fork (z:=C.q 1) j
    change turnAt L (C.q 1) (C.q 2) (C.q 3)≠_ ∨ turnAt L (D.q 1) (D.q 2) (D.q 3)≠_
    rw [←h1,←h2,turn_symm (C.q 1) (C.q 2) (C.q 3),turn_symm (C.q 1) (C.q 2) (D.q 3)]
    exact f.symm

include cubic no4 no8 no16 no32 in
/-- If two exceptional rings share an edge and both turns at each end are
ordinary, their vertex sets coincide. -/
theorem common_ordinary_edge (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    (c0 : C.turn L 0=.adjacent) (d0 : D.turn L 0=.adjacent)
    (c1 : C.turn L 1=.adjacent) (d1 : D.turn L 1=.adjacent) : Set.range C.q=Set.range D.q := by
  by_contra diff
  have sq := square_free L cubic no8 no16
  have absent (i : Fin 5) (ne : C.q i≠D.q i) : D.q i∉Set.range C.q := by
    rintro ⟨j,eq⟩;obtain rfl := aligned C D sq h0 h1 eq;exact ne eq
  have same (h2 : C.q 2=D.q 2) (h3 : C.q 3=D.q 3) (h4 : C.q 4=D.q 4) : False := by
    apply diff
    have eq : (fun i => C.q i)=(fun i => D.q i) := by
      funext i;fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
    exact congrArg Set.range eq
  have n3 : C.q 3≠D.q 3 := fun e => same (middle_eq C D sq 1 h1 e) e (middle_eq C D sq 3 e h0)
  have apart3 := absent 3 n3
  by_cases eq2 : C.q 2=D.q 2
  · have apart4 := absent 4 (fun e => n3 (middle_eq C D sq 2 eq2 e))
    have f := (path_ends cubic no4 no8 no16 C D bC bD h0 h1 eq2 (by
      intro j hj;have cases : j=3 ∨ j=4 := by omega
      rcases cases with rfl|rfl;exacts [apart3,apart4])).1
    exact f.elim (fun h => h c0) (fun h => h d0)
  have apart2 := absent 2 eq2
  by_cases eq4 : C.q 4=D.q 4
  · let A := walkFrom C 1 false
    let B := walkFrom D 1 false
    have out (j : Fin 5) (hj : 3≤j.val) : B.q j∉Set.range A.q := by
      change D.q (frame 1 false j)∉Set.range (walkFrom C 1 false).q
      rw [frame_range]
      have cases : j=3 ∨ j=4 := by omega
      rcases cases with rfl|rfl;exacts [apart3,apart2]
    have f := (path_ends cubic no4 no8 no16 A B (by simpa [A,frame_count] using bC)
      (by simpa [B,frame_count] using bD) h1 h0 eq4 out).1
    have ac : A.turn L 0=.adjacent := (frame_turn C 1 false 0).trans c1
    have ad : B.turn L 0=.adjacent := (frame_turn D 1 false 0).trans d1
    exact f.elim (fun h => h ac) (fun h => h ad)
  have apart4 := absent 4 eq4
  apply edge_only cubic no4 no8 no16 no32 C D bC bD h0 h1
  intro j hj;have cases : j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl;exacts [apart2,apart3,apart4]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Either orientation of a ring can start with a prescribed edge. -/
private theorem orient_edge (C : Five (L:=L)) (sq : SquareFree L.J) {x y : P L}
    (hx : x∈Set.range C.q) (hy : y∈Set.range C.q) (edge : L.J.Adj x y) :
    ∃ (a : Fin 5) (f : Bool), (walkFrom C a f).q 0=x ∧ (walkFrom C a f).q 1=y := by
  obtain ⟨a,rfl⟩ := hx;obtain ⟨b,rfl⟩ := hy
  rcases (neighbors_iff C sq a b).mp edge with fw|bw
  · exact ⟨a,true,by change C.q (a+0)=_;simp,by change C.q (a+1)=_;rw [fw]⟩
  · exact ⟨a,false,by change C.q (a-0)=_;simp,by change C.q (a-1)=_;rw [bw];simp⟩

include cubic no4 no8 in
private noncomputable def passage (C : Five (L:=L)) : Passage L where
  m := 4
  q := C.q.trans (Function.Embedding.subtype _)
  en i := portTo L (C.q i) (C.q (i-1))
  ex' i := portTo L (C.q i) (C.q (i+1))
  ne i := distinct_ports L cubic no4 no8 (C.prev L i) (C.edge i) (C.q.injective.ne
    (by intro eq;have e : i-1+(1:Fin 5)=i+1+1 := congrArg (·+1) eq
        rw [sub_add_cancel,add_assoc] at e
        exact (by decide : (0:Fin 5)≠1+1) (add_left_cancel (show i+0=i+(1+1) by rw [add_zero];exact e))))
  wire i := by simpa using port_wire L cubic no4 no8 (C.edge i)
  regular i h := (h (C.q i).2).elim

private theorem passage_turn (C : Five (L:=L)) : (passage cubic no4 no8 C).turn=C.turn L := by
  funext i;change (L.tile (C.q i).1).turn _ _=_
  simp only [Tile.turn,if_pos (C.q i).2];rfl

private theorem passage_pattern (C : Five (L:=L)) (one : count (C.turn L) .distant=1) :
    (passage cubic no4 no8 C).pattern 4 1 0 := by
  have c := C.counts L
  have z := Erdos64MixedCount.total (C.turn L)
  obtain ⟨a,d⟩ : count (C.turn L) .adjacent=4 ∧ count (C.turn L) .central=0 := by omega
  exact ⟨by rw [passage_turn];exact a,by rw [passage_turn];exact one,by rw [passage_turn];exact d⟩

include cubic no4 no8 no16 no32 in
/-- A pentagon cannot belong to the opposite edges of two exceptional
pure five-rings with different supports. No ordering of the rings is assumed. -/
theorem deep_overlap (C D : Five (L:=L)) (bC : count (C.turn L) .distant=1)
    (bD : count (D.turn L) .distant=1) {x : P L} (cx : x∈Set.range C.q) (dx : x∈Set.range D.q)
    (dc : Deep C x) (dd : Deep D x) : Set.range C.q=Set.range D.q := by
  have sq := square_free L cubic no8 no16
  by_cases neighbor : ∃ y, y∈Set.range C.q ∧ y∈Set.range D.q ∧ L.J.Adj x y
  · obtain ⟨y,cy,dy,xy⟩ := neighbor
    obtain ⟨a,f,ca,cb⟩ := orient_edge C sq cx cy xy
    obtain ⟨b,g,da,db⟩ := orient_edge D sq dx dy xy
    let A := walkFrom C a f;let B := walkFrom D b g
    have ac : Deep A x := frame_deep C a f dc
    have bd : Deep B x := frame_deep D b g dd
    rw [←frame_range C a f,←frame_range D b g]
    exact common_ordinary_edge cubic no4 no8 no16 no32 A B (by rw [frame_count,bC])
      (by rw [frame_count,bD]) (ca.trans da.symm) (cb.trans db.symm) (ac 0 (.inl ca))
      (bd 0 (.inl da)) (ac 1 (.inr (cb ▸ xy))) (bd 1 (.inr (db ▸ xy)))
  have only (y : P L) (cy : y∈Set.range C.q) (dy : y∈Set.range D.q) : y=x := by
    by_contra ne
    have far : ¬L.J.Adj x y := fun edge => neighbor ⟨y,cy,dy,edge⟩
    obtain ⟨s,cs,xs,ys⟩ := (crown C).middle cx cy (Ne.symm ne) far
    obtain ⟨t,dt,xt,yt⟩ := (crown D).middle dx dy (Ne.symm ne) far
    have eq := sq (Ne.symm ne) xs ys xt yt
    exact neighbor ⟨s,cs,eq ▸ dt,xs⟩
  obtain ⟨i,ci⟩ := cx;obtain ⟨j,dj⟩ := dx
  let A := walkFrom C i true;let B := walkFrom D j true
  have a0 : A.q 0=x := by change C.q (i+0)=x;simpa using ci
  have b0 : B.q 0=x := by change D.q (j+0)=x;simpa using dj
  have aa : A.turn L 0=.adjacent := frame_deep C i true dc 0 (.inl a0)
  have ba : B.turn L 0=.adjacent := frame_deep D j true dd 0 (.inl b0)
  let W := passage cubic no4 no8 A;let Z := passage cubic no4 no8 B
  apply False.elim;apply no32
  apply Erdos64SingleSplice.shared_ordinary_forces_32 W Z cubic
  · exact .inl (passage_pattern cubic no4 no8 A (by rw [frame_count,bC]))
  · exact .inl (passage_pattern cubic no4 no8 B (by rw [frame_count,bD]))
  · exact congrFun (passage_turn cubic no4 no8 A) 0 |>.trans aa
  · exact congrFun (passage_turn cubic no4 no8 B) 0 |>.trans ba
  · exact congrArg Subtype.val (a0.trans b0.symm)
  · intro u v eq
    have h : A.q u.succ=B.q v.succ := Subtype.ext eq
    have ra : A.q u.succ∈Set.range C.q := by rw [←frame_range C i true];exact ⟨_,rfl⟩
    have rb : A.q u.succ∈Set.range D.q := by rw [h,←frame_range D j true];exact ⟨_,rfl⟩
    exact Fin.succ_ne_zero u (A.q.injective ((only _ ra rb).trans a0.symm))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem opposite_deep (C : Five (L:=L)) (sq : SquareFree L.J)
    (ordinary : ∀ i : Fin 5, i≠0 → C.turn L i=.adjacent) {x : P L}
    (marked : x∈(crown C).opposite) : Deep C x := by
  have far := (crown C).opposite_far sq marked
  intro i hi;apply ordinary; rintro rfl
  exact hi.elim (fun h => far.1 h.symm) (fun h => far.2 h.symm)

include cubic no4 no8 no16 no32 in
/-- Canonically mark the edge opposite the unique distant turn on each pure
exceptional five-ring. Distinct five-ring supports receive disjoint edges. -/
theorem opposite_edges_disjoint (C D : Five (L:=L))
    (bC : count (C.turn L) .distant=1) (bD : count (D.turn L) .distant=1)
    (ac : ∀ i : Fin 5, i≠0 → C.turn L i=.adjacent) (ad : ∀ i : Fin 5, i≠0 → D.turn L i=.adjacent)
    (different : Set.range C.q≠Set.range D.q) : Disjoint (crown C).opposite (crown D).opposite := by
  have sq := square_free L cubic no8 no16
  apply Set.disjoint_left.mpr;intro x hx hy
  have mem (A : Five (L:=L)) (h : x∈(crown A).opposite) : x∈Set.range A.q := by
    rcases (show x=A.q 2 ∨ x=A.q 3 from h) with rfl|rfl;exacts [⟨2,rfl⟩,⟨3,rfl⟩]
  exact different (deep_overlap cubic no4 no8 no16 no32 C D bC bD (mem C hx) (mem D hy)
    (opposite_deep C sq ac hx) (opposite_deep D sq ad hy))

/-- A five-ring indexed with its unique distant turn at zero. -/
def Based (C : Five (L:=L)) := C.turn L 0=.distant ∧ ∀ i : Fin 5, i≠0 → C.turn L i=.adjacent

omit [Fintype V] [DecidableRel G.Adj] in
theorem based_count (C : Five (L:=L)) (h : Based C) : count (C.turn L) .distant=1 := by
  have eq : Finset.univ.filter (fun i => C.turn L i=.distant)={0} := by
    ext i;by_cases e : i=0
    · subst i;simp [h.1]
    · simp [e,h.2 i e]
  simp [count,eq]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The selected edge does not depend on the cyclic parameterization. -/
theorem same_opposite (C D : Five (L:=L)) (c : Based C) (d : Based D) (sq : SquareFree L.J)
    (support : Set.range C.q=Set.range D.q) : (crown C).opposite=(crown D).opposite := by
  have mem (i : Fin 5) : C.q i∈Set.range D.q := support ▸ ⟨i,rfl⟩
  obtain ⟨b,f,d0,d1⟩ := orient_edge D sq (mem 0) (mem 1) (C.edge 0)
  let B := walkFrom D b f
  have same (i : Fin 5) : C.q i=B.q i := by
    have hb : C.q i∈Set.range B.q := by rw [frame_range];exact mem i
    obtain ⟨j,hj⟩ := hb
    obtain rfl := aligned C B sq d0.symm d1.symm hj.symm
    exact hj.symm
  have bt : B.turn L 0=.distant := by
    change turnAt L (B.q 4) (B.q 0) (B.q 1)=.distant
    rw [←same,←same,←same];exact c.1
  have rot : b=0 := by
    by_contra e
    have db := d.2 b e
    have eq := frame_turn D b f 0
    have start : frame b f 0=b := by cases f <;> simp [frame]
    rw [start,db] at eq
    exact absurd (bt.symm.trans eq) (by decide)
  subst b
  cases f
  · have s2 : C.q 2=D.q 3 := same 2
    have s3 : C.q 3=D.q 2 := same 3
    ext x;change (x=C.q 2 ∨ x=C.q 3) ↔ (x=D.q 2 ∨ x=D.q 3)
    rw [s2,s3,or_comm]
  · have s2 : C.q 2=D.q 2 := same 2
    have s3 : C.q 3=D.q 3 := same 3
    ext x;change (x=C.q 2 ∨ x=C.q 3) ↔ (x=D.q 2 ∨ x=D.q 3)
    rw [s2,s3]

/-- The physical wire directed from a marked pentagon to its partner. -/
def OppositeWire (q : Q) (p : Fin 5) := ∃ (C : Five (L:=L)) (x y : P L), Based C ∧
  x∈(crown C).opposite ∧ y∈(crown C).opposite ∧ x≠y ∧ x.1=q ∧ portTo L x y=p

include cubic no4 no8 no16 no32 in
/-- Marking both directions of every opposite wire loses at most one outgoing
port at each pentagon, even when the same ring is traversed several ways. -/
def oppositeMask : Erdos64PentagonMatching.Mask L where
  deleted z := OppositeWire (L:=L) z.1 z.2
  pent := by
    rintro z ⟨C,x,y,_,_,_,_,eq,_⟩;rw [←eq];exact x.2
  unique := by
    rintro q i j ⟨C,x,y,bc,cx,cy,xy,hx,wi⟩ ⟨D,s,t,bd,ds,dt,st,hs,wj⟩
    obtain rfl : x=s := Subtype.ext (hx.trans hs.symm)
    have supp : Set.range C.q=Set.range D.q := by
      by_contra ne
      exact Set.disjoint_left.mp (opposite_edges_disjoint cubic no4 no8 no16 no32 C D
        (based_count C bc) (based_count D bd) bc.2 bd.2 ne) cx ds
    rw [←same_opposite C D bc bd (square_free L cubic no8 no16) supp] at dt
    have partner : y=t := by
      change x=C.q 2 ∨ x=C.q 3 at cx
      change y=C.q 2 ∨ y=C.q 3 at cy
      change t=C.q 2 ∨ t=C.q 3 at dt
      rcases cx with h|h <;> rcases cy with k|k <;> rcases dt with m|m <;> grind
    subst t;exact wi.symm.trans wj


include cubic no4 no8 in
/-- Every traversal of a pure exceptional five-ring crosses one of its
marked outgoing ports. The first index and orientation are arbitrary. -/
theorem hits_pure_five (W : Passage L) (pat : W.pattern 4 1 0) :
    ∃ i, OppositeWire (L:=L) (W.q i) (W.ex' i) := by
  obtain ⟨m,q,a,b,ne,wire,regular⟩ := W
  let w : Passage L := ⟨m,q,a,b,ne,wire,regular⟩
  change w.pattern 4 1 0 at pat
  have sz := Erdos64MixedCount.total w.turn
  rw [pat.1,pat.2.1,pat.2.2] at sz
  change 4+1+0=m+1 at sz
  obtain rfl : m=4 := by omega
  let t (i : Fin 5) := (L.tile (q i)).turn (a i) (b i)
  have zb : count t .central=0 := pat.2.2
  have never : ∀ i,t i≠.central := by simpa [count] using zb
  have pent (i : Fin 5) : (L.tile (q i)).isPent := ((L.tile _).turn_pent _ _).mp (never i)
  let C : Five (L:=L) := {
    q := ⟨fun i => ⟨q i,pent i⟩,fun i j h => q.injective (congrArg Subtype.val h)⟩
    edge := fun i => ⟨b i,a (i+1),wire i⟩ }
  have out (i : Fin 5) : portTo L (C.q i) (C.q (i+1))=b i := port_exact L cubic no4 no8 (wire i)
  have en (i : Fin 5) : portTo L (C.q i) (C.q (i-1))=a i := by
    have e := L.wired_symm (wire (i-1));rw [sub_add_cancel] at e
    exact port_exact L cubic no4 no8 e
  have tr (i : Fin 5) : C.turn L i=t i := by
    change pentKind (portTo L (C.q i) (C.q (i-1))) (portTo L (C.q i) (C.q (i+1)))=(L.tile (q i)).turn (a i) (b i)
    rw [en,out,Tile.turn,if_pos (pent i)]
  have single : (Finset.univ.filter (fun i => t i=.distant)).card=1 := pat.2.1
  obtain ⟨tip,only⟩ := Finset.card_eq_one.mp single
  have uniqueB (i : Fin 5) : t i=.distant ↔ i=tip := by
    have e := Finset.ext_iff.mp only i;simpa using e
  let A := walkFrom C tip true
  have based : Based A := by
    constructor
    · rw [frame_turn,tr,uniqueB];change tip+0=tip;apply add_zero
    · intro i nz
      rw [frame_turn];apply (C.possible L _).resolve_right
      rw [tr,uniqueB];change tip+i≠tip
      intro h;exact nz (add_left_cancel (show tip+i=tip+0 by rw [add_zero];exact h))
  refine ⟨tip+2,A,A.q 2,A.q 3,based,.inl rfl,.inr rfl,A.q.injective.ne (by decide),rfl,?_⟩
  change portTo L (C.q (tip+2)) (C.q (tip+3))=b (tip+2)
  simpa only [add_assoc,show (2:Fin 5)+1=3 by decide] using out (tip+2)

include cubic no4 no8 no16 no32 in
/-- A single mask suffices simultaneously for all pure exceptional five-rings. -/
theorem pure_five_mask : ∃ M : Erdos64PentagonMatching.Mask L,
    (∀ q p, M.deleted (q,p) ↔ OppositeWire (L:=L) q p) ∧
    ∀ W : Passage L, W.pattern 4 1 0 → ∃ i, M.deleted (W.q i,W.ex' i) :=
  ⟨oppositeMask cubic no4 no8 no16 no32,fun _ _ => Iff.rfl,hits_pure_five cubic no4 no8⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Read a pure five-ring from a specified directed edge, preserving its distant count. -/
theorem read_edge (C : Five (L:=L)) (sq : SquareFree L.J) {x y : P L}
    (hx : x∈Set.range C.q) (hy : y∈Set.range C.q) (xy : L.J.Adj x y) :
    ∃ B : Five (L:=L), B.q 0=x ∧ B.q 1=y ∧ count (B.turn L) .distant=count (C.turn L) .distant := by
  obtain ⟨a,f,h,k⟩ := orient_edge C sq hx hy xy
  exact ⟨walkFrom C a f,h,k,frame_count C a f⟩

include cubic no4 no8 in
/-- Every cyclic labeling of the pentagons gives a passage with the same vertex map. -/
theorem five_passage (C : Five (L:=L)) (one : count (C.turn L) .distant=1) :
    ∃ W : Passage L, W.pattern 4 1 0 ∧ Set.range W.q=Set.range (fun i => (C.q i).1) :=
  ⟨passage cubic no4 no8 C,passage_pattern cubic no4 no8 C one,rfl⟩

include cubic no4 no8 no16 in
private theorem blocked_path (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1) (h2 : C.q 2=D.q 2)
    (out : ∀ j : Fin 5,3≤j.val → D.q j∉Set.range C.q)
    {x y : P L} (cx : x∈Set.range C.q) (dy : y∈Set.range D.q) (nx : x∉Set.range D.q) (ny : y∉Set.range C.q)
    (dc : Deep C x) (dd : Deep D y) (xy : L.J.Adj x y) : False := by
  have ends := path_ends cubic no4 no8 no16 C D bC bD h0 h1 h2 out
  have lastTwo (A B : Five (L:=L)) (a0 : A.q 0=B.q 0) (a1 : A.q 1=B.q 1) (a2 : A.q 2=B.q 2)
      {v : P L} (inside : v∈Set.range A.q) (outside : v∉Set.range B.q) : v=A.q 3 ∨ v=A.q 4 := by
    obtain ⟨i,rfl⟩ := inside;fin_cases i
    exacts [(outside ⟨0,a0.symm⟩).elim,(outside ⟨1,a1.symm⟩).elim,(outside ⟨2,a2.symm⟩).elim,.inl rfl,.inr rfl]
  have sq := square_free L cubic no8 no16
  have cross (A B : Five (L:=L)) (same : A.q 0=B.q 0) (ne : A.q 4≠B.q 4) (edge : L.J.Adj (A.q 3) (B.q 4)) : False :=
    ne (sq (A.q.injective.ne (by decide : (3:Fin 5)≠0)) (A.edge 3) (A.edge 4).symm edge (same ▸ (B.edge 4).symm))
  rcases lastTwo C D h0 h1 h2 cx nx with rfl|rfl <;> rcases lastTwo D C h0.symm h1.symm h2.symm dy ny with rfl|rfl
  · exact ends.2.elim (fun h => h (dc 2 (.inr (C.edge 2).symm))) (fun h => h (dd 2 (.inr (D.edge 2).symm)))
  · exact cross C D h0 (fun e => out 4 (by decide) ⟨4,e⟩) xy
  · exact cross D C h0.symm (fun e => out 4 (by decide) ⟨4,e.symm⟩) xy.symm
  · exact ends.1.elim (fun h => h (dc 0 (.inr (C.edge 4)))) (fun h => h (dd 0 (.inr (D.edge 4))))

include cubic no4 no8 no16 no32 in
private theorem aligned_edge_blocks (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    {x y : P L} (cx : x∈Set.range C.q) (dy : y∈Set.range D.q) (nx : x∉Set.range D.q) (ny : y∉Set.range C.q)
    (dc : Deep C x) (dd : Deep D y) (xy : L.J.Adj x y) : False := by
  have sq := square_free L cubic no8 no16
  have absent (i : Fin 5) (ne : C.q i≠D.q i) : D.q i∉Set.range C.q := by
    rintro ⟨j,eq⟩;obtain rfl := aligned C D sq h0 h1 eq;exact ne eq
  have n3 : C.q 3≠D.q 3 := by
    intro e
    have e2 := middle_eq C D sq 1 h1 e;have e4 := middle_eq C D sq 3 e h0
    obtain ⟨i,rfl⟩ := cx
    apply nx;refine ⟨i,?_⟩;fin_cases i;exacts [h0.symm,h1.symm,e2.symm,e.symm,e4.symm]
  have a3 := absent 3 n3
  by_cases e2 : C.q 2=D.q 2
  · have a4 := absent 4 (fun e => n3 (middle_eq C D sq 2 e2 e))
    apply blocked_path cubic no4 no8 no16 C D bC bD h0 h1 e2 _ cx dy nx ny dc dd xy
    intro j h;have eq : j=3 ∨ j=4 := by omega
    rcases eq with rfl|rfl;exact a3;exact a4
  have a2 := absent 2 e2
  by_cases e4 : C.q 4=D.q 4
  · let A := walkFrom C 1 false;let B := walkFrom D 1 false
    have ra : Set.range A.q=Set.range C.q := frame_range C 1 false
    have rb : Set.range B.q=Set.range D.q := frame_range D 1 false
    apply blocked_path cubic no4 no8 no16 A B (by simpa [A,frame_count] using bC) (by simpa [B,frame_count] using bD)
      h1 h0 e4 _ (ra ▸ cx) (rb ▸ dy) (rb ▸ nx) (ra ▸ ny) (frame_deep C 1 false dc) (frame_deep D 1 false dd) xy
    intro j hj;rw [ra];have eq : j=3 ∨ j=4 := by omega
    rcases eq with rfl|rfl;exact a3;exact a2
  apply edge_only cubic no4 no8 no16 no32 C D bC bD h0 h1
  intro j hj;have eq : j=2 ∨ j=3 ∨ j=4 := by omega
  rcases eq with rfl|rfl|rfl;exacts [a2,a3,absent 4 e4]

include cubic no4 no8 no16 no32 in
/-- Adjacent marked vertices private to two different pure rings force
their supports to meet in at most one pentagon. -/
theorem adjacent_marks_one_contact (C D : Five (L:=L)) (c : Based C) (d : Based D)
    {x y : P L} (cm : x∈(crown C).opposite) (dm : y∈(crown D).opposite)
    (nx : x∉Set.range D.q) (ny : y∉Set.range C.q) (xy : L.J.Adj x y)
    {u v : P L} (uc : u∈Set.range C.q) (ud : u∈Set.range D.q) (vc : v∈Set.range C.q) (vd : v∈Set.range D.q) : u=v := by
  have sq := square_free L cubic no8 no16
  have oppmem (A : Five (L:=L)) {p : P L} (h : p∈(crown A).opposite) : p∈Set.range A.q := by
    rcases (show p=A.q 2 ∨ p=A.q 3 from h) with e|e;exact ⟨2,e.symm⟩;exact ⟨3,e.symm⟩
  have block {s : P L} (sc : s∈Set.range C.q) (sd : s∈Set.range D.q) (us : L.J.Adj u s) : False := by
    obtain ⟨i,a,c0,c1⟩ := orient_edge C sq uc sc us
    obtain ⟨j,b,d0,d1⟩ := orient_edge D sq ud sd us
    let A := walkFrom C i a;let B := walkFrom D j b
    have ra : Set.range A.q=Set.range C.q := frame_range C i a
    have rb : Set.range B.q=Set.range D.q := frame_range D j b
    apply aligned_edge_blocks cubic no4 no8 no16 no32 A B _ _ (c0.trans d0.symm) (c1.trans d1.symm)
      (ra ▸ oppmem C cm) (rb ▸ oppmem D dm) (rb ▸ nx) (ra ▸ ny)
      (frame_deep C i a (opposite_deep C sq c.2 cm)) (frame_deep D j b (opposite_deep D sq d.2 dm)) xy
    · change count ((walkFrom C i a).turn L) .distant≤1;rw [frame_count,based_count C c]
    · change count ((walkFrom D j b).turn L) .distant≤1;rw [frame_count,based_count D d]
  by_contra diff
  by_cases uv : L.J.Adj u v
  · exact block vc vd uv
  obtain ⟨s,sc,us,vs⟩ := (crown C).middle uc vc diff uv
  obtain ⟨t,td,ut,vt⟩ := (crown D).middle ud vd diff uv
  exact block sc (sq diff us vs ut vt ▸ td) us

end
end Erdos64CrownMatching


/- The pentagon-to-pentagon edges of regular mixed triangles form a matching. -/
namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64MixedTriangleContact Erdos64CrownMatching Erdos64DyadFactor
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Read the triangle starting at the midpoint port of the dyad. -/
structure Corner (L : Layout Q G) where
  d : Q
  dyad : ¬(L.tile d).isPent
  x : P L
  y : P L
  link : L.J.Adj x y
  u : Fin 5
  v : Fin 5
  h : Fin 5
  peripheral : h≠0
  first : L.Wired (d,0) (x.1,u)
  last : L.Wired (y.1,v) (d,h)
  farX : pentKind u (portTo L x y)=.distant
  farY : pentKind (portTo L y x) v=.distant

/-- Consecutive external wires with different destinations use different ports. -/
theorem compatible_ports [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5)
    (wire : ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1))) (apart : ∀ i : Fin n,i-1≠i+1) : ∀ i,a i≠b i := by
  intro i eq
  have p := L.wired_symm (wire (i-1));rw [sub_add_cancel,eq] at p
  exact apart i (q.injective (congrArg Prod.fst (L.wired_unique cubic p (wire i))))

/-- Each of two distant pentagon turns can complement a four- or five-vertex
path in a neighboring piece to eight vertices. -/
theorem two_distant_square [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (q : Fin 4 ↪ Q) (a b : Fin 4 → Fin 5) (w : ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1)))
    (p1 : (L.tile (q 1)).isPent) (p3 : (L.tile (q 3)).isPent)
    (f1 : pentKind (a 1) (b 1)=.distant) (f3 : pentKind (a 3) (b 3)=.distant) : cycleGraph 16 ⊑ G := by
  have ne := compatible_ports cubic q a b w (by decide)
  have any (i : Fin 4) : ∃ k,(k=4 ∨ k=5) ∧ (L.tile (q i)).Path (a i) (b i) k := by
    rcases (L.tile _).four_or_five (ne i) with h|h;exact ⟨4,.inl rfl,h⟩;exact ⟨5,.inr rfl,h⟩
  obtain ⟨s,hs,rs⟩ := any 0;obtain ⟨t,ht,rt⟩ := any 2
  have one := (L.tile _).pent_paths p1 (ne 1) (n:=8-s) (by rw [f1];change 8-s=3 ∨ 8-s=4;omega)
  have three := (L.tile _).pent_paths p3 (ne 3) (n:=8-t) (by rw [f3];change 8-t=3 ∨ 8-t=4;omega)
  apply (L.ring q a b w).lift ![s,8-s,t,8-t] _ _ (by decide)
  · intro i;fin_cases i;exacts [rs,one,rt,three]
  · simp [Fin.sum_univ_succ];omega

namespace Corner
variable (C : Corner L)
def paired (z t : P L) := z=C.x ∧ t=C.y ∨ z=C.y ∧ t=C.x

theorem midpoint_unique [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (D : Corner L) (same : C.d=D.d) : C.x=D.x := by
  have e := D.first;rw [←same] at e
  exact Subtype.ext (congrArg Prod.fst (L.wired_unique cubic C.first e))

/-- A fixed dyad can support only one marked pentagon edge. A pair of
different peripheral neighbors would give a 16-cycle. -/
theorem same_dyad [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (D : Corner L) (same : C.d=D.d) : C.x=D.x ∧ C.y=D.y := by
  have mx := C.midpoint_unique cubic D same
  refine ⟨mx,?_⟩;by_contra diff
  have xc : C.x.1≠C.y.1 := fun e => C.link.ne (Subtype.ext e)
  have xd : C.x.1≠D.y.1 := fun e => D.link.ne (mx ▸ Subtype.ext e)
  have yz : C.y.1≠D.y.1 := fun e => diff (Subtype.ext e)
  have missing (z : P L) : C.d≠z.1 := fun e => C.dyad (e ▸ z.2)
  let l := [C.d,C.y.1,C.x.1,D.y.1]
  have nd : l.Nodup := by simp [l,missing,xc.symm,xd,yz]
  let q : Fin 4 ↪ Q := ⟨l.get,nd.injective_get⟩
  obtain ⟨yc,xc',wireC⟩ := C.link.symm
  obtain ⟨xd',yd,wireD⟩ := D.link
  let a : Fin 4 → Fin 5 := ![D.h,C.v,xc',yd]
  let b : Fin 4 → Fin 5 := ![C.h,yc,xd',D.v]
  have ws (i : Fin 4) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    · exact L.wired_symm C.last
    · exact wireC
    · change L.Wired (C.x.1,xd') (D.y.1,yd);rw [mx];exact wireD
    · change L.Wired (D.y.1,D.v) (C.d,D.h);rw [same];exact D.last
  have fyc : yc=portTo L C.y C.x := (port_exact L cubic no4 no8 wireC).symm
  have fyd : yd=portTo L D.y D.x := (port_exact L cubic no4 no8 (L.wired_symm wireD)).symm
  apply no16 (two_distant_square cubic q a b ws C.y.2 D.y.2 ?_ ?_)
  · change pentKind C.v yc=.distant;rw [fyc,kind_symm];exact C.farY
  · change pentKind yd D.v=.distant;rw [fyd];exact D.farY

def order : Fin 3 ↪ Q := by
  let l := [C.d,C.x.1,C.y.1]
  have miss (p : P L) : C.d≠p.1 := fun e => C.dyad (e ▸ p.2)
  have diff : C.x.1≠C.y.1 := fun e => C.link.ne (Subtype.ext e)
  have nd : l.Nodup := by simp [l,miss,diff]
  exact ⟨l.get,nd.injective_get⟩

noncomputable def arrive : Fin 3 → Fin 5 := ![C.h,C.u,portTo L C.y C.x]
noncomputable def leave : Fin 3 → Fin 5 := ![0,portTo L C.x C.y,C.v]

noncomputable def passage [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) : Passage L := by
  have wire (i : Fin 3) : L.Wired (C.order i,C.leave i) (C.order (i+1),C.arrive (i+1)) := by
    fin_cases i
    exacts [C.first,port_wire L cubic no4 no8 C.link,C.last]
  exact { m := 2, q := C.order, en := C.arrive, ex' := C.leave,
          wire := wire, ne := compatible_ports cubic _ _ _ wire (by decide)
          regular := by
            intro i hn;fin_cases i
            · exact .inr ⟨rfl,numbering.injective.ne C.peripheral⟩
            · exact (hn C.x.2).elim
            · exact (hn C.y.2).elim }

theorem pattern [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) : (C.passage cubic no4 no8).pattern 0 2 1 := by
  have eq : (C.passage cubic no4 no8).turn=(![.central,.distant,.distant] : Fin 3 → Turn) := by
    funext i;fin_cases i
    · change (L.tile C.d).turn _ _=.central;simp [Tile.turn,C.dyad]
    · change (L.tile C.x.1).turn C.u (portTo L C.x C.y)=.distant
      simpa only [Tile.turn,if_pos C.x.2] using C.farX
    · change (L.tile C.y.1).turn (portTo L C.y C.x) C.v=.distant
      simpa only [Tile.turn,if_pos C.y.2] using C.farY
  unfold Passage.pattern;rw [eq]
  let f : Fin 3 → Turn := ![.central,.distant,.distant]
  exact (by decide : count f .adjacent=0 ∧ count f .distant=2 ∧ count f .central=1)

theorem endpoints {z t : P L} (h : C.paired z t) (i : Fin 3) :
    C.order i=C.d ∨ C.order i=z.1 ∨ C.order i=t.1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem mem_order {z t : P L} (h : C.paired z t) : z.1∈Set.range C.order := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩;exact ⟨1,rfl⟩;exact ⟨2,rfl⟩

end Corner

theorem second_contact [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (W Z : Passage L) (bb : W.pattern 0 2 1) (other : Erdos64PentagonMatching.Exceptional Z)
    {i : Fin (W.m+1)} {j : Fin (Z.m+1)} (pent : (L.tile (W.q i)).isPent)
    (contact : W.q i=Z.q j) : ∃ u v,W.q u=Z.q v ∧ W.q u≠W.q i := by
  by_contra! h
  let R := startAt W i;let T := startAt Z j
  have eq : R.q 0=T.q 0 := by change W.q (i+0)=Z.q (j+0);simpa using contact
  have pp : (L.tile (R.q 0)).isPent := (congrArg (fun k : Fin (W.m+1) => (L.tile (W.q k)).isPent) (add_zero i)).mpr pent
  have apart (u : Fin W.m) (v : Fin Z.m) : R.q u.succ≠T.q v.succ := by
    intro e
    have same := W.q.injective (h (i+u.succ) (j+v.succ) e)
    exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact same))
  have keep : Erdos64PentagonMatching.Exceptional T := by
    rcases other with p|p|p|p
    exacts [.inl (start_pattern Z j p),.inr (.inl (start_pattern Z j p)),
      .inr (.inr (.inl (start_pattern Z j p))),.inr (.inr (.inr (start_pattern Z j p)))]
  exact (Erdos64SingleSplice.rbb_singleton R T cubic (start_pattern W i bb) pp keep eq apart).elim no16 no32

namespace Corner
variable (C : Corner L)
theorem partner_unique [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (D : Corner L) {z t v : P L} (hc : C.paired z t) (hd : D.paired z v) : t=v := by
  by_cases same : C.d=D.d
  · obtain ⟨x,y⟩ := C.same_dyad cubic no4 no8 no16 D same
    rcases hc with ⟨h,k⟩|⟨h,k⟩ <;> rcases hd with ⟨u,w⟩|⟨u,w⟩ <;> grind
  obtain ⟨i,hi⟩ := C.mem_order hc;obtain ⟨j,hj⟩ := D.mem_order hd
  have pp : (L.tile (C.order i)).isPent := hi ▸ z.2
  obtain ⟨u,w,eq,other⟩ := second_contact cubic no16 no32 (C.passage cubic no4 no8) (D.passage cubic no4 no8)
    (C.pattern cubic no4 no8) (.inl (D.pattern cubic no4 no8)) (i:=i) (j:=j) pp (hi.trans hj.symm)
  change C.order u=D.order w at eq;change C.order u≠C.order i at other
  have notC (p : P L) : C.d≠p.1 := fun e => C.dyad (e ▸ p.2)
  have notD (p : P L) : D.d≠p.1 := fun e => D.dyad (e ▸ p.2)
  have c := C.endpoints hc u;have d := D.endpoints hd w
  have := notC v;have := notC z;have := notD t;have := notD z
  apply Subtype.ext;grind

end Corner
end Erdos64RbbPacking


/- The pentagon wires of regular mixed triangles avoid the exceptional pure rings. -/
namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64MixedTriangleContact Erdos64CrownMatching Erdos64DyadFactor
open Erdos64TriangleRouting Erdos64PentagonMatching
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

namespace Corner
variable (C : Corner L)
private def bit (t : Turn) : ℕ := if t=.distant then 1 else 0
private theorem small (t : Turn) : bit t≤1 := by unfold bit;split <;> decide
private theorem sum_bits {n : ℕ} (f : Fin n → Turn) : count f .distant=∑ i,bit (f i) := by
  simp only [count,card_filter,bit]

/-- Replacing the shared edge by the arc through the dyad preserves three
interior turns. At most three pentagons of the new six-piece ring are distant. -/
theorem five_detour [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (B : Five (L:=L)) (one : count (B.turn L) .distant=1)
    (hy : B.q 0=C.y) (hx : B.q 1=C.x) : cycleGraph 16 ⊑ G := by
  let l := [C.d,(B.q 1).1,(B.q 2).1,(B.q 3).1,(B.q 4).1,(B.q 0).1]
  have miss (i : Fin 5) : C.d≠(B.q i).1 := fun e => C.dyad (e ▸ (B.q i).2)
  have sep (i j : Fin 5) : (B.q i).1=(B.q j).1 ↔ i=j :=
    ⟨fun e => B.q.injective (Subtype.ext e),fun e => by rw [e]⟩
  have nd : l.Nodup := by simp [l,miss,sep]
  let q : Fin 6 ↪ Q := ⟨l.get,nd.injective_get⟩
  let back (i : Fin 5) := portTo L (B.q i) (B.q (i-1))
  let next (i : Fin 5) := portTo L (B.q i) (B.q (i+1))
  have side (i : Fin 5) : L.Wired ((B.q i).1,next i) ((B.q (i+1)).1,back (i+1)) := by
    simpa [next,back] using port_wire L cubic no4 no8 (B.edge i)
  let a : Fin 6 → Fin 5 := ![C.h,C.u,back 2,back 3,back 4,back 0]
  let b : Fin 6 → Fin 5 := ![0,next 1,next 2,next 3,next 4,C.v]
  have wire (i : Fin 6) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    · change L.Wired (C.d,0) ((B.q 1).1,C.u);rw [hx];exact C.first
    · exact side 1
    · exact side 2
    · exact side 3
    · exact side 4
    · change L.Wired ((B.q 0).1,C.v) (C.d,C.h);rw [hy];exact C.last
  let W : Passage L := {
    m := 5, q := q, en := a, ex' := b, ne := compatible_ports cubic _ _ _ wire (by decide)
    wire := wire, regular := by
      intro i hn;fin_cases i
      exacts [.inr ⟨rfl,numbering.injective.ne C.peripheral⟩,(hn (B.q 1).2).elim,(hn (B.q 2).2).elim,
        (hn (B.q 3).2).elim,(hn (B.q 4).2).elim,(hn (B.q 0).2).elim] }
  have center : W.turn 0=.central := by change (L.tile C.d).turn _ _=_;simp [Tile.turn,C.dyad]
  have middle (k : Fin 6) (j : Fin 5) (e : W.q k=(B.q j).1) (u : W.en k=back j) (v : W.ex' k=next j) :
      W.turn k=B.turn L j := by
    unfold Passage.turn;rw [e,u,v];simp only [Tile.turn,if_pos (B.q j).2];rfl
  have central : count W.turn .central=1 := by
    apply Finset.card_eq_one.mpr;refine ⟨0,?_⟩
    ext i;change (i∈Finset.univ.filter (fun i : Fin 6 => W.turn i=.central)) ↔ i∈({0}:Finset (Fin 6))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    have p (k : Fin 6) (j : Fin 5) (e : W.q k=(B.q j).1) : W.turn k≠.central :=
      ((L.tile _).turn_pent _ _).mpr (e ▸ (B.q j).2)
    fin_cases i
    · exact ⟨fun _ => rfl,fun _ => center⟩
    · exact iff_of_false (p 1 1 rfl) (by decide : (1:Fin 6)≠0)
    · exact iff_of_false (p 2 2 rfl) (by decide : (2:Fin 6)≠0)
    · exact iff_of_false (p 3 3 rfl) (by decide : (3:Fin 6)≠0)
    · exact iff_of_false (p 4 4 rfl) (by decide : (4:Fin 6)≠0)
    · exact iff_of_false (p 5 0 rfl) (by decide : (5:Fin 6)≠0)
  have bound : count W.turn .distant≤3 := by
    rw [sum_bits] at one ⊢
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at one ⊢
    change bit (B.turn L 0)+(bit (B.turn L 1)+(bit (B.turn L 2)+(bit (B.turn L 3)+bit (B.turn L 4))))=1 at one
    change bit (W.turn 0)+(bit (W.turn 1)+(bit (W.turn 2)+(bit (W.turn 3)+(bit (W.turn 4)+bit (W.turn 5)))))≤3
    rw [center,middle 2 2 rfl rfl rfl,middle 3 3 rfl rfl rfl,middle 4 4 rfl rfl rfl]
    have zero : bit .central=0 := rfl
    have := small (W.turn 1);have := small (W.turn 5);omega
  have n := Erdos64MixedCount.total W.turn
  change count W.turn .adjacent+count W.turn .distant+count W.turn .central=6 at n
  apply W.lift ⟨rfl,rfl,central⟩ _ (by decide)
  apply realize;unfold Fits lo hi;by_cases h : count W.turn .distant=0 <;> omega

theorem avoids_five [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (F : Five (L:=L)) (one : count (F.turn L) .distant=1) {z t : P L} (h : C.paired z t) :
    z∉Set.range F.q := by
  intro contact
  obtain ⟨W,pat,range_eq⟩ := five_passage cubic no4 no8 F one
  have lift_mem (s : P L) : s.1∈Set.range W.q ↔ s∈Set.range F.q := by
    rw [range_eq];constructor
    · rintro ⟨i,e⟩;exact ⟨i,Subtype.ext e⟩
    · rintro ⟨i,rfl⟩;exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := C.mem_order h;obtain ⟨j,hj⟩ := (lift_mem z).mpr contact
  obtain ⟨u,v,eq,other⟩ := second_contact cubic no16 no32 (C.passage cubic no4 no8) W (C.pattern cubic no4 no8)
    (.inr (.inr (.inr pat))) (i:=i) (j:=j) (show (L.tile (C.order i)).isPent from hi ▸ z.2) (hi.trans hj.symm)
  change C.order u=W.q v at eq;change C.order u≠C.order i at other
  have mem : C.order u∈Set.range W.q := ⟨v,eq.symm⟩
  have p : (L.tile (C.order u)).isPent := by
    rw [range_eq] at mem;obtain ⟨k,e⟩ := mem;rw [←e];exact (F.q k).2
  have mt : t∈Set.range F.q := by
    rcases C.endpoints h u with d|a|b
    · exact (C.dyad (d ▸ p)).elim
    · exact (other (a.trans hi.symm)).elim
    · exact (lift_mem t).mp (b ▸ mem)
  have both : C.x∈Set.range F.q ∧ C.y∈Set.range F.q := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨contact,mt⟩;exact ⟨mt,contact⟩
  obtain ⟨B,hy,hx,bcount⟩ := read_edge F (square_free L cubic no8 no16) both.2 both.1 C.link.symm
  exact no16 (C.five_detour cubic no4 no8 B (bcount.trans one) hy hx)
end Corner

end Erdos64RbbPacking


namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64MixedTriangleContact Erdos64CrownMatching Erdos64DyadFactor
open Erdos64TriangleRouting Erdos64PentagonMatching
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def TriangleWire (L : Layout Q G) (q : Q) (j : Fin 5) : Prop :=
  ∃ (C : Corner L) (z t : P L), C.paired z t ∧ z.1=q ∧ portTo L z t=j

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
include cubic no4 no8 no16 no32 in
def triangleWireMask : Mask L where
  deleted z := TriangleWire L z.1 z.2
  pent := by rintro q ⟨_,z,_,_,e,_⟩;rw [←e];exact z.2
  unique := by
    rintro q i j ⟨C,z,t,hc,e,rfl⟩ ⟨D,s,v,hd,g,rfl⟩
    obtain rfl : z=s := Subtype.ext (e.trans g.symm)
    rw [C.partner_unique cubic no4 no8 no16 no32 D hc hd]

include cubic no4 no8 no16 in
theorem avoids_triangle (T : Triangle L) (i : Fin 3) (p : Fin 5) : ¬TriangleWire L (T.q i).1 p := by
  rintro ⟨C,z,t,h,eq,_⟩
  obtain ⟨k,hk⟩ := C.mem_order h
  exact rbb_avoids_ordinary_triangle cubic no4 no8 no16 (C.passage cubic no4 no8) (C.pattern cubic no4 no8) T k i (hk.trans eq)

include cubic no4 no8 no16 no32 in
theorem avoids_opposite {q : Q} {i j : Fin 5} (h : TriangleWire L q i) : ¬OppositeWire (L:=L) q j := by
  obtain ⟨C,z,t,hc,eq,_⟩ := h
  rintro ⟨F,u,v,base,opp,_,_,f,_⟩
  obtain rfl : z=u := Subtype.ext (eq.trans f.symm)
  apply C.avoids_five cubic no4 no8 no16 no32 F (based_count F base) hc
  rcases (show z=F.q 2 ∨ z=F.q 3 from opp) with h|h
  exacts [⟨2,h.symm⟩,⟨3,h.symm⟩]

include cubic no4 no8 in
/-- In either cyclic orientation the marked wire occurs as a departure. -/
theorem hit_triangle (W : Passage L) (bb : W.pattern 0 2 1) : ∃ i,TriangleWire L (W.q i) (W.ex' i) := by
  obtain ⟨m,q,a,b,ne,wire,regular⟩ := W
  let W : Passage L := ⟨m,q,a,b,ne,wire,regular⟩
  change W.pattern 0 2 1 at bb
  have sz := Erdos64MixedCount.total W.turn
  rw [bb.1,bb.2.1,bb.2.2] at sz
  change 0+2+1=m+1 at sz
  obtain rfl : m=2 := by omega
  obtain ⟨k,only⟩ := Finset.card_eq_one.mp bb.2.2
  have centre (i : Fin 3) : W.turn i=.central ↔ i=k := by simpa using Finset.ext_iff.mp only i
  have piece (i : Fin 3) : (L.tile (W.q i)).isPent ↔ i≠k :=
    ((L.tile _).turn_pent (W.en i) (W.ex' i)).symm.trans (not_congr (centre i))
  have dyad : ¬(L.tile (W.q k)).isPent := fun h => (piece k).mp h rfl
  let x : P L := ⟨W.q (k+1),(piece _).mpr (by simp)⟩
  let y : P L := ⟨W.q (k-1),(piece _).mpr (by simp)⟩
  have miss : ∀ i,W.turn i≠.adjacent := by simpa [count] using bb.1
  have distant (i : Fin 3) (pn : (L.tile (W.q i)).isPent) : pentKind (W.en i) (W.ex' i)=.distant := by
    have e : W.turn i=pentKind (W.en i) (W.ex' i) := by simp only [Passage.turn,Tile.turn,if_pos pn]
    have m := miss i;rw [e] at m;unfold pentKind at m ⊢;split <;> simp_all
  have xy := W.wire (k+1)
  have offset := (by decide : ∀ i : Fin 3,i+1+1=i-1) k
  rw [offset] at xy
  have yk := W.wire (k-1);rw [sub_add_cancel] at yk
  have adj : L.J.Adj x y := ⟨_,_,xy⟩
  have out : portTo L x y=W.ex' (k+1) := port_exact L cubic no4 no8 xy
  have inn : portTo L y x=W.en (k-1) := port_exact L cubic no4 no8 (L.wired_symm xy)
  have fx : pentKind (W.en (k+1)) (portTo L x y)=.distant := by rw [out];exact distant _ x.2
  have fy : pentKind (portTo L y x) (W.ex' (k-1))=.distant := by rw [inn];exact distant _ y.2
  rcases W.regular k dyad with ⟨en,nex⟩|⟨ex,nen⟩
  · have ze : W.en k=0 := numbering.injective en
    have pe : W.ex' k≠0 := fun h => nex (congrArg numbering h)
    rw [ze] at yk
    let C : Corner L := ⟨W.q k,dyad,y,x,adj.symm,W.ex' (k-1),W.en (k+1),W.ex' k,pe,
      L.wired_symm yk,L.wired_symm (W.wire k),(kind_symm _ _).trans fy,(kind_symm _ _).trans fx⟩
    exact ⟨k+1,C,x,y,.inr ⟨rfl,rfl⟩,rfl,out⟩
  · have ze : W.ex' k=0 := numbering.injective ex
    have pe : W.en k≠0 := fun h => nen (congrArg numbering h)
    have kx := W.wire k;rw [ze] at kx
    let C : Corner L := ⟨W.q k,dyad,x,y,adj,W.en (k+1),W.ex' (k-1),W.en k,pe,kx,yk,fx,fy⟩
    exact ⟨k+1,C,x,y,.inl ⟨rfl,rfl⟩,rfl,out⟩
end Erdos64RbbPacking


/- Read a partition given by the reduction's raw labels as a graph layout,
retaining the supplied port coordinates. -/
namespace Erdos64LabeledLayout
open SimpleGraph Function Erdos64MixedNetwork Erdos64DyadFactor Erdos64DyadFactor.Node
variable {Q V : Type*} {G : SimpleGraph V}

private def thetaPoint (u v : V) (f : Fin 5 ↪ V) : Node → V
  | .pole false => u
  | .pole true => v
  | .mid => f 0
  | .side false false => f 1
  | .side false true => f 2
  | .side true false => f 3
  | .side true true => f 4

private theorem theta_piece (f : Fin 5 ↪ V) (u v : V) (uv : u≠v)
    (hu : u∉Set.range f) (hv : v∉Set.range f)
    (u0 : G.Adj u (f 0)) (v0 : G.Adj v (f 0))
    (u1 : G.Adj u (f 1)) (e12 : G.Adj (f 1) (f 2)) (v2 : G.Adj (f 2) v)
    (u3 : G.Adj u (f 3)) (e34 : G.Adj (f 3) (f 4)) (v4 : G.Adj (f 4) v) :
    ∃ T : Tile G, ¬T.isPent ∧ (∀ i,T.point i=f i) ∧ T.carrier=insert u (insert v (Set.range f)) := by
  let g := thetaPoint u v f
  have en (i : Fin 5) : g (port (numbering i))=f i := by fin_cases i <;> rfl
  have classify (n : Node) : n=pole false ∨ n=pole true ∨ ∃ i : Fin 5,n=port (numbering i) := by
    cases n with
    | mid => exact .inr (.inr ⟨0,rfl⟩)
    | pole b => cases b <;> simp
    | side w b => exact .inr (.inr ⟨portIndex (some (w,b)),by cases w <;> cases b <;> rfl⟩)
  have au (i : Fin 5) : u≠f i := fun e => hu ⟨i,e.symm⟩
  have av (i : Fin 5) : v≠f i := fun e => hv ⟨i,e.symm⟩
  let e : Node ↪ V := ⟨g,by
    intro x y eq
    rcases classify x with rfl|rfl|⟨i,rfl⟩ <;> rcases classify y with rfl|rfl|⟨j,rfl⟩
    · rfl
    · exact (uv eq).elim
    · rw [en] at eq;exact (au _ eq).elim
    · exact (uv eq.symm).elim
    · rfl
    · rw [en] at eq;exact (av _ eq).elim
    · rw [en] at eq;exact (au _ eq.symm).elim
    · rw [en] at eq;exact (av _ eq.symm).elim
    · rw [en,en] at eq;rw [f.injective eq]⟩
  have midEdge (b : Bool) : G.Adj (e (pole b)) (e mid) := by cases b;exacts [u0,v0]
  have tip (w b : Bool) : G.Adj (e (pole b)) (e (side w b)) := by
    cases w <;> cases b;exacts [u1,v2.symm,u3,v4.symm]
  have arm (w i j : Bool) (diff : i≠j) : G.Adj (e (side w i)) (e (side w j)) := by
    cases i <;> cases j <;> try contradiction
    · cases w;exacts [e12,e34]
    · cases w;exacts [e12.symm,e34.symm]
  let T : Tile G := .theta e (by
    intro x y h;cases x <;> cases y <;> simp only [Edge] at h <;> try contradiction
    · exact (midEdge _).symm
    · exact midEdge _
    · cases h;exact tip _ _
    · cases h;exact (tip _ _).symm
    · obtain ⟨rfl,d⟩ := h;exact arm _ _ _ d)
  refine ⟨T,by exact id,en,?_⟩
  ext x;constructor
  · rintro ⟨n,rfl⟩;rcases classify n with rfl|rfl|⟨i,rfl⟩
    exacts [.inl rfl,.inr (.inl rfl),.inr (.inr ⟨i,(en i).symm⟩)]
  · rintro (rfl|rfl|⟨i,rfl⟩);exacts [⟨pole false,rfl⟩,⟨pole true,rfl⟩,⟨_,en i⟩]

/-- The two layout presentations agree on which pieces are pentagons and
on the physical vertex at every labeled port. -/
theorem read (p : Q → Bool) (f : Q → Fin 5 ↪ V) (s : Q → Set V)
    (cover : ∀ x,∃ q,x∈s q) (apart : ∀ q r,q≠r → Disjoint (s q) (s r))
    (ps : ∀ q,p q=true → ∃ c : (cycleGraph 5).Copy G,(∀ i,c i=f q i) ∧ s q=Set.range c ∧
        ∀ d : (cycleGraph 5).Copy G,Set.range d≠Set.range c → Disjoint (Set.range c) (Set.range d))
    (ds : ∀ q,p q=false → ∃ u v,u≠v ∧ u∉Set.range (f q) ∧ v∉Set.range (f q) ∧
        s q=insert u (insert v (Set.range (f q))) ∧ G.Adj u (f q 0) ∧ G.Adj v (f q 0) ∧
        G.Adj u (f q 1) ∧ G.Adj (f q 1) (f q 2) ∧ G.Adj (f q 2) v ∧
        G.Adj u (f q 3) ∧ G.Adj (f q 3) (f q 4) ∧ G.Adj (f q 4) v) :
    ∃ L : Layout Q G, (∀ q,(L.tile q).isPent ↔ p q=true) ∧
      (∀ q i,(L.tile q).point i=f q i) ∧ ∀ q,(L.tile q).carrier=s q := by
  classical
  have pieces (q : Q) : ∃ T : Tile G,(T.isPent ↔ p q=true) ∧ (∀ i,T.point i=f q i) ∧ T.carrier=s q := by
    cases e : p q with
    | true => obtain ⟨c,atPort,carrier,iso⟩ := ps q e
              exact ⟨.pent c iso,by simp [Tile.isPent],atPort,carrier.symm⟩
    | false => obtain ⟨u,v,ne,hu,hv,carrier,a,b,c,d,e',f',g,h⟩ := ds q e
               obtain ⟨T,nt,ports,eq⟩ := theta_piece _ u v ne hu hv a b c d e' f' g h
               exact ⟨T,by simp [nt],ports,eq.trans carrier.symm⟩
  choose T flag ports eq using pieces
  let L : Layout Q G := ⟨T,fun q r d => by rw [eq,eq];exact apart q r d,by
    intro x;obtain ⟨q,h⟩ := cover x;exact ⟨q,by rw [eq];exact h⟩⟩
  exact ⟨L,flag,ports,eq⟩
end Erdos64LabeledLayout


/- Read and write the triangle with the exact port labels used by the reduction. -/
namespace Erdos64TriangleRouting
open SimpleGraph Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64PentagonPolygons
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def Raw (G : SimpleGraph V) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) :=
  ∀ i,p (q i)=true ∧ a i≠b i ∧ (b i-a i=1 ∨ b i-a i=4) ∧
      G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

include cubic no4 no8 flag ports in
theorem to_raw (T : Triangle L) :
    ∃ (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5), (∀ i,q i=(T.q i).1) ∧ Raw G p f q a b := by
  let q := T.q.trans (Function.Embedding.subtype _)
  let a (i : Fin 3) := portTo L (T.q i) (T.q (i-1))
  let b (i : Fin 3) := portTo L (T.q i) (T.q (i+1))
  refine ⟨q,a,b,fun _ => rfl,?_⟩
  intro i
  have ne : ∀ k : Fin 3,k-1≠k+1 := by decide
  have near : b i-a i=1 ∨ b i-a i=4 := by
    have ordinary : pentKind (a i) (b i)=.adjacent := T.ordinary i
    by_contra miss;simp [pentKind,miss] at ordinary
  refine ⟨(flag _).mp (T.q i).2,distinct_ports L cubic no4 no8 (T.toPolygon.prev L _) (T.edge _) (T.q.injective.ne (ne i)),near,?_⟩
  have w := (port_wire L cubic no4 no8 (T.edge i)).2
  change G.Adj ((L.tile _).point _) ((L.tile _).point _) at w
  rw [ports,ports] at w
  change G.Adj (f (T.q i).1 (b i)) (f (T.q (i+1)).1 (a (i+1)))
  simpa only [a,b,add_sub_cancel_right] using w

include cubic no4 no8 flag ports in
theorem of_raw (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) (tr : Raw G p f q a b) :
    ∃ T : Triangle L, (∀ i,(T.q i).1=q i) ∧ ∀ i,portTo L (T.q i) (T.q (i+1))=b i := by
  have pent (i : Fin 3) := (flag _).mpr (tr i).1
  have w (i : Fin 3) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    refine ⟨q.injective.ne (by simp),?_⟩
    change G.Adj ((L.tile _).point _) ((L.tile _).point _)
    rw [ports,ports];exact (tr i).2.2.2
  let C : Polygon L 2 := {
    q := ⟨fun i => ⟨q i,pent i⟩,fun i j h => q.injective (congrArg Subtype.val h)⟩
    edge := fun i => ⟨b i,a (i+1),w i⟩ }
  have out (i : Fin 3) : portTo L (C.q i) (C.q (i+1))=b i := port_exact L cubic no4 no8 (w i)
  have en (i : Fin 3) : portTo L (C.q i) (C.q (i-1))=a i := by
    have e := L.wired_symm (w (i-1));rw [sub_add_cancel] at e
    exact port_exact L cubic no4 no8 e
  have ordinary (i : Fin 3) : C.turn L i=.adjacent := by
    change pentKind (portTo L (C.q i) (C.q (i-1))) (portTo L (C.q i) (C.q (i+1)))=_
    rw [en,out,pentKind,if_pos (tr i).2.2.1]
  exact ⟨⟨C,ordinary⟩,fun _ => rfl,out⟩

end Erdos64TriangleRouting


namespace Erdos64CrownMatching
open SimpleGraph Function Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64PentagonPolygons
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- The mask defined by the reduction on a raw pair of labels agrees with
the physical opposite wire, in either direction. -/
theorem raw_opposite [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) {x : Q} {j : Fin 5}
    (ring : ∀ i,p (q i)=true ∧ a i≠b i ∧ G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1))) ∧
       (i≠0 ↔ b i-a i=1 ∨ b i-a i=4))
    (marked : (q 2=x ∧ b 2=j) ∨ (q 3=x ∧ a 3=j)) : OppositeWire (L:=L) x j := by
  have pent (i : Fin 5) := (flag _).mpr (ring i).1
  have w (i : Fin 5) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    refine ⟨q.injective.ne (by simp),?_⟩
    change G.Adj ((L.tile _).point _) ((L.tile _).point _)
    rw [ports,ports];exact (ring i).2.2.1
  let C : Five (L:=L) := {
    q := ⟨fun i => ⟨q i,pent i⟩,fun i j h => q.injective (congrArg Subtype.val h)⟩
    edge := fun i => ⟨b i,a (i+1),w i⟩ }
  have out (i : Fin 5) : portTo L (C.q i) (C.q (i+1))=b i := port_exact L cubic no4 no8 (w i)
  have en (i : Fin 5) : portTo L (C.q i) (C.q (i-1))=a i := by
    have e := L.wired_symm (w (i-1));rw [sub_add_cancel] at e
    exact port_exact L cubic no4 no8 e
  have tr (i : Fin 5) : C.turn L i=pentKind (a i) (b i) := by
    change pentKind (portTo L (C.q i) (C.q (i-1))) (portTo L (C.q i) (C.q (i+1)))=_
    rw [en,out]
  have based : Based C := by
    constructor
    · have h := (ring 0).2.2.2;rw [tr];simp [pentKind,←h]
    · intro i ne;rw [tr];simp [pentKind,(ring i).2.2.2.mp ne]
  rcases marked with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨C,C.q 2,C.q 3,based,.inl rfl,.inr rfl,C.q.injective.ne (by decide),rfl,out 2⟩
  · exact ⟨C,C.q 3,C.q 2,based,.inr rfl,.inl rfl,C.q.injective.ne (by decide),rfl,en 3⟩
end Erdos64CrownMatching


namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64TriangleRouting
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
def label (pent : Bool) (a b : Fin 5) : Fin 3 := if pent then (if b-a=1 ∨ b-a=4 then 0 else 1) else 2
def Word (G : SimpleGraph V) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5) (w : Fin n → Fin 3) :=
  ∀ i,label (p (q i)) (a i) (b i)=w i ∧ a i≠b i ∧ (p (q i)=false → a i=0 ∨ b i=0) ∧
    G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))

private theorem distant_label {p : Bool} {a b : Fin 5} (h : label p a b=1) :
    p=true ∧ pentKind a b=.distant := by
  cases p <;> simp only [label,Bool.false_eq_true,if_false,if_true] at h
  · contradiction
  · refine ⟨rfl,?_⟩;unfold pentKind;split_ifs with near
    · rw [if_pos near] at h;contradiction
    · rfl

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

include cubic no4 no8 flag ports in
theorem raw_triangle_wire (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) (w : Word G p f q a b ![2,1,1])
    {x : Q} {j : Fin 5} (marked : q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j) : TriangleWire L x j := by
  have lab0 : label (p (q 0)) (a 0) (b 0)=2 := (w 0).1
  have pd : p (q 0)=false := by
    cases e : p (q 0)
    · rfl
    · simp [label,e] at lab0;split at lab0 <;> contradiction
  have d : ¬(L.tile (q 0)).isPent := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
  have xh := distant_label (show label (p (q 1)) (a 1) (b 1)=1 from (w 1).1)
  have yh := distant_label (show label (p (q 2)) (a 2) (b 2)=1 from (w 2).1)
  let X : P L := ⟨q 1,(flag _).mpr xh.1⟩
  let Y : P L := ⟨q 2,(flag _).mpr yh.1⟩
  have wire (i : Fin 3) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    refine ⟨q.injective.ne (by simp),?_⟩
    change G.Adj ((L.tile _).point _) ((L.tile _).point _)
    rw [ports,ports];exact (w i).2.2.2
  have xy : L.Wired (X.1,b 1) (Y.1,a 2) := wire 1
  have dx : L.Wired (q 0,b 0) (X.1,a 1) := wire 0
  have yd : L.Wired (Y.1,b 2) (q 0,a 0) := wire 2
  have adj : L.J.Adj X Y := ⟨_,_,xy⟩
  have out : portTo L X Y=b 1 := port_exact L cubic no4 no8 xy
  have inn : portTo L Y X=a 2 := port_exact L cubic no4 no8 (L.wired_symm xy)
  have fx : pentKind (a 1) (portTo L X Y)=.distant := out ▸ xh.2
  have fy : pentKind (portTo L Y X) (b 2)=.distant := inn ▸ yh.2
  have packed : ∃ C : Corner L,C.paired X Y := by
    rcases (w 0).2.2.1 pd with h|h
    · rw [h] at yd
      let C : Corner L := ⟨q 0,d,Y,X,adj.symm,b 2,a 1,b 0,fun e => (w 0).2.1 (h.trans e.symm),
        L.wired_symm yd,L.wired_symm dx,(kind_symm _ _).trans fy,(kind_symm _ _).trans fx⟩
      exact ⟨C,.inr ⟨rfl,rfl⟩⟩
    · rw [h] at dx
      let C : Corner L := ⟨q 0,d,X,Y,adj,a 1,b 2,a 0,fun e => (w 0).2.1 (e.trans h.symm),dx,yd,fx,fy⟩
      exact ⟨C,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨C,h⟩ := packed
  rcases marked with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨C,X,Y,h,rfl,out⟩
  · have rev : C.paired Y X := by
      rcases h with ⟨a,b⟩|⟨a,b⟩;exact .inr ⟨b,a⟩;exact .inl ⟨b,a⟩
    exact ⟨C,Y,X,rev,rfl,inn⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem raw_ordinary (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) (w : Word G p f q a b ![0,0,0]) : Raw G p f q a b := by
  intro i
  have h := (w i).1
  rw [(by decide : ∀ i : Fin 3,(![0,0,0] : Fin 3 → Fin 3) i=0) i] at h
  have pn : p (q i)=true := by cases e : p (q i);simp [label,e] at h;rfl
  refine ⟨pn,(w i).2.1,?_,(w i).2.2.2⟩
  by_contra far;simp [label,pn,far] at h

include cubic no4 no8 flag ports in
theorem raw_five (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![1,0,0,0,0])
    {x : Q} {j : Fin 5} (mark : q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j) : OppositeWire (L:=L) x j := by
  apply raw_opposite cubic no4 no8 p f flag ports q a b _ mark
  intro i
  have h := (w i).1
  have normal := (by decide : ∀ i : Fin 5,(![1,0,0,0,0] : Fin 5 → Fin 3) i=if i=0 then 1 else 0) i
  rw [normal] at h
  have pn : p (q i)=true := by
    cases e : p (q i)
    · simp only [label,e,Bool.false_eq_true,if_false] at h;split at h <;> contradiction
    · rfl
  refine ⟨pn,(w i).2.1,(w i).2.2.2,?_⟩
  simp only [label,pn,if_true] at h
  by_cases z : i=0 <;> by_cases k : b i-a i=1 ∨ b i-a i=4 <;> simp_all
end Erdos64RbbPacking


/- A common midpoint wire determines the first edge of every regular
theta ring with four adjacent pentagon turns. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64MixedSpectrum
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

structure Long (L : Layout Q G) (d : Q) (x : P L) (r : Fin 5) where
  u : P L
  v : P L
  w : P L
  distinct : [x,u,v,w].Nodup
  xu : L.J.Adj x u
  uv : L.J.Adj u v
  vw : L.J.Adj v w
  h : Fin 5
  t : Fin 5
  last : L.Wired (w.1,t) (d,h)
  ax : pentKind r (portTo L x u)=.adjacent
  au : turnAt L x u v=.adjacent
  av : turnAt L u v w=.adjacent
  aw : pentKind (portTo L w v) t=.adjacent

/-- Two distinct neighbors of one attachment on a pentagon are distant. -/
theorem fork_turn {r i j : Fin 5} (a : pentKind r i=.adjacent) (b : pentKind r j=.adjacent) (ne : i≠j) :
    pentKind i j=.distant := by
  have limits (u : Fin 5) (h : pentKind r u=.adjacent) : u-r=1 ∨ u-r=4 := by
    by_contra miss;simp [pentKind,miss] at h
  have diff : j-i=(j-r)-(i-r) := by abel
  have uniq : i-r≠j-r := fun e => ne (by simpa using congrArg (·+r) e)
  rcases limits i a with f|f <;> rcases limits j b with g|g <;> rw [g,f] at diff
  all_goals first | exact (uniq (f.trans g.symm)).elim | simp [pentKind,diff]

/-- At least one adjacent pentagon turn on a triangle through an arbitrary
theta piece forces an 8- or 16-cycle. The theta can use any two distinct ports. -/
theorem theta_triangle [Fintype V] [DecidableRel G.Adj] (cubic : ∀ z,G.degree z=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {d : Q} (dyad : ¬(L.tile d).isPent) (x y : P L) (adj : L.J.Adj x y)
    {i j s t : Fin 5} (dx : L.Wired (d,i) (x.1,s)) (yd : L.Wired (y.1,t) (d,j))
    (near : pentKind (portTo L y x) t=.adjacent) : cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  let l := [d,x.1,y.1]
  have miss (p : P L) : d≠p.1 := fun e => dyad (e ▸ p.2)
  have diff : x.1≠y.1 := fun e => adj.ne (Subtype.ext e)
  have nd : l.Nodup := by simp [l,miss,diff]
  let q : Fin 3 ↪ Q := ⟨l.get,nd.injective_get⟩
  let a : Fin 3 → Fin 5 := ![j,s,portTo L y x]
  let b : Fin 3 → Fin 5 := ![i,portTo L x y,t]
  have wire (k : Fin 3) : L.Wired (q k,b k) (q (k+1),a (k+1)) := by
    fin_cases k
    · exact dx
    · change L.Wired (x.1,portTo L x y) (y.1,portTo L y x)
      exact port_wire L cubic no4 no8 adj
    · exact yd
  have ne := compatible_ports cubic q a b wire (by decide)
  let c := shape (numbering j) (numbering i)
  let z := pentKind s (portTo L x y)
  have choices : ∃ k m n,c.cost k ∧ z.cost m ∧ Turn.adjacent.cost n ∧ (k+m+n=8 ∨ k+m+n=16) := by
    have zz : z=.adjacent ∨ z=.distant := by unfold z pentKind;split <;> simp
    rcases zz with e|e <;> rw [e] <;> cases c
    exacts [⟨4,2,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,
      ⟨6,5,5,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inr rfl⟩,⟨6,5,5,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inr rfl⟩,
      ⟨4,2,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,⟨3,3,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,
      ⟨2,4,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,⟨3,3,2,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inl rfl⟩,
      ⟨7,4,5,by simp [ClosingDyad.cost],by simp [Turn.cost],by simp [Turn.cost],.inr rfl⟩]
  obtain ⟨k,m,n,hk,hm,hn,total⟩ := choices
  have get {N : ℕ} (e : k+m+n=N) (large : 3≤N) : cycleGraph N ⊑ G := by
    apply (L.ring q a b wire).lift ![k,m,n] _ _ large
    · intro z;fin_cases z
      · exact (L.tile d).dyad_paths dyad (ne 0) hk
      · exact (L.tile x.1).pent_paths x.2 (ne 1) hm
      · exact (L.tile y.1).pent_paths y.2 (ne 2) (near ▸ hn)
    · simp [Fin.sum_univ_succ];omega
  exact total.elim (fun h => .inl (get h (by decide))) (fun h => .inr (get h (by decide)))

namespace Long
variable {d : Q} {x : P L} {r : Fin 5}
variable (C D : Long L d x r)
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ z,G.degree z=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem separate :
    x≠C.u ∧ x≠C.v ∧ x≠C.w ∧ C.u≠C.v ∧ C.u≠C.w ∧ C.v≠C.w := by
  simpa only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_nil,
    List.not_mem_nil,not_false_eq_true,and_true,and_assoc] using C.distinct

include cubic no4 no8 in
theorem fork (different : C.u≠D.u) : turnAt L C.u x D.u=.distant :=
  fork_turn C.ax D.ax (distinct_ports L cubic no4 no8 C.xu D.xu different)

include cubic no4 no8 in
/-- Intersecting prefixes of lengths one and two would give an octagon. -/
theorem first_ne_second (different : C.u≠D.u) : C.u≠D.v := by
  intro contact
  let l := [x,D.u,D.v]
  have sep := D.separate
  have nd : l.Nodup := by simp [l,sep.1,sep.2.1,sep.2.2.2.1]
  let q : Fin 3 ↪ P L := ⟨l.get,nd.injective_get⟩
  let A : Polygon L 2 := ⟨q,by
    intro i;fin_cases i
    · exact D.xu
    · exact D.uv
    · change L.J.Adj D.v x;rw [←contact];exact C.xu.symm⟩
  have t0 : A.turn L 0=.distant := by
    change turnAt L D.v x D.u=.distant;rw [←contact];exact C.fork D cubic no4 no8 different
  have t1 : A.turn L 1=.adjacent := D.au
  have total := A.counts L
  have positive : 0<count (A.turn L) .distant := Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t0⟩⟩
  have pa : 0<count (A.turn L) .adjacent := Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t1⟩⟩
  apply no8 (A.realize L cubic no4 no8 (by decide) _ (by decide))
  apply Erdos64MixedSpectrum.realize;unfold Fits lo hi;omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Prefix lengths one and three would give two different common neighbors. -/
theorem first_ne_third (sq : Erdos64CrownOverlap.SquareFree L.J) : C.u≠D.w := by
  intro e
  have tail : L.J.Adj x D.w := e ▸ C.xu
  have sep := D.separate
  exact sep.2.2.2.2.1 (sq sep.2.1 D.xu D.uv.symm tail D.vw)

include cubic no4 no8 no16 in
/-- A penultimate vertex cannot be the other route's last vertex. The
remaining pentagon and the common theta close a triangle. -/
theorem second_ne_third (dyad : ¬(L.tile d).isPent) : C.v≠D.w := by
  intro e
  have dx : L.Wired (d,D.h) (C.v.1,D.t) := by rw [e];exact L.wired_symm D.last
  exact (theta_triangle cubic no4 no8 dyad C.v C.w C.vw dx C.last C.aw).elim no8 no16

omit [Fintype V] [DecidableRel G.Adj] in
theorem second_ne_second (sq : Erdos64CrownOverlap.SquareFree L.J) (different : C.u≠D.u) : C.v≠D.v := by
  intro contact
  have vu : L.J.Adj C.v D.u := by rw [contact];exact D.uv.symm
  exact different (sq C.separate.2.1 C.xu C.uv.symm D.xu vu)

include cubic no4 no8 no16 in
theorem third_ne_third (different : C.u≠D.u) : C.w≠D.w := by
  intro eqw
  have sq := square_free L cubic no8 no16
  have sc := C.separate;have sd := D.separate
  have cv := C.first_ne_second D cubic no4 no8 different
  have dv := D.first_ne_second C cubic no4 no8 different.symm
  have vv := C.second_ne_second D sq different
  let l := [x,C.u,C.v,C.w,D.v,D.u]
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let A : Polygon L 5 := ⟨q,by
    intro i;fin_cases i
    · exact C.xu
    · exact C.uv
    · exact C.vw
    · change L.J.Adj C.w D.v;rw [eqw];exact D.vw.symm
    · exact D.uv.symm
    · exact D.xu.symm⟩
  have t0 : A.turn L 0=.distant := D.fork C cubic no4 no8 different.symm
  have t1 : A.turn L 1=.adjacent := C.au
  have t2 : A.turn L 2=.adjacent := C.av
  have lower : 2≤count (A.turn L) .adjacent := by
    have sub : ({1,2}:Finset (Fin 6))⊆univ.filter (fun i => A.turn L i=.adjacent) := by
      intro i hi;rcases Finset.mem_insert.mp hi with rfl|e
      exact mem_filter.mpr ⟨mem_univ _,t1⟩
      obtain rfl := mem_singleton.mp e
      exact mem_filter.mpr ⟨mem_univ _,t2⟩
    exact (by decide : 2≤({1,2}:Finset (Fin 6)).card).trans (Finset.card_le_card sub)
  have size := A.counts L
  have rigid := Polygon.six_rigid L cubic no4 no8 no16 (D:=A) (by omega) 0
  rw [t0] at rigid;contradiction

include cubic no4 no8 no16 in
/-- If the first neighbors differ, every later pentagon on either route
is disjoint from the other route's three corresponding pentagons. -/
theorem tails_disjoint (dyad : ¬(L.tile d).isPent) (different : C.u≠D.u) :
    ∀ z, z∈[C.u,C.v,C.w] → z∉[D.u,D.v,D.w] := by
  have sq := square_free L cubic no8 no16
  have a := C.first_ne_second D cubic no4 no8 different
  have b := D.first_ne_second C cubic no4 no8 different.symm
  have c := C.first_ne_third D sq
  have e := D.first_ne_third C sq
  have f := C.second_ne_second D sq different
  have g := C.second_ne_third D cubic no4 no8 no16 dyad
  have h := D.second_ne_third C cubic no4 no8 no16 dyad
  have j := C.third_ne_third D cubic no4 no8 no16 different
  simp only [List.mem_cons]
  grind

include cubic no4 no8 in
/-- Joining two internally disjoint routes gives six adjacent pentagon turns.
Four long arcs and two short arcs contribute 24. The distant turn at the
fork complements a four- or five-vertex path at the theta to eight. -/
theorem disjoint_cycle (dyad : ¬(L.tile d).isPent) (different : C.u≠D.u)
    (apart : ∀ z,z∈[C.u,C.v,C.w] → z∉[D.u,D.v,D.w]) : cycleGraph 32 ⊑ G := by
  let l := [d,C.w.1,C.v.1,C.u.1,x.1,D.u.1,D.v.1,D.w.1]
  have miss (p : P L) : d≠p.1 := fun e => dyad (e ▸ p.2)
  have sc := C.separate;have sd := D.separate
  have wu := apart C.w (by simp);have vu := apart C.v (by simp);have uu := apart C.u (by simp)
  simp only [List.mem_cons] at wu vu uu
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      Subtype.val_inj,miss,not_or]
    grind
  let q : Fin 8 ↪ Q := ⟨l.get,nd.injective_get⟩
  let a : Fin 8 → Fin 5 := ![D.h,C.t,portTo L C.v C.w,portTo L C.u C.v,
    portTo L x C.u,portTo L D.u x,portTo L D.v D.u,portTo L D.w D.v]
  let b : Fin 8 → Fin 5 := ![C.h,portTo L C.w C.v,portTo L C.v C.u,portTo L C.u x,
    portTo L x D.u,portTo L D.u D.v,portTo L D.v D.w,D.t]
  have wire (i : Fin 8) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    exacts [L.wired_symm C.last,port_wire L cubic no4 no8 C.vw.symm,
      port_wire L cubic no4 no8 C.uv.symm,port_wire L cubic no4 no8 C.xu.symm,
      port_wire L cubic no4 no8 D.xu,port_wire L cubic no4 no8 D.uv,
      port_wire L cubic no4 no8 D.vw,D.last]
  have ne := compatible_ports cubic q a b wire (by decide)
  obtain ⟨s,hs,path⟩ : ∃ s,(s=4 ∨ s=5) ∧ (L.tile d).Path (a 0) (b 0) s := by
    rcases (L.tile d).four_or_five (ne 0) with h|h;exact ⟨4,.inl rfl,h⟩;exact ⟨5,.inr rfl,h⟩
  have ordinary (i : Fin 8) (p : (L.tile (q i)).isPent) (turn : pentKind (a i) (b i)=.adjacent) {n : ℕ}
      (length : n=2 ∨ n=5) : (L.tile (q i)).Path (a i) (b i) n :=
    (L.tile _).pent_paths p (ne i) (turn ▸ length)
  have forked := C.fork D cubic no4 no8 different
  have far : (L.tile (q 4)).Path (a 4) (b 4) (8-s) := by
    apply (L.tile _).pent_paths x.2 (ne 4)
    change (turnAt L C.u x D.u).cost (8-s);rw [forked];change 8-s=3 ∨ 8-s=4;omega
  apply (L.ring q a b wire).lift ![s,5,5,5,8-s,5,2,2] _ _ (by decide)
  · intro i;fin_cases i
    exacts [path,ordinary 1 C.w.2 ((kind_symm _ _).trans C.aw) (.inr rfl),
      ordinary 2 C.v.2 ((turn_symm _ _ _).trans C.av) (.inr rfl),
      ordinary 3 C.u.2 ((turn_symm _ _ _).trans C.au) (.inr rfl),far,
      ordinary 5 D.u.2 D.au (.inr rfl),ordinary 6 D.v.2 D.av (.inl rfl),ordinary 7 D.w.2 D.aw (.inl rfl)]
  · simp [Fin.sum_univ_succ];omega

include cubic no4 no8 no16 in
/-- The first pentagon-to-pentagon wire from a fixed midpoint attachment
is common to all four-pentagon rings with ordinary turns. -/
theorem first_unique (no32 : ¬cycleGraph 32 ⊑ G) (dyad : ¬(L.tile d).isPent) : C.u=D.u := by
  by_contra different
  exact no32 (C.disjoint_cycle D cubic no4 no8 dyad different (C.tails_disjoint D cubic no4 no8 no16 dyad different))

end Long
end Erdos64LongRings


/- Read the selected edge of a midpoint-oriented four-pentagon chain
directly from the port labels of the reduction. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64DyadFactor
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

omit [Fintype V] [DecidableRel G.Adj] in
theorem long_labels (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) :
    p (q 0)=false ∧ ∀ i,i≠0 → p (q i)=true ∧ pentKind (a i) (b i)=.adjacent := by
  constructor
  · have h : Erdos64RbbPacking.label (p (q 0)) (a 0) (b 0)=2 := (w 0).1
    cases z : p (q 0)
    · rfl
    · simp [Erdos64RbbPacking.label,z] at h;split at h <;> contradiction
  · intro i ne
    have h := (w i).1
    rw [(by decide : ∀ i : Fin 5,i≠0 → (![2,0,0,0,0] : Fin 5 → Fin 3) i=0) i ne] at h
    have pn : p (q i)=true := by cases z : p (q i);simp [Erdos64RbbPacking.label,z] at h;rfl
    refine ⟨pn,?_⟩;unfold pentKind;simp only [Erdos64RbbPacking.label,pn,if_true] at h
    split_ifs with near
    · rfl
    · rw [if_neg near] at h;contradiction

omit [Fintype V] [DecidableRel G.Adj] in
include ports in
theorem long_wires (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) (i : Fin 5) :
    L.Wired (q i,b i) (q (i+1),a (i+1)) := by
  refine ⟨q.injective.ne (by simp),?_⟩
  change G.Adj ((L.tile _).point _) ((L.tile _).point _)
  rw [ports,ports];exact (w i).2.2.2

include cubic no4 no8 flag ports in
theorem read_long (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) (mid : b 0=0) :
    ∃ (x : P L) (C : Long L (q 0) x (a 1)), x.1=q 1 ∧ C.u.1=q 2 ∧ portTo L x C.u=b 1 ∧
      portTo L C.u x=a 2 ∧ L.Wired (q 0,0) (x.1,a 1) ∧ ¬(L.tile (q 0)).isPent := by
  obtain ⟨pd,pa⟩ := long_labels p f q a b w
  have dy : ¬(L.tile (q 0)).isPent := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
  let Pn (i : Fin 5) (h : i≠0) : P L := ⟨q i,(flag _).mpr (pa i h).1⟩
  let x := Pn 1 (by decide)
  let u := Pn 2 (by decide)
  let v := Pn 3 (by decide)
  let z := Pn 4 (by decide)
  have ws := long_wires p f ports q a b w
  have e1 : L.Wired (x.1,b 1) (u.1,a 2) := ws 1
  have e2 : L.Wired (u.1,b 2) (v.1,a 3) := ws 2
  have e3 : L.Wired (v.1,b 3) (z.1,a 4) := ws 3
  have xu := port_exact L cubic no4 no8 e1
  have ux := port_exact L cubic no4 no8 (L.wired_symm e1)
  have uv := port_exact L cubic no4 no8 e2
  have vu := port_exact L cubic no4 no8 (L.wired_symm e2)
  have vz := port_exact L cubic no4 no8 e3
  have zv := port_exact L cubic no4 no8 (L.wired_symm e3)
  have nd (i j : Fin 5) (hi : i≠0) (hj : j≠0) : Pn i hi=Pn j hj ↔ i=j :=
    ⟨fun h => q.injective (congrArg Subtype.val h),fun e => by subst j;rfl⟩
  let C : Long L (q 0) x (a 1) := {
    u := u, v := v, w := z, distinct := by simp [x,u,v,z,nd]
    xu := ⟨_,_,e1⟩, uv := ⟨_,_,e2⟩, vw := ⟨_,_,e3⟩, h := a 0, t := b 4, last := ws 4
    ax := by rw [xu];exact (pa 1 (by decide)).2
    au := by unfold turnAt;rw [ux,uv];exact (pa 2 (by decide)).2
    av := by unfold turnAt;rw [vu,vz];exact (pa 3 (by decide)).2
    aw := by rw [zv];exact (pa 4 (by decide)).2 }
  have first : L.Wired (q 0,0) (x.1,a 1) := by
    have edge : L.Wired (q 0,b 0) (x.1,a 1) := ws 0
    rwa [mid] at edge
  exact ⟨x,C,rfl,rfl,xu,ux,first,dy⟩

omit [Fintype V] [DecidableRel G.Adj] in
include flag ports in
theorem read_passage (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) :
    ∃ W : Passage L, W.pattern 4 0 1 ∧ Set.range W.q=Set.range q ∧
      ∀ i : Fin (W.m+1),W.turn i=.central ↔ W.q i=q 0 := by
  obtain ⟨pd,pa⟩ := long_labels p f q a b w
  have dy : ¬(L.tile (q 0)).isPent := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
  let W : Passage L := {
    m := 4, q := q, en := a, ex' := b, ne := fun i => (w i).2.1
    wire := long_wires p f ports q a b w
    regular := by
      intro i hn
      have pf : p (q i)=false := by cases e : p (q i);rfl;exact (hn ((flag _).mpr e)).elim
      rcases (w i).2.2.1 pf with u|v
      · exact .inl ⟨congrArg numbering u,numbering.injective.ne (fun e => (w i).2.1 (u.trans e.symm))⟩
      · exact .inr ⟨congrArg numbering v,numbering.injective.ne (fun e => (w i).2.1 (e.trans v.symm))⟩ }
  let word : Fin 5 → Turn := ![.central,.adjacent,.adjacent,.adjacent,.adjacent]
  have turns : W.turn=word := by
    funext i;change (L.tile (q i)).turn (a i) (b i)=word i
    by_cases z : i=0
    · subst i;simp [Tile.turn,dy,word]
    · have h := pa i z
      rw [Tile.turn,if_pos ((flag _).mpr h.1),h.2]
      exact (by decide : ∀ i : Fin 5,i≠0 → Turn.adjacent=word i) i z
  refine ⟨W,?_,rfl,?_⟩
  · unfold Passage.pattern;rw [turns]
    exact (by decide : count word .adjacent=4 ∧ count word .distant=0 ∧ count word .central=1)
  · intro i;rw [turns];change word i=.central ↔ q i=q 0;rw [q.injective.eq_iff]
    exact (by decide : ∀ i : Fin 5,word i=.central ↔ i=0) i
include cubic no4 no8 in
theorem agree {d e : Q} {x y : P L} {r t : Fin 5} (C : Long L d x r) (D : Long L e y t)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G) (dyad : ¬(L.tile d).isPent)
    (same : d=e) (one : L.Wired (d,0) (x.1,r)) (two : L.Wired (e,0) (y.1,t)) : x=y ∧ C.u=D.u := by
  subst e
  have pair := L.wired_unique cubic one two
  obtain rfl : x=y := Subtype.ext (congrArg Prod.fst pair)
  obtain rfl : r=t := congrArg Prod.snd pair
  exact ⟨rfl,C.first_unique D cubic no4 no8 no16 no32 dyad⟩

include cubic no4 no8 flag ports in
theorem marked_at_dyad (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (d z : Q) (i j : Fin 5)
    (h : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=i ∨ q 2=z ∧ a 2=i))
    (k : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=j ∨ q 2=z ∧ a 2=j)) : i=j := by
  obtain ⟨q,a,b,w,m,dt,hit⟩ := h;obtain ⟨s,e,g,v,n,du,get⟩ := k
  obtain ⟨x,C,cx,cu,ct,cb,cw,dy⟩ := read_long cubic no4 no8 p f flag ports q a b w m
  obtain ⟨y,D,dx,du',dt',db,dw,_⟩ := read_long cubic no4 no8 p f flag ports s e g v n
  obtain ⟨xx,uu⟩ := agree cubic no4 no8 C D no16 no32 dy (dt.trans du.symm) cw dw
  obtain rfl := xx
  rw [←cx,←cu,←ct,←cb] at hit
  rw [←dx,←du',←dt',←db,←uu] at get
  have ne : x.1≠C.u.1 := fun e => C.xu.ne (Subtype.ext e)
  rcases hit with h|h <;> rcases get with k|k <;> grind
end Erdos64LongRings


/- Disjointness for exceptional rings through different regular theta pieces. -/
namespace Erdos64LongDisjoint
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64MixedTriangleContact Erdos64DyadFactor Erdos64MixedSpectrum Erdos64SingleSplice
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def body (L : Layout Q G) (s : Set Q) : Set V := {v | ∃ q∈s,v∈(L.tile q).carrier}

theorem body_disjoint {s t : Set Q} (h : Disjoint s t) : Disjoint (body L s) (body L t) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨q,hq,p⟩ ⟨r,hr,u⟩
  have ne : q≠r := fun e => Set.disjoint_left.mp h hq (e ▸ hr)
  exact Set.disjoint_left.mp (L.apart _ _ ne) p u

theorem body_tile {s : Set Q} {q : Q} (h : q∉s) : Disjoint (body L s) (L.tile q).carrier := by
  apply Set.disjoint_left.mpr
  rintro v ⟨r,hr,p⟩ u
  exact Set.disjoint_left.mp (L.apart r q (fun e => h (e ▸ hr))) p u

/-- An open arc includes its wires at the two endpoint pentagons. Its interior
consists of one regular theta piece and at most two adjacent pentagon turns. -/
structure Arc (L : Layout Q G) (x y : Q) where
  n : ℕ
  lower : 1 ≤ n
  upper : n ≤ 3
  inside : Set Q
  freshX : x∉inside
  freshY : y∉inside
  s : Fin 5
  t : Fin 5
  enter : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (x,s) q
  leave : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (y,t) q
  route : ∀ k,Attain (n-1) 0 1 k →
    Outside G (body L inside) ((L.tile x).point s) ((L.tile y).point t) k

def Arc.flip {x y : Q} (A : Arc L x y) : Arc L y x :=
  ⟨A.n,A.lower,A.upper,A.inside,A.freshY,A.freshX,A.t,A.s,A.leave,A.enter,fun k h => (A.route k h).symm⟩

/-- The two independent unit choices from the theta pieces fill the gaps
between successive multiples of three. -/
theorem arc_lengths {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (low : 2*(n+m)+2 ≤ k) (high : k ≤ 5*(n+m)+4) :
    ∃ r s, Attain (n-1) 0 1 r ∧ Attain (m-1) 0 1 s ∧ r+s=k := by
  let z := k-(2*(n+m)+2)
  let a := min n (z/3)
  let b := z/3-a
  let u := min 1 (z%3)
  let v := z%3-u
  refine ⟨lo (n-1) 0 1+3*a+u,lo (m-1) 0 1+3*b+v,⟨a,?_,u,?_,rfl⟩,⟨b,?_,v,?_,rfl⟩,?_⟩
  all_goals dsimp [a,b,u,v,z,lo];omega

/-- Join two internally disjoint dyad arcs at both endpoint pentagons. -/
theorem two_arcs [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    {x y : Q} (ne : x≠y) (px : (L.tile x).isPent) (py : (L.tile y).isPent)
    (A B : Arc L x y) (apart : Disjoint A.inside B.inside) : cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  have different {q : Q} {a b : Fin 5} (u : ∃ r : Q×Fin 5,r.1∈A.inside ∧ L.Wired (q,a) r)
      (v : ∃ r : Q×Fin 5,r.1∈B.inside ∧ L.Wired (q,b) r) : a≠b := by
    rintro rfl;obtain ⟨r,hr,wr⟩ := u;obtain ⟨s,hs,ws⟩ := v
    obtain rfl := L.wired_unique cubic wr ws;exact Set.disjoint_left.mp apart hr hs
  have short {q : Q} (p : (L.tile q).isPent) {i j : Fin 5} (h : i≠j) :
      ∃ k,2 ≤ k ∧ k ≤ 3 ∧ (L.tile q).Path i j k := by
    by_cases close : j-i=1 ∨ j-i=4
    · exact ⟨2,by decide,by decide,(L.tile q).pent_paths p h (by rw [pentKind,if_pos close];exact .inl rfl)⟩
    · exact ⟨3,by decide,by decide,(L.tile q).pent_paths p h (by rw [pentKind,if_neg close];exact .inl rfl)⟩
  obtain ⟨u,ul,uh,xp⟩ := short px (Ne.symm (different A.enter B.enter))
  obtain ⟨v,vl,vh,yp⟩ := short py (different A.leave B.leave)
  have get {N : ℕ} (lo' : 2*(A.n+B.n)+2+u+v ≤ N) (hi' : N ≤ 5*(A.n+B.n)+4+u+v) : cycleGraph N ⊑ G := by
    obtain ⟨r,s,ar,bs,sum⟩ := arc_lengths (k:=N-u-v) A.lower B.lower (by omega) (by omega)
    have h := splice (A.route r ar) (B.route s bs).symm yp xp (body_disjoint apart)
      (body_tile A.freshY) (body_tile A.freshX) (body_tile B.freshY) (body_tile B.freshX)
      (L.apart y x ne.symm) (by omega)
    rwa [show r+s+v+u=N by omega] at h
  have := A.lower;have := A.upper;have := B.lower;have := B.upper
  by_cases small : A.n+B.n ≤ 4
  · exact .inl (get (by omega) (by omega))
  · exact .inr (get (by omega) (by omega))

/-- The orientation starts at the regular theta piece. -/
structure Based (L : Layout Q G) where
  q : Fin 5 ↪ Q
  a : Fin 5 → Fin 5
  b : Fin 5 → Fin 5
  ne : ∀ i,a i≠b i
  wire : ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1))
  dyad : ¬(L.tile (q 0)).isPent
  reg : Regular (numbering (a 0)) (numbering (b 0))
  pent : ∀ i,i≠0 → (L.tile (q i)).isPent
  near : ∀ i,i≠0 → pentKind (a i) (b i)=.adjacent

namespace Based
variable (F : Based L)

def passage : Passage L := {
  m:=4, q:=F.q, en:=F.a, ex':=F.b, ne:=F.ne, wire:=F.wire
  regular:=fun i h => by by_cases z : i=0;subst i;exact F.reg;exact (h (F.pent i z)).elim }

theorem turn (i : Fin 5) : F.passage.turn i=if i=0 then .central else .adjacent := by
  by_cases e : i=0
  · subst i;change (L.tile (F.q 0)).turn _ _=_;simp [Tile.turn,F.dyad]
  · change (L.tile (F.q i)).turn _ _=_;simp only [Tile.turn,if_pos (F.pent i e),if_neg e];exact F.near i e

theorem pattern : F.passage.pattern 4 0 1 := by
  have eq : F.passage.turn=(![.central,.adjacent,.adjacent,.adjacent,.adjacent] : Fin 5 → Turn) := by
    apply funext;intro i
    change Fin 5 at i
    exact (F.turn i).trans ((by decide : ∀ i : Fin 5,(if i=0 then Turn.central else .adjacent)=
      ![.central,.adjacent,.adjacent,.adjacent,.adjacent] i) i)
  unfold Passage.pattern;rw [eq]
  let f : Fin 5 → Turn := ![.central,.adjacent,.adjacent,.adjacent,.adjacent]
  exact (by decide : count f .adjacent=4 ∧ count f .distant=0 ∧ count f .central=1)

theorem second [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3) (no32 : ¬cycleGraph 32 ⊑ G)
    (Z : Based L) {i j : Fin 5} (oi : i≠0) (oj : j≠0) (touch : F.q i=Z.q j) :
    ∃ u v,F.q u=Z.q v ∧ u≠i := by
  by_contra! h
  let A := startAt F.passage i;let B := startAt Z.passage j
  have a0 : A.turn 0=.adjacent := by
    change F.passage.turn (i+(0:Fin 5))=_;rw [add_zero,F.turn,if_neg oi]
  have b0 : B.turn 0=.adjacent := by
    change Z.passage.turn (j+(0:Fin 5))=_;rw [add_zero,Z.turn,if_neg oj]
  apply no32 (shared_ordinary_forces_32 A B cubic (.inr (start_pattern _ _ F.pattern))
    (.inr (start_pattern _ _ Z.pattern)) a0 b0 (by change F.q (i+0)=Z.q (j+0);simpa using touch) ?_)
  intro u v e
  change Fin 4 at u v
  have eq := h (i+u.succ) (j+v.succ) e
  exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact eq))

/-- The arc from the later marked pentagon to the earlier one through the
theta piece. Its other pentagons lie strictly outside the marked interval. -/
theorem arc (l r : Fin 5) (lr : l < r) (lp : l≠0) :
    ∃ A : Arc L (F.q r) (F.q l), ∀ q∈A.inside,∃ i : Fin 5,(i < l ∨ r < i) ∧ F.q i=q := by
  classical
  let n := 4+l.val-r.val
  have lu : 1 ≤ l.val := by by_contra! h;exact lp (Fin.ext (by omega))
  have rr := r.isLt;have ll := l.isLt
  have lt : l.val < r.val := lr
  have nl : 1 ≤ n := by dsimp [n];omega
  have nu : n ≤ 3 := by dsimp [n];omega
  let _ : NeZero n := ⟨by omega⟩
  let idx (i : Fin n) : Fin 5 := ⟨(r.val+i.val+1)%5,by omega⟩
  let tail : Fin n := ⟨n-1,by omega⟩
  have inj : Injective idx := by
    intro i j eq;have e := congrArg Fin.val eq
    change (r.val+i.val+1)%5=(r.val+j.val+1)%5 at e
    apply Fin.ext;have := i.isLt;have := j.isLt;omega
  have interval (i : Fin n) : idx i < l ∨ r < idx i := by
    change (r.val+i.val+1)%5 < l.val ∨ r.val < (r.val+i.val+1)%5
    have := i.isLt;dsimp [n] at this;omega
  have first : r+1=idx 0 := by apply Fin.ext;simp [idx,Fin.val_add]
  have last : idx tail+1=l := by
    apply Fin.ext;change ((r.val+(n-1)+1)%5+1)%5=l.val;dsimp [n];omega
  have next (i : Fin n) (h : i.val+1 < n) : idx i+1=idx (i+1) := by
    apply Fin.ext
    have nbig : 1 < n := by omega
    have one : (1 : Fin n).val=1 := Nat.mod_eq_of_lt nbig
    simp only [idx,Fin.val_add,Fin.val_one,one]
    rw [Nat.mod_eq_of_lt h];omega
  let q (i : Fin n) := F.q (idx i)
  let inside := Set.range q
  have avoid (i : Fin n) : q i≠F.q l ∧ q i≠F.q r := by
    have outside := interval i
    exact ⟨F.q.injective.ne (by rcases outside with h|h <;> omega),
      F.q.injective.ne (by rcases outside with h|h <;> omega)⟩
  have fwire := F.wire r;rw [first] at fwire
  have lwire := F.wire (idx tail);rw [last] at lwire
  let A (i : Fin n) := (L.tile (q i)).carrier
  let entry (i : Fin n) := (L.tile (q i)).point (F.a (idx i))
  let exit' (i : Fin n) := (L.tile (q i)).point (F.b (idx i))
  have union : body L inside=⋃ i,A i := by
    ext z;constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩;exact Set.mem_iUnion.mpr ⟨i,h⟩
    · rintro hz;obtain ⟨i,h⟩ := Set.mem_iUnion.mp hz;exact ⟨q i,⟨i,rfl⟩,h⟩
  have paths (k : ℕ) (att : Attain (n-1) 0 1 k) :
      Outside G (body L inside) ((L.tile (F.q r)).point (F.b r)) ((L.tile (F.q l)).point (F.a l)) k := by
    let t (i : Fin n) := F.passage.turn (idx i)
    let c : Fin n := ⟨4-r.val,by dsimp [n];omega⟩
    have ic : idx c=0 := by apply Fin.ext;change (r.val+(4-r.val)+1)%5=0;omega
    have one : count t .central=1 := by
      apply Finset.card_eq_one.mpr;refine ⟨c,?_⟩
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,t,F.turn]
      by_cases eq : idx i=0
      · simp [inj (eq.trans ic.symm),ic]
      · have d : i≠c := fun a => eq (a ▸ ic)
        simp [eq,d]
    have zero : count t .distant=0 := by
      simp only [count,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro i _;change F.passage.turn (idx i)≠.distant;rw [F.turn];split <;> decide
    have size := Erdos64MixedCount.total t
    have na : count t .adjacent=n-1 := by omega
    obtain ⟨weights',cost,sum⟩ := weights t (n:=k) (by rwa [na,zero,one])
    have block (i : Fin n) : InPiece G (A i) (entry i) (exit' i) (weights' i) :=
      (L.tile (q i)).turn_path (F.ne _) (F.passage.regular _) (cost i)
    have dis (i j : Fin n) (ij : i≠j) : Disjoint (A i) (A j) := L.apart _ _ (F.q.injective.ne (inj.ne ij))
    have links (i : Fin n) (h : i.val+1 < n) : G.Adj (exit' i) (entry (i+1)) := by
      have u := F.wire (idx i);rw [next i h] at u;exact u.2
    refine ⟨entry 0,exit' tail,fwire.2,?_,lwire.2⟩
    rw [union,←sum];exact path_blocks A entry exit' weights' block dis links
  refine ⟨⟨n,nl,nu,inside,?_,?_,F.b r,F.a l,?_,?_,paths⟩,?_⟩
  · rintro ⟨i,e⟩;exact (avoid i).2 e
  · rintro ⟨i,e⟩;exact (avoid i).1 e
  · exact ⟨_,⟨0,rfl⟩,fwire⟩
  · exact ⟨_,⟨tail,rfl⟩,L.wired_symm lwire⟩
  · rintro _ ⟨i,rfl⟩;exact ⟨idx i,interval i,rfl⟩

/-- The vertex sets of exceptional four-pentagon rings with different theta
pieces are disjoint, already under just the 16- and 32-cycle exclusions. -/
theorem disjoint [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G) (Z : Based L) (different : F.q 0≠Z.q 0) :
    Disjoint (Set.range F.q) (Set.range Z.q) := by
  classical
  have off (A B : Based L) (ab : A.q 0≠B.q 0) (i : Fin 5) : A.q 0≠B.q i := by
    intro e;by_cases z : i=0
    · exact ab (z ▸ e)
    · exact A.dyad (e ▸ B.pent i z)
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  have oi : i≠0 := fun e => off F Z different j (e ▸ hj.symm)
  have oj : j≠0 := fun e => off Z F different.symm i (e ▸ hj)
  obtain ⟨u,v,uv,ui⟩ := F.second cubic no32 Z oi oj hj.symm
  let S := Finset.univ.filter (fun t : Fin 5 => F.q t∈Set.range Z.q)
  have mem (t : Fin 5) : t∈S ↔ F.q t∈Set.range Z.q := by simp [S]
  have im := (mem i).mpr ⟨j,hj⟩;have um := (mem u).mpr ⟨v,uv.symm⟩
  have nn : S.Nonempty := ⟨i,im⟩
  let l := S.min' nn;let r := S.max' nn
  have lm : l∈S := S.min'_mem nn;have rm : r∈S := S.max'_mem nn
  have bound (z : Fin 5) (hz : z∈S) : l ≤ z ∧ z ≤ r := ⟨S.min'_le z hz,S.le_max' z hz⟩
  have lr : l < r := by have := bound i im;have := bound u um;exact lt_of_le_of_ne (bound l lm).2 (by intro eq;exact ui (by omega))
  obtain ⟨s,sl⟩ := (mem l).mp lm;obtain ⟨t,tr⟩ := (mem r).mp rm
  have lp : l≠0 := fun e => off F Z different s (e ▸ sl.symm)
  have rp : r≠0 := fun e => off F Z different t (e ▸ tr.symm)
  have sp : s≠0 := fun e => off Z F different.symm l (e ▸ sl)
  have tp : t≠0 := fun e => off Z F different.symm r (e ▸ tr)
  have st : s≠t := fun e => lr.ne (F.q.injective (sl.symm.trans ((congrArg Z.q e).trans tr)))
  obtain ⟨A,rangeA⟩ := F.arc l r lr lp
  have exclude (q : Q) (h : q∈A.inside) : q∉Set.range Z.q := by
    obtain ⟨k,bk,rfl⟩ := rangeA q h
    intro e;have b := bound k ((mem k).mpr e);omega
  have use {g h : Q} (B : Arc L g h) (g' : g=F.q r) (h' : h=F.q l) (rangeB : B.inside⊆Set.range Z.q) : False := by
    subst g;subst h
    have sep : Disjoint A.inside B.inside := Set.disjoint_left.mpr (fun z hz h' => exclude z hz (rangeB h'))
    exact (two_arcs cubic (F.q.injective.ne lr.ne.symm) (F.pent r rp) (F.pent l lp) A B sep).elim no16 no32
  rcases lt_or_gt_of_ne st with less|less
  · obtain ⟨B,h⟩ := Z.arc s t less sp
    apply use B tr sl
    intro q hq;obtain ⟨k,_,e⟩ := h q hq;exact ⟨_,e⟩
  · obtain ⟨B,h⟩ := Z.arc t s less tp
    apply use B.flip tr sl
    intro q hq;obtain ⟨k,_,e⟩ := h q hq;exact ⟨_,e⟩

end Based
/-- Rotate to the unique theta piece. The set of piece labels is preserved. -/
theorem present (W : Passage L) (pattern : W.pattern 4 0 1) :
    ∃ F : Based L,Set.range F.q=Set.range W.q := by
  obtain ⟨m,q,a,b,ne,wire,reg⟩ := W
  let W : Passage L := ⟨m,q,a,b,ne,wire,reg⟩
  change W.pattern 4 0 1 at pattern
  have size := Erdos64MixedCount.total W.turn
  rw [pattern.1,pattern.2.1,pattern.2.2] at size
  change 4+0+1=m+1 at size
  obtain rfl : m=4 := by omega
  obtain ⟨k,single⟩ := Finset.card_eq_one.mp pattern.2.2
  change Fin 5 at k
  have mid (i : Fin 5) : W.turn i=.central ↔ i=k := by simpa using Finset.ext_iff.mp single i
  have noB : ∀ i,W.turn i≠.distant := by simpa [count] using pattern.2.1
  have pent (i : Fin 5) : (L.tile (q i)).isPent ↔ i≠k :=
    ((L.tile _).turn_pent (a i) (b i)).symm.trans (not_congr (mid i))
  have p (i : Fin 5) (ne : i≠0) : (L.tile (q (k+i))).isPent :=
    (pent _).mpr (fun e => ne (add_left_cancel (show k+i=k+0 by rw [add_zero];exact e)))
  let C : Based L := {
    q := ⟨fun i => q (k+i),fun _ _ h => add_left_cancel (q.injective h)⟩
    a := fun i => a (k+i), b := fun i => b (k+i), ne := fun _ => ne _
    wire := fun i => by
      change L.Wired (q (k+i),b (k+i)) (q (k+(i+1)),a (k+(i+1)))
      simpa only [add_assoc] using wire (k+i)
    dyad := by change ¬(L.tile (q (k+0))).isPent;rw [add_zero];exact fun h => (pent k).mp h rfl
    reg := by
      change Regular (numbering (a (k+0))) (numbering (b (k+0)))
      rw [add_zero];exact reg k (fun h => (pent k).mp h rfl)
    pent := p
    near := by
      intro i neq
      have h := noB (k+i)
      change (L.tile (q (k+i))).turn (a (k+i)) (b (k+i))≠.distant at h
      rw [Tile.turn,if_pos (p _ neq)] at h
      unfold pentKind at h ⊢;split <;> simp_all }
  refine ⟨C,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩;exact ⟨k+i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i-k,congrArg q (show k+(i-k)=i by abel)⟩

/-- Two arbitrary cyclic listings of RAAAA rings with distinct theta pieces
have disjoint supports in the piece layout. -/
theorem different_thetas [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G) (W Z : Passage L)
    (ww : W.pattern 4 0 1) (zz : Z.pattern 4 0 1)
    (different : ∀ i j,¬(L.tile (W.q i)).isPent → ¬(L.tile (Z.q j)).isPent → W.q i≠Z.q j) :
    Disjoint (Set.range W.q) (Set.range Z.q) := by
  obtain ⟨A,aw⟩ := present W ww;obtain ⟨B,bz⟩ := present Z zz
  have w : A.q 0∈Set.range W.q := aw ▸ Set.mem_range_self 0
  have z : B.q 0∈Set.range Z.q := bz ▸ Set.mem_range_self 0
  obtain ⟨i,ei⟩ := w;obtain ⟨j,ej⟩ := z
  have ne := different i j (ei ▸ A.dyad) (ej ▸ B.dyad)
  rw [ei,ej] at ne
  rw [←aw,←bz];exact A.disjoint cubic no16 no32 B ne

end Erdos64LongDisjoint


/- A theta piece cannot occur in both exceptional mixed ring families. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64MixedSpectrum
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

namespace Long
variable (S : Corner L) (C : Long L S.d S.x S.u) [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ z,G.degree z=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G)

include cubic no4 no8 in
/-- Joining disjoint short and long tails leaves three adjacent pentagon turns,
one distant turn, one unrestricted pentagon, and an unrestricted theta. -/
theorem corner_detour (outside : S.y∉[C.u,C.v,C.w]) : cycleGraph 16 ⊑ G := by
  let l := [S.d,S.y.1,S.x.1,C.u.1,C.v.1,C.w.1]
  have miss (p : P L) : S.d≠p.1 := fun e => S.dyad (e ▸ p.2)
  have short := S.link.ne
  have long := C.distinct
  have nd : l.Nodup := by
    simp only [List.mem_cons] at outside
    simp only [List.nodup_cons,List.mem_cons] at long
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,Subtype.val_inj,miss,not_or]
    grind
  let q : Fin 6 ↪ Q := ⟨l.get,nd.injective_get⟩
  let a : Fin 6 → Fin 5 := ![C.h,S.v,portTo L S.x S.y,portTo L C.u S.x,portTo L C.v C.u,portTo L C.w C.v]
  let b : Fin 6 → Fin 5 := ![S.h,portTo L S.y S.x,portTo L S.x C.u,portTo L C.u C.v,portTo L C.v C.w,C.t]
  have wire (i : Fin 6) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    exacts [L.wired_symm S.last,port_wire L cubic no4 no8 S.link.symm,port_wire L cubic no4 no8 C.xu,
      port_wire L cubic no4 no8 C.uv,port_wire L cubic no4 no8 C.vw,C.last]
  have ne := compatible_ports cubic q a b wire (by decide)
  let c := shape (numbering C.h) (numbering S.h)
  let z := pentKind (a 2) (b 2)
  have pair : ∃ t m n,c.cost t ∧ Turn.distant.cost m ∧ z.cost n ∧ t+m+n=10 := by
    by_cases ordinary : z=.adjacent
    · obtain ⟨t,ht,u,hu⟩ : ∃ t,c.cost t ∧ ∃ u,Turn.distant.cost u ∧ t+u=8 := by
        rcases Erdos64MixedLocal.closing_four_five c with h|h
        exacts [⟨4,h,4,.inr rfl,rfl⟩,⟨5,h,3,.inl rfl,rfl⟩]
      obtain ⟨du,total⟩ := hu
      exact ⟨t,u,2,ht,du,ordinary ▸ (show Turn.adjacent.cost 2 from .inl rfl),by omega⟩
    · have far : z=.distant := by unfold z pentKind at ordinary ⊢;split <;> simp_all
      rw [far];cases c
      exacts [⟨3,3,4,by simp [ClosingDyad.cost],.inl rfl,.inr rfl,rfl⟩,
        ⟨2,4,4,by simp [ClosingDyad.cost],.inr rfl,.inr rfl,rfl⟩,
        ⟨3,3,4,by simp [ClosingDyad.cost],.inl rfl,.inr rfl,rfl⟩,
        ⟨4,3,3,by simp [ClosingDyad.cost],.inl rfl,.inl rfl,rfl⟩]
  obtain ⟨t,m,n,ht,hm,hn,total⟩ := pair
  have fy : pentKind (a 1) (b 1)=.distant := (kind_symm _ _).trans S.farY
  have ord (i : Fin 6) (p : (L.tile (q i)).isPent) (e : pentKind (a i) (b i)=.adjacent) :
      (L.tile (q i)).Path (a i) (b i) 2 := (L.tile _).pent_paths p (ne i) (e ▸ (show Turn.adjacent.cost 2 from .inl rfl))
  apply (L.ring q a b wire).lift ![t,m,n,2,2,2] _ _ (by decide)
  · intro i;fin_cases i
    exacts [(L.tile S.d).dyad_paths S.dyad (ne 0) ht,(L.tile S.y.1).pent_paths S.y.2 (ne 1) (fy ▸ hm),
      (L.tile S.x.1).pent_paths S.x.2 (ne 2) hn,ord 3 C.u.2 C.au,ord 4 C.v.2 C.av,ord 5 C.w.2 C.aw]
  · simp [Fin.sum_univ_succ];omega

include C cubic no4 no8 no16 in
theorem avoids_corner_at_dyad : False := by
  have sc : S.x≠C.u ∧ S.x≠C.v ∧ S.x≠C.w ∧ C.u≠C.v ∧ C.u≠C.w ∧ C.v≠C.w := by
    simpa only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,and_assoc] using C.distinct
  have yu : S.y≠C.u := by
    intro e
    have far := S.farX;rw [e,C.ax] at far;contradiction
  have yv : S.y≠C.v := by
    intro eq
    have e : L.Wired (S.d,S.h) (C.v.1,S.v) := by rw [←eq];exact L.wired_symm S.last
    exact (theta_triangle cubic no4 no8 S.dyad C.v C.w C.vw e C.last C.aw).elim no8 no16
  have yw : S.y≠C.w := by
    intro eq
    have edge : L.J.Adj S.x C.w := eq ▸ S.link
    exact sc.2.2.2.2.1 (square_free L cubic no8 no16 sc.2.1 C.xu C.uv.symm edge C.vw)
  exact no16 (C.corner_detour S cubic no4 no8 (by simp [yu,yv,yw]))

/-- Any two physical wires leaving the midpoint agree in both labels, so the
same-theta exclusion applies before choosing a common orientation. -/
theorem no_corner {d : Q} {x : P L} {r : Fin 5}
    (T : Long L d x r) (S : Corner L) (cubic : ∀ v,G.degree v=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (start : L.Wired (d,0) (x.1,r)) (same : d=S.d) : False := by
  subst d
  have pair := L.wired_unique cubic start S.first
  obtain rfl : x=S.x := Subtype.ext (congrArg Prod.fst pair)
  obtain rfl : r=S.u := congrArg Prod.snd pair
  exact T.avoids_corner_at_dyad S cubic no4 no8 no16

end Long
end Erdos64LongRings


/- No exceptional triangle with a theta piece meets a four-pentagon
theta ring at a pentagon. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64DyadFactor
open Erdos64LongDisjoint Erdos64SingleSplice Erdos64MixedSpectrum
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

theorem corner_arc (C : Corner L) : ∃ A : Arc L C.x.1 C.y.1,A.inside={C.d} := by
  let I : Set Q := {C.d}
  have eq : body L I=(L.tile C.d).carrier := by
    ext v;constructor
    · rintro ⟨q,hq,p⟩;obtain rfl : q=C.d := hq;exact p
    · exact fun h => ⟨C.d,rfl,h⟩
  have miss (p : P L) : p.1∉I := fun e => C.dyad ((show p.1=C.d from e) ▸ p.2)
  have ex := L.wired_symm C.first
  have ey := L.wired_symm C.last
  refine ⟨⟨1,by decide,by decide,I,miss C.x,miss C.y,C.u,C.v,⟨(C.d,0),Set.mem_singleton _,ex⟩,⟨(C.d,C.h),Set.mem_singleton _,C.last⟩,?_⟩,rfl⟩
  rintro k ⟨a,ha,b,hb,sum⟩
  have cost : Turn.central.cost k := by
    change k=3 ∨ k=4 ∨ k=6 ∨ k=7
    dsimp [lo] at sum;omega
  refine ⟨_,_,ex.2,?_,ey.2⟩
  rw [eq]
  exact (L.tile C.d).central_paths C.dyad (.inl ⟨rfl,numbering.injective.ne C.peripheral⟩) cost

theorem small_separate [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (F : Erdos64LongDisjoint.Based L) (C : Corner L) (diff : C.d≠F.q 0)
    {z t : P L} (endpt : C.paired z t) : z.1∉Set.range F.q := by
  rintro ⟨j,hj⟩
  have off (i : Fin 5) : C.d≠F.q i := by
    by_cases v : i=0
    · simpa only [v] using diff
    · exact fun e => C.dyad (e ▸ F.pent i v)
  obtain ⟨i,hi⟩ := C.mem_order endpt
  obtain ⟨u,v,eq,other⟩ := second_contact cubic no16 no32 (C.passage cubic no4 no8) F.passage (C.pattern cubic no4 no8)
    (.inr (.inl F.pattern)) (i:=i) (j:=j) (show (L.tile (C.order i)).isPent from hi ▸ z.2) (hi.trans hj.symm)
  change C.order u=F.q v at eq;change C.order u≠C.order i at other
  have tmem : t.1∈Set.range F.q := by
    rcases C.endpoints endpt u with d|e|e
    · exact (off v (d.symm.trans eq)).elim
    · exact (other (e.trans hi.symm)).elim
    · exact ⟨v,eq.symm.trans e⟩
  have both : C.x.1∈Set.range F.q ∧ C.y.1∈Set.range F.q := by
    have zm : z.1∈Set.range F.q := ⟨j,hj⟩
    rcases endpt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨zm,tmem⟩;exact ⟨tmem,zm⟩
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := both
  have sp : s≠0 := by rintro rfl;exact F.dyad (hs ▸ C.x.2)
  have tp : t≠0 := by rintro rfl;exact F.dyad (ht ▸ C.y.2)
  have xy : C.x.1≠C.y.1 := fun e => C.link.ne (Subtype.ext e)
  have st : s≠t := fun e => xy (hs.symm.trans ((congrArg F.q e).trans ht))
  obtain ⟨A,aset⟩ := corner_arc C
  have use {p q : Q} (B : Arc L p q) (e : p=C.x.1) (g : q=C.y.1) (bd : B.inside⊆Set.range F.q) : False := by
    subst p;subst q
    have sep : Disjoint A.inside B.inside := by
      rw [aset];apply Set.disjoint_left.mpr
      rintro _ rfl hb;obtain ⟨k,eq⟩ := bd hb;exact off k eq.symm
    exact (two_arcs cubic xy C.x.2 C.y.2 A B sep).elim no16 no32
  rcases lt_or_gt_of_ne st with sfirst|tfirst
  · obtain ⟨B,h⟩ := F.arc s t sfirst sp
    apply use B.flip hs ht
    intro q hz;obtain ⟨k,_,e⟩ := h q hz;exact ⟨k,e⟩
  · obtain ⟨B,h⟩ := F.arc t s tfirst tp
    apply use B hs ht
    intro q hz;obtain ⟨k,_,e⟩ := h q hz;exact ⟨k,e⟩

theorem read_based (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) :
    ∃ B : Erdos64LongDisjoint.Based L,B.q=q := by
  obtain ⟨pd,pa⟩ := long_labels p f q a b w
  refine ⟨{ q := q, a := a, b := b, ne := fun i => (w i).2.1, wire := long_wires p f ports q a b w
            dyad := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
            reg := ?_, pent := fun i ni => (flag _).mpr (pa i ni).1, near := fun i ni => (pa i ni).2 },rfl⟩
  rcases (w 0).2.2.1 pd with u|v
  · exact .inl ⟨congrArg numbering u,numbering.injective.ne (fun e => (w 0).2.1 (u.trans e.symm))⟩
  · exact .inr ⟨congrArg numbering v,numbering.injective.ne (fun e => (w 0).2.1 (e.trans v.symm))⟩

theorem raw_disjoint [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (d e z : Q) (i j : Fin 5) (diff : d≠e)
    (h : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=i ∨ q 2=z ∧ a 2=i))
    (k : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=e ∧ (q 1=z ∧ b 1=j ∨ q 2=z ∧ a 2=j)) : False := by
  obtain ⟨q,a,b,w,_,dh,hh⟩ := h;obtain ⟨s,a',b',w',_,eh,kk⟩ := k
  obtain ⟨B,hB⟩ := read_based p f flag ports q a b w
  obtain ⟨D,hD⟩ := read_based p f flag ports s a' b' w'
  have sep := B.disjoint cubic no16 no32 D (by rwa [hB,hD,dh,eh])
  rw [hB,hD] at sep
  have mem {v : Fin 5 ↪ Q} {a b : Fin 5 → Fin 5} {i : Fin 5} (t : v 1=z ∧ b 1=i ∨ v 2=z ∧ a 2=i) : z∈Set.range v := by
    rcases t with ⟨e,_⟩|⟨e,_⟩;exact ⟨1,e⟩;exact ⟨2,e⟩
  exact Set.disjoint_left.mp sep (mem hh) (mem kk)

theorem raw_avoids_small [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (d z : Q) (i j : Fin 5)
    (h : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=i ∨ q 2=z ∧ a 2=i))
    (k : ∃ q a b,Word G p f q a b ![2,1,1] ∧ (q 1=z ∧ b 1=j ∨ q 2=z ∧ a 2=j)) : False := by
  obtain ⟨q,a,b,w,m,dt,hit⟩ := h;obtain ⟨s,e,g,v,get⟩ := k
  obtain ⟨x,C,cx,cu,ct,cb,cw,dy⟩ := read_long cubic no4 no8 p f flag ports q a b w m
  obtain ⟨small,y,t,paired,hy,_⟩ := raw_triangle_wire cubic no4 no8 p f flag ports s e g v get
  by_cases same : q 0=small.d
  · exact C.no_corner small cubic no4 no8 no16 cw same
  obtain ⟨F,eq⟩ := read_based p f flag ports q a b w
  apply small_separate cubic no4 no8 no16 no32 F small (by rw [eq];exact Ne.symm same) paired
  rw [eq,hy];rcases hit with ⟨e,_⟩|⟨e,_⟩;exact ⟨1,e⟩;exact ⟨2,e⟩

end Erdos64LongRings


/- A pure exceptional five-ring meets a four-pentagon theta ring only at its distant turn. -/
namespace Erdos64LongFive
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64MixedTriangleContact Erdos64MixedSpectrum Erdos64SingleSplice
open Erdos64PentagonPolygons Erdos64LongDisjoint
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

structure PureArc (L : Layout Q G) (x y : Q) where
  a : ℕ
  b : ℕ
  few : b ≤ 1
  inside : Set Q
  freshX : x∉inside
  freshY : y∉inside
  s : Fin 5
  t : Fin 5
  enter : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (x,s) q
  leave : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (y,t) q
  route : ∀ k,Attain a b 0 k → Outside G (body L inside) ((L.tile x).point s) ((L.tile y).point t) k

def PureArc.flip {x y : Q} (A : PureArc L x y) : PureArc L y x :=
  ⟨A.a,A.b,A.few,A.inside,A.freshY,A.freshX,A.t,A.s,A.leave,A.enter,fun k h => (A.route k h).symm⟩

/-- Path-length choices split over disjoint families of pieces. -/
theorem split_weights {a b d a' b' d' N : ℕ} (h : Attain (a+a') (b+b') (d+d') N) :
    ∃ r s,Attain a b d r ∧ Attain a' b' d' s ∧ r+s=N := by
  obtain ⟨x,hx,y,hy,sum⟩ := h
  let u := min x (a+d);let v := min y (b+d)
  refine ⟨lo a b d+3*u+v,lo a' b' d'+3*(x-u)+(y-v),⟨u,?_,v,?_,rfl⟩,⟨x-u,?_,y-v,?_,rfl⟩,?_⟩
  all_goals dsimp [u,v,lo] at *;omega

theorem single_pentagon {i j : Fin 5} : ∃ a b : ℕ,a+b=1 ∧ ∀ N,Attain a b 0 N → (pentKind i j).cost N := by
  by_cases e : j-i=1 ∨ j-i=4
  · refine ⟨1,0,rfl,?_⟩
    rintro N ⟨x,hx,y,hy,sum⟩;rw [pentKind,if_pos e];change N=2 ∨ N=5
    dsimp [lo] at sum;omega
  · refine ⟨0,1,rfl,?_⟩
    rintro N ⟨x,hx,y,hy,sum⟩;rw [pentKind,if_neg e];change N=3 ∨ N=4
    dsimp [lo] at sum;omega

theorem mixed_length {a b : ℕ} (p : a+b=3 ∨ a+b=5 ∨ a+b=6 ∨ a+b=7) (few : b ≤ 3) :
    Attain a b 1 16 ∨ Attain a b 1 32 := by
  have fit : Fits a b 1 16 ∨ Fits a b 1 32 := by
    rcases p with h|h|h|h <;> by_cases z : b=0 <;> unfold Fits lo hi <;> omega
  exact fit.imp realize realize

theorem arcs [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    {x y : Q} (ne : x≠y) (px : (L.tile x).isPent) (py : (L.tile y).isPent)
    (A : Arc L x y) (B : PureArc L x y) (apart : Disjoint A.inside B.inside)
    (size : A.n+B.a+B.b+1=3 ∨ A.n+B.a+B.b+1=5 ∨ A.n+B.a+B.b+1=6 ∨ A.n+B.a+B.b+1=7) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  have different {q : Q} {a b : Fin 5} (u : ∃ r : Q×Fin 5,r.1∈A.inside ∧ L.Wired (q,a) r)
      (v : ∃ r : Q×Fin 5,r.1∈B.inside ∧ L.Wired (q,b) r) : a≠b := by
    rintro rfl;obtain ⟨r,hr,wr⟩ := u;obtain ⟨s,hs,ws⟩ := v
    obtain rfl := L.wired_unique cubic wr ws;exact Set.disjoint_left.mp apart hr hs
  obtain ⟨ax,bx,xone,cx⟩ := single_pentagon (i:=B.s) (j:=A.s)
  obtain ⟨ay,by',yone,cy⟩ := single_pentagon (i:=A.t) (j:=B.t)
  let a := (A.n-1+B.a)+(ax+ay);let b := (0+B.b)+(bx+by')
  have lower := A.lower;have small := B.few
  have same : a+b=A.n+B.a+B.b+1 := by dsimp [a,b];omega
  have few : b ≤ 3 := by dsimp [b];omega
  have lift {N : ℕ} (att : Attain a b 1 N) (big : 3 ≤ N) : cycleGraph N ⊑ G := by
    obtain ⟨i,j,hi,hj,sum⟩ := split_weights (a:=A.n-1+B.a) (a':=ax+ay) (b:=0+B.b) (b':=bx+by')
      (d:=1+0) (d':=0+0) att
    obtain ⟨r,s,ar,bs,row⟩ := split_weights (a:=A.n-1) (b:=0) (d:=1) (d':=0) hi
    obtain ⟨u,v,xu,yv,col⟩ := split_weights (a:=ax) (b:=bx) (d:=0) (d':=0) hj
    have xp := (L.tile x).pent_paths px (Ne.symm (different A.enter B.enter)) (cx _ xu)
    have yp := (L.tile y).pent_paths py (different A.leave B.leave) (cy _ yv)
    have path := splice (A.route r ar) (B.route s bs).symm yp xp (body_disjoint apart)
      (body_tile A.freshY) (body_tile A.freshX) (body_tile B.freshY) (body_tile B.freshX)
      (L.apart y x ne.symm) (by omega)
    rwa [show r+s+v+u=N by omega] at path
  rcases mixed_length (a:=a) (b:=b) (same ▸ size) few with h|h
  exacts [.inl (lift h (by decide)),.inr (lift h (by decide))]

abbrev Five := Erdos64CrownMatching.Five (L:=L)
namespace Pure
variable (F : Five (L:=L)) [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
  (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include cubic no4 no8 in
noncomputable def passage : Passage L where
  m := 4
  q := F.q.trans (Function.Embedding.subtype _)
  en i := portTo L (F.q i) (F.q (i-1))
  ex' i := portTo L (F.q i) (F.q (i+1))
  ne i := distinct_ports L cubic no4 no8 (F.prev L i) (F.edge i)
    (F.q.injective.ne ((by decide : ∀ k : Fin 5,k-1≠k+1) i))
  wire i := by simpa using port_wire L cubic no4 no8 (F.edge i)
  regular i h := (h (F.q i).2).elim

theorem passage_turn : (passage F cubic no4 no8).turn=F.turn L := by
  funext i;change (L.tile (F.q i).1).turn _ _=_;simp only [Tile.turn,if_pos (F.q i).2];rfl

theorem passage_pattern (one : count (F.turn L) .distant=1) : (passage F cubic no4 no8).pattern 4 1 0 := by
  have c := F.counts L;have h := Erdos64MixedCount.total (F.turn L)
  have h' : count (F.turn L) .adjacent=4 ∧ count (F.turn L) .central=0 := by omega
  exact ⟨by rw [passage_turn];exact h'.1,by rw [passage_turn];exact one,by rw [passage_turn];exact h'.2⟩

include cubic no4 no8 in
/-- Follow a segment of two, three, or four edges in the positive cyclic orientation. -/
theorem arc (one : count (F.turn L) .distant=1) (s t : Fin 5) (d : ℕ)
    (dl : 2 ≤ d) (du : d ≤ 4) (finish : (s.val+d)%5=t.val) :
    ∃ B : PureArc L (F.q s).1 (F.q t).1,B.a+B.b+1=d ∧ B.inside⊆Set.range (fun j => (F.q j).1) := by
  classical
  let n := d-1
  have nl : 1 ≤ n := by dsimp [n];omega
  have nu : n ≤ 3 := by dsimp [n];omega
  let _ : NeZero n := ⟨by omega⟩
  let idx (i : Fin n) : Fin 5 := ⟨(s.val+i.val+1)%5,by omega⟩
  let tail : Fin n := ⟨n-1,by omega⟩
  have sl := s.isLt
  have inj : Injective idx := by
    intro i j eq;have e := congrArg Fin.val eq
    change (s.val+i.val+1)%5=(s.val+j.val+1)%5 at e
    apply Fin.ext;have := i.isLt;have := j.isLt;omega
  have before (i : Fin n) : idx i≠s ∧ idx i≠t := by
    have := i.isLt
    constructor <;> intro e <;> have h := congrArg Fin.val e
    · change (s.val+i.val+1)%5=s.val at h;omega
    · change (s.val+i.val+1)%5=t.val at h;dsimp [n] at *;omega
  have first : s+1=idx 0 := by apply Fin.ext;simp [idx,Fin.val_add]
  have last : idx tail+1=t := by apply Fin.ext;change ((s.val+(n-1)+1)%5+1)%5=t.val;dsimp [n];omega
  have next (i : Fin n) (h : i.val+1 < n) : idx i+1=idx (i+1) := by
    apply Fin.ext
    have nbig : 1 < n := by omega
    have o : (1 : Fin n).val=1 := Nat.mod_eq_of_lt nbig
    simp only [idx,Fin.val_add,Fin.val_one,o];rw [Nat.mod_eq_of_lt h];omega
  let W := passage F cubic no4 no8
  let q (i : Fin n) := (F.q (idx i)).1
  let inside := Set.range q
  have wc (i : Fin 5) : L.Wired ((F.q i).1,W.ex' i) ((F.q (i+1)).1,W.en (i+(1:Fin 5))) := W.wire i
  have wstart := wc s;rw [first] at wstart
  have wend := wc (idx tail);rw [last] at wend
  let f (i : Fin n) := F.turn L (idx i)
  let A (i : Fin n) := (L.tile (q i)).carrier
  let entry (i : Fin n) := (L.tile (q i)).point (W.en (idx i))
  let exit' (i : Fin n) := (L.tile (q i)).point (W.ex' (idx i))
  have union : body L inside=⋃ i,A i := by
    ext z;constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩;exact Set.mem_iUnion.mpr ⟨i,h⟩
    · rintro hz;obtain ⟨i,h⟩ := Set.mem_iUnion.mp hz;exact ⟨q i,⟨i,rfl⟩,h⟩
  have zero : count f .central=0 := by
    simp only [count,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro i _;rcases F.possible L (idx i) with e|e <;> change F.turn L (idx i)≠.central <;> rw [e] <;> decide
  have few : count f .distant ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2;have hj' := (Finset.mem_filter.mp hj).2
    exact inj (Finset.card_le_one.mp one.le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩))
  have dis (i j : Fin n) (ij : i≠j) : Disjoint (A i) (A j) :=
    L.apart _ _ (fun h => ij (inj (F.q.injective (Subtype.ext h))))
  have links (i : Fin n) (h : i.val+1 < n) : G.Adj (exit' i) (entry (i+1)) := by
    have wr := wc (idx i);rw [next i h] at wr;exact wr.2
  have get (k : ℕ) (att : Attain (count f .adjacent) (count f .distant) 0 k) :
      Outside G (body L inside) ((L.tile (F.q s).1).point (W.ex' s)) ((L.tile (F.q t).1).point (W.en t)) k := by
    obtain ⟨weights',cs,ws⟩ := weights f (n:=k) (by rwa [zero])
    have block (i : Fin n) : InPiece G (A i) (entry i) (exit' i) (weights' i) := by
      apply (L.tile (q i)).turn_path (W.ne _) (W.regular _)
      change ((passage F cubic no4 no8).turn (idx i)).cost (weights' i)
      rw [passage_turn];exact cs i
    refine ⟨entry 0,exit' tail,wstart.2,?_,wend.2⟩
    rw [union,←ws];exact path_blocks A entry exit' weights' block dis links
  refine ⟨⟨count f .adjacent,count f .distant,few,inside,?_,?_,W.ex' s,W.en t,?_,?_,get⟩,?_,?_⟩
  · rintro ⟨i,e⟩;exact (before i).1 (F.q.injective (Subtype.ext e))
  · rintro ⟨i,e⟩;exact (before i).2 (F.q.injective (Subtype.ext e))
  · exact ⟨_,⟨0,rfl⟩,wstart⟩
  · exact ⟨_,⟨tail,rfl⟩,L.wired_symm wend⟩
  · have total := Erdos64MixedCount.total f
    change count f .adjacent+count f .distant+1=d;dsimp [n] at total;omega
  · rintro _ ⟨i,rfl⟩;exact ⟨idx i,rfl⟩

end Pure
/-- The two complementary arcs have lengths d and 5-d. One has an interior
pentagon and yields a ring of an admissible size, including the six-pentagon case. -/
theorem select_arc {n d : ℕ} (hn : 1 ≤ n) (hu : n ≤ 3) (hd : 1 ≤ d) (he : d ≤ 4) :
    (2 ≤ d ∧ (n+d=3 ∨ n+d=5 ∨ n+d=6 ∨ n+d=7)) ∨
    (2 ≤ 5-d ∧ (n+(5-d)=3 ∨ n+(5-d)=5 ∨ n+(5-d)=6 ∨ n+(5-d)=7)) := by omega

namespace Long
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G)
include cubic no4 no8 no16 no32 in
theorem one_contact (Z : Based L) (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    {i j u v : Fin 5} (ij : Z.q i=(F.q j).1) (uv : Z.q u=(F.q v).1) : i=u := by
  classical
  by_contra diff
  let rangeF := Set.range (fun j => (F.q j).1)
  let S := Finset.univ.filter (fun t : Fin 5 => Z.q t∈rangeF)
  have mem (t : Fin 5) : t∈S ↔ Z.q t∈rangeF := by simp [S]
  have im := (mem i).mpr ⟨j,ij.symm⟩;have um := (mem u).mpr ⟨v,uv.symm⟩
  have nn : S.Nonempty := ⟨i,im⟩
  let l := S.min' nn;let r := S.max' nn
  have lm : l∈S := S.min'_mem nn;have rm : r∈S := S.max'_mem nn
  have bound (z : Fin 5) (hz : z∈S) : l ≤ z ∧ z ≤ r := ⟨S.min'_le z hz,S.le_max' z hz⟩
  have lr : l < r := by have := bound i im;have := bound u um;exact lt_of_le_of_ne (bound l lm).2 (by intro eq;exact diff (by omega))
  obtain ⟨s,hs⟩ := (mem r).mp rm;obtain ⟨t,ht⟩ := (mem l).mp lm
  have lpos : l≠0 := fun h => Z.dyad ((h ▸ ht) ▸ (F.q t).2)
  have rpos : r≠0 := fun h => Z.dyad ((h ▸ hs) ▸ (F.q s).2)
  have st : s≠t := fun h => lr.ne (Z.q.injective (ht.symm.trans ((congrArg (fun z : Fin 5 => (F.q z).1) h).symm.trans hs)))
  obtain ⟨A,aa⟩ := Z.arc l r lr lpos
  have exclude (q : Q) (h : q∈A.inside) : q∉rangeF := by
    obtain ⟨k,bk,rfl⟩ := aa q h
    intro e;have b := bound k ((mem k).mpr e);omega
  have glue {g h : Q} (B : PureArc L g h) (g' : g=Z.q r) (h' : h=Z.q l)
      (rangeB : B.inside⊆rangeF)
      (size : A.n+B.a+B.b+1=3 ∨ A.n+B.a+B.b+1=5 ∨ A.n+B.a+B.b+1=6 ∨ A.n+B.a+B.b+1=7) : False := by
    subst g;subst h
    have sep : Disjoint A.inside B.inside := Set.disjoint_left.mpr (fun z hz h' => exclude z hz (rangeB h'))
    exact (arcs cubic (Z.q.injective.ne lr.ne.symm) (Z.pent r rpos) (Z.pent l lpos) A B sep size).elim no16 no32
  let d := (t.val+5-s.val)%5
  have sv := s.isLt;have tv := t.isLt
  have neq : s.val≠t.val := fun e => st (Fin.ext e)
  have dlo : 1 ≤ d := by dsimp [d];omega
  have dhi : d ≤ 4 := by dsimp [d];omega
  rcases select_arc A.lower A.upper dlo dhi with ⟨ok,size⟩|⟨ok,size⟩
  · obtain ⟨B,len,sub⟩ := Pure.arc F cubic no4 no8 one s t d ok dhi (by dsimp [d];omega)
    apply glue B hs ht sub
    omega
  · obtain ⟨B,len,sub⟩ := Pure.arc F cubic no4 no8 one t s (5-d) ok (by omega) (by dsimp [d];omega)
    apply glue B.flip hs ht sub
    change A.n+B.a+B.b+1=3 ∨ A.n+B.a+B.b+1=5 ∨ A.n+B.a+B.b+1=6 ∨ A.n+B.a+B.b+1=7
    omega

include cubic no4 no8 no16 no32 in
theorem only_distant (Z : Based L) (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    {i j : Fin 5} (touch : Z.q i=(F.q j).1) : F.turn L j=.distant := by
  apply (F.possible L j).resolve_left
  intro adj
  have zi : i≠0 := fun h => Z.dyad ((h ▸ touch) ▸ (F.q j).2)
  let W := Z.passage;let P := Pure.passage F cubic no4 no8
  let A := startAt W i;let B := startAt P j
  have az : A.turn 0=.adjacent := by change Z.passage.turn (i+(0:Fin 5))=_;rw [add_zero,Z.turn,if_neg zi]
  have bf : B.turn 0=.adjacent := by
    change (Pure.passage F cubic no4 no8).turn (j+(0:Fin 5))=_
    rw [add_zero,Pure.passage_turn];exact adj
  apply no32 (shared_ordinary_forces_32 A B cubic (.inr (start_pattern _ _ Z.pattern))
    (.inl (start_pattern _ _ (Pure.passage_pattern F cubic no4 no8 one))) az bf
    (by change Z.q (i+0)=(F.q (j+0)).1;simpa using touch) ?_)
  intro u v eq;change Fin 4 at u v
  have h := one_contact cubic no4 no8 no16 no32 Z F one (i:=i+u.succ) (j:=j+v.succ) eq touch
  exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact h))

include cubic no4 no8 no16 no32 in
theorem passage_only_distant (W : Passage L) (p : W.pattern 4 0 1) (F : Five (L:=L))
    (one : count (F.turn L) .distant=1) {i : Fin 5} (touch : (F.q i).1∈Set.range W.q) :
    F.turn L i=.distant := by
  obtain ⟨Z,eq⟩ := present W p
  rw [←eq] at touch;obtain ⟨j,h⟩ := touch
  exact only_distant cubic no4 no8 no16 no32 Z F one h

include cubic no4 no8 no16 no32 in
theorem avoids_opposite (W : Passage L) (p : W.pattern 4 0 1) (i : Fin (W.m+1)) (port : Fin 5) :
    ¬Erdos64CrownMatching.OppositeWire (L:=L) (W.q i) port := by
  rintro ⟨F,u,v,base,opp,_,_,eq,_⟩
  have one := Erdos64CrownMatching.based_count F base
  have forbid (j : Fin 5) (nonzero : j≠0) (val : u=F.q j) : False := by
    have mem : (F.q j).1∈Set.range W.q := ⟨i,eq.symm.trans (congrArg Subtype.val val)⟩
    have far := passage_only_distant cubic no4 no8 no16 no32 W p F one mem
    rw [base.2 j nonzero] at far;contradiction
  rcases (show u=F.q 2 ∨ u=F.q 3 from opp) with h|h
  exacts [forbid 2 (by decide) h,forbid 3 (by decide) h]

end Long
end Erdos64LongFive


/- An ordinary pentagon triangle and a regular four-pentagon theta ring
have at most one quotient vertex in common. -/
namespace Erdos64LongTriangle
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64MixedSpectrum
open Erdos64TriangleRouting Erdos64LongDisjoint Erdos64SingleSplice
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

private theorem direct_splice {B X Y : Set V} {a b c d : V} {k m n : ℕ}
    (outside : Outside G B a b k) (yp : InPiece G Y b c m) (wire : G.Adj c d) (xp : InPiece G X d a n)
    (by' : Disjoint B Y) (bx : Disjoint B X) (yx : Disjoint Y X) (large : 3≤k+m+n) :
    cycleGraph (k+m+n) ⊑ G := by
  obtain ⟨u,v,au,path,vb⟩ := outside
  let R : Ring G 3 := {
    piece := ![B,Y,X],entry := ![u,b,d],exit := ![v,c,a]
    apart := by
      intro i j ne;fin_cases i <;> fin_cases j
      all_goals first
        | exact (ne rfl).elim
        | exact by'
        | exact by'.symm
        | exact bx
        | exact bx.symm
        | exact yx
        | exact yx.symm
    link := by intro i;fin_cases i;exacts [vb,wire,au] }
  apply R.lift ![k,m,n] _ _ large
  · intro i;fin_cases i;exacts [path,yp,xp]
  · simp [Fin.sum_univ_succ];omega

/-- Fill the two junction pentagons and the arc through the theta. At arc
length two we use the triangle edge. Otherwise its third pentagon contributes
one adjacent turn. -/
private theorem budget (n : ℕ) (lower : 1≤n) (upper : n≤3) (p q : Turn)
    (hp : p=.adjacent ∨ p=.distant) (hq : q=.adjacent ∨ q=.distant) :
    ∃ k i j c,Attain (n-1) 0 1 k ∧ p.cost i ∧ q.cost j ∧
      (if n=2 then c=0 else Turn.adjacent.cost c) ∧ k+c+j+i=16 := by
  have one : n=1 ∨ n=2 ∨ n=3 := by omega
  rcases one with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  all_goals simp only [Nat.reduceEqDiff, Nat.reduceSub, if_false, if_true]
  exacts [
    ⟨7,2,2,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inr rfl,rfl⟩,
    ⟨6,2,3,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inr rfl,rfl⟩,
    ⟨6,3,2,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inr rfl,rfl⟩,
    ⟨4,3,4,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inr rfl,.inr rfl,rfl⟩,
    ⟨12,2,2,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,rfl,rfl⟩,
    ⟨11,2,3,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,rfl,rfl⟩,
    ⟨11,3,2,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,rfl,rfl⟩,
    ⟨9,3,4,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inr rfl,rfl,rfl⟩,
    ⟨10,2,2,2,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inl rfl,rfl⟩,
    ⟨8,2,4,2,realize (by unfold Fits lo hi;decide),.inl rfl,.inr rfl,.inl rfl,rfl⟩,
    ⟨8,4,2,2,realize (by unfold Fits lo hi;decide),.inr rfl,.inl rfl,.inl rfl,rfl⟩,
    ⟨8,3,3,2,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inl rfl,rfl⟩]

theorem triangle_turn (T : Triangle L) {x z y : P L}
    (tx : x∈T.vertices) (tz : z∈T.vertices) (ty : y∈T.vertices)
    (xz : x≠z) (xy : x≠y) (zy : z≠y) : turnAt L y z x=.adjacent := by
  obtain ⟨i,rfl⟩ := tx;obtain ⟨j,rfl⟩ := tz;obtain ⟨u,rfl⟩ := ty
  have h := (by decide : ∀ i j u : Fin 3,i≠j → i≠u → j≠u →
    (i=j+1 ∧ u=j-1) ∨ (i=j-1 ∧ u=j+1)) i j u (fun e => xz (congrArg T.q e))
    (fun e => xy (congrArg T.q e)) (fun e => zy (congrArg T.q e))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact T.ordinary j
  · exact (turn_symm _ _ _).trans (T.ordinary j)

/-- If the interior of a theta-containing arc misses all three pentagons of
a triangle, the triangle closes the arc to a sixteen-cycle. -/
theorem arc_triangle [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (T : Triangle L) (x y : P L) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (A : Arc L x.1 y.1) (clear : ∀ z∈T.vertices,z.1∉A.inside) : cycleGraph 16 ⊑ G := by
  obtain ⟨z,tz,zx,zy⟩ := T.third_vertex tx ty
  let jx := if A.n=2 then y else z
  let jy := if A.n=2 then x else z
  have xj : L.J.Adj x jx := by
    by_cases h : A.n=2
    · simpa only [jx,if_pos h] using T.adjacent tx ty xy
    · simpa only [jx,if_neg h] using T.adjacent tx tz zx.symm
  have yj : L.J.Adj y jy := by
    by_cases h : A.n=2
    · simpa only [jy,if_pos h] using T.adjacent ty tx xy.symm
    · simpa only [jy,if_neg h] using T.adjacent ty tz zy.symm
  have vary {v : Q} {p : Fin 5} (w : ∃ t : Q × Fin 5,t.1∈A.inside ∧ L.Wired (v,p) t)
      {u : Q} {i j : Fin 5} (h : L.Wired (v,i) (u,j)) (fresh : u∉A.inside) : p≠i := by
    rintro rfl;obtain ⟨t,mt,ht⟩ := w
    have eq : t.1=u := congrArg Prod.fst (L.wired_unique cubic ht h);exact fresh (eq ▸ mt)
  let px := portTo L x jx;let py := portTo L y jy
  have nx : A.s≠px := vary A.enter (port_wire L cubic no4 no8 xj) (clear jx (by unfold jx;split <;> assumption))
  have ny : A.t≠py := vary A.leave (port_wire L cubic no4 no8 yj) (clear jy (by unfold jy;split <;> assumption))
  have al (a b : Fin 5) : pentKind a b=.adjacent ∨ pentKind a b=.distant := by unfold pentKind;split <;> simp
  obtain ⟨k,i,j,c,ok,xc,yc,cc,total⟩ := budget A.n A.lower A.upper _ _ (al px A.s) (al A.t py)
  have xp := (L.tile x.1).pent_paths x.2 nx.symm xc
  have yp := (L.tile y.1).pent_paths y.2 ny yc
  have by' := body_tile (L:=L) A.freshY
  have bx := body_tile (L:=L) A.freshX
  have yx := L.apart y.1 x.1 (fun e => xy (Subtype.ext e.symm))
  by_cases direct : A.n=2
  · have c0 : c=0 := by simpa only [if_pos direct] using cc
    have edge : L.Wired (y.1,py) (x.1,px) := by
      simpa only [py,px,jx,jy,if_pos direct] using port_wire L cubic no4 no8 (T.adjacent ty tx xy.symm)
    have ts : k+j+i=16 := by omega
    exact ts ▸ direct_splice (A.route k ok) yp edge.2 xp by' bx yx (by omega)
  · have zc : Turn.adjacent.cost c := by simpa only [if_neg direct] using cc
    have yz := T.adjacent ty tz zy.symm;have zx' := T.adjacent tz tx zx
    have wyz : L.Wired (y.1,py) (z.1,portTo L z y) := by
      simpa only [py,jy,if_neg direct] using port_wire L cubic no4 no8 yz
    have wzx : L.Wired (z.1,portTo L z x) (x.1,px) := by
      simpa only [px,jx,if_neg direct] using port_wire L cubic no4 no8 zx'
    have nz := distinct_ports L cubic no4 no8 yz.symm zx' xy.symm
    have turn : pentKind (portTo L z y) (portTo L z x)=.adjacent := triangle_turn T tx tz ty zx.symm xy zy
    have mid : Outside G (L.tile z.1).carrier ((L.tile y.1).point py) ((L.tile x.1).point px) c :=
      ⟨_,_,wyz.2,(L.tile z.1).pent_paths z.2 nz (turn ▸ zc),wzx.2⟩
    exact total ▸ splice (A.route k ok) mid yp xp (body_tile (clear z tz)) by' bx
      (L.apart _ _ (fun e => zy (Subtype.ext e))) (L.apart _ _ (fun e => zx (Subtype.ext e))) yx (by omega)

/-- Two common pentagons would determine an exterior arc between the first
and last contacts. This arc contains the theta and avoids the triangle. -/
theorem at_most_one [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (F : Based L) (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (fx : x.1∈Set.range F.q) (fy : y.1∈Set.range F.q) : x=y := by
  classical
  by_contra xy
  obtain ⟨i,hi⟩ := fx;obtain ⟨j,hj⟩ := fy
  let U := Finset.univ.filter (fun k : Fin 5 => ∃ z∈T.vertices,F.q k=z.1)
  have mem (k : Fin 5) : k∈U ↔ ∃ z∈T.vertices,F.q k=z.1 := by simp [U]
  have im := (mem i).mpr ⟨x,tx,hi⟩;have jm := (mem j).mpr ⟨y,ty,hj⟩
  have ne : i≠j := fun e => xy (Subtype.ext (hi.symm.trans ((congrArg F.q e).trans hj)))
  have nn : U.Nonempty := ⟨i,im⟩
  let l := U.min' nn;let r := U.max' nn
  have lm : l∈U := U.min'_mem nn;have rm : r∈U := U.max'_mem nn
  have bound (z : Fin 5) (hz : z∈U) : l≤z ∧ z≤r := ⟨U.min'_le z hz,U.le_max' z hz⟩
  have lr : l<r := by have := bound i im;have := bound j jm;omega
  obtain ⟨a,ma,ea⟩ := (mem r).mp rm;obtain ⟨b,mb,eb⟩ := (mem l).mp lm
  have lp : l≠0 := fun h => F.dyad (show (L.tile (F.q 0)).isPent from (h ▸ eb) ▸ b.2)
  obtain ⟨A,inside⟩ := F.arc l r lr lp
  have clear (z : P L) (tz : z∈T.vertices) : z.1∉A.inside := by
    intro hz;obtain ⟨k,bk,e⟩ := inside z.1 hz
    have b := bound k ((mem k).mpr ⟨z,tz,e⟩);omega
  have met {u v : Q} (B : Arc L u v) (hu : u=a.1) (hv : v=b.1) (clr : ∀ z∈T.vertices,z.1∉B.inside) : False := by
    subst u;subst v
    have ab : a≠b := fun e => lr.ne.symm (F.q.injective (ea.trans ((congrArg Subtype.val e).trans eb.symm)))
    exact no16 (arc_triangle cubic no4 no8 T a b ma mb ab B clr)
  exact met A ea eb clear

end Erdos64LongTriangle


/- Exceptional pure five-rings can meet ordinary triangles at one ordinary pentagon only. -/
namespace Erdos64PureTriangle
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64MixedSpectrum
open Erdos64TriangleRouting Erdos64LongRings Erdos64LongTriangle Erdos64SingleSplice Erdos64MixedTriangleContact
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ z,G.degree z=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)

include cubic no4 no8 no16 in
theorem edge_detour (B : Five (L:=L)) (one : count (B.turn L) .distant=1)
    (T : Triangle L) (m0 : B.q 0∈T.vertices) (m1 : B.q 1∈T.vertices) : False := by
  let sq := square_free L cubic no8 no16
  have Bne {i j : Fin 5} (h : i≠j) : B.q i≠B.q j := B.q.injective.ne h
  have n01 := Bne (by decide : (0:Fin 5)≠1)
  obtain ⟨z,tz,z0,z1⟩ := T.third_vertex m0 m1
  have z0a := T.adjacent tz m0 z0
  have z1a := T.adjacent tz m1 z1
  have z2 : z≠B.q 2 := by
    intro e;rw [e] at z0a;exact (crown B).no_chord sq 0 z0a.symm
  have z3 : z≠B.q 3 := by
    intro e;rw [e] at z0a;exact (crown B).no_chord sq 3 z0a
  have z4 : z≠B.q 4 := by
    intro e;rw [e] at z1a;exact (crown B).no_chord sq 4 z1a
  let l := [B.q 0,z,B.q 1,B.q 2,B.q 3,B.q 4]
  have nd : l.Nodup := by
    simp [l,B.q.injective.eq_iff,z0.symm,z1,z2,z3,z4]
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let A : Polygon L 5 := ⟨q,by
    intro i;fin_cases i
    exacts [z0a.symm,z1a,B.edge 1,B.edge 2,B.edge 3,B.edge 4]⟩
  have oneA (i j : Fin 5) (ne : i≠j) : B.turn L i=.adjacent ∨ B.turn L j=.adjacent := by
    by_contra! bad
    obtain ⟨k,unique⟩ := Finset.card_eq_one.mp one
    have test (u : Fin 5) : B.turn L u=.distant ↔ u=k := by simpa using Finset.ext_iff.mp unique u
    exact ne (((test _).mp ((B.possible L i).resolve_left bad.1)).trans
      ((test _).mp ((B.possible L j).resolve_left bad.2)).symm)
  have t1 : A.turn L 1=.adjacent := triangle_turn T m1 tz m0 z1.symm n01.symm z0
  have lower {j : Fin 6} (j1 : (1:Fin 6)≠j) (tj : A.turn L j=.adjacent) : 2≤count (A.turn L) .adjacent := by
    have sub : ({1,j}:Finset (Fin 6))⊆univ.filter (fun i => A.turn L i=.adjacent) := by
      intro i e;rcases Finset.mem_insert.mp e with rfl|e
      exact mem_filter.mpr ⟨mem_univ _,t1⟩
      obtain rfl := mem_singleton.mp e
      exact mem_filter.mpr ⟨mem_univ _,tj⟩
    have size : ({1,j}:Finset (Fin 6)).card=2 := by simp [j1]
    exact size ▸ card_le_card sub
  have atLeast : 2≤count (A.turn L) .adjacent := by
    rcases oneA 2 3 (by decide) with a|b
    exacts [lower (j:=3) (by decide) a,lower (j:=4) (by decide) b]
  have total := A.counts L
  have rigid := Polygon.six_rigid L cubic no4 no8 no16 (D:=A) (by omega)
  rcases oneA 0 1 (by decide) with a|a
  · have nearT := triangle_turn T tz m0 m1 z0 z1 n01
    have nearB : turnAt L (B.q 1) (B.q 0) (B.q 4)=.adjacent := (turn_symm _ _ _).trans a
    have cross : A.turn L 0=.distant := fork_turn nearB nearT
      (distinct_ports L cubic no4 no8 (B.edge 4).symm z0a.symm z4.symm)
    exact (by decide : Turn.adjacent≠.distant) ((rigid 0).symm.trans cross)
  · have nearT := triangle_turn T tz m1 m0 z1 z0 n01.symm
    have cross : A.turn L 2=.distant := fork_turn nearT a
      (distinct_ports L cubic no4 no8 z1a.symm (B.edge 1) z2)
    exact (by decide : Turn.adjacent≠.distant) ((rigid 2).symm.trans cross)

include cubic no4 no8 no16 in
theorem at_most_one (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (fx : x∈Set.range F.q) (fy : y∈Set.range F.q) : x=y := by
  by_contra diff
  obtain ⟨B,hx,hy,bcount⟩ := read_edge F (square_free L cubic no8 no16) fx fy (T.adjacent tx ty diff)
  exact edge_detour cubic no4 no8 no16 B (bcount.trans one) T (hx ▸ tx) (hy ▸ ty)

include cubic no4 no8 no16 in
theorem contact_ordinary (F : Five (L:=L)) (one : count (F.turn L) .distant=1)
    (T : Triangle L) (i : Fin 5) (touch : F.q i∈T.vertices) : F.turn L i=.adjacent := by
  apply (F.possible L i).resolve_right
  intro distant
  obtain ⟨j,hj⟩ := touch
  let W := Erdos64LongFive.Pure.passage F cubic no4 no8
  let R := startAt W i
  let Z := T.passage cubic no4 no8 j
  have pat := start_pattern W i (Erdos64LongFive.Pure.passage_pattern F cubic no4 no8 one)
  have far : R.turn 0=.distant := by
    change W.turn (i+(0:Fin 5))=.distant;rw [add_zero]
    exact (congrFun (Erdos64LongFive.Pure.passage_turn F cubic no4 no8) i).trans distant
  have turnZ : Z.turn=fun _ => .adjacent := funext (T.passage_turn cubic no4 no8 j)
  have tp : Z.pattern 3 0 0 := by unfold Passage.pattern;rw [turnZ];simp [count];rfl
  have gate : R.q 0=Z.q 0 := by change (F.q (i+0)).1=(T.q (j+0)).1;simpa using congrArg Subtype.val hj.symm
  have apart (u : Fin R.m) (v : Fin Z.m) : R.q u.succ≠Z.q v.succ := by
    change Fin 4 at u;change Fin 2 at v
    intro e
    have ef : F.q (i+u.succ)=T.q (j+v.succ) := Subtype.ext e
    have t : F.q (i+u.succ)∈T.vertices := ⟨j+v.succ,ef.symm⟩
    have orig : F.q i∈T.vertices := ⟨j,hj⟩
    have eq := F.q.injective (at_most_one cubic no4 no8 no16 F one T t orig ⟨_,rfl⟩ ⟨_,rfl⟩)
    exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact eq))
  exact no16 (distant_splice_of_costs (n:=8) (r:=4) R Z cubic (by change 1≤4;decide) (by change 1≤2;decide)
    (.inl far) gate apart (tail_realizes R pat far (by unfold Fits lo hi;decide))
    (tail_realizes Z tp (congrFun turnZ 0) (by unfold Fits lo hi;decide)))

end Erdos64PureTriangle


/- Replace the long way around a pentagon by a path that also visits an attached ring. -/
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


/- Detours through two disjoint exceptional rings that meet distinct
pentagons of an ordinary triangle yield a simple cycle of length 32. -/
namespace Erdos64DisjointCrownsTriangle
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64MixedSpectrum
open Erdos64TriangleRouting Erdos64LongDisjoint Erdos64SingleSplice Erdos64LongTriangle
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

private theorem crown_tail (W : Passage L) (five : W.pattern 4 1 0 ∨ W.pattern 4 0 1)
    (ordinary : W.turn 0=.adjacent) : 1≤W.m ∧ TailCost W 10 := by
  have total := Erdos64MixedCount.total W.turn
  rcases five with h|h
  · have sz := h.1;have ds := h.2.1;have th := h.2.2
    exact ⟨by omega,tail_realizes W h ordinary (by unfold Fits lo hi;decide)⟩
  · have sz := h.1;have ds := h.2.1;have th := h.2.2
    exact ⟨by omega,tail_realizes W h ordinary (by unfold Fits lo hi;decide)⟩

private theorem junction_path [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (W : Passage L) (five : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (ordinary : W.turn 0=.adjacent)
    (x u v : P L) (gate : W.q 0=x.1) (xu : L.J.Adj x u) (xv : L.J.Adj x v)
    (freshU : u.1∉Set.range W.q) (freshV : v.1∉Set.range W.q)
    (near : turnAt L u x v=.adjacent) :
    InPiece G (body L (Set.range W.q)) ((L.tile x.1).point (portTo L x u)) ((L.tile x.1).point (portTo L x v)) 15 := by
  obtain ⟨wm,w10⟩ := crown_tail W five ordinary
  have pent : (L.tile (W.q 0)).isPent := gate ▸ x.2
  have wa : pentKind (W.en 0) (W.ex' 0)=.adjacent := by simpa [Passage.turn,Tile.turn,pent] using ordinary
  have ed (i) : G.Adj ((L.tile x.1).point i) ((L.tile x.1).point (i+1)) := by
    have px := x.2
    cases e : L.tile x.1 with
    | pent c iso => exact c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))
    | theta f h => rw [e] at px;exact px.elim
  have diff (k : Fin 5) (side : k=W.en 0 ∨ k=W.ex' 0)
      (z : P L) (wire : L.J.Adj x z) (fresh : z.1∉Set.range W.q) : k≠portTo L x z := by
    intro eq
    obtain ⟨i,ei⟩ := gate_neighbor W cubic wm k side
    rw [gate,eq] at ei
    have dest : L.dest x.1 (portTo L x z)=z.1 := congrArg Prod.fst (L.mate_of_wire cubic (port_wire L cubic no4 no8 wire))
    exact fresh ⟨i.succ,ei.symm.trans dest⟩
  have op := (cut W wm 10 w10).symm
  have df := exterior_disjoint_gate W
  rw [gate] at op df
  have got := Erdos64TriangleDetour.ordinary_detour (L.tile x.1).point ed near wa (W.ne 0)
    (diff _ (.inl rfl) u xu freshU) (diff _ (.inl rfl) v xv freshV)
    (diff _ (.inr rfl) u xu freshU) (diff _ (.inr rfl) v xv freshV) op df
  obtain ⟨l,len,nd,chain,head,last,mem⟩ := got
  refine ⟨l,len,nd,chain,head,last,fun w hw => ?_⟩
  rcases mem w hw with outside|onGate
  · obtain ⟨i,wi⟩ := Set.mem_iUnion.mp outside
    exact ⟨W.q i.succ,⟨i.succ,rfl⟩,wi⟩
  · obtain ⟨k,rfl⟩ := onGate
    exact ⟨x.1,⟨0,gate⟩,(L.tile x.1).mem k⟩

/-- Each distinguished ring has a 10-vertex exterior path. Inserting a
five-vertex crossing at each junction gives two 15-vertex sides of the
triangle; its third pentagon contributes the final two vertices. -/
theorem double_detour [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (W Z : Passage L) (hw : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (hz : Z.pattern 4 1 0 ∨ Z.pattern 4 0 1)
    (ow : W.turn 0=.adjacent) (oz : Z.turn 0=.adjacent) (apart : Disjoint (Set.range W.q) (Set.range Z.q))
    (T : Triangle L) (x y : P L) (gx : W.q 0=x.1) (gy : Z.q 0=y.1)
    (tx : x∈T.vertices) (ty : y∈T.vertices)
    (singleW : ∀ z∈T.vertices,z.1∈Set.range W.q → z=x) (singleZ : ∀ z∈T.vertices,z.1∈Set.range Z.q → z=y) :
    cycleGraph 32 ⊑ G := by
  have xy : x≠y := by
    intro e;exact Set.disjoint_left.mp apart (show x.1∈Set.range W.q from ⟨0,gx⟩) (e ▸ (show y.1∈Set.range Z.q from ⟨0,gy⟩))
  obtain ⟨z,tz,zx,zy⟩ := T.third_vertex tx ty
  have xa := T.adjacent tx ty xy;have ya := T.adjacent ty tz zy.symm;have za := T.adjacent tz tx zx
  have xz := triangle_turn T ty tx tz xy.symm zy.symm zx.symm
  have yz := triangle_turn T tz ty tx zy zx xy.symm
  have zz := triangle_turn T tx tz ty zx.symm xy zy
  have zw : z.1∉Set.range W.q := fun h => zx (singleW z tz h)
  have zz' : z.1∉Set.range Z.q := fun h => zy (singleZ z tz h)
  have pw := junction_path cubic no4 no8 W hw ow x z y gx za.symm xa zw (fun h => xy (singleW y ty h).symm) xz
  have pz := junction_path cubic no4 no8 Z hz oz y x z gy xa.symm ya (fun h => xy (singleZ x tx h)) zz' yz
  have pn := distinct_ports L cubic no4 no8 ya.symm za xy.symm
  have third := (L.tile z.1).pent_paths z.2 pn (n:=2) (show (pentKind (portTo L z y) (portTo L z x)).cost 2 by
    change (turnAt L y z x).cost 2;rw [zz];exact .inl rfl)
  let entry : Fin 3 → V := ![(L.tile x.1).point (portTo L x z),(L.tile y.1).point (portTo L y x),
    (L.tile z.1).point (portTo L z y)]
  let exit' : Fin 3 → V := ![(L.tile x.1).point (portTo L x y),(L.tile y.1).point (portTo L y z),
    (L.tile z.1).point (portTo L z x)]
  have wx := body_disjoint (L:=L) apart
  have wz := body_tile (L:=L) zw;have yz' := body_tile (L:=L) zz'
  let R : Ring G 3 := {
    piece := ![body L (Set.range W.q),body L (Set.range Z.q),(L.tile z.1).carrier],entry := entry,exit := exit'
    apart := by
      intro i j ne;fin_cases i <;> fin_cases j
      all_goals first | exact (ne rfl).elim | exact wx | exact wx.symm | exact wz | exact wz.symm | exact yz' | exact yz'.symm
    link := by
      intro i;fin_cases i
      exacts [(port_wire L cubic no4 no8 xa).2,(port_wire L cubic no4 no8 ya).2,(port_wire L cubic no4 no8 za).2] }
  apply R.lift ![15,15,2] _ _ (by decide)
  · intro i;fin_cases i;exacts [pw,pz,third]
  · simp [Fin.sum_univ_succ]

theorem start_range (W : Passage L) (i : Fin (W.m+1)) :
    Set.range (Erdos64MixedTriangleContact.startAt W i).q=Set.range W.q := by
  ext q;constructor
  · rintro ⟨j,e⟩;change Fin (W.m+1) at j;exact ⟨i+j,e⟩
  · rintro ⟨j,e⟩;refine ⟨j-i,?_⟩
    change W.q (i+(j-i))=q;simpa using e

/-- The gate can occur at any position in either of the two oriented rings. -/
theorem disjoint_crowns [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (W Z : Passage L) (hw : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (hz : Z.pattern 4 1 0 ∨ Z.pattern 4 0 1)
    (i : Fin (W.m+1)) (j : Fin (Z.m+1)) (ow : W.turn i=.adjacent) (oz : Z.turn j=.adjacent)
    (apart : Disjoint (Set.range W.q) (Set.range Z.q)) (T : Triangle L) (x y : P L)
    (gx : W.q i=x.1) (gy : Z.q j=y.1) (tx : x∈T.vertices) (ty : y∈T.vertices)
    (sw : ∀ z∈T.vertices,z.1∈Set.range W.q → z=x) (sz : ∀ z∈T.vertices,z.1∈Set.range Z.q → z=y) :
    cycleGraph 32 ⊑ G := by
  let A := Erdos64MixedTriangleContact.startAt W i;let B := Erdos64MixedTriangleContact.startAt Z j
  have pat (U : Passage L) (k : Fin (U.m+1)) (hh : U.pattern 4 1 0 ∨ U.pattern 4 0 1) :=
    hh.imp (Erdos64MixedTriangleContact.start_pattern U k) (Erdos64MixedTriangleContact.start_pattern U k)
  have rw' := start_range W i;have rz := start_range Z j
  refine double_detour cubic no4 no8 A B (pat W i hw) (pat Z j hz) ?_ ?_ ?_ T x y ?_ ?_ tx ty ?_ ?_
  · change W.turn (i+(0 : Fin (W.m+1)))=.adjacent;rw [add_zero];exact ow
  · change Z.turn (j+(0 : Fin (Z.m+1)))=.adjacent;rw [add_zero];exact oz
  · simpa only [A,B,rw',rz] using apart
  · change W.q (i+(0 : Fin (W.m+1)))=x.1;rw [add_zero];exact gx
  · change Z.q (j+(0 : Fin (Z.m+1)))=y.1;rw [add_zero];exact gy
  · simpa only [A,rw'] using sw
  · simpa only [B,rz] using sz

/-- All exceptional mixed five-rings meeting a fixed ordinary triangle
use the same theta piece. -/
theorem one_dyad [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ u,G.degree u=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (F H : Based L) (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (fx : x.1∈Set.range F.q) (hy : y.1∈Set.range H.q) : F.q 0=H.q 0 := by
  by_contra diff
  obtain ⟨i,gi⟩ := fx;obtain ⟨j,gj⟩ := hy
  have near (A : Based L) (u : Fin 5) (z : P L) (same : A.q u=z.1) : A.passage.turn u=.adjacent := by
    have ne : u≠0 := by rintro rfl;exact A.dyad (same ▸ z.2)
    exact (A.turn u).trans (if_neg ne)
  have apart := F.disjoint cubic no16 no32 H diff
  exact no32 (disjoint_crowns cubic no4 no8 F.passage H.passage (.inr F.pattern) (.inr H.pattern)
    i j (near F i x gi) (near H j y gj) apart T x y gi gj tx ty
    (fun z hz e => at_most_one cubic no4 no8 no16 F T hz tx e ⟨i,gi⟩)
    (fun z hz e => at_most_one cubic no4 no8 no16 H T hz ty e ⟨j,gj⟩))

end Erdos64DisjointCrownsTriangle


/- A single contact between two crowns cannot occupy two vertices of one ordinary triangle. -/
namespace Erdos64TouchingCrowns
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64PentagonPolygons Erdos64TriangleRouting Erdos64CrownMatching
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Positions 0..4 follow the pure five-ring from the distant turn. Positions
5,6 complete the ordinary triangle with the marked position 2. -/
structure Frame (L : Layout Q G) where
  q : Fin 7 ↪ P L
  za : L.J.Adj (q 0) (q 1)
  ax : L.J.Adj (q 1) (q 2)
  xc : L.J.Adj (q 2) (q 3)
  cb : L.J.Adj (q 3) (q 4)
  bz : L.J.Adj (q 4) (q 0)
  xy : L.J.Adj (q 2) (q 5)
  yt : L.J.Adj (q 5) (q 6)
  tx : L.J.Adj (q 6) (q 2)
  a : turnAt L (q 0) (q 1) (q 2)=.adjacent
  c : turnAt L (q 2) (q 3) (q 4)=.adjacent
  b : turnAt L (q 3) (q 4) (q 0)=.adjacent
  y : turnAt L (q 2) (q 5) (q 6)=.adjacent
  t : turnAt L (q 2) (q 6) (q 5)=.adjacent

namespace Frame
variable (H : Frame L)

theorem nodes (indices : List (Fin 7)) (extra : List (P L)) (ni : indices.Nodup) (ne : extra.Nodup)
    (apart : ∀ p∈extra,p∉Set.range H.q) : (indices.map H.q++extra).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨ni.map H.q.injective,ne,?_⟩
  rintro _ m ex;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact apart _ ex ⟨i,rfl⟩

private theorem certify {m n : ℕ} (C : Polygon L m) (indices : List (Fin (m+1))) (nd : indices.Nodup)
    (size : indices.length=n) (marks : ∀ i∈indices,C.turn L i=.adjacent) :
    n ≤ count (C.turn L) .adjacent := by
  classical
  have sub : indices.toFinset⊆Finset.univ.filter (fun i => C.turn L i=.adjacent) := by
    intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,marks _ (List.mem_toFinset.mp hi)⟩
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,size] at h;exact h

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no8 no16 in
theorem no_direct : ¬L.J.Adj (H.q 5) (H.q 0) := by
  intro yz
  exact H.q.injective.ne (by decide : (1:Fin 7)≠5)
    (square_free L cubic no8 no16 (H.q.injective.ne (by decide : (0:Fin 7)≠2)) H.za H.ax.symm yz.symm H.xy)

include cubic no4 no8 no16 in
theorem no_two {u : P L} (fresh : u∉Set.range H.q) (yu : L.J.Adj (H.q 5) u) (uz : L.J.Adj u (H.q 0)) : False := by
  let l := ([0,1,2,6,5] : List (Fin 7)).map H.q++[u]
  have nd : l.Nodup := H.nodes _ _ (by decide) (by simp) (by simpa using fresh)
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let C : Polygon L 5 := ⟨q,by
    intro i;fin_cases i;exacts [H.za,H.ax,H.tx.symm,H.yt.symm,yu,uz]⟩
  have ac : 2 ≤ count (C.turn L) .adjacent := certify C [1,3] (by decide) rfl (by
    intro i hi;rcases (show i=1 ∨ i=3 by simpa using hi) with rfl|rfl;exacts [H.a,H.t])
  have csz := C.counts L
  have first : turnAt L (H.q 6) (H.q 5) u=.adjacent :=
    Polygon.six_rigid L (D:=C) cubic no4 no8 no16 (by omega) 4
  let l' := ([0,4,3,2,5] : List (Fin 7)).map H.q++[u]
  have nd' : l'.Nodup := H.nodes _ _ (by decide) (by simp) (by simpa using fresh)
  let q' : Fin 6 ↪ P L := ⟨l'.get,nd'.injective_get⟩
  let D : Polygon L 5 := ⟨q',by
    intro i;fin_cases i;exacts [H.bz.symm,H.cb.symm,H.xc.symm,H.xy,yu,uz]⟩
  have ad : 2 ≤ count (D.turn L) .adjacent := certify D [1,2] (by decide) rfl (by
    intro i hi;rcases (show i=1 ∨ i=2 by simpa using hi) with rfl|rfl
    exacts [(turn_symm _ _ _).trans H.b,(turn_symm _ _ _).trans H.c])
  have dsz := D.counts L
  have second : turnAt L (H.q 2) (H.q 5) u=.adjacent :=
    Polygon.six_rigid L (D:=D) cubic no4 no8 no16 (by omega) 4
  exact (Erdos64ResetWalk.parallel_pair _ _ (portTo L (H.q 5) u) H.y).elim (fun h => h second) (fun h => h first)

include cubic no4 no8 no16 no32 in
theorem no_three {u v : P L} (fu : u∉Set.range H.q) (fv : v∉Set.range H.q) (uv : L.J.Adj u v)
    (yu : L.J.Adj (H.q 5) u) (vz : L.J.Adj v (H.q 0))
    (near : turnAt L (H.q 5) u v=.adjacent ∨ turnAt L u v (H.q 0)=.adjacent) : False := by
  let l := ([0,4,3,2,6,5] : List (Fin 7)).map H.q++[u,v]
  have nd : l.Nodup := H.nodes _ _ (by decide) (by simp [uv.ne]) (by simpa using And.intro fu fv)
  let q : Fin 8 ↪ P L := ⟨l.get,nd.injective_get⟩
  let C : Polygon L 7 := ⟨q,by
    intro i;fin_cases i;exacts [H.bz.symm,H.cb.symm,H.xc.symm,H.tx.symm,H.yt.symm,yu,uv,vz]⟩
  have known : C.turn L 1=.adjacent ∧ C.turn L 2=.adjacent ∧ C.turn L 4=.adjacent :=
    ⟨(turn_symm _ _ _).trans H.b,(turn_symm _ _ _).trans H.c,H.t⟩
  have mark : ∃ k : Fin 8,(k=6 ∨ k=7) ∧ C.turn L k=.adjacent := near.elim (fun h => ⟨6,.inl rfl,h⟩) (fun h => ⟨7,.inr rfl,h⟩)
  obtain ⟨k,where',ok⟩ := mark
  have ac : 4 ≤ count (C.turn L) .adjacent := certify C [1,2,4,k] (by rcases where' with rfl|rfl <;> decide) rfl (by
    intro i hi;rcases (show i=1 ∨ i=2 ∨ i=4 ∨ i=k by simpa using hi) with rfl|rfl|rfl|rfl
    exacts [known.1,known.2.1,known.2.2,ok])
  have sz := C.counts L
  exact Polygon.no_eight L (D:=C) cubic no4 no8 no16 no32 (by omega)

end Frame
private def reversed (F : Five (L:=L)) : Five (L:=L) where
  q := ⟨fun i => F.q (-i),fun _ _ h => neg_injective (F.q.injective h)⟩
  edge i := by
    change L.J.Adj (F.q (-i)) (F.q (-(i+1)))
    rw [show -(i+1)= -i-1 by abel];exact F.prev L _

private theorem reversal (F : Five (L:=L)) (i : Fin 5) : (reversed F).turn L i=F.turn L (-i) := by
  change turnAt L (F.q (-(i-1))) (F.q (-i)) (F.q (-(i+1)))=_
  rw [show -(i-1)= -i+1 by abel,show -(i+1)= -i-1 by abel]
  exact turn_symm _ _ _

private theorem orient (F : Five (L:=L)) (base : Based F) {x : P L} (marked : x∈(crown F).opposite) :
    ∃ B : Five (L:=L),Based B ∧ B.q 0=F.q 0 ∧ B.q 2=x ∧ Set.range B.q=Set.range F.q := by
  rcases (show x=F.q 2 ∨ x=F.q 3 from marked) with h|h
  · exact ⟨F,base,rfl,h.symm,rfl⟩
  · refine ⟨reversed F,⟨?_,?_⟩,rfl,h.symm,?_⟩
    · rw [reversal,neg_zero];exact base.1
    · intro i ne;rw [reversal];exact base.2 _ (neg_ne_zero.mpr ne)
    · apply Set.Subset.antisymm
      · rintro _ ⟨i,rfl⟩;exact ⟨-i,rfl⟩
      · rintro _ ⟨i,rfl⟩;exact ⟨-i,congrArg F.q (neg_neg i)⟩

private theorem ordinary (T : Triangle L) {x y t : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (tt : t∈T.vertices) (xy : x≠y) (yt : y≠t) (xt : x≠t) : turnAt L x y t=.adjacent := by
  obtain ⟨i,rfl⟩ := tx;obtain ⟨j,rfl⟩ := ty;obtain ⟨k,rfl⟩ := tt
  have classify : ∀ i j k : Fin 3,i≠j → j≠k → i≠k → (i=j-1 ∧ k=j+1) ∨ (i=j+1 ∧ k=j-1) := by decide
  rcases classify i j k (fun e => xy (congrArg T.q e)) (fun e => yt (congrArg T.q e)) (fun e => xt (congrArg T.q e))
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [T.ordinary j,(turn_symm _ _ _).trans (T.ordinary j)]

theorem frame (T : Triangle L) (F : Five (L:=L)) (base : Based F) {x y : P L}
    (marked : x∈(crown F).opposite) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (touch : ∀ u,u∈T.vertices → u∈Set.range F.q → u=x) :
    ∃ H : Frame L,H.q 0=F.q 0 ∧ H.q 2=x ∧ H.q 5=y ∧ Set.range H.q⊆Set.range F.q∪T.vertices := by
  classical
  obtain ⟨K,bk,kz,kx,cover⟩ := orient F base marked
  obtain ⟨t,tt,nt,nyt⟩ := T.third_vertex tx ty
  let front := ([0,1,2,3,4] : List (Fin 5)).map K.q
  let l := front++[y,t]
  have sub (u : P L) (h : u∈front) : u∈Set.range F.q := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;rw [←cover];exact ⟨i,rfl⟩
  have nd : l.Nodup := by
    rw [List.nodup_append'];refine ⟨List.Nodup.map K.q.injective (by decide : ([0,1,2,3,4] : List (Fin 5)).Nodup),
      by simp [Ne.symm nyt],?_⟩
    intro u hu hi;rcases (show u=y ∨ u=t by simpa using hi) with rfl|rfl
    exacts [xy.symm (touch _ ty (sub _ hu)),nt (touch _ tt (sub _ hu))]
  let q : Fin 7 ↪ P L := ⟨l.get,nd.injective_get⟩
  let H : Frame L := ⟨q,K.edge 0,K.edge 1,K.edge 2,K.edge 3,K.edge 4,
    kx ▸ T.adjacent tx ty xy,T.adjacent ty tt nyt.symm,kx ▸ T.adjacent tt tx nt,
    bk.2 1 (by decide),bk.2 3 (by decide),bk.2 4 (by decide),
    kx ▸ ordinary T tx ty tt xy nyt.symm nt.symm,kx ▸ ordinary T tx tt ty nt.symm nyt xy⟩
  refine ⟨H,kz,kx,rfl,?_⟩
  rintro _ ⟨i,rfl⟩
  have m : H.q i∈l := List.get_mem l i
  rcases List.mem_append.mp m with a|b
  · exact .inl (sub _ a)
  · rcases (show H.q i=y ∨ H.q i=t by simpa using b) with h|h
    exacts [.inr (h ▸ ty),.inr (h ▸ tt)]

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no4 no8 no16 in
theorem pure_pure (T : Triangle L) (F D : Five (L:=L)) (base : Based F) {x y : P L}
    (marked : x∈(crown F).opposite) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (touchF : ∀ u,u∈T.vertices → u∈Set.range F.q → u=x)
    (touchD : ∀ u,u∈T.vertices → u∈Set.range D.q → u=y)
    (meet : ∀ u,u∈Set.range F.q → u∈Set.range D.q → u=F.q 0)
    (dy : y∈Set.range D.q) (dz : F.q 0∈Set.range D.q) : False := by
  obtain ⟨H,hz,_,hy,cover⟩ := frame T F base marked tx ty xy touchF
  have sy : H.q 5∈Set.range D.q := hy ▸ dy
  have sz : H.q 0∈Set.range D.q := hz ▸ dz
  by_cases near : L.J.Adj (H.q 5) (H.q 0)
  · exact H.no_direct cubic no8 no16 near
  obtain ⟨u,du,yu,zu⟩ := (crown D).middle sy sz (H.q.injective.ne (by decide : (5:Fin 7)≠0)) near
  have fresh : u∉Set.range H.q := by
    intro hu;rcases cover hu with m|m
    · exact zu.ne ((meet _ m du).trans hz.symm).symm
    · exact yu.ne ((touchD _ m du).trans hy.symm).symm
  exact H.no_two cubic no4 no8 no16 fresh yu zu.symm

include cubic no4 no8 no16 no32 in
theorem pure_long (T : Triangle L) (F : Five (L:=L)) (W : Erdos64ResetWalk.Passage L)
    (base : Based F) (pat : W.pattern 4 0 1) {x y : P L}
    (marked : x∈(crown F).opposite) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (touchF : ∀ u,u∈T.vertices → u∈Set.range F.q → u=x)
    (touchW : ∀ u : P L,u∈T.vertices → u.1∈Set.range W.q → u=y)
    (meet : ∀ u : P L,u∈Set.range F.q → u.1∈Set.range W.q → u=F.q 0)
    (wy : y.1∈Set.range W.q) (wz : (F.q 0).1∈Set.range W.q) : False := by
  obtain ⟨H,hz,_,hy,cover⟩ := frame T F base marked tx ty xy touchF
  obtain ⟨D,rangeD⟩ := Erdos64LongDisjoint.present W pat
  let p (i : Fin 4) : P L := ⟨D.q i.succ,D.pent _ (Fin.succ_ne_zero _)⟩
  have inj : Injective p := fun i j h => Fin.succ_injective _ (D.q.injective (congrArg Subtype.val h))
  have inW (i : Fin 4) : (p i).1∈Set.range W.q := rangeD ▸ Set.mem_range_self i.succ
  have onChain {h : P L} (m : h.1∈Set.range W.q) : h∈Set.range p := by
    rw [←rangeD] at m;obtain ⟨i,hi⟩ := m
    by_cases zero : i=0
    · exact (D.dyad ((zero ▸ hi) ▸ h.2)).elim
    · obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr zero
      exact ⟨k,Subtype.ext hi⟩
  obtain ⟨i,iy⟩ := onChain (h:=H.q 5) (hy ▸ wy)
  obtain ⟨j,jz⟩ := onChain (h:=H.q 0) (hz ▸ wz)
  have ij : i≠j := fun e => H.q.injective.ne (by decide : (5:Fin 7)≠0) (iy.symm.trans ((congrArg p e).trans jz))
  have fresh (k : Fin 4) (ki : k≠i) (kj : k≠j) : p k∉Set.range H.q := by
    intro ht;rcases cover ht with m|m
    · exact kj (inj ((meet _ m (inW k)).trans (hz.symm.trans jz.symm)))
    · exact ki (inj ((touchW _ m (inW k)).trans (hy.symm.trans iy.symm)))
  have step (i j : Fin 4) (edge : i.val+1=j.val) : L.J.Adj (p i) (p j) := by
    have same : i.succ+(1:Fin 5)=j.succ := by apply Fin.ext;simp [Fin.val_add,Fin.val_succ];omega
    have w := D.wire i.succ;rw [same] at w;exact ⟨_,_,w⟩
  have adj (i j : Fin 4) (edge : i.val+1=j.val ∨ j.val+1=i.val) : L.J.Adj (p i) (p j) :=
    edge.elim (step i j) (fun h => (step j i h).symm)
  have near : turnAt L (p 0) (p 1) (p 2)=.adjacent := by
    have a : portTo L (p 1) (p 0)=D.a 2 := port_exact L cubic no4 no8 (L.wired_symm (D.wire 1))
    have b : portTo L (p 1) (p 2)=D.b 2 := port_exact L cubic no4 no8 (D.wire 2)
    rw [turnAt,a,b];exact D.near _ (by decide)
  have classify : ∀ i j : Fin 4,i≠j →
      (i.val+1=j.val ∨ j.val+1=i.val) ∨ (∃ k : Fin 4,(i.val+1=k.val ∨ k.val+1=i.val) ∧ (k.val+1=j.val ∨ j.val+1=k.val)) ∨
      (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) := by decide
  rcases classify i j ij with a|⟨k,ik,kj⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have v := adj i j a;rw [iy,jz] at v;exact H.no_direct cubic no8 no16 v
  · have a := adj i k ik;have b := adj k j kj;rw [iy] at a;rw [jz] at b
    exact H.no_two cubic no4 no8 no16 (fresh k (by intro eq;subst k;omega) (by intro eq;subst k;omega)) a b
  · have a := step 0 1 (by decide);have b := step 1 2 (by decide);have c := step 2 3 (by decide)
    rw [iy] at a;rw [jz] at c;rw [iy] at near
    exact H.no_three cubic no4 no8 no16 no32 (fresh 1 (by decide) (by decide)) (fresh 2 (by decide) (by decide)) b a c (.inl near)
  · have a := (step 2 3 (by decide)).symm;have b := (step 1 2 (by decide)).symm;have c := (step 0 1 (by decide)).symm
    rw [iy] at a;rw [jz] at c;rw [jz] at near
    exact H.no_three cubic no4 no8 no16 no32 (fresh 2 (by decide) (by decide)) (fresh 1 (by decide) (by decide)) b a c
      (.inr ((turn_symm _ _ _).trans near))

end Erdos64TouchingCrowns


/- A common pentagon of two marked rings cannot give a second occupied
vertex of the same ordinary triangle. -/
namespace Erdos64PrivateMarks
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64TriangleRouting
open Erdos64MixedTriangleContact Erdos64SingleSplice
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)

omit [Fintype V] [DecidableRel G.Adj] in
theorem opp_mem (C : Five (L:=L)) {p : P L} (h : p∈(crown C).opposite) : p∈Set.range C.q := by
  rcases (show p=C.q 2 ∨ p=C.q 3 from h) with e|e;exact ⟨2,e.symm⟩;exact ⟨3,e.symm⟩

include cubic no4 no8 no32 in
theorem private_distant (F D : Five (L:=L)) (bf : Based F) (bd : Based D)
    {i j : Fin 5} (eq : F.q i=D.q j)
    (only : ∀ u v : P L,u∈Set.range F.q → u∈Set.range D.q → v∈Set.range F.q → v∈Set.range D.q → u=v) :
    i=0 ∨ j=0 := by
  by_contra! h
  let W := Erdos64LongFive.Pure.passage F cubic no4 no8
  let Z := Erdos64LongFive.Pure.passage D cubic no4 no8
  let A := startAt W i;let B := startAt Z j
  have far (u : Fin 4) (v : Fin 4) : A.q u.succ≠B.q v.succ := by
    intro e
    have same : F.q (i+u.succ)=D.q (j+v.succ) := Subtype.ext e
    have z := only _ _ ⟨i+u.succ,rfl⟩ ⟨j+v.succ,same.symm⟩ ⟨i,rfl⟩ ⟨j,eq.symm⟩
    exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact F.q.injective z))
  have a0 : A.turn 0=.adjacent := by
    change W.turn (i+(0:Fin 5))=_;rw [add_zero];exact (congrFun (Erdos64LongFive.Pure.passage_turn F cubic no4 no8) i).trans (bf.2 i h.1)
  have b0 : B.turn 0=.adjacent := by
    change Z.turn (j+(0:Fin 5))=_;rw [add_zero];exact (congrFun (Erdos64LongFive.Pure.passage_turn D cubic no4 no8) j).trans (bd.2 j h.2)
  apply no32 (shared_ordinary_forces_32 A B cubic
    (.inl (start_pattern W i (Erdos64LongFive.Pure.passage_pattern F cubic no4 no8 (based_count F bf))))
    (.inl (start_pattern Z j (Erdos64LongFive.Pure.passage_pattern D cubic no4 no8 (based_count D bd)))) a0 b0 _ far)
  change (F.q (i+0)).1=(D.q (j+0)).1;simp only [add_zero];exact congrArg Subtype.val eq

include cubic no4 no8 no16 no32 in
theorem pure_pair_touch (T : Triangle L) (F D : Five (L:=L)) (bf : Based F) (bd : Based D)
    {x y : P L} (mx : x∈(crown F).opposite) (my : y∈(crown D).opposite)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (meet : ∃ z,z∈Set.range F.q ∧ z∈Set.range D.q)
    (only : ∀ u v : P L,u∈Set.range F.q → u∈Set.range D.q → v∈Set.range F.q → v∈Set.range D.q → u=v) : False := by
  obtain ⟨z,⟨i,hi⟩,⟨j,hj⟩⟩ := meet
  have touch (A : Five (L:=L)) (b : Based A) {v : P L} (m : v∈(crown A).opposite) (t : v∈T.vertices)
      (u : P L) (ut : u∈T.vertices) (uf : u∈Set.range A.q) : u=v :=
    Erdos64PureTriangle.at_most_one cubic no4 no8 no16 A (based_count A b) T ut t uf (opp_mem A m)
  rcases private_distant cubic no4 no8 no32 F D bf bd (hi.trans hj.symm) only with rfl|rfl
  · have dz : F.q 0∈Set.range D.q := ⟨j,hj.trans hi.symm⟩
    exact Erdos64TouchingCrowns.pure_pure cubic no4 no8 no16 T F D bf mx tx ty xy (touch F bf mx tx) (touch D bd my ty)
      (fun u cu du => only u _ cu du ⟨0,rfl⟩ dz) (opp_mem D my) dz
  · have fz : D.q 0∈Set.range F.q := ⟨i,hi.trans hj.symm⟩
    exact Erdos64TouchingCrowns.pure_pure cubic no4 no8 no16 T D F bd my ty tx xy.symm (touch D bd my ty) (touch F bf mx tx)
      (fun u du cu => only u _ cu du fz ⟨0,rfl⟩) (opp_mem F mx) fz

include cubic no4 no8 no16 no32 in
theorem mixed_pure_touch (T : Triangle L) (B : Erdos64LongDisjoint.Based L) (F : Five (L:=L)) (bf : Based F)
    {x y : P L} (mx : x∈(crown F).opposite) (by' : y.1∈Set.range B.q)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (meet : ∃ z : P L,z∈Set.range F.q ∧ z.1∈Set.range B.q) : False := by
  have only (z : P L) (fz : z∈Set.range F.q) (bz : z.1∈Set.range B.q) : z=F.q 0 := by
    obtain ⟨i,rfl⟩ := fz;obtain ⟨j,hj⟩ := bz
    have far := Erdos64LongFive.Long.only_distant cubic no4 no8 no16 no32 B F (based_count F bf) hj
    by_cases zero : i=0
    · rw [zero]
    · rw [bf.2 i zero] at far;contradiction
  obtain ⟨z,fz,bz⟩ := meet
  have gate : (F.q 0).1∈Set.range B.q := only z fz bz ▸ bz
  apply Erdos64TouchingCrowns.pure_long cubic no4 no8 no16 no32 T F B.passage bf B.pattern mx tx ty xy _ _ only by' gate
  · intro u tu fu;exact Erdos64PureTriangle.at_most_one cubic no4 no8 no16 F (based_count F bf) T tu tx fu (opp_mem F mx)
  · intro u tu bu;exact Erdos64LongTriangle.at_most_one cubic no4 no8 no16 B T tu ty bu by'
end Erdos64PrivateMarks


/- At most one pentagon of an ordinary triangle is marked by a pure
or mixed exceptional five-ring. Hence two pentagons remain entirely free. -/
namespace Erdos64TriangleRoom
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64TriangleRouting
open Erdos64RbbPacking Erdos64LongRings
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

structure Mixed (L : Layout Q G) where
  B : Erdos64LongDisjoint.Based L
  x : P L
  r : Fin 5
  C : Long L (B.q 0) x r
  mid : L.Wired (B.q 0,0) (x.1,r)
  first : x.1=B.q 1
  second : C.u.1=B.q 2

def Mixed.marked (M : Mixed L) (z : P L) : Prop := z=M.x ∨ z=M.C.u

theorem Mixed.mem (M : Mixed L) {z : P L} (h : M.marked z) : z.1∈Set.range M.B.q := by
  rcases h with rfl|rfl;exact ⟨1,M.first.symm⟩;exact ⟨2,M.second.symm⟩

def Occupied (L : Layout Q G) (z : P L) : Prop :=
  (∃ M : Mixed L,M.marked z) ∨ ∃ F : Five (L:=L),Based F ∧ z∈(crown F).opposite

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no4 no8 no16 no32 in
private theorem mixed_pair (T : Triangle L) (M N : Mixed L) {x y : P L}
    (tx : x∈T.vertices) (ty : y∈T.vertices) (mx : M.marked x) (ny : N.marked y) : x=y := by
  have same := Erdos64DisjointCrownsTriangle.one_dyad cubic no4 no8 no16 no32 M.B N.B T tx ty (M.mem mx) (N.mem ny)
  obtain ⟨first,second⟩ := agree cubic no4 no8 M.C N.C no16 no32 M.B.dyad same M.mid N.mid
  have my : M.marked y := ny.imp (fun e => e.trans first.symm) (fun e => e.trans second.symm)
  exact Erdos64LongTriangle.at_most_one cubic no4 no8 no16 M.B T tx ty (M.mem mx) (M.mem my)

private def Gate (T : Triangle L) (x : P L) (W : Passage L) : Prop :=
  (W.pattern 4 1 0 ∨ W.pattern 4 0 1) ∧
  (∃ i : Fin (W.m+1),W.turn i=.adjacent ∧ W.q i=x.1) ∧
  ∀ z∈T.vertices,z.1∈Set.range W.q → z=x

include cubic no4 no8 no16 in
private theorem pure_gate (T : Triangle L) (F : Five (L:=L)) (bf : Based F)
    {x : P L} (tx : x∈T.vertices) (fx : x∈Set.range F.q) :
    Gate T x (Erdos64LongFive.Pure.passage F cubic no4 no8) := by
  have one := based_count F bf
  obtain ⟨i,hi⟩ := fx
  refine ⟨.inl (Erdos64LongFive.Pure.passage_pattern F cubic no4 no8 one),
    ⟨i,?_,congrArg Subtype.val hi⟩,?_⟩
  · rw [congrFun (Erdos64LongFive.Pure.passage_turn F cubic no4 no8) i]
    exact Erdos64PureTriangle.contact_ordinary cubic no4 no8 no16 F one T i (hi ▸ tx)
  · rintro z tz ⟨j,hj⟩
    exact Erdos64PureTriangle.at_most_one cubic no4 no8 no16 F one T tz tx ⟨j,Subtype.ext hj⟩ ⟨i,hi⟩

include cubic no4 no8 no16 in
private theorem mixed_gate (T : Triangle L) (B : Erdos64LongDisjoint.Based L)
    {y : P L} (ty : y∈T.vertices) (by' : y.1∈Set.range B.q) : Gate T y B.passage := by
  obtain ⟨j,hj⟩ := by'
  have nz : j≠0 := by rintro rfl;exact B.dyad (hj ▸ y.2)
  exact ⟨.inr B.pattern,⟨j,(B.turn j).trans (if_neg nz),hj⟩,
    fun z tz bz => Erdos64LongTriangle.at_most_one cubic no4 no8 no16 B T tz ty bz ⟨j,hj⟩⟩

include cubic no4 no8 no32 in
private theorem disjoint_gates (T : Triangle L) (x y : P L) (W Z : Passage L)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (gw : Gate T x W) (gz : Gate T y Z)
    (apart : Disjoint (Set.range W.q) (Set.range Z.q)) : False := by
  obtain ⟨hw,⟨i,ow,wx⟩,sw⟩ := gw;obtain ⟨hz,⟨j,oz,zy⟩,sz⟩ := gz
  exact no32 (Erdos64DisjointCrownsTriangle.disjoint_crowns cubic no4 no8 W Z hw hz i j ow oz apart T x y wx zy tx ty sw sz)

include cubic no4 no8 no16 no32 in
private theorem mixed_pure (T : Triangle L) (B : Erdos64LongDisjoint.Based L) (F : Five (L:=L)) (bf : Based F)
    {x y : P L} (mx : x∈(crown F).opposite) (by' : y.1∈Set.range B.q)
    (tx : x∈T.vertices) (ty : y∈T.vertices) : x=y := by
  by_contra xy
  by_cases meet : ∃ z : P L,z∈Set.range F.q ∧ z.1∈Set.range B.q
  · exact Erdos64PrivateMarks.mixed_pure_touch cubic no4 no8 no16 no32 T B F bf mx by' tx ty xy meet
  apply disjoint_gates cubic no4 no8 no32 T x y _ _ tx ty
    (pure_gate cubic no4 no8 no16 T F bf tx (Erdos64PrivateMarks.opp_mem F mx))
    (mixed_gate cubic no4 no8 no16 T B ty by')
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ hb
  exact meet ⟨F.q i,⟨i,rfl⟩,hb⟩

include cubic no4 no8 no16 no32 in
private theorem pure_pair (T : Triangle L) (F D : Five (L:=L)) (bf : Based F) (bd : Based D)
    {x y : P L} (mx : x∈(crown F).opposite) (my : y∈(crown D).opposite)
    (tx : x∈T.vertices) (ty : y∈T.vertices) : x=y := by
  by_contra xy
  have fx := Erdos64PrivateMarks.opp_mem F mx
  have dy := Erdos64PrivateMarks.opp_mem D my
  by_cases meet : ∃ z : P L,z∈Set.range F.q ∧ z∈Set.range D.q
  · have nx : x∉Set.range D.q := fun h =>
      xy (Erdos64PureTriangle.at_most_one cubic no4 no8 no16 D (based_count D bd) T tx ty h dy)
    have ny : y∉Set.range F.q := fun h =>
      xy (Erdos64PureTriangle.at_most_one cubic no4 no8 no16 F (based_count F bf) T tx ty fx h)
    apply Erdos64PrivateMarks.pure_pair_touch cubic no4 no8 no16 no32 T F D bf bd mx my tx ty xy meet
    intro u v uc ud vc vd
    exact adjacent_marks_one_contact cubic no4 no8 no16 no32 F D bf bd mx my nx ny (T.adjacent tx ty xy) uc ud vc vd
  apply disjoint_gates cubic no4 no8 no32 T x y _ _ tx ty
    (pure_gate cubic no4 no8 no16 T F bf tx fx) (pure_gate cubic no4 no8 no16 T D bd ty dy)
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact meet ⟨F.q i,⟨i,rfl⟩,⟨j,Subtype.ext hj⟩⟩

include cubic no4 no8 no16 no32 in
theorem unique_occupied (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (hx : Occupied L x) (hy : Occupied L y) : x=y := by
  rcases hx with ⟨M,mx⟩|⟨F,bf,fx⟩ <;> rcases hy with ⟨N,ny⟩|⟨D,bd,dy⟩
  · exact mixed_pair cubic no4 no8 no16 no32 T M N tx ty mx ny
  · exact (mixed_pure cubic no4 no8 no16 no32 T M.B D bd dy (M.mem mx) ty tx).symm
  · exact mixed_pure cubic no4 no8 no16 no32 T N.B F bf fx (N.mem ny) tx ty
  · exact pure_pair cubic no4 no8 no16 no32 T F D bf bd fx dy tx ty

include cubic no4 no8 no16 no32 in
theorem two_free (T : Triangle L) : ∃ i j : Fin 3,i≠j ∧ ¬Occupied L (T.q i) ∧ ¬Occupied L (T.q j) := by
  by_cases any : ∃ k : Fin 3,Occupied L (T.q k)
  · obtain ⟨k,hk⟩ := any
    obtain ⟨i,j,ij,ik,jk⟩ := (by decide : ∀ k : Fin 3,∃ i j : Fin 3,i≠j ∧ i≠k ∧ j≠k) k
    have free (t : Fin 3) (ne : t≠k) : ¬Occupied L (T.q t) := fun h =>
      ne (T.q.injective (unique_occupied cubic no4 no8 no16 no32 T ⟨t,rfl⟩ ⟨k,rfl⟩ h hk))
    exact ⟨i,j,ij,free i ik,free j jk⟩
  exact ⟨0,1,by decide,fun h => any ⟨0,h⟩,fun h => any ⟨1,h⟩⟩

variable (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

def RawPure (x : Q) (j : Fin 5) := ∃ q a b,Word G p f q a b ![1,0,0,0,0] ∧ (q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j)
def RawMixed (d x : Q) (j : Fin 5) := ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
  (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)

include cubic no4 no8 flag ports in
private theorem from_pure (z : P L) (k : Fin 5) (h : RawPure (G:=G) p f z.1 k) : Occupied L z := by
  obtain ⟨q,a,b,w,m⟩ := h
  obtain ⟨F,u,v,bf,ou,_,_,eq,_⟩ := raw_five cubic no4 no8 p f flag ports q a b w m
  have same : u=z := Subtype.ext eq
  exact .inr ⟨F,bf,same ▸ ou⟩

include cubic no4 no8 flag ports in
private theorem from_mixed (z : P L) (d : Q) (k : Fin 5) (h : RawMixed (G:=G) p f d z.1 k) : Occupied L z := by
  obtain ⟨q,a,b,w,m,_,hit⟩ := h
  obtain ⟨B,rfl⟩ := read_based p f flag ports q a b w
  obtain ⟨x,C,gx,gu,_,_,wire,_⟩ := read_long cubic no4 no8 p f flag ports B.q a b w m
  let M : Mixed L := ⟨B,x,a 1,C,wire,gx,gu⟩
  refine .inl ⟨M,?_⟩
  rcases hit with h|h
  · exact .inl (Subtype.ext (gx.trans h.1).symm)
  · exact .inr (Subtype.ext (gu.trans h.1).symm)

include cubic no4 no8 no16 no32 flag ports in
theorem raw_room :
    (∀ d x i j,RawMixed (G:=G) p f d x i → ¬RawPure (G:=G) p f x j) ∧
    ∀ q a b,Word G p f q a b ![0,0,0] → ∃ i j : Fin 3,i≠j ∧ ∀ k,
      ((∀ d,¬RawMixed (G:=G) p f d (q i) k) ∧ ¬RawPure (G:=G) p f (q i) k) ∧
      ((∀ d,¬RawMixed (G:=G) p f d (q j) k) ∧ ¬RawPure (G:=G) p f (q j) k) := by
  constructor
  · rintro d x i j ⟨q,a,b,w,_,_,hx⟩ ⟨s,e,g,v,hy⟩
    obtain ⟨B,rfl⟩ := read_based p f flag ports q a b w
    have py := raw_five cubic no4 no8 p f flag ports s e g v hy
    rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩
    exacts [Erdos64LongFive.Long.avoids_opposite cubic no4 no8 no16 no32 B.passage B.pattern 1 j py,
      Erdos64LongFive.Long.avoids_opposite cubic no4 no8 no16 no32 B.passage B.pattern 2 j py]
  · intro q a b w
    obtain ⟨T,vertices,_⟩ := Erdos64TriangleRouting.of_raw cubic no4 no8 p f flag ports q a b (raw_ordinary p f q a b w)
    obtain ⟨i,j,ij,fi,fj⟩ := two_free cubic no4 no8 no16 no32 T
    have free (t : Fin 3) (k : Fin 5) (h : ¬Occupied L (T.q t)) :
        (∀ d,¬RawMixed (G:=G) p f d (q t) k) ∧ ¬RawPure (G:=G) p f (q t) k := by
      rw [←vertices t]
      exact ⟨fun d m => h (from_mixed cubic no4 no8 p f flag ports _ d k m),
        fun m => h (from_pure cubic no4 no8 p f flag ports _ k m)⟩
    exact ⟨i,j,ij,fun k => ⟨free i k fi,free j k fj⟩⟩

end Erdos64TriangleRoom



/- A pentagon is labeled cyclically. In a dyad, port 0 is the midpoint of the
short arm, 1--2 and 3--4 are the two longer arms, and u and v are the poles.
The three turn labels encode adjacent pentagon ports, distant pentagon ports,
and a middle-to-peripheral dyad passage. -/
namespace Erdos64PentagonCertificate.R0
open SimpleGraph

/-- Vertexwise coverage supplies a finite layout. A counterexample cannot
break all four exceptional ring types with one marked port per pentagon. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Nonempty V →
    (∀ x,G.degree x=3) → (∀ x,∃ c : (cycleGraph 5).Copy G, x∈Set.range c) →
    (¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) →
    ∃ Q : Type, Finite Q ∧ Nonempty Q ∧ ∃ (pent : Q → Bool) (port : Q → Fin 5 ↪ V) (piece : Q → Set V),
      ((∀ x, ∃ q, x ∈ piece q) ∧
       (∀ q r, q ≠ r → Disjoint (piece q) (piece r)) ∧
       (∀ q, pent q = true →
         ∃ c : (cycleGraph 5).Copy G, (∀ i, c i = port q i) ∧ piece q = Set.range c ∧
           ∀ c' : (cycleGraph 5).Copy G, Set.range c' ≠ Set.range c → Disjoint (Set.range c) (Set.range c')) ∧
       (∀ q, pent q = false → ∃ u v, u ≠ v ∧ u ∉ Set.range (port q) ∧ v ∉ Set.range (port q) ∧
         piece q = insert u (insert v (Set.range (port q))) ∧
         G.Adj u (port q 0) ∧ G.Adj v (port q 0) ∧
         G.Adj u (port q 1) ∧ G.Adj (port q 1) (port q 2) ∧ G.Adj (port q 2) v ∧
         G.Adj u (port q 3) ∧ G.Adj (port q 3) (port q 4) ∧ G.Adj (port q 4) v)) ∧
      ¬(∃ mark : Q → Fin 5 → Prop,
          (∀ q i, mark q i → pent q = true) ∧ (∀ q i j, mark q i → mark q j → i = j) ∧
          ∀ (m : ℕ) (q : Fin (m+1) ↪ Q) (en ex' : Fin (m+1) → Fin 5),
            (∀ i, en i ≠ ex' i) →
            (∀ i, q i ≠ q (i+1) ∧ G.Adj (port (q i) (ex' i)) (port (q (i+1)) (en (i+1)))) →
            (∀ i, pent (q i) = false → en i = 0 ∨ ex' i = 0) →
            let turn := fun i => if pent (q i) then
              (if ex' i - en i = 1 ∨ ex' i - en i = 4 then (0 : Fin 3) else 1) else 2
            let count := fun t : Fin 3 => (Finset.univ.filter (fun i => turn i = t)).card
            ((count 0, count 1, count 2) = (0,2,1) ∨ (count 0, count 1, count 2) = (4,0,1) ∨
             (count 0, count 1, count 2) = (3,0,0) ∨ (count 0, count 1, count 2) = (4,1,0)) →
            ∃ i, mark (q i) (ex' i))

/-- Excluding cycles of lengths 4, 8, 16 and 32 forces a marking of the finite layout.
The only rings to hit consist of three or five pieces. -/
def H2 : Prop :=
  ∀ (V Q : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Finite Q] [Nonempty Q],
    (∀ x,G.degree x=3) → (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) →
    (¬cycleGraph 16 ⊑ G) → (¬cycleGraph 32 ⊑ G) →
    ∀ (pent : Q → Bool) (port : Q → Fin 5 ↪ V) (piece : Q → Set V),
      ((∀ x, ∃ q, x ∈ piece q) ∧
       (∀ q r, q ≠ r → Disjoint (piece q) (piece r)) ∧
       (∀ q, pent q = true →
         ∃ c : (cycleGraph 5).Copy G, (∀ i, c i = port q i) ∧ piece q = Set.range c ∧
           ∀ c' : (cycleGraph 5).Copy G, Set.range c' ≠ Set.range c → Disjoint (Set.range c) (Set.range c')) ∧
       (∀ q, pent q = false → ∃ u v, u ≠ v ∧ u ∉ Set.range (port q) ∧ v ∉ Set.range (port q) ∧
         piece q = insert u (insert v (Set.range (port q))) ∧
         G.Adj u (port q 0) ∧ G.Adj v (port q 0) ∧
         G.Adj u (port q 1) ∧ G.Adj (port q 1) (port q 2) ∧ G.Adj (port q 2) v ∧
         G.Adj u (port q 3) ∧ G.Adj (port q 3) (port q 4) ∧ G.Adj (port q 4) v)) →
      ∃ mark : Q → Fin 5 → Prop,
        (∀ q i, mark q i → pent q = true) ∧ (∀ q i j, mark q i → mark q j → i = j) ∧
        ∀ (m : ℕ) (q : Fin (m+1) ↪ Q) (en ex' : Fin (m+1) → Fin 5),
          (∀ i, en i ≠ ex' i) →
          (∀ i, q i ≠ q (i+1) ∧ G.Adj (port (q i) (ex' i)) (port (q (i+1)) (en (i+1)))) →
          (∀ i, pent (q i) = false → en i = 0 ∨ ex' i = 0) →
          let turn := fun i => if pent (q i) then
            (if ex' i - en i = 1 ∨ ex' i - en i = 4 then (0 : Fin 3) else 1) else 2
          let count := fun t : Fin 3 => (Finset.univ.filter (fun i => turn i = t)).card
          ((count 0, count 1, count 2) = (0,2,1) ∨ (count 0, count 1, count 2) = (4,0,1) ∨
           (count 0, count 1, count 2) = (3,0,0) ∨ (count 0, count 1, count 2) = (4,1,0)) →
          ∃ i, mark (q i) (ex' i)

end Erdos64PentagonCertificate.R0



/- Separate the canonical opposite wires on pure five-rings from the three remaining short ring types. -/
namespace Erdos64PentagonCertificate.R1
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

theorem main : H1 → H2 → Erdos64PentagonCertificate.R0.H2 := by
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

end Erdos64PentagonCertificate.R1



/- Extend compatible marks on mixed rings across disjoint ordinary triangles. -/
namespace Erdos64PentagonCertificate.R2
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

theorem main : H1 → H2 → Erdos64PentagonCertificate.R1.H2 := by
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
  have size : n 0+n 1+n 2=m+1 := Erdos64PentagonCertificate.R1.three_counts t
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

end Erdos64PentagonCertificate.R2



/- Reserve the pentagon edges of regular mixed triangles. -/
namespace Erdos64PentagonCertificate.R3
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

theorem main : H1 → H2 → Erdos64PentagonCertificate.R2.H2 := by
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
  have size : n 0+n 1+n 2=m+1 := Erdos64PentagonCertificate.R1.three_counts t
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

end Erdos64PentagonCertificate.R3



/- Mark each four-pentagon chain at its first wire from the theta midpoint. -/
namespace Erdos64PentagonCertificate.R4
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

theorem main : H1 → H2 → H3 → H4 → Erdos64PentagonCertificate.R3.H2 := by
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

end Erdos64PentagonCertificate.R4



section
open SimpleGraph Erdos64MixedNetwork Erdos64MixedRings Erdos64MixedPieces Erdos64ResetWalk
open Erdos64DyadFactor Erdos64PentagonMatching

private theorem poles {V : Type} {G : SimpleGraph V} (T : Tile G) (d : ¬T.isPent) :
    ∃ u v, u≠v ∧ u∉Set.range T.point ∧ v∉Set.range T.point ∧
      T.carrier=insert u (insert v (Set.range T.point)) ∧
      G.Adj u (T.point 0) ∧ G.Adj v (T.point 0) ∧
      G.Adj u (T.point 1) ∧ G.Adj (T.point 1) (T.point 2) ∧ G.Adj (T.point 2) v ∧
      G.Adj u (T.point 3) ∧ G.Adj (T.point 3) (T.point 4) ∧ G.Adj (T.point 4) v := by
  cases T with
  | pent c iso => exact (d trivial).elim
  | theta f roads =>
    let p (i : Fin 5) := f (port (numbering i))
    have miss (b : Bool) : f (.pole b)∉Set.range p := by
      rintro ⟨i,eq⟩
      have en := f.injective eq
      cases h : numbering i with
      | none => simp [h,port] at en
      | some a => obtain ⟨w,t⟩ := a;simp [h,port] at en
    have same : Set.range f=insert (f (.pole false)) (insert (f (.pole true)) (Set.range p)) := by
      ext x;constructor
      · rintro ⟨y,rfl⟩
        cases y with
        | mid => exact Or.inr (Or.inr ⟨0,rfl⟩)
        | pole b => cases b <;> simp
        | side w b => exact Or.inr (Or.inr ⟨numbering.symm (some (w,b)),by simp [p,port]⟩)
      · rintro (rfl|rfl|⟨i,rfl⟩)
        exacts [⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩]
    exact ⟨_,_,f.injective.ne (by decide : Node.pole false≠Node.pole true),miss false,miss true,same,
      roads (.pole false) .mid trivial,roads (.pole true) .mid trivial,
      roads (.pole false) (.side false false) rfl,roads (.side false false) (.side false true) ⟨rfl,by decide⟩,
      roads (.side false true) (.pole true) rfl,roads (.pole false) (.side true false) rfl,
      roads (.side true false) (.side true true) ⟨rfl,by decide⟩,roads (.side true true) (.pole true) rfl⟩

private def networkTurnIndex : Turn → Fin 3
  | .adjacent => 0
  | .distant => 1
  | .central => 2

private theorem label_eq {t s : Turn} : networkTurnIndex t=networkTurnIndex s ↔ t=s := by cases t <;> cases s <;> decide

theorem Erdos64PentagonCertificate.step0h1 : Erdos64PentagonCertificate.R0.H1 := by
  intro V G _ _ inhabited cubic cover avoid
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  obtain ⟨Q,fq,⟨L⟩⟩ := layout_exists G (fun x => (cubic x).le) no4 no8 cover
  obtain ⟨x⟩ := inhabited
  obtain ⟨q₀,_⟩ := L.cover x
  let _ : Nonempty Q := ⟨q₀⟩
  let p (q : Q) := decide (L.tile q).isPent
  refine ⟨Q,inferInstance,⟨q₀⟩,p,fun q => (L.tile q).point,fun q => (L.tile q).carrier,
    ⟨L.cover,L.apart,?_,?_⟩,?_⟩
  · intro q yes
    have hp : (L.tile q).isPent := by simpa [p] using yes
    cases h : L.tile q with
    | pent c iso =>
      refine ⟨c,?_,?_,iso⟩
      · intro i;change c i=(L.tile q).point i;rw [h];rfl
      · change (L.tile q).carrier=Set.range c;rw [h];rfl
    | theta f e => rw [h] at hp;exact hp.elim
  · intro q np;exact poles (L.tile q) (by simpa [p] using np)
  · rintro ⟨mark,only,unique,hits⟩
    let M : Mask L := ⟨fun z => mark z.1 z.2,fun z h => by simpa [p] using only _ _ h,unique⟩
    apply avoid (M.forces cubic ?_)
    intro W pat
    have reg (i) (np : p (W.q i)=false) : W.en i=0 ∨ W.ex' i=0 := by
      have h := W.regular i (by simpa [p] using np)
      rcases h with ⟨a,_⟩|⟨a,_⟩
      · exact .inl (numbering.injective (a.trans (by rfl : none=numbering 0)))
      · exact .inr (numbering.injective (a.trans (by rfl : none=numbering 0)))
    apply hits W.m W.q W.en W.ex' W.ne W.wire reg
    let num (i : Fin (W.m+1)) : Fin 3 := if p (W.q i) then
      (if W.ex' i - W.en i=1 ∨ W.ex' i - W.en i=4 then 0 else 1) else 2
    have loc (i) : num i=networkTurnIndex (W.turn i) := by
      by_cases hp : (L.tile (W.q i)).isPent
      · by_cases adj : W.ex' i-W.en i=1 ∨ W.ex' i-W.en i=4 <;> simp [num,p,hp,Passage.turn,Tile.turn,adj,pentKind,networkTurnIndex]
      · simp [num,p,hp,Passage.turn,Tile.turn,networkTurnIndex]
    have card (t : Turn) :
        (Finset.univ.filter (fun i => num i=networkTurnIndex t)).card=count W.turn t := by simp [loc,count,label_eq]
    let cnt (t : Fin 3) := (Finset.univ.filter (fun i => num i=t)).card
    change (cnt 0,cnt 1,cnt 2)=(0,2,1) ∨ (cnt 0,cnt 1,cnt 2)=(4,0,1) ∨
      (cnt 0,cnt 1,cnt 2)=(3,0,0) ∨ (cnt 0,cnt 1,cnt 2)=(4,1,0)
    have ca : cnt 0=count W.turn .adjacent := card .adjacent
    have cb : cnt 1=count W.turn .distant := card .distant
    have cd : cnt 2=count W.turn .central := card .central
    rw [ca,cb,cd]
    unfold Exceptional Passage.pattern at pat
    simpa only [Prod.mk.injEq] using pat

end


section

open Erdos64CrownMatching Erdos64PentagonMatching Erdos64MixedNetwork

theorem Erdos64PentagonCertificate.step1h1 : Erdos64PentagonCertificate.R1.H1 := by
  intro V Q G _ _ _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  let M := oppositeMask (L:=L) cubic no4 no8 no16 no32
  intro markedWire x i j hi hj
  apply M.unique x i j
  · obtain ⟨q,a,b,ring,marked⟩ := hi
    exact raw_opposite cubic no4 no8 p f flag ports q a b ring marked
  · obtain ⟨q,a,b,ring,marked⟩ := hj
    exact raw_opposite cubic no4 no8 p f flag ports q a b ring marked

end


section

open Erdos64TriangleRouting Erdos64MixedNetwork Erdos64PentagonPolygons Erdos64PentagonMatching

theorem Erdos64PentagonCertificate.step2h1 : Erdos64PentagonCertificate.R2.H1 := by
  intro V Q G _ _ cubic no4 no8 no16 p f s cover apart ps ds tri U enough
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  have room (T : Triangle L) : Room U T := by
    obtain ⟨q,a,b,vertices,raw⟩ := to_raw cubic no4 no8 p f flag ports T
    obtain ⟨i,j,ne,fi,fj⟩ := enough q a b raw
    exact ⟨T.q i,⟨i,rfl⟩,T.q j,⟨j,rfl⟩,T.q.injective.ne ne,vertices i ▸ fi,vertices j ▸ fj⟩
  obtain ⟨A,free,hits⟩ := triangle_mask cubic no4 no8 no16 U room
  refine ⟨fun x i => A.deleted (x,i),fun x i h => ⟨(flag x).mp (A.pent _ h),free x i h⟩,A.unique,?_⟩
  intro q a b raw
  obtain ⟨T,eq,labels⟩ := of_raw cubic no4 no8 p f flag ports q a b raw
  obtain ⟨i,hi⟩ := hits T
  exact ⟨i,by rwa [eq,labels] at hi⟩

end


section

open Erdos64RbbPacking Erdos64TriangleRouting Erdos64MixedNetwork

theorem Erdos64PentagonCertificate.step3h1 : Erdos64PentagonCertificate.R3.H1 := by
  intro V Q G _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds R S F x i h
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  have physical (z : Q) (j : Fin 5) (m : S z j) : TriangleWire L z j := by
    obtain ⟨q,a,b,w,mark⟩ := m
    exact raw_triangle_wire cubic no4 no8 p f flag ports q a b w mark
  let M := triangleWireMask (L:=L) cubic no4 no8 no16 no32
  have m := physical x i h
  refine ⟨(flag x).mp (M.pent (x,i) m),fun j hj => M.unique x i j m (physical x j hj),?_,?_⟩
  · rintro j ⟨q,a,b,w,e⟩
    exact avoids_opposite cubic no4 no8 no16 no32 m (raw_five cubic no4 no8 p f flag ports q a b w e)
  · intro q a b w k eq
    obtain ⟨T,vertices,_⟩ := of_raw cubic no4 no8 p f flag ports q a b (raw_ordinary p f q a b w)
    exact avoids_triangle cubic no4 no8 no16 T k i ((vertices k).trans eq ▸ m)

end


section

open Erdos64LongRings

theorem Erdos64PentagonCertificate.step4h1 : Erdos64PentagonCertificate.R4.H1 := by
  intro V Q G _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds R T d z i j h k
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  exact marked_at_dyad cubic no4 no8 p f flag ports no16 no32 d z i j h k

end


section

open Erdos64LongRings

theorem Erdos64PentagonCertificate.step4h2 : Erdos64PentagonCertificate.R4.H2 := by
  intro V Q G _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds R T d e z i j diff h k
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  exact raw_disjoint cubic no16 no32 p f flag ports d e z i j diff h k

end


section

open Erdos64LongRings

theorem Erdos64PentagonCertificate.step4h3 : Erdos64PentagonCertificate.R4.H3 := by
  intro V Q G _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds R S T d z i j h k
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  exact raw_avoids_small cubic no4 no8 no16 no32 p f flag ports d z i j h k

end


theorem Erdos64PentagonCertificate.step4h4 : Erdos64PentagonCertificate.R4.H4 := by
  intro V Q G _ _ cubic no4 no8 no16 no32 p f s cover apart ps ds
  obtain ⟨L,flag,ports,_⟩ := Erdos64LabeledLayout.read p f s cover apart ps ds
  exact Erdos64TriangleRoom.raw_room cubic no4 no8 no16 no32 p f flag ports


namespace Erdos64PentagonCovered
open SimpleGraph Erdos64PentagonCertificate

private theorem finite_zero {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] (cubic : ∀ x, G.degree x = 3)
    (cover : ∀ x, ∃ c : (cycleGraph 5).Copy G, x ∈ Set.range c) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  classical
  by_contra avoid
  obtain ⟨Q, fq, nq, pent, port, piece, layout, miss⟩ :=
    step0h1 _ G inferInstance cubic cover avoid
  let _ : Finite Q := fq
  let _ : Nonempty Q := nq
  have matchings : Erdos64PentagonCertificate.R0.H2 := Erdos64PentagonCertificate.R1.main step1h1
    (Erdos64PentagonCertificate.R2.main step2h1 (Erdos64PentagonCertificate.R3.main step3h1 (Erdos64PentagonCertificate.R4.main step4h1 step4h2 step4h3 step4h4)))
  exact miss (matchings _ Q G cubic (fun h => avoid ⟨2, by decide, h⟩)
    (fun h => avoid ⟨3, by decide, h⟩) (fun h => avoid ⟨4, by decide, h⟩)
    (fun h => avoid ⟨5, by decide, h⟩) pent port piece layout)

/-- Every finite nonempty cubic simple graph in which every vertex lies on a pentagon
contains a simple cycle whose length is a power of two with exponent at least two. -/
theorem power_of_two_cycle {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] (cubic : ∀ x, G.degree x = 3)
    (cover : ∀ x, ∃ c : (cycleGraph 5).Copy G, x ∈ Set.range c) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  classical
  let e := Fintype.equivFin V
  let H := G.map e
  let I : G ≃g H := SimpleGraph.Iso.map e G
  let _ : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.choice (inferInstance : Nonempty V))⟩
  have hcub (i : Fin (Fintype.card V)) : H.degree i = 3 := by
    obtain ⟨x, rfl⟩ := I.surjective i
    exact (I.degree_eq x).trans (cubic x)
  have hc (i : Fin (Fintype.card V)) : ∃ c : (cycleGraph 5).Copy H, i ∈ Set.range c := by
    obtain ⟨x, rfl⟩ := I.surjective i
    obtain ⟨c, j, hj⟩ := cover x
    exact ⟨I.toCopy.comp c, j, congrArg I hj⟩
  obtain ⟨k, hk, h⟩ := finite_zero H hcub hc
  exact ⟨k, hk, (SimpleGraph.isContained_congr_right I).mpr h⟩

end Erdos64PentagonCovered



theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2.H3 := by
  intro n G _ _ cubic _ _ _ _ _ _ _ large cover _
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, hk, cy⟩ := Erdos64PentagonCovered.power_of_two_cycle G cubic cover
  have enough : 2 < 2 ^ k := lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v, w, hw, length⟩ := (SimpleGraph.cycleGraph_isContained_iff enough).mp cy
  exact ⟨k, v, w, hk, hw, length⟩
