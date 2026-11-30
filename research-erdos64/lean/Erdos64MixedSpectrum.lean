import Mathlib

/-! A first-return spectrum for an arbitrary mixture of pentagons and theta(2,3,3)
pieces. Only pentagons advance the period-four clock. -/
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
