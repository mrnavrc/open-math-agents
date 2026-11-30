import Erdos64PentagonMatching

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
