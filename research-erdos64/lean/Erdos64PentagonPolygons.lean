import Erdos64OrdinaryJunction

/-! Quotient pentagon cycles with their canonical ports and actual cycle lifts. -/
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
