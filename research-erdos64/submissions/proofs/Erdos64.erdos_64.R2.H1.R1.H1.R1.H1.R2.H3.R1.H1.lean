import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1
import Mathlib

/-! A square-free graph with two vertices of degree at least three has
order at least six if deleting the endpoints of each edge leaves an edge. -/
namespace Erdos64PentagonNeighbors
open SimpleGraph Finset

theorem six {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (square : ∀ {a b s t : V}, a≠b → H.Adj a s → H.Adj b s →
      H.Adj a t → H.Adj b t → s=t)
    (escape : ∀ x y,H.Adj x y → ∃ u v,H.Adj u v ∧ u≠x ∧ u≠y ∧ v≠x ∧ v≠y)
    {x y : V} (ne : x≠y) (hx : 3 ≤ H.degree x) (hy : 3 ≤ H.degree y) :
    6 ≤ Fintype.card V := by
  classical
  by_contra! small
  let A := H.neighborFinset x
  let B := H.neighborFinset y
  have ac : 3 ≤ A.card := by simpa [A] using hx
  have bc : 3 ≤ B.card := by simpa [B] using hy
  have inter : (A∩B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    simp [A,B,H.mem_neighborFinset] at hs ht
    exact square ne hs.1 hs.2 ht.1 ht.2
  have total := Finset.card_union_add_card_inter A B
  have all : A∪B=univ := Finset.eq_univ_of_card _ (by have := Finset.card_le_univ (A∪B);omega)
  have cov (v) : H.Adj x v ∨ H.Adj y v := by
    have h : v∈A∪B := all ▸ Finset.mem_univ v
    simpa [A,B,H.mem_neighborFinset] using h
  have xy : H.Adj x y := ((cov x).resolve_left ((fun h : H.Adj x x => h.ne rfl))).symm
  obtain ⟨u,v,uv,ux,uy,vx,vy⟩ := escape x y xy
  have either (z : V) (zu : z≠u) (zv : z≠v) (degree : 3 ≤ H.degree z) :
      H.Adj z u ∨ H.Adj z v := by
    by_contra! denied
    have apart : Disjoint (H.neighborFinset z) ({z,u,v} : Finset V) := by
      apply Finset.disjoint_left.mpr
      intro t ht mem
      rw [H.mem_neighborFinset] at ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl
      exacts [ht.ne rfl,denied.1 ht,denied.2 ht]
    have h := Finset.card_le_univ (H.neighborFinset z ∪ {z,u,v})
    rw [Finset.card_union_of_disjoint apart] at h
    simp [zu,zv,uv.ne] at h
    omega
  have xv := either x ux.symm vx.symm hx
  have yv := either y uy.symm vy.symm hy
  have first : ¬(H.Adj x u ∧ H.Adj y v) :=
    fun e => uy (square vx.symm e.1 uv.symm xy e.2.symm)
  have second : ¬(H.Adj x v ∧ H.Adj y u) :=
    fun e => vy (square ux.symm e.1 uv xy e.2.symm)
  have cu := cov u
  have cv := cov v
  tauto

end Erdos64PentagonNeighbors

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H3_R1.H1 := by
  intro P _ H _ square escape high
  obtain ⟨x,y,ne,hx,hy⟩ := high
  exact Erdos64PentagonNeighbors.six H square escape ne hx hy
