import Erdos64MixedQuotient

/-! Choose the exits used in the first-return argument. -/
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

/-- At a low-degree pentagon, the incoming pentagon and the two candidate
exits would give three distinct pentagon neighbors if both exits stayed. -/
theorem Layout.low_select_kind [Fintype {q // (L.tile q).isPent}] [DecidableRel L.J.Adj] {q : Q} (pq : (L.tile q).isPent)
    (i : Fin 5) (far : Bool) (incoming : (L.tile (L.dest q i)).isPent) (low : L.J.degree ⟨q,pq⟩≤2) :
    ∃ j,i≠j ∧ pentKind i j=pentTurn far ∧ ¬(L.tile (L.dest q j)).isPent := by
  classical
  obtain ⟨j,k,ij,ik,jk,hj,hk⟩ := choices i far
  by_cases pj : (L.tile (L.dest q j)).isPent
  · refine ⟨k,ik,hk,?_⟩
    intro pk
    let v : {q // (L.tile q).isPent} := ⟨q,pq⟩
    let u : {q // (L.tile q).isPent} := ⟨_,incoming⟩
    let x : {q // (L.tile q).isPent} := ⟨_,pj⟩
    let y : {q // (L.tile q).isPent} := ⟨_,pk⟩
    have ux : u≠x := fun e => ij (L.same_pent_dest cubic no4 no8 pq incoming (congrArg Subtype.val e))
    have uy : u≠y := fun e => ik (L.same_pent_dest cubic no4 no8 pq incoming (congrArg Subtype.val e))
    have xy : x≠y := fun e => jk (L.same_pent_dest cubic no4 no8 pq pj (congrArg Subtype.val e))
    have hx (s : Fin 5) (p : (L.tile (L.dest q s)).isPent) : L.J.Adj v ⟨L.dest q s,p⟩ :=
      L.joins_dest (L.pent_cross cubic no4 pq s)
    have sub : ({u,x,y} : Finset _) ⊆ L.J.neighborFinset v := by
      simpa [Finset.insert_subset_iff,L.J.mem_neighborFinset] using And.intro (hx i incoming) (And.intro (hx j pj) (hx k pk))
    have h := Finset.card_le_card sub
    simp only [Finset.card_insert_of_notMem (by simp [ux,uy] : u∉({x,y} : Finset _)),
      Finset.card_insert_of_notMem (by simp [xy] : x∉({y} : Finset _)),Finset.card_singleton,
      L.J.card_neighborFinset_eq_degree] at h
    change L.J.degree v≤2 at low
    exact (by omega : False)
  · exact ⟨j,ij,hj,pj⟩
end

end Erdos64MixedNetwork
