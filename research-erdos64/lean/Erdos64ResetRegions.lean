import Erdos64ResetMotif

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
