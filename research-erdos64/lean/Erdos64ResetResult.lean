import Erdos64ResetRegions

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
