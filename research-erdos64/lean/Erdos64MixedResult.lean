import Erdos64MixedEscape

namespace Erdos64MixedNetwork
open SimpleGraph Function Erdos64MixedPartition
variable {V : Type} {G : SimpleGraph V}

/-- The graph of isolated pentagons in a pentagon-covered cubic counterexample
is square-free, has two branching vertices, and retains an edge on deleting
the endpoints of any one edge. Its vertices label distinct pentagons of G. -/
theorem counterexample_structure (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (nonempty : Nonempty V) (cubic : ∀ v,G.degree v=3)
    (cover : ∀ v,∃ c : (cycleGraph 5).Copy G,v∈Set.range c)
    (avoid : ¬∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ (P : Type) (_ : Fintype P) (H : SimpleGraph P) (_ : DecidableRel H.Adj),
      (∀ {a b s t : P},a≠b → H.Adj a s → H.Adj b s → H.Adj a t → H.Adj b t → s=t) ∧
      (∀ x y,H.Adj x y → ∃ u v,H.Adj u v ∧ u≠x ∧ u≠y ∧ v≠x ∧ v≠y) ∧
      (∃ x y,x≠y ∧ 3 ≤ H.degree x ∧ 3 ≤ H.degree y) ∧
      ∃ c : P → (cycleGraph 5).Copy G,Injective (fun i => Set.range (c i)) ∧ ∀ i,Isolated (c i) := by
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  have no16 : ¬cycleGraph 16 ⊑ G := fun h => avoid ⟨4,by decide,h⟩
  obtain ⟨Q,fq,⟨L⟩⟩ := layout_exists G (fun x => (cubic x).le) no4 no8 cover
  obtain ⟨v⟩ := nonempty
  obtain ⟨q,_⟩ := L.cover v
  let _ : Nonempty Q := ⟨q⟩
  exact ⟨_,inferInstance,L.J,inferInstance,L.J_square cubic no8 no16,L.escape cubic avoid,
    L.two_high cubic avoid,L.labels⟩

/-- A nonempty finite cubic graph covered by pentagons contains a cycle of
power-of-two length unless it has six distinct isolated pentagons. -/
theorem six_isolated_or_cycle (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (nonempty : Nonempty V) (cubic : ∀ v,G.degree v=3)
    (cover : ∀ v,∃ c : (cycleGraph 5).Copy G,v∈Set.range c) :
    (∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨
    ∃ c : Fin 6 → (cycleGraph 5).Copy G,Injective (fun i => Set.range (c i)) ∧ ∀ i,Isolated (c i) := by
  classical
  by_cases done : ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G
  · exact Or.inl done
  right
  obtain ⟨P,fp,H,adj,square,escape,⟨x,y,xy,hx,hy⟩,c,inj,iso⟩ :=
    counterexample_structure G nonempty cubic cover done
  have bound := Erdos64PentagonNeighbors.six H square escape xy hx hy
  let f : Fin 6 ↪ P := (Fin.castLEEmb bound).trans (Fintype.equivFin P).symm.toEmbedding
  exact ⟨fun i => c (f i),inj.comp f.injective,fun i => iso (f i)⟩

end Erdos64MixedNetwork
