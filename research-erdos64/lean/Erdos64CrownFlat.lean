import Erdos64CrownMatching
import Erdos64LabeledLayout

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
