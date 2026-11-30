import Erdos64TriangleRouting
import Erdos64LabeledLayout

/-! Read and write the triangle with the exact port labels used by the reduction. -/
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
