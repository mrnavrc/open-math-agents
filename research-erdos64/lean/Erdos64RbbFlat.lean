import Erdos64RbbMask
import Erdos64TriangleFlat
import Erdos64CrownFlat

namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64TriangleRouting
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
def label (pent : Bool) (a b : Fin 5) : Fin 3 := if pent then (if b-a=1 ∨ b-a=4 then 0 else 1) else 2
def Word (G : SimpleGraph V) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5) (w : Fin n → Fin 3) :=
  ∀ i,label (p (q i)) (a i) (b i)=w i ∧ a i≠b i ∧ (p (q i)=false → a i=0 ∨ b i=0) ∧
    G.Adj (f (q i) (b i)) (f (q (i+1)) (a (i+1)))

private theorem distant_label {p : Bool} {a b : Fin 5} (h : label p a b=1) :
    p=true ∧ pentKind a b=.distant := by
  cases p <;> simp only [label,Bool.false_eq_true,if_false,if_true] at h
  · contradiction
  · refine ⟨rfl,?_⟩;unfold pentKind;split_ifs with near
    · rw [if_pos near] at h;contradiction
    · rfl

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

include cubic no4 no8 flag ports in
theorem raw_triangle_wire (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) (w : Word G p f q a b ![2,1,1])
    {x : Q} {j : Fin 5} (marked : q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j) : TriangleWire L x j := by
  have lab0 : label (p (q 0)) (a 0) (b 0)=2 := (w 0).1
  have pd : p (q 0)=false := by
    cases e : p (q 0)
    · rfl
    · simp [label,e] at lab0;split at lab0 <;> contradiction
  have d : ¬(L.tile (q 0)).isPent := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
  have xh := distant_label (show label (p (q 1)) (a 1) (b 1)=1 from (w 1).1)
  have yh := distant_label (show label (p (q 2)) (a 2) (b 2)=1 from (w 2).1)
  let X : P L := ⟨q 1,(flag _).mpr xh.1⟩
  let Y : P L := ⟨q 2,(flag _).mpr yh.1⟩
  have wire (i : Fin 3) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    refine ⟨q.injective.ne (by simp),?_⟩
    change G.Adj ((L.tile _).point _) ((L.tile _).point _)
    rw [ports,ports];exact (w i).2.2.2
  have xy : L.Wired (X.1,b 1) (Y.1,a 2) := wire 1
  have dx : L.Wired (q 0,b 0) (X.1,a 1) := wire 0
  have yd : L.Wired (Y.1,b 2) (q 0,a 0) := wire 2
  have adj : L.J.Adj X Y := ⟨_,_,xy⟩
  have out : portTo L X Y=b 1 := port_exact L cubic no4 no8 xy
  have inn : portTo L Y X=a 2 := port_exact L cubic no4 no8 (L.wired_symm xy)
  have fx : pentKind (a 1) (portTo L X Y)=.distant := out ▸ xh.2
  have fy : pentKind (portTo L Y X) (b 2)=.distant := inn ▸ yh.2
  have packed : ∃ C : Corner L,C.paired X Y := by
    rcases (w 0).2.2.1 pd with h|h
    · rw [h] at yd
      let C : Corner L := ⟨q 0,d,Y,X,adj.symm,b 2,a 1,b 0,fun e => (w 0).2.1 (h.trans e.symm),
        L.wired_symm yd,L.wired_symm dx,(kind_symm _ _).trans fy,(kind_symm _ _).trans fx⟩
      exact ⟨C,.inr ⟨rfl,rfl⟩⟩
    · rw [h] at dx
      let C : Corner L := ⟨q 0,d,X,Y,adj,a 1,b 2,a 0,fun e => (w 0).2.1 (e.trans h.symm),dx,yd,fx,fy⟩
      exact ⟨C,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨C,h⟩ := packed
  rcases marked with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨C,X,Y,h,rfl,out⟩
  · have rev : C.paired Y X := by
      rcases h with ⟨a,b⟩|⟨a,b⟩;exact .inr ⟨b,a⟩;exact .inl ⟨b,a⟩
    exact ⟨C,Y,X,rev,rfl,inn⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem raw_ordinary (q : Fin 3 ↪ Q) (a b : Fin 3 → Fin 5) (w : Word G p f q a b ![0,0,0]) : Raw G p f q a b := by
  intro i
  have h := (w i).1
  rw [(by decide : ∀ i : Fin 3,(![0,0,0] : Fin 3 → Fin 3) i=0) i] at h
  have pn : p (q i)=true := by cases e : p (q i);simp [label,e] at h;rfl
  refine ⟨pn,(w i).2.1,?_,(w i).2.2.2⟩
  by_contra far;simp [label,pn,far] at h

include cubic no4 no8 flag ports in
theorem raw_five (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![1,0,0,0,0])
    {x : Q} {j : Fin 5} (mark : q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j) : OppositeWire (L:=L) x j := by
  apply raw_opposite cubic no4 no8 p f flag ports q a b _ mark
  intro i
  have h := (w i).1
  have normal := (by decide : ∀ i : Fin 5,(![1,0,0,0,0] : Fin 5 → Fin 3) i=if i=0 then 1 else 0) i
  rw [normal] at h
  have pn : p (q i)=true := by
    cases e : p (q i)
    · simp only [label,e,Bool.false_eq_true,if_false] at h;split at h <;> contradiction
    · rfl
  refine ⟨pn,(w i).2.1,(w i).2.2.2,?_⟩
  simp only [label,pn,if_true] at h
  by_cases z : i=0 <;> by_cases k : b i-a i=1 ∨ b i-a i=4 <;> simp_all
end Erdos64RbbPacking
