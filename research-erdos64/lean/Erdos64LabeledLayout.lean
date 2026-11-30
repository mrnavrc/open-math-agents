import Erdos64PentagonPolygons

/-! Read a partition given by the reduction's raw labels as a graph layout,
retaining the supplied port coordinates. -/
namespace Erdos64LabeledLayout
open SimpleGraph Function Erdos64MixedNetwork Erdos64DyadFactor Erdos64DyadFactor.Node
variable {Q V : Type*} {G : SimpleGraph V}

private def thetaPoint (u v : V) (f : Fin 5 ↪ V) : Node → V
  | .pole false => u
  | .pole true => v
  | .mid => f 0
  | .side false false => f 1
  | .side false true => f 2
  | .side true false => f 3
  | .side true true => f 4

private theorem theta_piece (f : Fin 5 ↪ V) (u v : V) (uv : u≠v)
    (hu : u∉Set.range f) (hv : v∉Set.range f)
    (u0 : G.Adj u (f 0)) (v0 : G.Adj v (f 0))
    (u1 : G.Adj u (f 1)) (e12 : G.Adj (f 1) (f 2)) (v2 : G.Adj (f 2) v)
    (u3 : G.Adj u (f 3)) (e34 : G.Adj (f 3) (f 4)) (v4 : G.Adj (f 4) v) :
    ∃ T : Tile G, ¬T.isPent ∧ (∀ i,T.point i=f i) ∧ T.carrier=insert u (insert v (Set.range f)) := by
  let g := thetaPoint u v f
  have en (i : Fin 5) : g (port (numbering i))=f i := by fin_cases i <;> rfl
  have classify (n : Node) : n=pole false ∨ n=pole true ∨ ∃ i : Fin 5,n=port (numbering i) := by
    cases n with
    | mid => exact .inr (.inr ⟨0,rfl⟩)
    | pole b => cases b <;> simp
    | side w b => exact .inr (.inr ⟨portIndex (some (w,b)),by cases w <;> cases b <;> rfl⟩)
  have au (i : Fin 5) : u≠f i := fun e => hu ⟨i,e.symm⟩
  have av (i : Fin 5) : v≠f i := fun e => hv ⟨i,e.symm⟩
  let e : Node ↪ V := ⟨g,by
    intro x y eq
    rcases classify x with rfl|rfl|⟨i,rfl⟩ <;> rcases classify y with rfl|rfl|⟨j,rfl⟩
    · rfl
    · exact (uv eq).elim
    · rw [en] at eq;exact (au _ eq).elim
    · exact (uv eq.symm).elim
    · rfl
    · rw [en] at eq;exact (av _ eq).elim
    · rw [en] at eq;exact (au _ eq.symm).elim
    · rw [en] at eq;exact (av _ eq.symm).elim
    · rw [en,en] at eq;rw [f.injective eq]⟩
  have midEdge (b : Bool) : G.Adj (e (pole b)) (e mid) := by cases b;exacts [u0,v0]
  have tip (w b : Bool) : G.Adj (e (pole b)) (e (side w b)) := by
    cases w <;> cases b;exacts [u1,v2.symm,u3,v4.symm]
  have arm (w i j : Bool) (diff : i≠j) : G.Adj (e (side w i)) (e (side w j)) := by
    cases i <;> cases j <;> try contradiction
    · cases w;exacts [e12,e34]
    · cases w;exacts [e12.symm,e34.symm]
  let T : Tile G := .theta e (by
    intro x y h;cases x <;> cases y <;> simp only [Edge] at h <;> try contradiction
    · exact (midEdge _).symm
    · exact midEdge _
    · cases h;exact tip _ _
    · cases h;exact (tip _ _).symm
    · obtain ⟨rfl,d⟩ := h;exact arm _ _ _ d)
  refine ⟨T,by exact id,en,?_⟩
  ext x;constructor
  · rintro ⟨n,rfl⟩;rcases classify n with rfl|rfl|⟨i,rfl⟩
    exacts [.inl rfl,.inr (.inl rfl),.inr (.inr ⟨i,(en i).symm⟩)]
  · rintro (rfl|rfl|⟨i,rfl⟩);exacts [⟨pole false,rfl⟩,⟨pole true,rfl⟩,⟨_,en i⟩]

/-- The two layout presentations agree on which pieces are pentagons and
on the physical vertex at every labeled port. -/
theorem read (p : Q → Bool) (f : Q → Fin 5 ↪ V) (s : Q → Set V)
    (cover : ∀ x,∃ q,x∈s q) (apart : ∀ q r,q≠r → Disjoint (s q) (s r))
    (ps : ∀ q,p q=true → ∃ c : (cycleGraph 5).Copy G,(∀ i,c i=f q i) ∧ s q=Set.range c ∧
        ∀ d : (cycleGraph 5).Copy G,Set.range d≠Set.range c → Disjoint (Set.range c) (Set.range d))
    (ds : ∀ q,p q=false → ∃ u v,u≠v ∧ u∉Set.range (f q) ∧ v∉Set.range (f q) ∧
        s q=insert u (insert v (Set.range (f q))) ∧ G.Adj u (f q 0) ∧ G.Adj v (f q 0) ∧
        G.Adj u (f q 1) ∧ G.Adj (f q 1) (f q 2) ∧ G.Adj (f q 2) v ∧
        G.Adj u (f q 3) ∧ G.Adj (f q 3) (f q 4) ∧ G.Adj (f q 4) v) :
    ∃ L : Layout Q G, (∀ q,(L.tile q).isPent ↔ p q=true) ∧
      (∀ q i,(L.tile q).point i=f q i) ∧ ∀ q,(L.tile q).carrier=s q := by
  classical
  have pieces (q : Q) : ∃ T : Tile G,(T.isPent ↔ p q=true) ∧ (∀ i,T.point i=f q i) ∧ T.carrier=s q := by
    cases e : p q with
    | true => obtain ⟨c,atPort,carrier,iso⟩ := ps q e
              exact ⟨.pent c iso,by simp [Tile.isPent],atPort,carrier.symm⟩
    | false => obtain ⟨u,v,ne,hu,hv,carrier,a,b,c,d,e',f',g,h⟩ := ds q e
               obtain ⟨T,nt,ports,eq⟩ := theta_piece _ u v ne hu hv a b c d e' f' g h
               exact ⟨T,by simp [nt],ports,eq.trans carrier.symm⟩
  choose T flag ports eq using pieces
  let L : Layout Q G := ⟨T,fun q r d => by rw [eq,eq];exact apart q r d,by
    intro x;obtain ⟨q,h⟩ := cover x;exact ⟨q,by rw [eq];exact h⟩⟩
  exact ⟨L,flag,ports,eq⟩
end Erdos64LabeledLayout
