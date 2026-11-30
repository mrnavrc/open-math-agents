import Erdos64LongRings

/-! A theta piece cannot occur in both exceptional mixed ring families. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64MixedSpectrum
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

namespace Long
variable (S : Corner L) (C : Long L S.d S.x S.u) [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ z,G.degree z=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G)

include cubic no4 no8 in
/-- Joining disjoint short and long tails leaves three adjacent pentagon turns,
one distant turn, one unrestricted pentagon, and an unrestricted theta. -/
theorem corner_detour (outside : S.y∉[C.u,C.v,C.w]) : cycleGraph 16 ⊑ G := by
  let l := [S.d,S.y.1,S.x.1,C.u.1,C.v.1,C.w.1]
  have miss (p : P L) : S.d≠p.1 := fun e => S.dyad (e ▸ p.2)
  have short := S.link.ne
  have long := C.distinct
  have nd : l.Nodup := by
    simp only [List.mem_cons] at outside
    simp only [List.nodup_cons,List.mem_cons] at long
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,Subtype.val_inj,miss,not_or]
    grind
  let q : Fin 6 ↪ Q := ⟨l.get,nd.injective_get⟩
  let a : Fin 6 → Fin 5 := ![C.h,S.v,portTo L S.x S.y,portTo L C.u S.x,portTo L C.v C.u,portTo L C.w C.v]
  let b : Fin 6 → Fin 5 := ![S.h,portTo L S.y S.x,portTo L S.x C.u,portTo L C.u C.v,portTo L C.v C.w,C.t]
  have wire (i : Fin 6) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    exacts [L.wired_symm S.last,port_wire L cubic no4 no8 S.link.symm,port_wire L cubic no4 no8 C.xu,
      port_wire L cubic no4 no8 C.uv,port_wire L cubic no4 no8 C.vw,C.last]
  have ne := compatible_ports cubic q a b wire (by decide)
  let c := shape (numbering C.h) (numbering S.h)
  let z := pentKind (a 2) (b 2)
  have pair : ∃ t m n,c.cost t ∧ Turn.distant.cost m ∧ z.cost n ∧ t+m+n=10 := by
    by_cases ordinary : z=.adjacent
    · obtain ⟨t,ht,u,hu⟩ : ∃ t,c.cost t ∧ ∃ u,Turn.distant.cost u ∧ t+u=8 := by
        rcases Erdos64MixedLocal.closing_four_five c with h|h
        exacts [⟨4,h,4,.inr rfl,rfl⟩,⟨5,h,3,.inl rfl,rfl⟩]
      obtain ⟨du,total⟩ := hu
      exact ⟨t,u,2,ht,du,ordinary ▸ (show Turn.adjacent.cost 2 from .inl rfl),by omega⟩
    · have far : z=.distant := by unfold z pentKind at ordinary ⊢;split <;> simp_all
      rw [far];cases c
      exacts [⟨3,3,4,by simp [ClosingDyad.cost],.inl rfl,.inr rfl,rfl⟩,
        ⟨2,4,4,by simp [ClosingDyad.cost],.inr rfl,.inr rfl,rfl⟩,
        ⟨3,3,4,by simp [ClosingDyad.cost],.inl rfl,.inr rfl,rfl⟩,
        ⟨4,3,3,by simp [ClosingDyad.cost],.inl rfl,.inl rfl,rfl⟩]
  obtain ⟨t,m,n,ht,hm,hn,total⟩ := pair
  have fy : pentKind (a 1) (b 1)=.distant := (kind_symm _ _).trans S.farY
  have ord (i : Fin 6) (p : (L.tile (q i)).isPent) (e : pentKind (a i) (b i)=.adjacent) :
      (L.tile (q i)).Path (a i) (b i) 2 := (L.tile _).pent_paths p (ne i) (e ▸ (show Turn.adjacent.cost 2 from .inl rfl))
  apply (L.ring q a b wire).lift ![t,m,n,2,2,2] _ _ (by decide)
  · intro i;fin_cases i
    exacts [(L.tile S.d).dyad_paths S.dyad (ne 0) ht,(L.tile S.y.1).pent_paths S.y.2 (ne 1) (fy ▸ hm),
      (L.tile S.x.1).pent_paths S.x.2 (ne 2) hn,ord 3 C.u.2 C.au,ord 4 C.v.2 C.av,ord 5 C.w.2 C.aw]
  · simp [Fin.sum_univ_succ];omega

include C cubic no4 no8 no16 in
theorem avoids_corner_at_dyad : False := by
  have sc : S.x≠C.u ∧ S.x≠C.v ∧ S.x≠C.w ∧ C.u≠C.v ∧ C.u≠C.w ∧ C.v≠C.w := by
    simpa only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,and_assoc] using C.distinct
  have yu : S.y≠C.u := by
    intro e
    have far := S.farX;rw [e,C.ax] at far;contradiction
  have yv : S.y≠C.v := by
    intro eq
    have e : L.Wired (S.d,S.h) (C.v.1,S.v) := by rw [←eq];exact L.wired_symm S.last
    exact (theta_triangle cubic no4 no8 S.dyad C.v C.w C.vw e C.last C.aw).elim no8 no16
  have yw : S.y≠C.w := by
    intro eq
    have edge : L.J.Adj S.x C.w := eq ▸ S.link
    exact sc.2.2.2.2.1 (square_free L cubic no8 no16 sc.2.1 C.xu C.uv.symm edge C.vw)
  exact no16 (C.corner_detour S cubic no4 no8 (by simp [yu,yv,yw]))

/-- Any two physical wires leaving the midpoint agree in both labels, so the
same-theta exclusion applies before choosing a common orientation. -/
theorem no_corner {d : Q} {x : P L} {r : Fin 5}
    (T : Long L d x r) (S : Corner L) (cubic : ∀ v,G.degree v=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (start : L.Wired (d,0) (x.1,r)) (same : d=S.d) : False := by
  subst d
  have pair := L.wired_unique cubic start S.first
  obtain rfl : x=S.x := Subtype.ext (congrArg Prod.fst pair)
  obtain rfl : r=S.u := congrArg Prod.snd pair
  exact T.avoids_corner_at_dyad S cubic no4 no8 no16

end Long
end Erdos64LongRings
