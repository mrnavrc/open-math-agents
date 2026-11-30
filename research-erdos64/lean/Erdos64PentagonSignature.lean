import Erdos64FourPaths
import Erdos64HealthyPacking

/-! Exact pentagon counts at a bipartizing edge in the near-spanning case. -/
namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function Erdos64FourPaths

theorem thirty_two_or_signature {V Q : Type*} [Fintype V] [Nonempty V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (f : Q × Fin 6 ↪ V)
    (ring : ∀ q i, G.Adj (f (q,i)) (f (q,i+1))) (s t : V)
    (floor : ∀ v, 2≤G.degree v) (ordinary : ∀ v, v≠s → v≠t → 3≤G.degree v)
    (b : Bool) (small : (univ.filter (fun v => c v=b)).card<32)
    (covers : (univ.filter (fun v => c v=b)).card≤3*Fintype.card Q+1)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G ∨ Signature G s t := by
  rcases thirty_two_or_local_defects G c f ring floor b small covers no4 no8 no16 with cycle|pat
  · exact .inl cycle
  · exact .inr (terminal_signature c no4 no8 f ring ordinary pat)

theorem dyadic_or_pentagon_signature {V Q : Type*} [Fintype V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (st : G.Adj s t)
    (c : (G.deleteEdges {s(s,t)}).Coloring Bool) (f : Q × Fin 6 ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (f (q,i)) (f (q,i+1)))
    (degree : ∀ v, 3≤G.degree v) (b : Bool)
    (near : (univ.filter (fun v => c v=b)).card≤3*Fintype.card Q+1) :
    (∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) ∨
    Signature (G.deleteEdges {s(s,t)}) s t := by
  classical
  let J := G.deleteEdges {s(s,t)}
  have incl : J ≤ G := G.deleteEdges_le _
  have : Nonempty V := ⟨s⟩
  by_cases bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G
  · by_cases same : c s=c t
    · have badJ : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ J := by
        rintro ⟨k,hk,cy⟩; exact bad ⟨k,hk,cy.trans ⟨Copy.ofLE _ _ incl⟩⟩
      let C : J.Coloring (Fin 2) := J.recolorOfEquiv finTwoEquiv.symm c
      have col : C s=C t := congrArg finTwoEquiv.symm same
      have kept (q : Q) (i : Fin 6) : J.Adj (f (q,i)) (f (q,i+1)) :=
        Defects.surviving_hexagon G s t C col ((ring q).trans f) (rings q) i
      obtain ⟨ds,dt,elsewhere⟩ := OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.singleEdgeDegrees G st
      have ordinary (v : V) (vs : v≠s) (vt : v≠t) : 3≤J.degree v := by
        rw [show J.degree v=G.degree v from elsewhere v vs vt]; exact degree v
      have floor (v : V) : 2≤J.degree v := by
        by_cases vs : v=s
        · subst v; change J.degree s+1=G.degree s at ds; have := degree s; omega
        by_cases vt : v=t
        · subst v; change J.degree t+1=G.degree t at dt; have := degree t; omega
        exact (by decide : 2≤3).trans (ordinary v vs vt)
      rcases part_or_local_defects J c f kept floor badJ b with high|patterns
      · omega
      · have no4 : ¬cycleGraph 4 ⊑ J := fun h => badJ ⟨2,by decide,h⟩
        have no8 : ¬cycleGraph 8 ⊑ J := fun h => badJ ⟨3,by decide,h⟩
        exact .inr (terminal_signature c no4 no8 f kept ordinary patterns)
    · have valid {v w : V} (edge : G.Adj v w) : c v≠c w := by
        by_cases key : s(v,w)=s(s,t)
        · rcases Sym2.eq_iff.mp key with h|h
          · simpa only [h.1,h.2] using same
          · simpa only [h.1,h.2] using Ne.symm same
        · exact c.valid (deleteEdges_adj.mpr ⟨edge,key⟩)
      let D : G.Coloring Bool := Coloring.mk c (fun edge => valid edge)
      have large := part_lower_bound G D f rings s (fun q i _ => degree _) (fun v => (by decide : 2≤3).trans (degree v)) bad b
      change 3*Fintype.card Q+2 ≤ (univ.filter (fun v => c v=b)).card at large
      omega
  · exact .inl (Classical.not_not.mp bad)

end Erdos64HexagonFactor.Packing
