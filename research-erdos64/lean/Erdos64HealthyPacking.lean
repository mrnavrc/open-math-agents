import Erdos64HexagonFactor
import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2

/-! Bounds on the size of a bipartition class from disjoint hexagons whose
vertices have degree at least three with one possible exception. The
uncovered vertices only need degree two. -/
namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.HexagonNeighborhood

/-- Each ring contributes at least three vertices of a fixed color, in
addition to the uncovered vertices of that color. -/
private theorem count_part {V Q S : Type*} [Fintype V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) (c : G.Coloring Bool) (f : Q × Fin 6 ↪ V)
    (ring : ∀ q i, G.Adj (f (q,i)) (f (q,i+1))) (e : Sites Q S ≃ V)
    (coords : ∀ z, e (.inl z)=f z) (b : Bool) (M : Finset S)
    (same : ∀ s ∈ M, c (e (.inr s))=b) (points : 2 ≤ M.card) :
    3*Fintype.card Q+2 ≤ (univ.filter (fun v => c v=b)).card := by
  classical
  let A := univ.filter (fun v : V => c v=b)
  let P (q : Q) := univ.filter (fun i : Fin 6 => c (f (q,i))=b)
  have ports (q : Q) : ∃ g : Fin 3 ↪ Fin 6, ∀ j, g j ∈ P q := by
    let h : cycleGraph 6 →g G := ⟨fun i => f (q,i), by
      intro i j edge
      rcases cycleGraph_adj.mp edge with eq|eq
      · have same : i=j+1 := by rw [←eq]; abel
        simpa only [←same] using (ring q j).symm
      · have same : j=i+1 := by rw [←eq]; abel
        simpa only [←same] using ring q i⟩
    have x := cycleFitsPart (c.comp h) b (k:=4) (SimpleGraph.IsContained.refl (cycleGraph 6))
    change 6 ≤ 2*(P q).card at x
    obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin 3) (s:=P q) (by simp only [Fintype.card_fin]; omega)
    exact ⟨g,fun j => hg ⟨j,rfl⟩⟩
  choose pick picked using ports
  let packed : Q × Fin 3 ↪ Q × Fin 6 :=
    ⟨fun z => (z.1,pick z.1 z.2),by
      rintro ⟨q,i⟩ ⟨r,j⟩ eq
      obtain rfl : q=r := congrArg Prod.fst eq
      exact Prod.ext rfl ((pick q).injective (congrArg Prod.snd eq))⟩
  let emb : (Q × Fin 3) ⊕ M ↪ V :=
    (packed.sumMap (Function.Embedding.subtype (· ∈ M))).trans e.toEmbedding
  have incl (z) : emb z ∈ A := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    cases z with
    | inl z =>
      change c (e (.inl (z.1,pick z.1 z.2)))=b
      rw [coords]
      exact (mem_filter.mp (picked z.1 z.2)).2
    | inr s => exact same s.val s.property
  have bound := Fintype.card_le_of_embedding (emb.codRestrict (A : Set V) incl)
  change Fintype.card ((Q × Fin 3) ⊕ M) ≤ Fintype.card A at bound
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at bound
  change 3*Fintype.card Q+2 ≤ A.card
  omega

/-- In a graph without power-of-two cycles, each bipartition class must
contain at least three vertices per packed hexagon and two more, even with
one exceptional packed vertex. -/
theorem part_lower_bound {V Q : Type*} [Fintype V] [Nonempty V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool)
    (f : Q × Fin 6 ↪ V) (ring : ∀ q i, G.Adj (f (q,i)) (f (q,i+1)))
    (defect : V) (healthy : ∀ q i, f (q,i) ≠ defect → 3 ≤ G.degree (f (q,i))) (floor : ∀ v, 2 ≤ G.degree v)
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (b : Bool) :
    3 * Fintype.card Q + 2 ≤ (univ.filter (fun v => c v=b)).card := by
  classical
  let S := (Set.range f)ᶜ
  let e : Sites Q S ≃ V := ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl S)).trans (Equiv.Set.sumCompl _)
  let bit (v : Bool) : Fin 2 := if v then 1 else 0
  have inj : Injective bit := by decide
  let C : G.Coloring (Fin 2) := .mk (fun v => bit (c v)) (fun h eq => c.valid h (inj eq))
  let M := univ.filter (fun s : S => C (e (.inr s)) = bit b)
  have points : 2≤M.card :=
    two_uncovered_per_color_with_exception G C e ring defect healthy (fun s => floor _) bad (bit b)
  exact count_part G c f ring e (fun _ => rfl) b M (fun s hs => inj ((mem_filter.mp hs).2)) points

/-- A bipartition class of size at most 3q+1 forces a dyadic cycle
unless the packing contains one of the two local defect patterns. -/
theorem part_or_local_defects {V Q : Type*} [Fintype V] [Nonempty V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool)
    (f : Q × Fin 6 ↪ V) (ring : ∀ q i, G.Adj (f (q,i)) (f (q,i+1)))
    (floor : ∀ v, 2 ≤ G.degree v)
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (b : Bool) :
    3 * Fintype.card Q + 2 ≤ (univ.filter (fun v => c v=b)).card ∨
    SameRingDefects G f ∨ DoubleLinkDefects G f := by
  classical
  let S := (Set.range f)ᶜ
  let e : Sites Q S ≃ V := ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl S)).trans (Equiv.Set.sumCompl _)
  let bit (v : Bool) : Fin 2 := if v then 1 else 0
  have inj : Injective bit := by decide
  let C : G.Coloring (Fin 2) := .mk (fun v => bit (c v)) (fun h eq => c.valid h (inj eq))
  let M := univ.filter (fun s : S => C (e (.inr s)) = bit b)
  rcases two_uncovered_or_local_defects G C e ring (fun s => floor _) bad (bit b) with points|patterns
  · exact .inl (count_part G c f ring e (fun _ => rfl) b M (fun s hs => inj ((mem_filter.mp hs).2)) points)
  · exact .inr patterns

/-- The four exclusions and a small color class identify the cycle length. -/
private theorem identify_thirty_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring Bool) (b : Bool) (small : (univ.filter (fun v => c v=b)).card < 32)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (existsCycle : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) : cycleGraph 32 ⊑ G := by
  obtain ⟨k,hk,cy⟩ := existsCycle
  have lo : 2≤2^k := (show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega))
  have eq : 2^k-2+2=2^k := by omega
  have lim := cycleFitsPart c b (k:=2^k-2) (eq.symm ▸ cy)
  have klt : k<6 := by
    by_contra! large
    have many : 2^6≤2^k := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at many
    omega
  have choices : k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  · exact (no4 cy).elim
  · exact (no8 cy).elim
  · exact (no16 cy).elim
  · exact cy

/-- If a side has fewer than 32 vertices, is within one vertex of being
covered by the packing, and C4, C8 and C16 are excluded, then C32 occurs.
Ten disjoint hexagons suffice in the bounded reduction if at most one
packed vertex has degree two. Edges among uncovered vertices are unrestricted. -/
theorem thirty_two_of_small_part {V Q : Type*} [Fintype V] [Nonempty V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool)
    (f : Q × Fin 6 ↪ V) (ring : ∀ q i, G.Adj (f (q,i)) (f (q,i+1)))
    (defect : V) (healthy : ∀ q i, f (q,i) ≠ defect → 3 ≤ G.degree (f (q,i))) (floor : ∀ v, 2 ≤ G.degree v)
    (b : Bool) (small : (univ.filter (fun v => c v=b)).card < 32)
    (covers : (univ.filter (fun v => c v=b)).card ≤ 3*Fintype.card Q+1)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  have existsCycle : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
    by_contra bad
    have := part_lower_bound G c f ring defect healthy floor bad b
    omega
  exact identify_thirty_two G c b small no4 no8 no16 existsCycle

/-- The bounded reduction forces C32 or an explicitly located pair of
degree-two vertices. There is no restriction on their number. -/
theorem thirty_two_or_local_defects {V Q : Type*} [Fintype V] [Nonempty V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool)
    (f : Q × Fin 6 ↪ V) (ring : ∀ q i, G.Adj (f (q,i)) (f (q,i+1)))
    (floor : ∀ v, 2 ≤ G.degree v)
    (b : Bool) (small : (univ.filter (fun v => c v=b)).card < 32)
    (covers : (univ.filter (fun v => c v=b)).card ≤ 3*Fintype.card Q+1)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G ∨ SameRingDefects G f ∨ DoubleLinkDefects G f := by
  by_cases existsCycle : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G
  · exact .inl (identify_thirty_two G c b small no4 no8 no16 existsCycle)
  · rcases part_or_local_defects G c f ring floor existsCycle b with count|patterns
    · omega
    · exact .inr patterns

end Erdos64HexagonFactor.Packing

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function

/-- Deleting one edge makes the graph bipartite. If a packing in the
original graph covers all but at most one vertex of some color, a
dyadic cycle exists or the deleted edge belongs to a pentagon. -/
theorem dyadic_or_pentagon_at_deleted_edge {V Q : Type*} [Fintype V] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (st : G.Adj s t)
    (c : (G.deleteEdges {s(s,t)}).Coloring Bool) (f : Q × Fin 6 ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (f (q,i)) (f (q,i+1)))
    (degree : ∀ v, 3≤G.degree v) (b : Bool)
    (near : (univ.filter (fun v => c v=b)).card≤3*Fintype.card Q+1) :
    (∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) ∨
    ((∃ p : (G.deleteEdges {s(s,t)}).Walk s t, p.IsPath ∧ p.length=4) ∧ cycleGraph 5 ⊑ G) := by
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
      · obtain ⟨_,_,p,hp,len,_⟩ := terminal_path_of_local_defects J f kept s t ordinary patterns
        let w : G.Walk s t := p.mapLe incl
        have wl : w.support.length=5 := by simp [w,Walk.length_support,len]
        have path : w.IsPath := hp.mapLe incl
        have pent := cycle_of_ring G w.support (by omega) (Walk.isPath_def w |>.mp path) w.isChain_adj_support
          (by intro h; simpa using st.symm)
        exact .inr ⟨⟨p,hp,len⟩,wl ▸ pent⟩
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
