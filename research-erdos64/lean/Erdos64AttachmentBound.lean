import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1
import Erdos64HexagonFactor

/-! A size obstruction for attachments to one parity of packed hexagons.
The sphere recurrence is from the merged two-defect reduction on Left to
Solve. The local lifting theorem is in Erdos64HexagonFactor.Packing. -/

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles

/-- A four-level count with different forward degree bounds on the two
sides. It counts only vertices of the root's color. -/
private theorem side_growth_connected {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) (x : V) (a b : ℕ)
    (degree : ∀ v, (if c v=c x then a+1 else b+1) ≤ G.degree v)
    (short : ∀ w (p : G.Walk w w), p.IsCycle → 8 < p.length) :
    1+b*G.degree x+b*(a*(b*G.degree x)) ≤ (univ.filter (fun v => c v=c x)).card := by
  classical
  let S (i : ℕ) := univ.filter (fun v => G.dist x v=i)
  have grow (i k : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) (deg : ∀ v ∈ S i, k+1 ≤ G.degree v) :
      k*(S i).card ≤ (S (i+1)).card := by
    have layers := sphereRecurrence G conn c x i lo (fun w p h => by have := short w p h; omega)
    change (S (i+1)).card+(S i).card=∑ v ∈ S i, G.degree v at layers
    have bound := Finset.sum_le_sum (s:=S i) (f:=fun _ => k+1) deg
    simp only [sum_const,smul_eq_mul,Nat.mul_add,Nat.mul_one] at bound
    rw [Nat.mul_comm]; omega
  have color {i v} (h : v ∈ S i) : (c v=c x) ↔ Even i := by
    have write := (mem_filter.mp h).2
    exact (eq_comm.trans (evenDistIff c (conn x v)).symm).trans (by rw [write])
  have first : (S 1).card=G.degree x := by
    have eq : S 1=G.neighborFinset x := by ext z; simp [S]
    rw [eq,card_neighborFinset_eq_degree]
  have two : b*G.degree x ≤ (S 2).card := by
    rw [←first]
    apply grow 1 b (by decide) (by decide)
    intro v h
    have odd : c v≠c x := fun e => (by decide : ¬Even 1) ((color h).mp e)
    simpa [odd] using degree v
  have three : a*(S 2).card ≤ (S 3).card := by
    apply grow 2 a (by decide) (by decide)
    intro v h
    simpa [(color h).mpr (by decide : Even 2)] using degree v
  have four : b*(S 3).card ≤ (S 4).card := by
    apply grow 3 b (by decide) (by decide)
    intro v h
    have odd : c v≠c x := fun e => (by decide : ¬Even 3) ((color h).mp e)
    simpa [odd] using degree v
  have depth := (Nat.mul_le_mul_left b ((Nat.mul_le_mul_left a two).trans three)).trans four
  have zero : 1 ≤ (S 0).card := card_pos.mpr ⟨x,by simp [S]⟩
  have dis {i j : ℕ} (h : i≠j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro v vi vj
    exact h ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)
  have subset : S 0 ∪ S 2 ∪ S 4 ⊆ univ.filter (fun v => c v=c x) := by
    intro v hv
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · exact (color h).mpr (by decide : Even 0)
      · exact (color h).mpr (by decide : Even 2)
    · exact (color h).mpr (by decide : Even 4)
  have sum := card_le_card subset
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dis (by decide),dis (by decide)⟩),
    card_union_of_disjoint (dis (by decide : 0≠2))] at sum
  omega

private theorem side_growth {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (x : V) (a b : ℕ)
    (degree : ∀ v, (if c v=c x then a+1 else b+1) ≤ G.degree v)
    (short : ∀ w (p : G.Walk w w), p.IsCycle → 8 < p.length) :
    1+b*G.degree x+b*(a*(b*G.degree x)) ≤ (univ.filter (fun v => c v=c x)).card := by
  classical
  let C := G.connectedComponentMk x
  let emb : (G.induce C.supp) ↪g G := Embedding.induce _
  let D : (G.induce C.supp).Coloring Bool := c.comp emb.toHom
  let root : C.supp := ⟨x,ConnectedComponent.connectedComponentMk_mem⟩
  have deg (v : C.supp) : (G.induce C.supp).degree v=G.degree v.val :=
    degree_induce_of_neighborSet_subset fun _ h => C.mem_supp_of_adj_mem_supp v.property h
  have inherited (v : C.supp) : (if D v=D root then a+1 else b+1) ≤ (G.induce C.supp).degree v := by
    rw [deg]; exact degree v.val
  have bound := side_growth_connected (G.induce C.supp) C.connected_toSimpleGraph D root a b inherited
    (fun w p h => by simpa using short _ (p.map emb.toHom) (h.map emb.injective))
  rw [deg] at bound
  let F := (univ : Finset C.supp).filter (fun v => D v=D root)
  have sub : F.map (.subtype (· ∈ C.supp)) ⊆ univ.filter (fun v => c v=c x) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  exact bound.trans (by simpa only [card_map] using card_le_card sub)

/-- Any selected incidence graph avoiding ambient 8- and 16-cycles has
girth at least ten. This conclusion needs no global bipartition of G. -/
theorem incidence_girth {Q S V : Type*} (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (A : Q → S → Prop) (p : Q → S → Fin 6)
    (contact : ∀ q s, A q s → G.Adj (e (.inl (q,p q s))) (e (.inr s)))
    (proper : ∀ q s t, A q s → A q t → s≠t →
      p q s≠p q t ∧ (p q s).val%2=(p q t).val%2)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    ∀ w (z : (incidence A).Walk w w), z.IsCycle → 8 < z.length := by
  let c : (incidence A).Coloring Bool := Coloring.mk Sum.isRight (by rintro (q|s) (r|t) h <;> simp_all [incidence])
  intro w z hz
  by_contra! le
  obtain ⟨k,hk⟩ := (c.even_length_iff_congr z).mpr Iff.rfl
  have lo := hz.three_le_length
  have possibilities : z.length=4 ∨ z.length=6 ∨ z.length=8 := by omega
  have lift (n : ℕ) (len : z.length=n) (j : ℕ) (hj : 2*j ≤ n) :=
    incidence_spectrum G e rings A p contact proper (by omega : 3 ≤ n)
      ((cycleGraph_isContained_iff (by omega : 2<n)).mpr ⟨w,z,hz,len⟩) j hj
  rcases possibilities with h|h|h
  · exact no8 (lift 4 h 0 (by decide))
  · exact no16 (lift 6 h 2 (by decide))
  · exact no16 (lift 8 h 0 (by decide))

/-- Three selected neighbors per ring and two per exterior vertex force
at least 75 ambient vertices if there is neither an 8- nor a 16-cycle. -/
theorem incidence_order_bound {Q S V : Type} [Fintype Q] [Nonempty Q] [Fintype S] [Fintype V]
    (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (A : Q → S → Prop) [DecidableRel (incidence A).Adj] (p : Q → S → Fin 6)
    (contact : ∀ q s, A q s → G.Adj (e (.inl (q,p q s))) (e (.inr s)))
    (proper : ∀ q s t, A q s → A q t → s≠t →
      p q s≠p q t ∧ (p q s).val%2=(p q t).val%2)
    (left : ∀ q : Q, 3 ≤ (incidence A).degree (.inl q))
    (right : ∀ s : S, 2 ≤ (incidence A).degree (.inr s))
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) : 75 ≤ Fintype.card V := by
  classical
  let I := incidence A
  let c : I.Coloring Bool := Coloring.mk Sum.isRight (by rintro (q|s) (r|t) h <;> simp_all [I,incidence])
  let L := (univ : Finset Q).map (Function.Embedding.inl (β:=S))
  let R := (univ : Finset S).map (Function.Embedding.inr (α:=Q))
  have short := incidence_girth G e rings A p contact proper no8 no16
  have filterL (q : Q) : univ.filter (fun v => c v=c (.inl q))=L := by
    ext v; cases v <;> simp [c,Coloring.mk,L]
  have filterR (s : S) : univ.filter (fun v => c v=c (.inr s))=R := by
    ext v; cases v <;> simp [c,Coloring.mk,R]
  have cap := Fintype.card_le_of_embedding e
  change Fintype.card ((Q × Fin 6) ⊕ S) ≤ _ at cap
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at cap
  let q := Classical.arbitrary Q
  have fromL : ∀ v, (if c v=c (.inl q) then 2+1 else 1+1) ≤ I.degree v := by
    rintro (i|s)
    · exact left _
    · exact right _
  have ringsBound := side_growth I c (.inl q) 2 1 fromL short
  rw [filterL] at ringsBound
  simp only [L,card_map,card_univ,one_mul] at ringsBound
  have qfloor : 3 ≤ I.degree (.inl q) := left q
  have ten : 10 ≤ Fintype.card Q := by omega
  by_cases high : ∃ s : S, 3 ≤ I.degree (.inr s)
  · obtain ⟨s,ds⟩ := high
    have fromR : ∀ v, (if c v=c (.inr s) then 1+1 else 2+1) ≤ I.degree v := by
      rintro (j|t)
      · exact left _
      · exact right _
    have many := side_growth I c (.inr s) 1 2 fromR short
    rw [filterR] at many
    simp only [R,card_map,card_univ,one_mul] at many
    omega
  · have balance : I.IsBipartiteWith (L : Set _) (R : Set _) := by
      constructor
      · apply Set.disjoint_left.mpr
        rintro (j|s) h k <;> simp_all [L,R]
      · rintro (j|s) (k|t) h <;> simp_all [I,incidence,L,R]
    have equal := isBipartiteWith_sum_degrees_eq balance
    change (∑ v ∈ L, I.degree v)=∑ v ∈ R,I.degree v at equal
    have fixed (s : S) : I.degree (.inr s)=2 := by
      have := right s; have ub : ¬3 ≤ I.degree (.inr s) := fun h => high ⟨s,h⟩
      change 2 ≤ I.degree (.inr s) at this; omega
    simp only [L,R,sum_map] at equal
    change (∑ j : Q,I.degree (.inl j))=∑ s : S,I.degree (.inr s) at equal
    simp only [fixed,sum_const,card_univ,smul_eq_mul] at equal
    have lower := Finset.sum_le_sum (s:=univ) (f:=fun _ : Q => 3) (fun j _ => left j)
    simp only [sum_const,card_univ,smul_eq_mul] at lower
    change Fintype.card Q*3 ≤ ∑ j : Q, I.degree (.inl j) at lower
    omega

/-- In a graph on fewer than 75 vertices with no 8- or 16-cycle, every
nonempty selection of triples has a private exterior vertex. The hexagons
need not cover the graph; extra edges and unused exterior vertices are allowed. -/
theorem private_attachment {Q S V : Type} [Fintype Q] [Nonempty Q] [Fintype S] [Fintype V]
    (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (point : Q → Fin 3 ↪ S) (ports : Q → Fin 3 ↪ Fin 6)
    (oneColor : ∀ q i j, (ports q i).val%2=(ports q j).val%2)
    (touch : ∀ q i, G.Adj (e (.inl (q,ports q i))) (e (.inr (point q i))))
    (small : Fintype.card V < 75) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    ∃ (q : Q) (i : Fin 3), ∀ (r : Q) (j : Fin 3), point r j=point q i → r=q := by
  classical
  let W := {s : S // ∃ (q : Q) (i : Fin 3), point q i=s}
  let e' : Sites Q W ↪ V := ((Function.Embedding.refl (Q × Fin 6)).sumMap
    (Function.Embedding.subtype (fun s : S => ∃ (q : Q) (i : Fin 3), point q i=s))).trans e
  let A (q : Q) (s : W) := ∃ i, point q i=s.val
  let p (q : Q) (s : W) := if h : A q s then ports q h.choose else 0
  have value (q : Q) (s : W) (i : Fin 3) (h : point q i=s.val) : p q s=ports q i := by
    have yes : A q s := ⟨i,h⟩
    exact (dif_pos yes).trans (congrArg (ports q) ((point q).injective (yes.choose_spec.trans h.symm)))
  have contact (q : Q) (s : W) (h : A q s) :
      G.Adj (e' (.inl (q,p q s))) (e' (.inr s)) := by
    obtain ⟨i,eq⟩ := h
    change G.Adj (e (.inl (q,p q s))) (e (.inr s.val))
    rw [value q s i eq,←eq]; exact touch q i
  have proper (q : Q) (s t : W) (hs : A q s) (ht : A q t) (ne : s≠t) :
      p q s≠p q t ∧ (p q s).val%2=(p q t).val%2 := by
    obtain ⟨i,si⟩ := hs; obtain ⟨j,tj⟩ := ht
    rw [value q s i si,value q t j tj]
    exact ⟨fun eq => ne (Subtype.ext (si.symm.trans (((ports q).injective eq) ▸ tj))),oneColor q i j⟩
  let I := incidence A
  have left (q : Q) : 3 ≤ I.degree (.inl q) := by
    let f : Fin 3 → I.neighborFinset (.inl q) := fun i =>
      ⟨.inr ⟨point q i,⟨q,i,rfl⟩⟩,(I.mem_neighborFinset ..).mpr (show A q _ from ⟨i,rfl⟩)⟩
    have inj : Injective f := by
      intro i j eq
      exact (point q).injective (congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val eq)))
    simpa only [Fintype.card_fin,Fintype.card_coe,card_neighborFinset_eq_degree] using
      Fintype.card_le_of_injective f inj
  by_contra! shared
  have right (s : W) : 2 ≤ I.degree (.inr s) := by
    obtain ⟨q,i,hit⟩ := s.property
    obtain ⟨r,j,eq,ne⟩ := shared q i
    have hq : (.inl q : Q ⊕ W) ∈ I.neighborFinset (.inr s) :=
      (I.mem_neighborFinset ..).mpr (show A q s from ⟨i,hit⟩)
    have hr : (.inl r : Q ⊕ W) ∈ I.neighborFinset (.inr s) :=
      (I.mem_neighborFinset ..).mpr (show A r s from ⟨j,eq.trans hit⟩)
    have sub : {Sum.inl r,Sum.inl q} ⊆ I.neighborFinset (.inr s) := by
      intro z hz; rcases mem_insert.mp hz with h|h
      · exact h ▸ hr
      · exact (mem_singleton.mp h) ▸ hq
    simpa [ne,card_neighborFinset_eq_degree] using card_le_card sub
  have impossible := incidence_order_bound G e' rings A p contact proper left right no8 no16
  omega

/-- A nonempty collection of r rings with selected triples needs at least
r+2 distinct exterior vertices when the ambient order is below 75. -/
theorem attachment_expansion {Q S V : Type} [Fintype Q] [Fintype S] [Fintype V] [DecidableEq S]
    (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (point : Q → Fin 3 ↪ S) (ports : Q → Fin 3 ↪ Fin 6)
    (oneColor : ∀ q i j, (ports q i).val%2=(ports q j).val%2)
    (touch : ∀ q i, G.Adj (e (.inl (q,ports q i))) (e (.inr (point q i))))
    (small : Fintype.card V < 75) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (T : Finset Q) (nonempty : T.Nonempty) :
    T.card+2 ≤ (T.biUnion (fun q => univ.map (point q))).card := by
  classical
  let B (q : Q) := univ.map (point q)
  change T.card+2 ≤ (T.biUnion B).card
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have : Nonempty T := by obtain ⟨q,hq⟩ := nonempty; exact ⟨⟨q,hq⟩⟩
    let sub : Sites T S ↪ Sites Q S :=
      (((Function.Embedding.subtype (· ∈ T)).prodMap (Function.Embedding.refl (Fin 6))).sumMap
        (Function.Embedding.refl S))
    obtain ⟨r,i,privatePoint⟩ := private_attachment G (sub.trans e) (fun q => rings q.val)
      (fun q => point q.val) (fun q => ports q.val) (fun q => oneColor q.val) (fun q => touch q.val)
      small no8 no16
    let U := T.erase r.val
    have cardU : U.card+1=T.card := card_erase_add_one r.property
    have incl : U.biUnion B ⊆ T.biUnion B := by
      intro v h; obtain ⟨q,hq,hv⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨q,(mem_erase.mp hq).2,hv⟩
    by_cases rest : U.Nonempty
    · have bound := ih U (erase_ssubset r.property) rest
      have pin : point r.val i ∈ T.biUnion B :=
        mem_biUnion.mpr ⟨r.val,r.property,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
      have outside : point r.val i ∉ U.biUnion B := by
        intro h
        obtain ⟨q,hq,hv⟩ := mem_biUnion.mp h
        obtain ⟨j,_,eq⟩ := mem_map.mp hv
        obtain ⟨ne,mem⟩ := mem_erase.mp hq
        exact ne (congrArg Subtype.val (privatePoint ⟨q,mem⟩ j eq))
      have strict := card_lt_card (show U.biUnion B ⊂ T.biUnion B from ⟨incl,fun h => outside (h pin)⟩)
      omega
    · have empty : U=∅ := not_nonempty_iff_eq_empty.mp rest
      have inc : B r.val ⊆ T.biUnion B := by
        intro v h; exact mem_biUnion.mpr ⟨_,r.property,h⟩
      have three := card_le_card inc
      simp only [B,card_map,card_univ,Fintype.card_fin] at three
      change 3 ≤ (T.biUnion B).card at three
      rw [empty,card_empty] at cardU
      omega

end Erdos64HexagonFactor.Packing
