import Erdos64DyadFactor
import Erdos64PentagonClusters

/-! Overlapping pentagons localize to disjoint seven-vertex dyads. -/
namespace Erdos64DyadCover
open SimpleGraph Erdos64PentagonClusters Erdos64FourPaths Erdos64DyadFactor
variable {V : Type*} {G : SimpleGraph V} {s t : V}

private theorem three_neighbors [Fintype V] [DecidableRel G.Adj] {s a b c x : V}
    (degree : G.degree s≤3) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (sx : G.Adj s x) :
    x=a ∨ x=b ∨ x=c := by
  classical
  have eq : ({a,b,c} : Finset V) = G.neighborFinset s := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.insert_subset_iff,G.mem_neighborFinset] using And.intro sa (And.intro sb sc)
    · simpa [ab,ac,bc] using degree
  simpa [←eq] using ((G.mem_neighborFinset _ _).mpr sx)

private theorem cell_of_chord (D : Dyad G) (chord : G.Adj D.b D.c) :
    ∃ f : Fin 7 ↪ V, Erdos64PentagonBlocks.Cell G f ∧ Set.range f=D.carrier := by
  let L := [D.o,D.u,D.v,D.w,D.z,D.b,D.c]
  have hn : L.Nodup := by
    have h := D.separate
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind
  let f : Fin 7 ↪ V := ⟨L.get,hn.injective_get⟩
  refine ⟨f,⟨D.ou,D.ov,D.ow,D.uz,D.vb,D.wc,D.bz.symm,chord,D.cz⟩,?_⟩
  ext x
  change (∃ i : Fin L.length, L.get i=x) ↔ _
  rw [←List.mem_iff_get (l := L)]
  simp [L,Dyad.carrier]; tauto

private theorem copy_of_pentagon (st : G.Adj s t) (p : FourPath G s t) :
    ∃ c : (cycleGraph 5).Copy G, Set.range c=vertices p := by
  let L := [s,p.first,p.middle,p.last,t]
  let f : Fin 5 ↪ V := ⟨L.get,p.distinct.injective_get⟩
  have next (i : Fin 5) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact p.left | exact p.leftMid | exact p.midRight | exact p.right | exact st.symm
  let c : (cycleGraph 5).Copy G := ⟨⟨f,by
    intro i j h
    rcases cycleGraph_adj.mp h with h|h
    · have eq : i=j+1 := by rw [←h]; abel
      exact eq ▸ (next j).symm
    · have eq : j=i+1 := by rw [←h]; abel
      exact eq ▸ next i⟩,f.injective⟩
  refine ⟨c,?_⟩; ext x
  change (∃ i : Fin L.length, L.get i=x) ↔ _
  rw [←List.mem_iff_get (l:=L)]; simp [L,vertices]

def swapArms (D : Dyad G) : Dyad G :=
  ⟨D.o,D.u,D.z,D.w,D.c,D.v,D.b,D.ou,D.uz,D.ow,D.wc,D.cz,D.ov,D.vb,D.bz,by
    have h := D.separate
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind⟩

theorem swap_carrier (D : Dyad G) : (swapArms D).carrier=D.carrier := by
  ext; simp [swapArms,Dyad.carrier]; tauto

private theorem region_sub (D : Dyad G) : D.region⊆D.carrier := by
  intro x hx; simp [Dyad.region,Dyad.carrier] at hx ⊢; tauto

private theorem touches [Fintype V] [DecidableRel G.Adj] (low : G.degree s≤3)
    {a b : V} (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b)
    (C : (cycleGraph 5).Copy G) (hs : s∈Set.range C) :
    a∈Set.range C ∨ b∈Set.range C := by
  obtain ⟨t,p,st,eq⟩ := present_copy C hs
  have mt : t∈Set.range C := by rw [←eq]; simp [vertices]
  have mf : p.first∈Set.range C := by rw [←eq]; simp [vertices]
  by_cases ta : t=a
  · exact .inl (ta ▸ mt)
  by_cases tb : t=b
  · exact .inr (tb ▸ mt)
  have hn := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  rcases three_neighbors low ab (Ne.symm ta) (Ne.symm tb) sa sb st p.left with h|h|h
  · exact .inl (h ▸ mf)
  · exact .inr (h ▸ mf)
  · exact (hn.2.1.2.2 h).elim

/-- Every pentagon that meets a dyad is contained in its seven vertices. -/
theorem trapped_dyad [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (C : (cycleGraph 5).Copy G) {x : V} (hx : x∈D.carrier) (hc : x∈Set.range C) :
    Set.range C⊆D.carrier := by
  have closed (E : Dyad G) (same : E.carrier=D.carrier) (chord : G.Adj E.b E.c) :
      Set.range C⊆D.carrier := by
    obtain ⟨f,cell,eq⟩ := cell_of_chord E chord
    rw [←same,←eq] at hx ⊢
    exact trapped_cell f cell low no4 no8 x hx (present_copy C hc)
  by_cases bc : G.Adj D.b D.c
  · exact closed D rfl bc
  by_cases vw : G.Adj D.v D.w
  · exact closed D.flip D.flip_carrier vw
  have atTip (E : Dyad G) (same : E.carrier=D.carrier)
      (absent : ¬(G.Adj E.b E.c ∨ G.Adj E.v E.w)) (he : E.v∈Set.range C) :
      Set.range C⊆D.carrier := by
    obtain ⟨t,p,st,eq⟩ := present_copy C he
    rw [←eq,(through_long_arm E low no4 no8 st p).resolve_right absent,←same]
    exact region_sub E
  have v := atTip D rfl (not_or_intro bc vw)
  have b := atTip D.flip D.flip_carrier (not_or_intro vw bc)
  have w := atTip (swapArms D) (swap_carrier D)
    (not_or_intro (fun a => bc a.symm) (fun a => vw a.symm))
  have c := atTip (swapArms D).flip ((swapArms D).flip_carrier.trans (swap_carrier D))
    (not_or_intro (fun a => vw a.symm) (fun a => bc a.symm))
  have sep := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at sep
  have o (h : D.o∈Set.range C) := (touches (low _) (by grind) D.ov D.ow C h).elim v w
  have z (h : D.z∈Set.range C) := (touches (low _) (by grind) D.bz.symm D.cz.symm C h).elim b c
  have u (h : D.u∈Set.range C) := (touches (low _) (by grind) D.ou.symm D.uz C h).elim o z
  simp only [Dyad.carrier,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [o hc,u hc,z hc,v hc,b hc,w hc,c hc]

private theorem with_pole (D : Dyad G) {x : V} (hx : x∈D.carrier) :
    ∃ C : (cycleGraph 5).Copy G,D.o∈Set.range C ∧ x∈Set.range C := by
  have sep := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at sep
  let p : FourPath G D.o D.v := ⟨D.u,D.z,D.b,D.ou,D.uz,D.bz.symm,D.vb.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let q : FourPath G D.o D.w := ⟨D.u,D.z,D.c,D.ou,D.uz,D.cz.symm,D.wc.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  obtain ⟨P,hp⟩ := copy_of_pentagon D.ov p
  obtain ⟨Q,hq⟩ := copy_of_pentagon D.ow q
  have either : x∈Set.range P ∨ x∈Set.range Q := by
    simp [hp,hq,vertices,p,q,Dyad.carrier] at hx ⊢
    tauto
  exact either.elim (fun h => ⟨P,by simp [hp,vertices,p],h⟩)
    (fun h => ⟨Q,by simp [hq,vertices,q],h⟩)

theorem dyads_equal [Fintype V] [DecidableRel G.Adj] (D E : Dyad G)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {x : V} (hd : x∈D.carrier) (he : x∈E.carrier) : D.carrier=E.carrier := by
  have sub {A B : Dyad G} (xa : x∈A.carrier) (xb : x∈B.carrier) : A.carrier⊆B.carrier := by
    obtain ⟨p,root,through⟩ := with_pole A xa
    have placed := trapped_dyad B low no4 no8 p xb through root
    intro y hy
    obtain ⟨q,root',through'⟩ := with_pole A hy
    exact trapped_dyad B low no4 no8 q placed root' through'
  exact Set.Subset.antisymm (sub hd he) (sub he hd)

theorem covered_by_dyads [Fintype V] [DecidableRel G.Adj] (low : ∀ x, G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x, ∃ p : (cycleGraph 5).Copy G,x∈Set.range p)
    (meet : ∀ p : (cycleGraph 5).Copy G,∃ q : (cycleGraph 5).Copy G,Set.range p≠Set.range q ∧
      ∃ y,y∈Set.range p ∧ y∈Set.range q) (x : V) : ∃ D : Dyad G,x∈D.carrier := by
  obtain ⟨p,hx⟩ := cover x
  obtain ⟨q,ne,y,hp,hq⟩ := meet p
  obtain ⟨D,hy⟩ := dyad_at y (low _) no4 no8 ⟨_,_,ne,present_copy p hp,present_copy q hq⟩
  exact ⟨D,trapped_dyad D low no4 no8 p hy hp hx⟩

open Erdos64DyadFactor.Node

private def coord : Node → Fin 7
  | pole false => 0
  | mid => 1
  | pole true => 2
  | side false false => 3
  | side false true => 4
  | side true false => 5
  | side true true => 6

private def decode : Fin 7 → Node :=
  ![pole false,mid,pole true,side false false,side false true,side true false,side true true]

private def coords : Node ≃ Fin 7 where
  toFun := coord
  invFun := decode
  left_inv n := by
    cases n with
    | mid => rfl
    | pole b => cases b <;> rfl
    | side w b => cases w <;> cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def label (D : Dyad G) : Node ↪ V :=
  coords.toEmbedding.trans
    (show Fin 7 ↪ V from ⟨[D.o,D.u,D.z,D.v,D.b,D.w,D.c].get,D.separate.injective_get⟩)

private theorem label_range (D : Dyad G) : Set.range (label D)=D.carrier := by
  let L := [D.o,D.u,D.z,D.v,D.b,D.w,D.c]
  ext x
  change (∃ n, L.get (coords n)=x) ↔ _
  calc
    _ ↔ ∃ i : Fin L.length,L.get i=x := by
      constructor
      · rintro ⟨n,h⟩; exact ⟨coords n,h⟩
      · rintro ⟨i,h⟩; exact ⟨coords.symm i,by simpa using h⟩
    _ ↔ _ := by rw [←List.mem_iff_get (l:=L)]; simp [L,Dyad.carrier]

private theorem label_edges (D : Dyad G) (a b : Node) (h : Edge a b) :
    G.Adj (label D a) (label D b) := by
  have short (i : Bool) : G.Adj (label D mid) (label D (pole i)) := by
    cases i; exact D.ou.symm; exact D.uz
  have tip (w i : Bool) : G.Adj (label D (pole i)) (label D (side w i)) := by
    cases w <;> cases i
    exacts [D.ov,D.bz.symm,D.ow,D.cz.symm]
  have arm (w i j : Bool) (ne : i≠j) : G.Adj (label D (side w i)) (label D (side w j)) := by
    cases i <;> cases j <;> try contradiction
    · cases w; exact D.vb; exact D.wc
    · cases w; exact D.vb.symm; exact D.wc.symm
  cases a <;> cases b <;> simp only [Edge] at h <;> try contradiction
  · exact short _
  · exact (short _).symm
  · cases h; exact tip _ _
  · cases h; exact (tip _ _).symm
  · obtain ⟨rfl,ne⟩ := h; exact arm _ _ _ ne

/-- A pentagon cover without isolated pentagons partitions into dyads,
and the route choices inside these dyads force a power of two. -/
theorem covered_pentagons_force_dyadic {V : Type} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] (cubic : ∀ x, G.degree x=3)
    (cover : ∀ x, ∃ p : (cycleGraph 5).Copy G,x∈Set.range p)
    (meet : ∀ p : (cycleGraph 5).Copy G,∃ q : (cycleGraph 5).Copy G,Set.range p≠Set.range q ∧
      ∃ y,y∈Set.range p ∧ y∈Set.range q) : ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases no4 : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,no4⟩
  by_cases no8 : cycleGraph 8 ⊑ G
  · exact ⟨3,by decide,no8⟩
  have low (x) := (cubic x).le
  let Q := {S : Set V // ∃ D : Dyad G,D.carrier=S}
  let a (q : Q) := q.property.choose
  have spec (q : Q) : (a q).carrier=q.val := q.property.choose_spec
  let j (z : Q × Node) := label (a z.1) z.2
  have inj : Function.Injective j := by
    rintro ⟨q,i⟩ ⟨r,k⟩ eq
    change label (a q) i=label (a r) k at eq
    have hq : label (a q) i∈(a q).carrier := label_range _ ▸ Set.mem_range_self i
    have hr : label (a q) i∈(a r).carrier := by rw [eq,←label_range]; exact Set.mem_range_self k
    have same : q=r := Subtype.ext ((spec q).symm.trans ((dyads_equal _ _ low no4 no8 hq hr).trans (spec r)))
    subst r
    exact Prod.ext rfl ((label (a q)).injective eq)
  have surj : Function.Surjective j := by
    intro x
    obtain ⟨D,hx⟩ := covered_by_dyads low no4 no8 cover meet x
    let q : Q := ⟨D.carrier,D,rfl⟩
    have placed : x∈Set.range (label (a q)) := by rw [label_range,spec]; exact hx
    obtain ⟨i,hi⟩ := placed
    exact ⟨(q,i),hi⟩
  let e := Equiv.ofBijective j ⟨inj,surj⟩
  let : Nonempty Q := ⟨(e.symm (Classical.arbitrary V)).1⟩
  exact dyad_factor G e (fun q u v h => label_edges (a q) u v h) cubic

end Erdos64DyadCover
