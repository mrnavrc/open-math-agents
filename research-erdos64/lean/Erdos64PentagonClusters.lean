import Erdos64FourPaths
import Erdos64PentagonBlocks

/-! Local alignment of intersecting pentagons in a cubic graph. -/
namespace Erdos64PentagonClusters
open SimpleGraph Erdos64FourPaths
variable {V : Type*} {G : SimpleGraph V} {s t : V}

def vertices (p : FourPath G s t) : Set V := {s,p.first,p.middle,p.last,t}

/-- Read the same pentagon with the edge from s to its first path vertex
as the closing edge. -/
def shift (st : G.Adj s t) (p : FourPath G s t) : FourPath G s p.first :=
  ⟨t,p.last,p.middle,st,p.right.symm,p.midRight.symm,p.leftMid.symm,by
    have h := p.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind⟩

@[simp] theorem vertices_shift (st : G.Adj s t) (p : FourPath G s t) :
    vertices (shift st p)=vertices p := by ext; simp [vertices,shift]; tauto

@[simp] theorem vertices_reverse (p : FourPath G s t) : vertices p.reverse=vertices p := by
  ext; simp [vertices,FourPath.reverse]; tauto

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

private theorem unique_middle (no4 : ¬cycleGraph 4 ⊑ G) {a b x y : V}
    (ab : a≠b) (ax : G.Adj a x) (xb : G.Adj x b) (ay : G.Adj a y) (yb : G.Adj y b) : x=y := by
  by_contra xy
  exact no4 (Erdos64HexagonFactor.cycle_of_ring G [a,x,b,y] (by simp)
    (by simp [ab,xy,ax.ne,xb.ne,ay.ne,yb.ne.symm]) (by simp [ax,xb,yb.symm]) (by simpa using ay.symm))

/-- The two poles are o,z, with arms o-u-z, o-v-b-z and o-w-c-z. -/
structure Dyad (G : SimpleGraph V) where
  o : V
  u : V
  z : V
  v : V
  b : V
  w : V
  c : V
  ou : G.Adj o u
  uz : G.Adj u z
  ov : G.Adj o v
  vb : G.Adj v b
  bz : G.Adj b z
  ow : G.Adj o w
  wc : G.Adj w c
  cz : G.Adj c z
  separate : [o,u,z,v,b,w,c].Nodup

private theorem shift_cast {z : V} (st : G.Adj s t) (p : FourPath G s t) (h : p.first=z) :
    let q : FourPath G s z := h ▸ shift st p
    q.first=t ∧ q.last=p.middle := by subst z; exact ⟨rfl,rfl⟩

def Dyad.flip (D : Dyad G) : Dyad G :=
  ⟨D.z,D.u,D.o,D.b,D.v,D.c,D.w,D.uz.symm,D.ou.symm,D.bz.symm,D.vb.symm,D.ov.symm,
    D.cz.symm,D.wc.symm,D.ow.symm,by have hn := D.separate; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at hn ⊢; grind⟩

def Dyad.region (D : Dyad G) : Set V := {D.o,D.u,D.z,D.b,D.v}

theorem Dyad.flip_region (D : Dyad G) : D.flip.region=D.region := by
  ext; simp [Dyad.flip,Dyad.region]; tauto

/-- A pentagon through the edge ov is the displayed one unless the
opposite ends b,c of the long arms are joined. -/
theorem pole_edge [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : G.degree D.o≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (p : FourPath G D.o D.v) : vertices p=D.region ∨ G.Adj D.b D.c := by
  have separate := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at separate
  let A : FourPath G D.o D.v := ⟨D.u,D.z,D.b,D.ou,D.uz,D.bz.symm,D.vb.symm,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let B : FourPath G D.o D.u := ⟨D.w,D.c,D.z,D.ow,D.wc,D.cz,D.uz.symm,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let C : FourPath G D.o D.w := ⟨D.u,D.z,D.c,D.ou,D.uz,D.cz.symm,D.wc.symm,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  have pn := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at pn
  rcases three_neighbors cubic (by grind) (by grind) (by grind)
      D.ou D.ov D.ow p.left with h|h|h
  · let q : FourPath G D.o D.u := h ▸ shift D.ov p
    have props : q.first=D.v ∧ q.last=p.middle := shift_cast D.ov p h
    have middle := (pentagon_overlap no4 no8 D.ou q B).resolve_left (by
      change q.first≠D.w; rw [props.1]; grind)
    have eq : p.middle=D.z := props.2.symm.trans middle
    have last : p.last=D.b := unique_middle no4 (by grind : D.z≠D.v)
      (eq ▸ p.midRight) p.right D.bz.symm D.vb.symm
    have same := determined no4 p A h last
    exact .inl (by rw [same]; rfl)
  · exact (pn.2.1.2.2 h).elim
  · have last := (pentagon_overlap no4 no8 D.ov p A).resolve_left (by
      change p.first≠D.u; rw [h]; grind)
    let q : FourPath G D.o D.w := h ▸ shift D.ov p
    have props : q.first=D.v ∧ q.last=p.middle := shift_cast D.ov p h
    have middle := (pentagon_overlap no4 no8 D.ow q C).resolve_left (by
      change q.first≠D.u; rw [props.1]; grind)
    have mid : p.middle=D.c := props.2.symm.trans middle
    have last' : p.last=D.b := last
    exact .inr (by simpa only [mid,last'] using p.midRight.symm)

private def turn {w : V} (st : G.Adj s t) (p : FourPath G s t) (h : p.first=w) : FourPath G w s :=
  (h ▸ shift st p : FourPath G s w).reverse

private theorem turn_vertices {w : V} (st : G.Adj s t) (p : FourPath G s t) (h : p.first=w) :
    vertices (turn st p h)=vertices p := by subst w; simp [turn]

theorem long_edge [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (p : FourPath G D.v D.b) : vertices p=D.region ∨ G.Adj D.b D.c ∨ G.Adj D.v D.w := by
  let P : FourPath G D.v D.b := ⟨D.o,D.u,D.z,D.ov.symm,D.ou,D.uz,D.bz.symm,by
    have h := D.separate
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h ⊢
    grind⟩
  rcases pentagon_overlap no4 no8 D.vb p P with h|h
  · have eq : p.first=D.o := h
    rcases pole_edge D (cubic _) no4 no8 (turn D.vb p eq) with same|chord
    · exact .inl ((turn_vertices ..).symm.trans same)
    · exact .inr (.inl chord)
  · have eq : p.reverse.first=D.z := h
    rcases pole_edge D.flip (cubic _) no4 no8 (turn D.vb.symm p.reverse eq) with same|chord
    · exact .inl ((vertices_reverse p).symm.trans ((turn_vertices ..).symm.trans (same.trans D.flip_region)))
    · exact .inr (.inr chord)

/-- If neither triangle-closing chord exists, every pentagon containing
the interior vertex v of a long arm has the same vertex set. -/
theorem through_long_arm [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {t : V} (st : G.Adj D.v t) (p : FourPath G D.v t) :
    vertices p=D.region ∨ G.Adj D.b D.c ∨ G.Adj D.v D.w := by
  have atNeighbor {z : V} (r : FourPath G D.v z) (hz : z=D.o ∨ z=D.b) :
      vertices r=D.region ∨ G.Adj D.b D.c ∨ G.Adj D.v D.w := by
    rcases hz with rfl|rfl
    · rcases pole_edge D (cubic _) no4 no8 r.reverse with eq|chord
      · exact .inl ((vertices_reverse r).symm.trans eq)
      · exact .inr (.inl chord)
    · exact long_edge D cubic no4 no8 r
  by_cases atEnd : t=D.o ∨ t=D.b
  · exact atNeighbor p atEnd
  have h := D.separate
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h nd
  have first : p.first=D.o ∨ p.first=D.b := by
    have poss := three_neighbors (cubic _) (by grind) (by grind) (by grind)
      D.ov.symm D.vb st p.left
    grind
  simpa only [vertices_shift] using (atNeighbor (shift st p) first)

def Presented (G : SimpleGraph V) (x : V) (A : Set V) :=
  ∃ t, ∃ p : FourPath G x t, G.Adj x t ∧ vertices p=A

/-- In a graph with two pentagons through every vertex, every dyad is
completed by the edge between the tips at one of its poles. -/
theorem chord_of_density [Fintype V] [DecidableRel G.Adj] (D : Dyad G)
    (cubic : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (dense : ∃ A B : Set V, A≠B ∧ Presented G D.v A ∧ Presented G D.v B) :
    G.Adj D.b D.c ∨ G.Adj D.v D.w := by
  obtain ⟨A,B,ne,⟨t,p,st,rfl⟩,⟨t',q,st',rfl⟩⟩ := dense
  by_contra absent
  exact ne (((through_long_arm D cubic no4 no8 st p).resolve_right absent).trans
    ((through_long_arm D cubic no4 no8 st' q).resolve_right absent).symm)

def Dyad.carrier (D : Dyad G) : Set V := {D.o,D.u,D.z,D.v,D.b,D.w,D.c}

theorem Dyad.flip_carrier (D : Dyad G) : D.flip.carrier=D.carrier := by
  ext; simp [Dyad.flip,Dyad.carrier]; tauto

private theorem no_center_edge (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t) (p : FourPath G s t) :
    ¬G.Adj t p.middle := by
  intro h
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.2.1.2.2 (unique_middle no4 nd.1.2.1 p.left p.leftMid st h)

private theorem dyad_of_first (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t)
    (p q : FourPath G s t) (first : p.first=q.first) (distinct : vertices p≠vertices q) :
    ∃ D : Dyad G, s∈D.carrier ∧ t∈D.carrier := by
  have nd := p.distinct
  have nq := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd nq
  have last : p.last≠q.last := fun eq => distinct (congrArg vertices (determined no4 p q first eq))
  have mid : p.middle≠q.middle := by
    intro eq
    exact last (unique_middle no4 nd.2.2.1.2 p.midRight p.right (eq ▸ q.midRight) q.right)
  have cross (a b : FourPath G s t) : a.middle≠b.last :=
    fun eq => no_center_edge no4 st a (eq ▸ b.right.symm)
  let D : Dyad G :=
    ⟨p.first,s,t,p.middle,p.last,q.middle,q.last,p.left.symm,st,p.leftMid,p.midRight,p.right,
      first ▸ q.leftMid,q.midRight,q.right,by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
        grind⟩
  exact ⟨D,by simp [D,Dyad.carrier],by simp [D,Dyad.carrier]⟩

private theorem dyad_of_edge (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (st : G.Adj s t) (p q : FourPath G s t) (distinct : vertices p≠vertices q) :
    ∃ D : Dyad G, s∈D.carrier := by
  rcases pentagon_overlap no4 no8 st p q with first|last
  · obtain ⟨D,h,_⟩ := dyad_of_first no4 st p q first distinct
    exact ⟨D,h⟩
  · obtain ⟨D,_,h⟩ := dyad_of_first no4 st.symm p.reverse q.reverse last (by simpa using distinct)
    exact ⟨D,h⟩

private theorem presented_common_edge [Fintype V] [DecidableRel G.Adj]
    (low : G.degree s≤3) {A B : Set V} (hp : Presented G s A) (hq : Presented G s B) :
    ∃ t, G.Adj s t ∧ ∃ p q : FourPath G s t, vertices p=A ∧ vertices q=B := by
  obtain ⟨t,p,st,rfl⟩ := hp
  obtain ⟨z,q,sz,rfl⟩ := hq
  by_cases tz : t=z
  · subst z; exact ⟨t,st,p,q,rfl,rfl⟩
  by_cases ft : q.first=t
  · exact ⟨t,st,p,ft ▸ shift sz q,rfl,by subst t; exact vertices_shift sz q⟩
  have pn := p.distinct
  have qn := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at pn qn
  have pos := three_neighbors low tz (Ne.symm ft) (Ne.symm qn.2.1.2.2) st sz q.left p.left
  rcases pos.resolve_left pn.2.1.2.2 with eq|eq
  · exact ⟨z,sz,eq ▸ shift st p,q,by subst z; exact vertices_shift st p,rfl⟩
  · have same {a b : V} (e : a=b) (r : FourPath G s a) :
        vertices (e ▸ r : FourPath G s b)=vertices r := by subst b; rfl
    exact ⟨q.first,q.left,eq ▸ shift st p,shift sz q,(same eq _).trans (vertices_shift st p),vertices_shift sz q⟩

/-- Any two distinct pentagons meeting at a subcubic vertex give a dyad
through that vertex once squares and octagons have been excluded. -/
theorem dyad_at [Fintype V] [DecidableRel G.Adj] (s : V) (low : G.degree s≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (two : ∃ A B : Set V, A≠B ∧ Presented G s A ∧ Presented G s B) :
    ∃ D : Dyad G, s∈D.carrier := by
  obtain ⟨A,B,ne,hp,hq⟩ := two
  obtain ⟨t,st,p,q,eq,eq'⟩ := presented_common_edge low hp hq
  exact dyad_of_edge no4 no8 st p q (fun h => ne (eq.symm.trans (h.trans eq')))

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

theorem cell_at [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x, G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (two : ∀ x, ∃ A B : Set V, A≠B ∧ Presented G x A ∧ Presented G x B) (x : V) :
    ∃ f : Fin 7 ↪ V, Erdos64PentagonBlocks.Cell G f ∧ x ∈ Set.range f := by
  obtain ⟨D,hx⟩ := dyad_at x (cubic _) no4 no8 (two x)
  rcases chord_of_density D cubic no4 no8 (two D.v) with h|h
  · obtain ⟨f,hf,eq⟩ := cell_of_chord D h
    exact ⟨f,hf,eq ▸ hx⟩
  · obtain ⟨f,hf,eq⟩ := cell_of_chord D.flip h
    exact ⟨f,hf,(eq.trans D.flip_carrier) ▸ hx⟩

/-- Rotate a copy of the five-cycle to start at a specified vertex. -/
theorem present_copy (c : (cycleGraph 5).Copy G) {x : V} (hx : x∈Set.range c) :
    Presented G x (Set.range c) := by
  obtain ⟨i,rfl⟩ := hx
  let f : Fin 5 ↪ V := ⟨fun j => c (i+j),fun _ _ h => add_left_cancel (c.injective h)⟩
  have edge (j : Fin 5) : G.Adj (f j) (f (j+1)) := by
    apply c.toHom.map_adj
    apply cycleGraph_adj.mpr
    right; abel
  let p : FourPath G (f 0) (f 4) := ⟨f 1,f 2,f 3,edge 0,edge 1,edge 2,edge 3,by simp⟩
  have start : f 0=c i := congrArg c (add_zero _)
  rw [←start]
  refine ⟨f 4,p,(edge 4).symm,?_⟩
  ext x
  change x∈({f 0,f 1,f 2,f 3,f 4} : Set V) ↔ x∈Set.range c
  constructor
  · intro hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩
    have eq : f (j-i)=c j := congrArg c (by abel)
    rw [←eq]
    generalize j-i=k
    fin_cases k <;> simp

theorem covered_by_cells [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x, G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (dense : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x∈Set.range p ∧ x∈Set.range q ∧ Set.range p≠Set.range q) (x : V) :
    ∃ f : Fin 7 ↪ V, Erdos64PentagonBlocks.Cell G f ∧ x∈Set.range f := by
  apply cell_at cubic no4 no8 _ x
  intro y
  obtain ⟨p,q,hp,hq,diff⟩ := dense y
  exact ⟨_,_,diff,present_copy p hp,present_copy q hq⟩

/-- At maximum degree three the triangle-free dense case always contains
a square or an octagon. -/
theorem triangle_free_dense [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (degree : ∀ x, G.degree x≤3) (no3 : ¬cycleGraph 3 ⊑ G)
    (dense : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x∈Set.range p ∧ x∈Set.range q ∧ Set.range p≠Set.range q) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  by_contra none
  have h4 : ¬cycleGraph 4 ⊑ G := fun h => none (.inl h)
  have h8 : ¬cycleGraph 8 ⊑ G := fun h => none (.inr h)
  obtain ⟨f,cell,_⟩ := covered_by_cells degree h4 h8 dense (Classical.arbitrary V)
  obtain ⟨_,_,_,_,_,_,ab,bc,ca⟩ := cell
  exact no3 (Erdos64HexagonFactor.cycle_of_ring G [f 4,f 5,f 6] (by simp) (by simp)
    (by simp [ab,bc]) (by simpa using ca))


private def Trapped (G : SimpleGraph V) (S : Set V) (s t : V) :=
  ∀ p : FourPath G s t, vertices p⊆S

private theorem Trapped.symm {S : Set V} (h : Trapped G S s t) : Trapped G S t s :=
  fun p => by simpa using h p.reverse

private theorem trapped_by_pair [Fintype V] [DecidableRel G.Adj] {S : Set V}
    (low : G.degree s≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (st : G.Adj s t)
    (p q : FourPath G s t) (sep : p.first≠q.first) (pin : vertices p⊆S) (qin : vertices q⊆S) :
    Trapped G S s t := by
  intro r
  have nd (w : FourPath G s t) : w.first≠t := by
    have hn := w.distinct; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    exact hn.2.1.2.2
  have same := (pentagon_overlap no4 no8 st p q).resolve_left sep
  rcases (three_neighbors low sep (nd p) (nd q) p.left q.left st r.left) with h|h|h
  · have last := (pentagon_overlap no4 no8 st r q).resolve_left (fun e => sep (h.symm.trans e))
    exact determined no4 r p h (last.trans same.symm) ▸ pin
  · have last := (pentagon_overlap no4 no8 st r p).resolve_left (fun e => sep (e.symm.trans h))
    exact determined no4 r q h (last.trans same) ▸ qin
  · exact (nd r h).elim

private theorem trapped_between_two [Fintype V] [DecidableRel G.Adj] {S : Set V} {a b : V}
    (low : G.degree s≤3) (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b)
    (first : Trapped G S s a) (second : Trapped G S s b) (st : G.Adj s t) (p : FourPath G s t) :
    vertices p⊆S := by
  by_cases ta : t=a
  · subst t; exact first p
  by_cases tb : t=b
  · subst t; exact second p
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  rcases three_neighbors low ab (Ne.symm ta) (Ne.symm tb) sa sb st p.left with h|h|h
  · exact (turn_vertices st p h) ▸ first.symm (turn st p h)
  · exact (turn_vertices st p h) ▸ second.symm (turn st p h)
  · exact (nd.2.1.2.2 h).elim

private theorem trapped_triangle [Fintype V] [DecidableRel G.Adj] {S : Set V} {a b c : V}
    (low : G.degree s≤3) (no4 : ¬cycleGraph 4 ⊑ G) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (link : G.Adj b c)
    (safe : Trapped G S s a) (st : G.Adj s t) (p : FourPath G s t) : vertices p⊆S := by
  by_cases ta : t=a
  · subst t; exact safe p
  by_cases fa : p.first=a
  · exact (turn_vertices st p fa) ▸ safe.symm (turn st p fa)
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have exclude : ¬G.Adj p.first t := by
    intro chord
    exact nd.2.2.1.2 (unique_middle no4 nd.2.1.2.1 p.leftMid p.midRight chord p.right.symm)
  have x := (three_neighbors low ab ac bc sa sb sc st).resolve_left ta
  have y := (three_neighbors low ab ac bc sa sb sc p.left).resolve_left fa
  grind [SimpleGraph.Adj.symm]

/-- An embedded seven-vertex piece contains every pentagon touching it. -/
theorem trapped_cell [Fintype V] [DecidableRel G.Adj] (f : Fin 7 ↪ V) (cell : Erdos64PentagonBlocks.Cell G f)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (x : V) (hx : x∈Set.range f) {A : Set V} (pent : Presented G x A) : A⊆Set.range f := by
  obtain ⟨e01,e02,e03,e14,e25,e36,e45,e56,e64⟩ := cell
  have build {i j a b c d e z : Fin 7} (edge : G.Adj (f i) (f j)) (distinct : a≠d)
      (P : FourPath G (f i) (f j)) (Pcoords : P.first=f a ∧ P.middle=f b ∧ P.last=f c)
      (Q : FourPath G (f i) (f j)) (Qcoords : Q.first=f d ∧ Q.middle=f e ∧ Q.last=f z) :
      Trapped G (Set.range f) (f i) (f j) := by
    refine trapped_by_pair (low _) no4 no8 edge P Q (by rw [Pcoords.1,Qcoords.1]; simpa) ?_ ?_
    · simp [vertices,Pcoords.1,Pcoords.2.1,Pcoords.2.2,Set.insert_subset_iff]
    · simp [vertices,Qcoords.1,Qcoords.2.1,Qcoords.2.2,Set.insert_subset_iff]
  have h01 : Trapped G (Set.range f) (f 0) (f 1) :=
    build (a:=2) (b:=5) (c:=4) (d:=3) (e:=6) (z:=4) e01 (by decide)
      ⟨f 2,f 5,f 4,e02,e25,e45.symm,e14.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 3,f 6,f 4,e03,e36,e64,e14.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h41 : Trapped G (Set.range f) (f 4) (f 1) :=
    build (a:=5) (b:=2) (c:=0) (d:=6) (e:=3) (z:=0) e14.symm (by decide)
      ⟨f 5,f 2,f 0,e45,e25.symm,e02.symm,e01,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 6,f 3,f 0,e64.symm,e36.symm,e03.symm,e01,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h02 : Trapped G (Set.range f) (f 0) (f 2) :=
    build (a:=1) (b:=4) (c:=5) (d:=3) (e:=6) (z:=5) e02 (by decide)
      ⟨f 1,f 4,f 5,e01,e14,e45,e25.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 3,f 6,f 5,e03,e36,e56.symm,e25.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h52 : Trapped G (Set.range f) (f 5) (f 2) :=
    build (a:=4) (b:=1) (c:=0) (d:=6) (e:=3) (z:=0) e25.symm (by decide)
      ⟨f 4,f 1,f 0,e45.symm,e14.symm,e01.symm,e02,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 6,f 3,f 0,e56,e36.symm,e03.symm,e02,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h03 : Trapped G (Set.range f) (f 0) (f 3) :=
    build (a:=1) (b:=4) (c:=6) (d:=2) (e:=5) (z:=6) e03 (by decide)
      ⟨f 1,f 4,f 6,e01,e14,e64.symm,e36.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 2,f 5,f 6,e02,e25,e56,e36.symm,by simp⟩ ⟨rfl,rfl,rfl⟩
  have h63 : Trapped G (Set.range f) (f 6) (f 3) :=
    build (a:=4) (b:=1) (c:=0) (d:=5) (e:=2) (z:=0) e36.symm (by decide)
      ⟨f 4,f 1,f 0,e64,e14.symm,e01.symm,e03,by simp⟩ ⟨rfl,rfl,rfl⟩
      ⟨f 5,f 2,f 0,e56.symm,e25.symm,e02.symm,e03,by simp⟩ ⟨rfl,rfl,rfl⟩
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨t,p,st,rfl⟩ := pent
  fin_cases i
  · exact trapped_between_two (low _) (by simp) e01 e02 h01 h02 st p
  · exact trapped_between_two (low _) (by simp) e01.symm e14 h01.symm h41.symm st p
  · exact trapped_between_two (low _) (by simp) e02.symm e25 h02.symm h52.symm st p
  · exact trapped_between_two (low _) (by simp) e03.symm e36 h03.symm h63.symm st p
  · exact trapped_triangle (low _) no4 (by simp) (by simp) (by simp) e14.symm e45 e64.symm e56 h41 st p
  · exact trapped_triangle (low _) no4 (by simp) (by simp) (by simp) e25.symm e45.symm e56 e64.symm h52 st p
  · exact trapped_triangle (low _) no4 (by simp) (by simp) (by simp) e36.symm e64 e56.symm e45 h63 st p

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

private theorem with_center (f : Fin 7 ↪ V) (cell : Erdos64PentagonBlocks.Cell G f)
    {x : V} (hx : x∈Set.range f) : ∃ c : (cycleGraph 5).Copy G, f 0∈Set.range c ∧ x∈Set.range c := by
  obtain ⟨a,b,c,d,e,z,g,h,k⟩ := cell
  let P : FourPath G (f 0) (f 1) := ⟨f 2,f 5,f 4,b,e,g.symm,d.symm,by simp⟩
  let Q : FourPath G (f 0) (f 1) := ⟨f 3,f 6,f 4,c,z,k,d.symm,by simp⟩
  obtain ⟨p,pa⟩ := copy_of_pentagon a P
  obtain ⟨q,qa⟩ := copy_of_pentagon a Q
  have first : f 0∈Set.range p := by simp [pa,vertices,P]
  have second : f 0∈Set.range q := by simp [qa,vertices,Q]
  obtain ⟨i,rfl⟩ := hx
  have incl : f i∈Set.range p ∨ f i∈Set.range q := by
    fin_cases i <;> simp [pa,qa,vertices,P,Q]
  exact incl.elim (fun h => ⟨_,first,h⟩) (fun h => ⟨_,second,h⟩)

/-- Two pieces with a common vertex have identical vertex sets. -/
theorem cells_equal [Fintype V] [DecidableRel G.Adj] (f g : Fin 7 ↪ V)
    (cf : Erdos64PentagonBlocks.Cell G f) (cg : Erdos64PentagonBlocks.Cell G g)
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {x : V} (xf : x∈Set.range f) (xg : x∈Set.range g) : Set.range f=Set.range g := by
  have sub {a b : Fin 7 ↪ V} (ca : Erdos64PentagonBlocks.Cell G a) (cb : Erdos64PentagonBlocks.Cell G b)
      (xa : x∈Set.range a) (xb : x∈Set.range b) : Set.range a⊆Set.range b := by
    obtain ⟨p,root,through⟩ := with_center a ca xa
    have center := trapped_cell b cb low no4 no8 x xb (present_copy p through) root
    intro y hy
    obtain ⟨q,root',through'⟩ := with_center a ca hy
    exact trapped_cell b cb low no4 no8 _ center (present_copy q root') through'
  exact Set.Subset.antisymm (sub cf cg xf xg) (sub cg cf xg xf)

/-- There is a disjoint partition by actual embedded cells. -/
theorem cell_partition {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (low : ∀ x, G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (dense : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x∈Set.range p ∧ x∈Set.range q ∧ Set.range p≠Set.range q) :
    ∃ (Q : Type) (_ : Fintype Q) (e : Q × Fin 7 ≃ V),
      ∀ q, Erdos64PentagonBlocks.Cell G
        (Function.Embedding.trans (show Fin 7 ↪ Q × Fin 7 from ⟨fun i => (q,i),fun _ _ h => congrArg Prod.snd h⟩)
          e.toEmbedding) := by
  classical
  let Q := {S : Set V // ∃ f : Fin 7 ↪ V, Erdos64PentagonBlocks.Cell G f ∧ Set.range f=S}
  let a (q : Q) := q.property.choose
  have spec (q : Q) : Erdos64PentagonBlocks.Cell G (a q) ∧ Set.range (a q)=q.val := q.property.choose_spec
  let j (z : Q × Fin 7) := a z.1 z.2
  have inj : Function.Injective j := by
    rintro ⟨q,i⟩ ⟨r,k⟩ eq
    change a q i=a r k at eq
    have ranges := cells_equal (a q) (a r) (spec q).1 (spec r).1 low no4 no8 ⟨i,rfl⟩ ⟨k,eq.symm⟩
    have same : q=r := Subtype.ext ((spec q).2.symm.trans (ranges.trans (spec r).2))
    subst r
    exact Prod.ext rfl ((a q).injective eq)
  have surj : Function.Surjective j := by
    intro x
    obtain ⟨f,hf,hx⟩ := covered_by_cells low no4 no8 dense x
    let q : Q := ⟨Set.range f,f,hf,rfl⟩
    have placed : x∈Set.range (a q) := (spec q).2 ▸ hx
    obtain ⟨i,hi⟩ := placed
    exact ⟨(q,i),hi⟩
  exact ⟨Q,inferInstance,Equiv.ofBijective j ⟨inj,surj⟩,fun q => (spec q).1⟩

end Erdos64PentagonClusters
