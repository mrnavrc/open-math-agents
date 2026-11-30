import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2
import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic

/-! Overlapping pentagons in cubic graphs. Every graph has arbitrary finite order. -/
namespace Erdos64HexagonFactor
open SimpleGraph Finset Function

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Join pairwise vertex-disjoint paths around a cycle of blocks. The length
is the sum of the block vertex counts, including singleton closing blocks. -/
theorem glue_blocks {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (block : Fin n → List V) (nonempty : ∀ i, block i ≠ [])
    (unique : ∀ i, (block i).Nodup) (within : ∀ i, (block i).IsChain G.Adj)
    (apart : ∀ i j, i≠j → (block i).Disjoint (block j))
    (link : ∀ i, G.Adj ((block i).getLast (nonempty i)) ((block (i+1)).head (nonempty _)))
    (large : 3 ≤ ∑ i, (block i).length) : cycleGraph (∑ i, (block i).length) ⊑ G := by
  classical
  let l := List.ofFn block
  have nz : n ≠ 0 := NeZero.ne n
  have hl : l ≠ [] := by simp [l,nz]
  have hn : [] ∉ l := by simpa [l,List.mem_ofFn] using (show ∀ i, ¬ block i=[] from nonempty)
  have len : l.flatten.length = ∑ i, (block i).length := by
    simp [l,List.length_flatten,List.sum_ofFn,Function.comp_def]
  rw [← len] at large ⊢
  apply cycle_of_ring G _ large
  · apply List.nodup_flatten.mpr
    refine ⟨?_,List.pairwise_ofFn.mpr (fun {_ _} h => apart _ _ (ne_of_lt h))⟩
    simpa [l,List.mem_ofFn] using unique
  · apply (List.isChain_flatten hn).mpr
    refine ⟨?_,List.isChain_ofFn.mpr ?_⟩
    · simpa [l,List.mem_ofFn] using within
    · intro i hi x hx y hy
      let a : Fin n := ⟨i,by omega⟩
      let b : Fin n := ⟨i+1,hi⟩
      have next : a+1=b := Fin.ext (by simp [a,b,Fin.val_add,Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show 1<n by omega)])
      change x ∈ (block a).getLast? at hx
      change y ∈ (block b).head? at hy
      simp only [List.getLast?_eq_some_getLast (nonempty a),Option.mem_some_iff] at hx
      simp only [List.head?_eq_some_head (nonempty b),Option.mem_some_iff] at hy
      subst x; subst y
      simpa [next] using link a
  · intro h
    let last : Fin n := ⟨n-1,by omega⟩
    have wrap : last+1=0 := by
      apply Fin.ext
      simp [last,Fin.val_add,Nat.add_mod_mod,show n-1+1=n by omega]
    have lastEq : l.getLast hl = block last := by simp [l,List.getLast_eq_getElem,last]
    have headEq : l.head hl = block 0 := by simp [l,List.head_eq_getElem]
    rw [List.head_flatten_eq_head_head h (headEq ▸ nonempty 0),List.getLast_flatten_eq_getLast_getLast h (lastEq ▸ nonempty last)]
    simpa [lastEq,headEq,wrap] using link last

end Erdos64HexagonFactor

namespace Erdos64FourPaths
open SimpleGraph Erdos64HexagonFactor
variable {V : Type*} {G : SimpleGraph V} {s t : V}

/-- Internal vertices are ordered from the specified first endpoint. -/
structure FourPath (G : SimpleGraph V) (s t : V) where
  first : V
  middle : V
  last : V
  left : G.Adj s first
  leftMid : G.Adj first middle
  midRight : G.Adj middle last
  right : G.Adj last t
  distinct : [s,first,middle,last,t].Nodup

private theorem equal_coords (p q : FourPath G s t)
    (a : p.first=q.first) (b : p.middle=q.middle) (c : p.last=q.last) : p=q := by
  cases p; cases q; simp_all

def FourPath.reverse (p : FourPath G s t) : FourPath G t s :=
  ⟨p.last,p.middle,p.first,p.right.symm,p.midRight.symm,p.leftMid.symm,p.left.symm,
    by change [s,p.first,p.middle,p.last,t].reverse.Nodup; exact List.nodup_reverse.mpr p.distinct⟩

private theorem unique_middle (no4 : ¬cycleGraph 4 ⊑ G) {a b x y : V}
    (ab : a≠b) (ax : G.Adj a x) (xb : G.Adj x b) (ay : G.Adj a y) (yb : G.Adj y b) : x=y := by
  by_contra xy
  exact no4 (cycle_of_ring G [a,x,b,y] (by simp)
    (by simp [ab,xy,ax.ne,xb.ne,ay.ne,yb.ne.symm]) (by simp [ax,xb,yb.symm]) (by simpa using ay.symm))

theorem determined (no4 : ¬cycleGraph 4 ⊑ G) (p q : FourPath G s t)
    (x : p.first=q.first) (y : p.last=q.last) : p=q := by
  have nd := p.distinct
  have ne : p.first≠p.last := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd; exact nd.2.1.2.1
  apply equal_coords p q x _ y
  exact unique_middle no4 ne p.leftMid p.midRight (x ▸ q.leftMid) (y ▸ q.midRight)

private theorem last_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (p : FourPath G s t) : ¬G.Adj s p.last := by
  intro extra
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.1.2.1 (unique_middle no4 nd.2.1.2.1 p.left.symm extra p.leftMid p.midRight)

/-- Two paths with distinct first edges and distinct last edges would give
an octagon. Triangle-freeness is only needed at the two endpoints. -/
private theorem overlap_of_middle (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (avoidS : ∀ p : FourPath G s t, ¬G.Adj s p.middle)
    (avoidT : ∀ p : FourPath G s t, ¬G.Adj t p.middle)
    (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last := by
  by_contra! sep
  have nd := p.distinct
  have nq := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd nq
  have m : p.middle≠q.middle := by
    intro h
    exact sep.1 (unique_middle no4 nd.1.2.1 p.left p.leftMid q.left (h ▸ q.leftMid))
  have cross (a b : FourPath G s t) : a.first≠b.last :=
    fun h => last_not_neighbor no4 b (h ▸ a.left)
  have leftM (a b : FourPath G s t) : a.first≠b.middle :=
    fun h => avoidS b (h ▸ a.left)
  have lastM (a b : FourPath G s t) : a.last≠b.middle :=
    fun h => avoidT b (h ▸ a.right.symm)
  apply no8 (cycle_of_ring G [s,p.first,p.middle,p.last,t,q.last,q.middle,q.first] (by simp) ?_
    (by simp [p.left,p.leftMid,p.midRight,p.right,q.right.symm,q.midRight.symm,q.leftMid.symm])
    (by simpa using q.left.symm))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
  grind

/-- In a square-free graph all pentagons are induced. -/
private theorem middle_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t)
    (p : FourPath G s t) : ¬G.Adj s p.middle := by
  intro sm
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.2.2.1.2 (unique_middle no4 nd.1.2.2.1 sm p.midRight st p.right.symm)

/-- Two pentagons sharing an edge must share one of its adjacent edges.
There is no degree, girth, bipartition, finiteness or packing hypothesis. -/
theorem pentagon_overlap (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (st : G.Adj s t) (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last :=
  overlap_of_middle no4 no8 (middle_not_neighbor no4 st)
    (fun r => middle_not_neighbor no4 st.symm r.reverse) p q

end Erdos64FourPaths

namespace Erdos64PentagonBlocks
open SimpleGraph Finset Erdos64HexagonFactor
variable {V : Type*} {G : SimpleGraph V}

/-- Vertex zero is the center, 1,2,3 are the ports, and 4,5,6 are the
vertices of the outer triangle, joined to their respective ports. -/
def Cell (G : SimpleGraph V) (v : Fin 7 ↪ V) : Prop :=
  G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2) ∧ G.Adj (v 0) (v 3) ∧
  G.Adj (v 1) (v 4) ∧ G.Adj (v 2) (v 5) ∧ G.Adj (v 3) (v 6) ∧
  G.Adj (v 4) (v 5) ∧ G.Adj (v 5) (v 6) ∧ G.Adj (v 6) (v 4)

end Erdos64PentagonBlocks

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

end Erdos64PentagonClusters

namespace Erdos64DyadFactor
open SimpleGraph Function Finset Erdos64HexagonFactor

inductive Node where
  | mid
  | pole (endBit : Bool)
  | side (wing endBit : Bool)
  deriving DecidableEq, Fintype

open Node
abbrev Port := Option (Bool × Bool)

def port : Port → Node
  | none => mid
  | some (w,b) => side w b

/-- The two poles are joined by one two-edge arm and two three-edge arms. -/
def Edge : Node → Node → Prop
  | mid,pole _ | pole _,mid => True
  | pole a,side _ b | side _ b,pole a => a=b
  | side w a,side z b => w=z ∧ a≠b
  | _,_ => False

private theorem edge_symm {a b} (h : Edge a b) : Edge b a := by
  cases a <;> cases b <;> simp_all [Edge,eq_comm]

/-- Count the vertices of the internal path. This accounts for the edge
to the next piece when the paths are joined around a cycle. -/
def Route (a b : Port) (n : ℕ) :=
  ∃ l : List Node, l.length=n ∧ l.Nodup ∧ l.IsChain Edge ∧
    l.head?=some (port a) ∧ l.getLast?=some (port b)

private theorem backwards {a b n} (r : Route a b n) : Route b a n := by
  obtain ⟨l,len,nd,ed,h,t⟩ := r
  refine ⟨l.reverse,by simpa using len,List.nodup_reverse.mpr nd,?_,by simpa using t,by simpa using h⟩
  exact (List.isChain_reverse.mpr (ed.imp (fun _ _ e => edge_symm e)))

def Regular (a b : Port) := a=none ∧ b≠none ∨ b=none ∧ a≠none

private theorem middle_paths (w b : Bool) :
    Route none (some (w,b)) 3 ∧ Route none (some (w,b)) 4 ∧
    Route none (some (w,b)) 6 ∧ Route none (some (w,b)) 7 := by
  refine ⟨⟨[mid,pole b,side w b],?_⟩,
    ⟨[mid,pole (!b),side w (!b),side w b],?_⟩,
    ⟨[mid,pole (!b),side (!w) (!b),side (!w) b,pole b,side w b],?_⟩,
    ⟨[mid,pole b,side (!w) b,side (!w) (!b),pole (!b),side w (!b),side w b],?_⟩⟩
  all_goals simp [port,Edge]

private theorem regular_paths {a b} (reg : Regular a b) :
    Route a b 3 ∧ Route a b 4 ∧ Route a b 6 ∧ Route a b 7 := by
  rcases reg with ⟨rfl,nb⟩|⟨rfl,na⟩
  · obtain ⟨⟨w,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp nb
    exact middle_paths w b
  · obtain ⟨⟨w,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp na
    obtain ⟨h,j,k,l⟩ := middle_paths w b
    exact ⟨backwards h,backwards j,backwards k,backwards l⟩

private def Closing (a b : Port) :=
  (∃ lo, 2≤lo ∧ lo≤4 ∧ Route a b lo) ∧ (∃ hi, 6≤hi ∧ hi≤7 ∧ Route a b hi) ∧
    (Route a b 4 ∨ Route a b 5)

private theorem closing_paths {a b : Port} (ne : a≠b) : Closing a b := by
  by_cases regular : Regular a b
  · obtain ⟨r,s,t,_⟩ := regular_paths regular
    exact ⟨⟨3,by decide,by decide,r⟩,⟨6,by decide,by decide,t⟩,.inl s⟩
  obtain ⟨⟨w,i⟩,rfl⟩ : ∃ v, a=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact regular (.inl ⟨rfl,Ne.symm ne⟩))
  obtain ⟨⟨z,j⟩,rfl⟩ : ∃ v, b=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact regular (.inr ⟨rfl,ne⟩))
  by_cases wing : w=z
  · subst z
    have opposite : j=(!i) := by cases i <;> cases j <;> simp_all
    subst j
    refine ⟨⟨2,by decide,by decide,[side w i, side w (!i)],?_⟩,
      ⟨6,by decide,by decide,[side w i,pole i,side (!w) i,side (!w) (!i),pole (!i),side w (!i)],?_⟩,
      .inr ⟨[side w i,pole i,mid,pole (!i),side w (!i)],?_⟩⟩
    all_goals simp [Edge,port]
  · have other : z=(!w) := by cases z <;> cases w <;> simp_all
    subst z
    by_cases same : i=j
    · subst j
      refine ⟨⟨3,by decide,by decide,[side w i,pole i,side (!w) i],?_⟩,
        ⟨6,by decide,by decide,[side w i,pole i,mid,pole (!i),side (!w) (!i),side (!w) i],?_⟩,
        .inr ⟨[side w i,side w (!i),pole (!i),side (!w) (!i),side (!w) i],?_⟩⟩
      all_goals simp [Edge,port]
    · have opposite : j=(!i) := by cases i <;> cases j <;> simp_all
      subst j
      refine ⟨⟨4,by decide,by decide,[side w i,pole i,side (!w) i,side (!w) (!i)],?_⟩,
        ⟨7,by decide,by decide,[side w i,side w (!i),pole (!i),mid,pole i,side (!w) i,side (!w) (!i)],?_⟩,
        .inr ⟨[side w i,pole i,mid,pole (!i),side (!w) (!i)],?_⟩⟩
      all_goals simp [Edge,port]

private theorem bits {m k : ℕ} (hk : k ≤ m) : ∃ f : Fin m → ℕ, (∀ i, f i≤1) ∧ ∑ i, f i=k := by
  induction m generalizing k with
  | zero => exact ⟨Fin.elim0,(fun i => i.elim0),by simp_all⟩
  | succ m ih =>
    by_cases zero : k=0
    · exact ⟨fun _ => 0,by simp,by simp [zero]⟩
    obtain ⟨f,small,sum⟩ := ih (k:=k-1) (by omega)
    exact ⟨Fin.cons 1 f,Fin.cases (by simp) (fun i => by simpa using small i),
      by rw [Fin.sum_univ_succ]; simp [sum]; omega⟩

/-- Independent choices in m regular pieces give the full interval
[3m,7m] as soon as m≥2. Their extra contributions are 3x+y. -/
theorem regular_interval {m n : ℕ} (hm : 2 ≤ m) (lo : 3*m≤n) (hi : n≤7*m)
    (a b : Fin m → Port) (good : ∀ i, Regular (a i) (b i)) :
    ∃ f : Fin m → ℕ, (∀ i, Route (a i) (b i) (f i)) ∧ ∑ i, f i=n := by
  let d := n-3*m
  let x := min m (d/3)
  let y := d-3*x
  have hx : x ≤ m := min_le_left .. 
  have hy : y ≤ m := by dsimp [y,x,d]; omega
  have eq : 3*m+3*x+y=n := by dsimp [y,x,d]; omega
  obtain ⟨A,As,At⟩ := bits hx
  obtain ⟨B,Bs,Bt⟩ := bits hy
  refine ⟨fun i => 3+3*A i+B i,fun i => ?_,?_⟩
  · obtain ⟨f,g,h,k⟩ := regular_paths (good i)
    have := As i; have := Bs i
    have cases' : 3+3*A i+B i=3 ∨ 3+3*A i+B i=4 ∨ 3+3*A i+B i=6 ∨ 3+3*A i+B i=7 := by omega
    change Route (a i) (b i) (3+3*A i+B i)
    rcases cases' with eq|eq|eq|eq <;> rw [eq] <;> assumption
  · simp only [sum_add_distrib,←mul_sum,At,Bt,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega

variable {Q V : Type*} {G : SimpleGraph V}

def Edges (G : SimpleGraph V) (e : Q × Node ↪ V) :=
  ∀ q a b, Edge a b → G.Adj (e (q,a)) (e (q,b))

private theorem join_routes {m n : ℕ} (e : Q × Node ↪ V) (edges : Edges G e)
    (q : Fin (m+1) ↪ Q) (a b : Fin (m+1) → Port)
    (link : ∀ i, G.Adj (e (q i,port (b i))) (e (q (i+1),port (a (i+1)))))
    (f : Fin (m+1) → ℕ) (routes : ∀ i, Route (a i) (b i) (f i))
    (sum : ∑ i, f i=n) (large : 3≤n) : cycleGraph n ⊑ G := by
  classical
  choose l len nd chain first last using routes
  let F (i : Fin (m+1)) : Node ↪ V := ⟨fun x => e (q i,x),fun _ _ h => congrArg Prod.snd (e.injective h)⟩
  let B (i : Fin (m+1)) := (l i).map (F i)
  have nz (i) : B i≠[] := by
    have h := first i
    intro eq
    have h' : l i=[] := List.map_eq_nil_iff.mp eq
    simp [h'] at h
  have size : ∑ i, (B i).length=n := by simpa [B,len] using sum
  rw [←size]
  apply glue_blocks G B nz (fun i => (nd i).map (F i).injective)
    (fun i => (List.isChain_map _).mpr ((chain i).imp (fun u v h => edges (q i) u v h)))
  · intro i j ij x hi hj
    obtain ⟨u,_,eu⟩ := List.mem_map.mp hi
    obtain ⟨v,_,ev⟩ := List.mem_map.mp hj
    exact ij (q.injective (congrArg (fun z : Q × Node => z.1) (e.injective (eu.trans ev.symm))))
  · intro i
    have fst (j) : (B j).head (nz j)=e (q j,port (a j)) := by
      have eq : (B j).head?=some (e (q j,port (a j))) := by simp [B,first,F]; rfl
      simpa [List.head?_eq_some_head (nz j)] using eq
    have lst (j) : (B j).getLast (nz j)=e (q j,port (b j)) := by
      have eq : (B j).getLast?=some (e (q j,port (b j))) := by simp [B,last,F]; rfl
      simpa [List.getLast?_eq_some_getLast (nz j)] using eq
    rw [fst,lst]; exact link i
  · rwa [size]

private theorem add_closing {m n : ℕ} (e : Q × Node ↪ V) (edges : Edges G e)
    (q : Fin (m+1) ↪ Q) (a b : Fin (m+1) → Port)
    (link : ∀ i, G.Adj (e (q i,port (b i))) (e (q (i+1),port (a (i+1)))))
    {c : ℕ} (close : Route (a 0) (b 0) c) {f : Fin m → ℕ}
    (routes : ∀ i, Route (a i.succ) (b i.succ) (f i)) (sum : c+∑ i, f i=n)
    (large : 3≤n) : cycleGraph n ⊑ G := by
  apply join_routes e edges q a b link (Fin.cons c f) (Fin.cases close routes) _ large
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] using sum

/-- A return with m+1 pieces and m prescribed central turns. Two pieces
give an octagon. For m≥2 every length from 3m+4 to 7m+6 occurs. -/
theorem return_interval {m : ℕ} (hm : 2 ≤ m) (e : Q × Node ↪ V) (edges : Edges G e)
    (q : Fin (m+1) ↪ Q) (a b : Fin (m+1) → Port)
    (link : ∀ i, G.Adj (e (q i,port (b i))) (e (q (i+1),port (a (i+1)))))
    (ne : a 0≠b 0) (good : ∀ i : Fin m, Regular (a i.succ) (b i.succ))
    {n : ℕ} (lo : 3*m+4≤n) (hi : n≤7*m+6) : cycleGraph n ⊑ G := by
  obtain ⟨⟨s,sl,sh,sr⟩,⟨t,tl,th,tr⟩,_⟩ := closing_paths ne
  have fill {c : ℕ} (r : Route (a 0) (b 0) c) (left : 3*m+c≤n) (right : n≤7*m+c) : cycleGraph n ⊑ G := by
    obtain ⟨f,p,total⟩ := regular_interval (n:=n-c) hm (by omega) (by omega)
      (fun i => a i.succ) (fun i => b i.succ) good
    exact add_closing e edges q a b link r p (by rw [total]; omega) (by omega)
  by_cases small : n≤7*m+s
  · exact fill sr (by omega) small
  · exact fill tr (by omega) (by omega)

theorem return_dyadic {m : ℕ} (hm : 1 ≤ m) (e : Q × Node ↪ V) (edges : Edges G e)
    (q : Fin (m+1) ↪ Q) (a b : Fin (m+1) → Port)
    (link : ∀ i, G.Adj (e (q i,port (b i))) (e (q (i+1),port (a (i+1)))))
    (ne : a 0≠b 0) (good : ∀ i : Fin m, Regular (a i.succ) (b i.succ)) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases two : m=1
  · subst m
    refine ⟨3,by decide,?_⟩
    obtain ⟨_,_,r|r⟩ := closing_paths ne
    · exact add_closing e edges q a b link r (f:=fun _ => 4) (fun i => (regular_paths (good i)).2.1) (by simp) (by decide)
    · exact add_closing e edges q a b link r (f:=fun _ => 3) (fun i => (regular_paths (good i)).1) (by simp) (by decide)
  let k := (3*m+3).log2
  have nz : 3*m+3≠0 := by omega
  have lower : 2^k≤3*m+3 := (Nat.le_log2 nz).mp le_rfl
  have upper : 3*m+3<2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self k)
  have one : 1≤k := (Nat.le_log2 nz).mpr (by norm_num)
  exact ⟨k+1,by omega,return_interval (by omega) e edges q a b link ne good (by omega) (by rw [pow_succ]; omega)⟩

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

private theorem remaining_neighbor [Fintype V] [DecidableRel G.Adj] {s a b : V}
    (deg : G.degree s=3) (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b) :
    ∃! x, G.Adj s x ∧ x≠a ∧ x≠b := by
  classical
  have ex : ∃ x, G.Adj s x ∧ x≠a ∧ x≠b := by
    by_contra none
    have sub : G.neighborFinset s ⊆ {a,b} := by
      intro x hx
      have adj := (G.mem_neighborFinset _ _).mp hx
      by_contra h; simp only [mem_insert,mem_singleton,not_or] at h
      exact none ⟨x,adj,h⟩
    have h := (card_le_card sub).trans (card_le_two (a:=a) (b:=b))
    rw [G.card_neighborFinset_eq_degree,deg] at h; omega
  obtain ⟨x,sx,xa,xb⟩ := ex
  refine ⟨x,⟨sx,xa,xb⟩,?_⟩
  rintro y ⟨sy,ya,yb⟩
  exact ((three_neighbors deg.le ab xa.symm xb.symm sa sb sx sy).resolve_left ya).resolve_left yb

private def n1 : Port → Node
  | none => pole false
  | some (_,b) => pole b

private def n2 : Port → Node
  | none => pole true
  | some (w,b) => side w (!b)

private theorem inner (p : Port) (x : Node) : Edge (port p) x ↔ x=n1 p ∨ x=n2 p := by
  cases p with
  | none => cases x with
            | pole b => cases b <;> simp [port,Edge,n1,n2]
            | _ => simp [port,Edge,n1,n2]
  | some z =>
    obtain ⟨w,b⟩ := z
    cases x with
    | mid => simp [port,Edge,n1,n2]
    | pole i => simp [port,Edge,n1,n2]
    | side t i => cases b <;> cases i <;> simp [port,Edge,n1,n2,eq_comm]

private theorem internal_ne (p : Port) : n1 p≠n2 p := by
  rcases p with _|⟨w,b⟩ <;> simp [n1,n2]

private theorem port_inj : Injective port := by
  rintro (_|⟨w,b⟩) (_|⟨v,c⟩) h <;> simp_all [port]

private def loc (e : Q × Node ≃ V) (z : Q × Port) := e (z.1,port z.2)

private def Spare (G : SimpleGraph V) (e : Q × Node ≃ V) (z w : Q × Port) :=
  G.Adj (loc e z) (loc e w) ∧ ¬(z.1=w.1 ∧ Edge (port z.2) (port w.2))

private theorem spare_symm {e : Q × Node ≃ V} {z w : Q × Port} (s : Spare G e z w) : Spare G e w z :=
  ⟨s.1.symm,fun h => s.2 ⟨h.1.symm,edge_symm h.2⟩⟩

private theorem port_matching [Fintype V] [DecidableRel G.Adj] (e : Q × Node ≃ V)
    (edges : Edges G e.toEmbedding) (degree : ∀ v, G.degree v=3) :
    ∃ mate : Q × Port → Q × Port, Involutive mate ∧ ∀ z, Spare G e z (mate z) := by
  classical
  have equival (q r : Q) (p : Port) (j : Node) :
      (e (r,j)≠e (q,n1 p) ∧ e (r,j)≠e (q,n2 p)) ↔ ¬(q=r ∧ Edge (port p) j) := by
    rw [inner]
    constructor
    · rintro ⟨ha,hb⟩ ⟨rfl,h|h⟩
      · exact ha (h ▸ rfl)
      · exact hb (h ▸ rfl)
    · intro denied
      constructor <;> intro eq
      · have eq' := e.injective eq
        exact denied ⟨(congrArg Prod.fst eq').symm,.inl (congrArg Prod.snd eq')⟩
      · have eq' := e.injective eq
        exact denied ⟨(congrArg Prod.fst eq').symm,.inr (congrArg Prod.snd eq')⟩
  have choose (z : Q × Port) : ∃! w : Q × Port, Spare G e z w := by
    obtain ⟨q,p⟩ := z
    have a := edges q _ _ ((inner p (n1 p)).mpr (.inl rfl))
    have b := edges q _ _ ((inner p (n2 p)).mpr (.inr rfl))
    have diff : e (q,n1 p) ≠ e (q,n2 p) := fun h => internal_ne p (congrArg Prod.snd (e.injective h))
    obtain ⟨x,⟨sx,xa,xb⟩,unique⟩ := remaining_neighbor (degree (e (q,port p))) diff a b
    obtain ⟨⟨r,j⟩,rfl⟩ := e.surjective x
    have avoid := (equival q r p j).mp ⟨xa,xb⟩
    have isPort : ∃ k : Port, j=port k := by
      cases j with
      | mid => exact ⟨none,rfl⟩
      | side w b => exact ⟨some (w,b),rfl⟩
      | pole t =>
        have h := three_neighbors (degree (e (r,pole t))).le
          (by simp : e (r,mid)≠e (r,side false t)) (by simp : e (r,mid)≠e (r,side true t))
          (by simp : e (r,side false t)≠e (r,side true t))
          (edges r _ _ (show Edge (pole t) mid from trivial))
          (edges r _ _ (show Edge (pole t) (side false t) from rfl))
          (edges r _ _ (show Edge (pole t) (side true t) from rfl)) sx.symm
        rcases h with h|h|h
        all_goals
          have coord := e.injective h
          have label := congrArg Prod.snd coord
          simp only at label
          exact (avoid ⟨congrArg Prod.fst coord,by rw [label]; trivial⟩).elim
    obtain ⟨k,rfl⟩ := isPort
    refine ⟨(r,k),⟨sx,avoid⟩,?_⟩
    rintro ⟨u,v⟩ sv
    have eq := unique (e (u,port v)) ⟨sv.1,(equival q u p (port v)).mpr sv.2⟩
    have coord := e.injective eq
    exact Prod.ext (congrArg (fun z : Q × Node => z.1) coord) (port_inj (congrArg Prod.snd coord))
  let mate := fun z => (choose z).choose
  have edge (z) : Spare G e z (mate z) := (choose z).choose_spec.1
  exact ⟨mate,fun z => ((choose (mate z)).choose_spec.2 z (spare_symm (edge z))).symm,edge⟩

private theorem square_by_route (e : Q × Node ≃ V) (edges : Edges G e.toEmbedding)
    (q : Q) {a b : Port} (r : Route a b 4) (link : G.Adj (loc e (q,a)) (loc e (q,b))) :
    cycleGraph 4 ⊑ G := by
  let F : Node ↪ V := ⟨fun i => e (q,i),fun _ _ h => congrArg Prod.snd (e.injective h)⟩
  obtain ⟨l,len,nd,chain,head,last⟩ := r
  let L := l.map F
  have size : L.length=4 := by simpa [L] using len
  rw [←size]
  apply cycle_of_ring G L (by omega) (nd.map F.injective)
    ((List.isChain_map _).mpr (chain.imp (fun i j h => edges q i j h)))
  intro live
  have h : L.head?=some (F (port a)) := by simp [L,head]
  have t : L.getLast?=some (F (port b)) := by simp [L,last]
  have h' : L.head live=F (port a) := by simpa [List.head?_eq_some_head live] using h
  have t' : L.getLast live=F (port b) := by simpa [List.getLast?_eq_some_getLast live] using t
  rw [h',t']; exact link.symm

/-- An unused edge inside a dyad can only join the tips of two long arms
at the same pole, unless it already closes a square. -/
private theorem internal_spare (e : Q × Node ≃ V) (edges : Edges G e.toEmbedding)
    (no4 : ¬cycleGraph 4 ⊑ G) {q : Q} {p r : Port} (extra : Spare G e (q,p) (q,r)) :
    ∃ w b, p=some (w,b) ∧ r=some (!w,b) := by
  have ne : p≠r := fun eq => extra.1.ne (eq ▸ rfl)
  have none : ¬Regular p r := fun h => no4 (square_by_route e edges q (regular_paths h).2.1 extra.1)
  obtain ⟨⟨w,i⟩,rfl⟩ : ∃ v, p=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact none (.inl ⟨rfl,Ne.symm ne⟩))
  obtain ⟨⟨z,j⟩,rfl⟩ : ∃ v, r=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact none (.inr ⟨rfl,ne⟩))
  have wing : w≠z := by
    rintro rfl
    have bits : i≠j := by rintro rfl; exact ne rfl
    exact extra.2 ⟨rfl,rfl,bits⟩
  have poleEq : i=j := by
    by_contra ij
    have path : Route (some (w,i)) (some (z,j)) 4 :=
      ⟨[side w i,pole i,side z i,side z j],by simp [Edge,port,wing,ij]⟩
    exact no4 (square_by_route e edges q path extra.1)
  subst j
  exact ⟨w,i,rfl,by cases w <;> cases z <;> simp_all⟩

private theorem choose_turn (e : Q × Node ≃ V) (edges : Edges G e.toEmbedding)
    (no4 : ¬cycleGraph 4 ⊑ G) (mate : Q × Port → Q × Port) (sp : ∀ z, Spare G e z (mate z))
    (q : Q) : ∃ a : Port, a≠none ∧ (mate (q,a)).1≠q := by
  by_contra missing
  have local' (w b : Bool) : (mate (q,some (w,b))).1=q := by
    by_contra ne; exact missing ⟨_,by simp,ne⟩
  have across (b : Bool) : G.Adj (e (q,side false b)) (e (q,side true b)) := by
    obtain ⟨r,p,eq⟩ : ∃ (r : Q) (p : Port), mate (q,some (false,b))=(r,p) :=
      ⟨_,_,rfl⟩
    have qr := local' false b; rw [eq] at qr; change r=q at qr; subst r
    have h := sp (q,some (false,b)); rw [eq] at h
    obtain ⟨w,i,id,other⟩ := internal_spare e edges no4 h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj id)
    subst p; exact h.1
  let F : Node ↪ V := ⟨fun i => e (q,i),fun _ _ h => congrArg Prod.snd (e.injective h)⟩
  have arm (w : Bool) : G.Adj (F (side w false)) (F (side w true)) :=
    edges q _ _ (show Edge (side w false) (side w true) from ⟨rfl,by decide⟩)
  exact no4 (cycle_of_ring G [F (side false false),F (side false true),F (side true true),F (side true false)]
    (by simp) (by simp) (by simp [arm false,(arm true).symm,show G.Adj (F (side false true)) (F (side true true)) from across true])
    (by simpa using (show G.Adj (F (side true false)) (F (side false false)) from (across false).symm)))

private theorem first_collision {Q : Type*} [Finite Q] (r : ℕ → Q) :
    ∃ s t : ℕ, s<t ∧ r s=r t ∧ Set.InjOn r (Set.Iio t) := by
  classical
  have rep : ∃ t, ∃ s<t, r s=r t := by
    have h : ¬ Function.Injective r := not_injective_infinite_finite r
    simp only [Function.Injective,not_forall] at h
    obtain ⟨i,j,h⟩ := h
    have eq : r i=r j := by tauto
    have ne : i≠j := by tauto
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨j,i,l,eq⟩
    · exact ⟨i,j,l,eq.symm⟩
  obtain ⟨s,hs,eq⟩ := Nat.find_spec rep
  let t := Nat.find rep
  refine ⟨s,t,hs,eq,?_⟩
  intro i hi j hj e
  change i<t at hi; change j<t at hj
  by_contra neq
  rcases lt_or_gt_of_ne neq with l|l
  · exact Nat.find_min rep hj ⟨i,l,e⟩
  · exact Nat.find_min rep hi ⟨j,l,e.symm⟩


private theorem cyclic_ports [Finite Q] [Nonempty Q] (e : Q × Node ≃ V)
    (mate : Q × Port → Q × Port) (inv : Involutive mate)
    (edge : ∀ z, Spare G e z (mate z)) (out : Q → Port → Port)
    (reg : ∀ q p, Regular p (out q p)) (away : ∀ q p, (mate (q,out q p)).1≠q) :
    ∃ (m : ℕ) (piece : Fin (m+1) ↪ Q) (en ex : Fin (m+1) → Port),
      1 ≤ m ∧ (∀ i, en i≠ex i) ∧ (∀ i : Fin m, Regular (en i.succ) (ex i.succ)) ∧ ∀ i, G.Adj (loc e (piece i,ex i)) (loc e (piece (i+1),en (i+1))) := by
  let z : ℕ → Q × Port := Nat.rec (Classical.arbitrary Q,none) fun _ v => mate (v.1,out v.1 v.2)
  let r (i : ℕ) := (z i).1
  let en (i : ℕ) := (z i).2
  let ex (i : ℕ) := out (r i) (en i)
  have step (i : ℕ) : z (i+1)=mate (r i,ex i) := rfl
  have diff (i : ℕ) : en i≠ex i := by
    have same := reg (r i) (en i); change Regular (en i) (ex i) at same
    rcases same with ⟨h,n⟩|⟨h,n⟩ <;> grind
  have join (i : ℕ) : G.Adj (loc e (r i,ex i)) (loc e (r (i+1),en (i+1))) :=
    (edge (r i,ex i)).1
  obtain ⟨s,t,lt,close,distinct⟩ := first_collision r
  have far : s+2≤t := by
    by_contra! near
    have eq : t=s+1 := by omega
    exact away (r s) (en s) ((eq ▸ close).symm)
  have ends : en t≠ex s := by
    intro same
    have back : z t=(r s,ex s) := Prod.ext close.symm same
    by_cases short : t=s+1
    · have err := (edge (r s,ex s)).1.ne
      rw [←step,←short,back] at err
      exact err rfl
    let k := t-1
    have kt : k+1=t := by dsimp [k]; omega
    have eq : z (s+1)=(r k,ex k) := by
      rw [step,←back,←kt,step,inv]
    have projects := congrArg (fun v : Q × Port => v.1) eq
    have idx : s+1=k := distinct (show s+1<t by omega) (show k<t by dsimp [k]; omega) projects
    have ports := congrArg Prod.snd eq
    change en (s+1)=ex k at ports
    exact diff k (idx ▸ ports)
  let m := t-s-1
  have stop : s+m+1=t := by dsimp [m]; omega
  let idx (i : Fin (m+1)) := s+i.val
  have inside (i : Fin (m+1)) : idx i<t := by dsimp [idx]; have := i.isLt; omega
  let label : Fin (m+1) ↪ Q := ⟨fun i => r (idx i),fun i j eq =>
    Fin.ext (Nat.add_left_cancel (distinct (inside i) (inside j) eq))⟩
  let entry (i : Fin (m+1)) := if i=0 then en t else en (idx i)
  refine ⟨m,label,entry,fun i => ex (idx i),by dsimp [m]; omega,?_,?_,?_⟩
  · intro i
    by_cases zero : i=0
    · subst i; simpa [entry,idx] using ends
    · simpa [entry,zero] using diff (idx i)
  · intro i; simpa [entry] using reg (r (idx i.succ)) (en (idx i.succ))
  · intro i
    change G.Adj (loc e (r (idx i),ex (idx i))) (loc e (r (idx (i+1)),entry (i+1)))
    by_cases last : i.val=m
    · have wrap : i+1=0 := by apply Fin.ext; simp [Fin.val_add,last,Nat.add_mod_mod]
      have idx0 : idx 0=s := by simp [idx]
      have h := join (idx i)
      have hpos : idx i+1=t := by simpa [idx,last] using stop
      rw [hpos,←close] at h
      simpa [entry,wrap,idx0] using h
    · have next : (i+1 : Fin (m+1)).val=i.val+1 := by
        have lt : i.val + 1 < m + 1 := by have := i.isLt; omega
        simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt lt]
      have nz : i+1≠0 := by intro h; rw [h] at next; simp at next
      have inc : idx (i+1)=idx i+1 := by simp [idx,next,Nat.add_assoc]
      simpa [entry,nz,inc] using join (idx i)

theorem dyad_factor {Q V : Type*} [Fintype Q] [Nonempty Q] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Q × Node ≃ V) (edges : Edges G e.toEmbedding)
    (cubic : ∀ v, G.degree v=3) : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,four⟩
  obtain ⟨mate,inv,edge⟩ := port_matching e edges cubic
  choose chosen used away using choose_turn e edges four mate edge
  let out (q : Q) (p : Port) := if p=none then chosen q else none
  have reg (q p) : Regular p (out q p) := by
    by_cases h : p=none
    · exact .inl ⟨h,by simpa [out,h] using used q⟩
    · exact .inr ⟨by simp [out,h],h⟩
  have cross (q p) : (mate (q,out q p)).1≠q := by
    by_cases h : p=none
    · simpa [out,h] using away q
    · simp only [out,if_neg h]
      intro eq
      have r := edge (q,none)
      obtain ⟨j,t,key⟩ : ∃ (j : Q) (t : Port), mate (q,none)=(j,t) := ⟨_,_,rfl⟩
      rw [key] at r eq; change j=q at eq; subst j
      obtain ⟨_,_,h,_⟩ := internal_spare e edges four r
      cases h
  obtain ⟨m,q,a,b,hm,ne,regular,link⟩ := cyclic_ports e mate inv edge out reg cross
  exact return_dyadic hm e.toEmbedding edges q a b link (ne 0) regular

end Erdos64DyadFactor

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

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro V G _ _ ne cubic cover meet
  have := ne
  exact Erdos64DyadCover.covered_pentagons_force_dyadic G cubic cover meet
