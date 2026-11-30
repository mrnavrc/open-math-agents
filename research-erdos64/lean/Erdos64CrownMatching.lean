import Erdos64PentagonPolygons

/-! Opposite edges of exceptional pure five-rings in the pentagon adjacency graph. -/
namespace Erdos64CrownMatching
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64CrownOverlap Erdos64PentagonPolygons
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

theorem kind_symm (i j : Fin 5) : pentKind i j=pentKind j i := by
  have neg : i-j= -(j-i) := by abel
  have swap : (j-i=1 ∨ j-i=4) ↔ (i-j=1 ∨ i-j=4) := by
    rw [neg];generalize j-i=t
    constructor <;> intro h
    · rcases h with rfl|rfl <;> decide
    · rcases h with h|h <;> have e := congrArg Neg.neg h <;> simp only [neg_neg] at e <;> rw [e] <;> decide
  simp only [pentKind,swap]

theorem turn_symm (a b c : P L) : turnAt L a b c=turnAt L c b a := kind_symm _ _

abbrev Five := Polygon L 4

def crown (C : Five (L:=L)) : Crown L.J := ⟨C.q,C.edge⟩

private theorem chord (C : Five (L:=L)) (sq : SquareFree L.J) (i : Fin 5) :
    ¬L.J.Adj (C.q i) (C.q (i+2)) := (crown C).no_chord sq i

def Near (i j : Fin 5) := j=i+1 ∨ i=j+1

private theorem neighbors_iff (C : Five (L:=L)) (sq : SquareFree L.J) (i j : Fin 5) :
    L.J.Adj (C.q i) (C.q j) ↔ Near i j := by
  constructor
  · intro h
    have e : j=i+(j-i) := by abel
    generalize j-i=k at e
    have offsets : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases offsets with rfl|rfl|rfl|rfl|rfl
    · simp_all
    · exact .inl e
    · exact (chord C sq i (e ▸ h)).elim
    · exact (chord C sq j (by rw [show j+2=i by rw [e,add_assoc];simp];exact h.symm)).elim
    · exact .inr (by rw [e,add_assoc];simp)
  · rintro (rfl|rfl)
    exacts [C.edge i,(C.edge j).symm]

/-- The two endpoints of any edge distinguish all five vertices by equality
and adjacency. Thus aligned five-cycles can meet only at corresponding indices. -/
private theorem aligned (C D : Five (L:=L)) (sq : SquareFree L.J)
    (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1) {i j : Fin 5} (h : C.q i=D.q j) : i=j := by
  have id (k : Fin 5) (hk : C.q k=D.q k) : (i=k ↔ j=k) ∧ (Near k i ↔ Near k j) := by
    constructor
    · rw [←C.q.injective.eq_iff,←D.q.injective.eq_iff,h,hk]
    · rw [←neighbors_iff C sq,←neighbors_iff D sq,h,hk]
  obtain ⟨a,b⟩ := id 0 h0
  obtain ⟨d,e⟩ := id 1 h1
  have distinguish : ∀ i j : Fin 5, (i=0 ↔ j=0) → (i=1 ↔ j=1) →
      (Near 0 i ↔ Near 0 j) → (Near 1 i ↔ Near 1 j) → i=j := by
    unfold Near;decide
  exact distinguish i j a d b e

/-- Concatenating the long arcs retains simplicity exactly when their
interior pieces on the second arc are missing from the first cycle. -/
private theorem arc_nodup (C D : Five (L:=L)) (left right : List (Fin 5))
    (lc : left.Nodup) (rd : right.Nodup)
    (apart : ∀ j∈right, D.q j∉Set.range C.q) :
    (left.map C.q ++ right.map D.q).Nodup := by
  rw [List.nodup_append']
  refine ⟨lc.map C.q.injective,rd.map D.q.injective,?_⟩
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hy
  exact apart j hj ⟨i,eq.symm⟩

private def bit (t : Turn) := if t=.distant then 1 else 0
private theorem bit_le (t : Turn) : bit t≤1 := by unfold bit;split <;> decide
private theorem sum_bit {n : ℕ} (f : Fin n → Turn) : count f .distant=∑ i, bit (f i) := by
  simp only [count,card_filter,bit]

private theorem arc_bound (A : Five (L:=L)) (h : count (A.turn L) .distant≤1) :
    bit (A.turn L 2)+bit (A.turn L 3)+bit (A.turn L 4)≤1 := by
  rw [sum_bit] at h
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  change bit (A.turn L 0)+(bit (A.turn L 1)+(bit (A.turn L 2)+(bit (A.turn L 3)+bit (A.turn L 4))))≤1 at h
  omega

/-- Rotation and reversal preserve both the chosen wires and each actual turn. -/
private def frame (a : Fin 5) (forward : Bool) : Fin 5 ≃ Fin 5 where
  toFun i := if forward then a+i else a-i
  invFun j := if forward then j-a else a-j
  left_inv i := by cases forward <;> simp
  right_inv i := by cases forward <;> simp

private def walkFrom (C : Five (L:=L)) (a : Fin 5) (f : Bool) : Five (L:=L) where
  q := (frame a f).toEmbedding.trans C.q
  edge i := by
    cases f
    · change L.J.Adj (C.q (a-i)) (C.q (a-(i+1)))
      simpa only [show a-(i+1)+1=a-i by abel] using (C.edge (a-(i+1))).symm
    · change L.J.Adj (C.q (a+i)) (C.q (a+(i+1)))
      simpa [add_assoc] using C.edge (a+i)

private theorem frame_turn (C : Five (L:=L)) (a : Fin 5) (f : Bool) (i : Fin 5) :
    (walkFrom C a f).turn L i=C.turn L (frame a f i) := by
  cases f
  · change turnAt L (C.q (a-(i-1))) (C.q (a-i)) (C.q (a-(i+1)))=turnAt L (C.q (a-i-1)) _ (C.q (a-i+1))
    rw [show a-(i-1)=a-i+1 by abel,show a-(i+1)=a-i-1 by abel,turn_symm];rfl
  · change turnAt L (C.q (a+(i-1))) (C.q (a+i)) (C.q (a+(i+1)))=turnAt L (C.q (a+i-1)) _ (C.q (a+i+1))
    rw [show a+(i-1)=a+i-1 by abel,add_assoc];rfl

private theorem frame_count (C : Five (L:=L)) (a : Fin 5) (f : Bool) :
    count ((walkFrom C a f).turn L) .distant=count (C.turn L) .distant := by
  simp only [sum_bit,frame_turn]
  exact (frame a f).sum_comp (fun i => bit (C.turn L i))

private theorem frame_range (C : Five (L:=L)) (a : Fin 5) (f : Bool) :
    Set.range (walkFrom C a f).q=Set.range C.q := by
  ext x;constructor
  · rintro ⟨i,rfl⟩;exact ⟨frame a f i,rfl⟩
  · rintro ⟨j,rfl⟩;obtain ⟨i,rfl⟩ := (frame a f).surjective j;exact ⟨i,rfl⟩

/-- The selected opposite edge consists of vertices at which the turn and
both neighboring turns are ordinary. This description is invariant under relabeling. -/
def Deep (C : Five (L:=L)) (x : P L) :=
  ∀ i, C.q i=x ∨ L.J.Adj x (C.q i) → C.turn L i=.adjacent

private theorem frame_deep (C : Five (L:=L)) (a : Fin 5) (f : Bool) {x : P L} (d : Deep C x) :
    Deep (walkFrom C a f) x := fun i h => (frame_turn C a f i).trans (d _ h)

private theorem middle_eq (C D : Five (L:=L)) (sq : SquareFree L.J) (i : Fin 5)
    (hi : C.q i=D.q i) (hj : C.q (i+2)=D.q (i+2)) : C.q (i+1)=D.q (i+1) := by
  have edge (A : Five (L:=L)) : L.J.Adj (A.q (i+2)) (A.q (i+1)) := by
    simpa only [add_assoc,show (1:Fin 5)+1=2 by decide] using (A.edge (i+1)).symm
  have neq : C.q i≠C.q (i+2) := C.q.injective.ne (by
    intro eq;exact (by decide : (0:Fin 5)≠2) (add_left_cancel (show i+0=i+2 by rw [add_zero];exact eq)))
  exact sq neq (C.edge i) (edge C) (hi ▸ D.edge i) (hj ▸ edge D)

section
variable [Fintype V] [DecidableRel G.Adj]
variable (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
variable (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no4 no8 no16 no32 in
/-- The complementary arcs to a single common edge form an eight-cycle.
At most four turns are distant: the two joins and one on each inherited arc. -/
theorem edge_only (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    (apart : ∀ j : Fin 5, 2≤j.val → D.q j∉Set.range C.q) : False := by
  let l : List (P L) := ([1,2,3,4,0] : List (Fin 5)).map C.q ++ ([4,3,2] : List (Fin 5)).map D.q
  have nd : l.Nodup := arc_nodup C D _ _ (by decide) (by decide) (by
    intro j hj;apply apart;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> decide)
  let q : Fin 8 ↪ P L := ⟨l.get,nd.injective_get⟩
  let E : Polygon L 7 := ⟨q,by
    intro i;fin_cases i
    · exact C.edge 1
    · exact C.edge 2
    · exact C.edge 3
    · exact C.edge 4
    · exact h0 ▸ (D.edge 4).symm
    · exact (D.edge 3).symm
    · exact (D.edge 2).symm
    · exact h1 ▸ (D.edge 1).symm⟩
  have t1 : E.turn L 1=C.turn L 2 := rfl
  have t2 : E.turn L 2=C.turn L 3 := rfl
  have t3 : E.turn L 3=C.turn L 4 := rfl
  have t5 : E.turn L 5=D.turn L 4 := by
    change turnAt L (C.q 0) (D.q 4) (D.q 3)=turnAt L (D.q 3) (D.q 4) (D.q 0)
    rw [h0,turn_symm]
  have t6 : E.turn L 6=D.turn L 3 := turn_symm _ _ _
  have t7 : E.turn L 7=D.turn L 2 := by
    change turnAt L (D.q 3) (D.q 2) (C.q 1)=turnAt L (D.q 1) (D.q 2) (D.q 3)
    rw [h1,turn_symm]
  apply Polygon.no_eight L (D:=E) cubic no4 no8 no16 no32
  rw [sum_bit]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change bit (E.turn L 0)+(bit (E.turn L 1)+(bit (E.turn L 2)+(bit (E.turn L 3)+(bit (E.turn L 4)+(bit (E.turn L 5)+(bit (E.turn L 6)+bit (E.turn L 7)))))))≤4
  rw [t1,t2,t3,t5,t6,t7]
  have bc' := arc_bound C bC;have bd' := arc_bound D bD
  have e0 := bit_le (E.turn L 0);have e4 := bit_le (E.turn L 4)
  omega

include cubic no4 no8 no16 in
/-- A common two-edge path leaves a six-cycle on the complementary arcs.
All its turns must be adjacent. At each end of the common path this is
incompatible with both original turns being adjacent. -/
theorem path_ends (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    (h2 : C.q 2=D.q 2) (apart : ∀ j : Fin 5, 3≤j.val → D.q j∉Set.range C.q) :
    (C.turn L 0≠.adjacent ∨ D.turn L 0≠.adjacent) ∧
    (C.turn L 2≠.adjacent ∨ D.turn L 2≠.adjacent) := by
  let l : List (P L) := ([2,3,4,0] : List (Fin 5)).map C.q ++ ([4,3] : List (Fin 5)).map D.q
  have nd : l.Nodup := arc_nodup C D _ _ (by decide) (by decide) (by
    intro j hj;apply apart;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl <;> decide)
  let q : Fin 6 ↪ P L := ⟨l.get,nd.injective_get⟩
  let E : Polygon L 5 := ⟨q,by
    intro i;fin_cases i
    · exact C.edge 2
    · exact C.edge 3
    · exact C.edge 4
    · exact h0 ▸ (D.edge 4).symm
    · exact (D.edge 3).symm
    · exact h2 ▸ (D.edge 2).symm⟩
  have t1 : E.turn L 1=C.turn L 3 := rfl
  have t2 : E.turn L 2=C.turn L 4 := rfl
  have t4 : E.turn L 4=D.turn L 4 := by
    change turnAt L (C.q 0) (D.q 4) (D.q 3)=turnAt L (D.q 3) (D.q 4) (D.q 0)
    rw [h0,turn_symm]
  have t5 : E.turn L 5=D.turn L 3 := by
    change turnAt L (D.q 4) (D.q 3) (C.q 2)=turnAt L (D.q 2) (D.q 3) (D.q 4)
    rw [h2,turn_symm]
  have rigid := Polygon.six_rigid L (D:=E) cubic no4 no8 no16 (by
    rw [sum_bit];simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change bit (E.turn L 0)+(bit (E.turn L 1)+(bit (E.turn L 2)+(bit (E.turn L 3)+(bit (E.turn L 4)+bit (E.turn L 5)))))≤4
    rw [t1,t2,t4,t5]
    have c := arc_bound C bC;have d := arc_bound D bD
    have e0 := bit_le (E.turn L 0);have e3 := bit_le (E.turn L 3)
    omega)
  have fork {v x y z : P L} (xy : turnAt L x v y=.adjacent) :
      turnAt L x v z≠.adjacent ∨ turnAt L y v z≠.adjacent := parallel_pair _ _ _ xy
  constructor
  · have j : turnAt L (C.q 4) (C.q 0) (D.q 4)=.adjacent := rigid 3
    have f := fork (z:=C.q 1) j
    change turnAt L (C.q 4) (C.q 0) (C.q 1)≠_ ∨ turnAt L (D.q 4) (D.q 0) (D.q 1)≠_
    rwa [←h0,←h1]
  · have j : turnAt L (D.q 3) (C.q 2) (C.q 3)=.adjacent := rigid 0
    have f := fork (z:=C.q 1) j
    change turnAt L (C.q 1) (C.q 2) (C.q 3)≠_ ∨ turnAt L (D.q 1) (D.q 2) (D.q 3)≠_
    rw [←h1,←h2,turn_symm (C.q 1) (C.q 2) (C.q 3),turn_symm (C.q 1) (C.q 2) (D.q 3)]
    exact f.symm

include cubic no4 no8 no16 no32 in
/-- If two exceptional rings share an edge and both turns at each end are
ordinary, their vertex sets coincide. -/
theorem common_ordinary_edge (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    (c0 : C.turn L 0=.adjacent) (d0 : D.turn L 0=.adjacent)
    (c1 : C.turn L 1=.adjacent) (d1 : D.turn L 1=.adjacent) : Set.range C.q=Set.range D.q := by
  by_contra diff
  have sq := square_free L cubic no8 no16
  have absent (i : Fin 5) (ne : C.q i≠D.q i) : D.q i∉Set.range C.q := by
    rintro ⟨j,eq⟩;obtain rfl := aligned C D sq h0 h1 eq;exact ne eq
  have same (h2 : C.q 2=D.q 2) (h3 : C.q 3=D.q 3) (h4 : C.q 4=D.q 4) : False := by
    apply diff
    have eq : (fun i => C.q i)=(fun i => D.q i) := by
      funext i;fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
    exact congrArg Set.range eq
  have n3 : C.q 3≠D.q 3 := fun e => same (middle_eq C D sq 1 h1 e) e (middle_eq C D sq 3 e h0)
  have apart3 := absent 3 n3
  by_cases eq2 : C.q 2=D.q 2
  · have apart4 := absent 4 (fun e => n3 (middle_eq C D sq 2 eq2 e))
    have f := (path_ends cubic no4 no8 no16 C D bC bD h0 h1 eq2 (by
      intro j hj;have cases : j=3 ∨ j=4 := by omega
      rcases cases with rfl|rfl;exacts [apart3,apart4])).1
    exact f.elim (fun h => h c0) (fun h => h d0)
  have apart2 := absent 2 eq2
  by_cases eq4 : C.q 4=D.q 4
  · let A := walkFrom C 1 false
    let B := walkFrom D 1 false
    have out (j : Fin 5) (hj : 3≤j.val) : B.q j∉Set.range A.q := by
      change D.q (frame 1 false j)∉Set.range (walkFrom C 1 false).q
      rw [frame_range]
      have cases : j=3 ∨ j=4 := by omega
      rcases cases with rfl|rfl;exacts [apart3,apart2]
    have f := (path_ends cubic no4 no8 no16 A B (by simpa [A,frame_count] using bC)
      (by simpa [B,frame_count] using bD) h1 h0 eq4 out).1
    have ac : A.turn L 0=.adjacent := (frame_turn C 1 false 0).trans c1
    have ad : B.turn L 0=.adjacent := (frame_turn D 1 false 0).trans d1
    exact f.elim (fun h => h ac) (fun h => h ad)
  have apart4 := absent 4 eq4
  apply edge_only cubic no4 no8 no16 no32 C D bC bD h0 h1
  intro j hj;have cases : j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl;exacts [apart2,apart3,apart4]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Either orientation of a ring can start with a prescribed edge. -/
private theorem orient_edge (C : Five (L:=L)) (sq : SquareFree L.J) {x y : P L}
    (hx : x∈Set.range C.q) (hy : y∈Set.range C.q) (edge : L.J.Adj x y) :
    ∃ (a : Fin 5) (f : Bool), (walkFrom C a f).q 0=x ∧ (walkFrom C a f).q 1=y := by
  obtain ⟨a,rfl⟩ := hx;obtain ⟨b,rfl⟩ := hy
  rcases (neighbors_iff C sq a b).mp edge with fw|bw
  · exact ⟨a,true,by change C.q (a+0)=_;simp,by change C.q (a+1)=_;rw [fw]⟩
  · exact ⟨a,false,by change C.q (a-0)=_;simp,by change C.q (a-1)=_;rw [bw];simp⟩

include cubic no4 no8 in
private noncomputable def passage (C : Five (L:=L)) : Passage L where
  m := 4
  q := C.q.trans (Function.Embedding.subtype _)
  en i := portTo L (C.q i) (C.q (i-1))
  ex' i := portTo L (C.q i) (C.q (i+1))
  ne i := distinct_ports L cubic no4 no8 (C.prev L i) (C.edge i) (C.q.injective.ne
    (by intro eq;have e : i-1+(1:Fin 5)=i+1+1 := congrArg (·+1) eq
        rw [sub_add_cancel,add_assoc] at e
        exact (by decide : (0:Fin 5)≠1+1) (add_left_cancel (show i+0=i+(1+1) by rw [add_zero];exact e))))
  wire i := by simpa using port_wire L cubic no4 no8 (C.edge i)
  regular i h := (h (C.q i).2).elim

private theorem passage_turn (C : Five (L:=L)) : (passage cubic no4 no8 C).turn=C.turn L := by
  funext i;change (L.tile (C.q i).1).turn _ _=_
  simp only [Tile.turn,if_pos (C.q i).2];rfl

private theorem passage_pattern (C : Five (L:=L)) (one : count (C.turn L) .distant=1) :
    (passage cubic no4 no8 C).pattern 4 1 0 := by
  have c := C.counts L
  have z := Erdos64MixedCount.total (C.turn L)
  obtain ⟨a,d⟩ : count (C.turn L) .adjacent=4 ∧ count (C.turn L) .central=0 := by omega
  exact ⟨by rw [passage_turn];exact a,by rw [passage_turn];exact one,by rw [passage_turn];exact d⟩

include cubic no4 no8 no16 no32 in
/-- A pentagon cannot belong to the opposite edges of two exceptional
pure five-rings with different supports. No ordering of the rings is assumed. -/
theorem deep_overlap (C D : Five (L:=L)) (bC : count (C.turn L) .distant=1)
    (bD : count (D.turn L) .distant=1) {x : P L} (cx : x∈Set.range C.q) (dx : x∈Set.range D.q)
    (dc : Deep C x) (dd : Deep D x) : Set.range C.q=Set.range D.q := by
  have sq := square_free L cubic no8 no16
  by_cases neighbor : ∃ y, y∈Set.range C.q ∧ y∈Set.range D.q ∧ L.J.Adj x y
  · obtain ⟨y,cy,dy,xy⟩ := neighbor
    obtain ⟨a,f,ca,cb⟩ := orient_edge C sq cx cy xy
    obtain ⟨b,g,da,db⟩ := orient_edge D sq dx dy xy
    let A := walkFrom C a f;let B := walkFrom D b g
    have ac : Deep A x := frame_deep C a f dc
    have bd : Deep B x := frame_deep D b g dd
    rw [←frame_range C a f,←frame_range D b g]
    exact common_ordinary_edge cubic no4 no8 no16 no32 A B (by rw [frame_count,bC])
      (by rw [frame_count,bD]) (ca.trans da.symm) (cb.trans db.symm) (ac 0 (.inl ca))
      (bd 0 (.inl da)) (ac 1 (.inr (cb ▸ xy))) (bd 1 (.inr (db ▸ xy)))
  have only (y : P L) (cy : y∈Set.range C.q) (dy : y∈Set.range D.q) : y=x := by
    by_contra ne
    have far : ¬L.J.Adj x y := fun edge => neighbor ⟨y,cy,dy,edge⟩
    obtain ⟨s,cs,xs,ys⟩ := (crown C).middle cx cy (Ne.symm ne) far
    obtain ⟨t,dt,xt,yt⟩ := (crown D).middle dx dy (Ne.symm ne) far
    have eq := sq (Ne.symm ne) xs ys xt yt
    exact neighbor ⟨s,cs,eq ▸ dt,xs⟩
  obtain ⟨i,ci⟩ := cx;obtain ⟨j,dj⟩ := dx
  let A := walkFrom C i true;let B := walkFrom D j true
  have a0 : A.q 0=x := by change C.q (i+0)=x;simpa using ci
  have b0 : B.q 0=x := by change D.q (j+0)=x;simpa using dj
  have aa : A.turn L 0=.adjacent := frame_deep C i true dc 0 (.inl a0)
  have ba : B.turn L 0=.adjacent := frame_deep D j true dd 0 (.inl b0)
  let W := passage cubic no4 no8 A;let Z := passage cubic no4 no8 B
  apply False.elim;apply no32
  apply Erdos64SingleSplice.shared_ordinary_forces_32 W Z cubic
  · exact .inl (passage_pattern cubic no4 no8 A (by rw [frame_count,bC]))
  · exact .inl (passage_pattern cubic no4 no8 B (by rw [frame_count,bD]))
  · exact congrFun (passage_turn cubic no4 no8 A) 0 |>.trans aa
  · exact congrFun (passage_turn cubic no4 no8 B) 0 |>.trans ba
  · exact congrArg Subtype.val (a0.trans b0.symm)
  · intro u v eq
    have h : A.q u.succ=B.q v.succ := Subtype.ext eq
    have ra : A.q u.succ∈Set.range C.q := by rw [←frame_range C i true];exact ⟨_,rfl⟩
    have rb : A.q u.succ∈Set.range D.q := by rw [h,←frame_range D j true];exact ⟨_,rfl⟩
    exact Fin.succ_ne_zero u (A.q.injective ((only _ ra rb).trans a0.symm))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem opposite_deep (C : Five (L:=L)) (sq : SquareFree L.J)
    (ordinary : ∀ i : Fin 5, i≠0 → C.turn L i=.adjacent) {x : P L}
    (marked : x∈(crown C).opposite) : Deep C x := by
  have far := (crown C).opposite_far sq marked
  intro i hi;apply ordinary; rintro rfl
  exact hi.elim (fun h => far.1 h.symm) (fun h => far.2 h.symm)

include cubic no4 no8 no16 no32 in
/-- Canonically mark the edge opposite the unique distant turn on each pure
exceptional five-ring. Distinct five-ring supports receive disjoint edges. -/
theorem opposite_edges_disjoint (C D : Five (L:=L))
    (bC : count (C.turn L) .distant=1) (bD : count (D.turn L) .distant=1)
    (ac : ∀ i : Fin 5, i≠0 → C.turn L i=.adjacent) (ad : ∀ i : Fin 5, i≠0 → D.turn L i=.adjacent)
    (different : Set.range C.q≠Set.range D.q) : Disjoint (crown C).opposite (crown D).opposite := by
  have sq := square_free L cubic no8 no16
  apply Set.disjoint_left.mpr;intro x hx hy
  have mem (A : Five (L:=L)) (h : x∈(crown A).opposite) : x∈Set.range A.q := by
    rcases (show x=A.q 2 ∨ x=A.q 3 from h) with rfl|rfl;exacts [⟨2,rfl⟩,⟨3,rfl⟩]
  exact different (deep_overlap cubic no4 no8 no16 no32 C D bC bD (mem C hx) (mem D hy)
    (opposite_deep C sq ac hx) (opposite_deep D sq ad hy))

/-- A five-ring indexed with its unique distant turn at zero. -/
def Based (C : Five (L:=L)) := C.turn L 0=.distant ∧ ∀ i : Fin 5, i≠0 → C.turn L i=.adjacent

omit [Fintype V] [DecidableRel G.Adj] in
theorem based_count (C : Five (L:=L)) (h : Based C) : count (C.turn L) .distant=1 := by
  have eq : Finset.univ.filter (fun i => C.turn L i=.distant)={0} := by
    ext i;by_cases e : i=0
    · subst i;simp [h.1]
    · simp [e,h.2 i e]
  simp [count,eq]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The selected edge does not depend on the cyclic parameterization. -/
theorem same_opposite (C D : Five (L:=L)) (c : Based C) (d : Based D) (sq : SquareFree L.J)
    (support : Set.range C.q=Set.range D.q) : (crown C).opposite=(crown D).opposite := by
  have mem (i : Fin 5) : C.q i∈Set.range D.q := support ▸ ⟨i,rfl⟩
  obtain ⟨b,f,d0,d1⟩ := orient_edge D sq (mem 0) (mem 1) (C.edge 0)
  let B := walkFrom D b f
  have same (i : Fin 5) : C.q i=B.q i := by
    have hb : C.q i∈Set.range B.q := by rw [frame_range];exact mem i
    obtain ⟨j,hj⟩ := hb
    obtain rfl := aligned C B sq d0.symm d1.symm hj.symm
    exact hj.symm
  have bt : B.turn L 0=.distant := by
    change turnAt L (B.q 4) (B.q 0) (B.q 1)=.distant
    rw [←same,←same,←same];exact c.1
  have rot : b=0 := by
    by_contra e
    have db := d.2 b e
    have eq := frame_turn D b f 0
    have start : frame b f 0=b := by cases f <;> simp [frame]
    rw [start,db] at eq
    exact absurd (bt.symm.trans eq) (by decide)
  subst b
  cases f
  · have s2 : C.q 2=D.q 3 := same 2
    have s3 : C.q 3=D.q 2 := same 3
    ext x;change (x=C.q 2 ∨ x=C.q 3) ↔ (x=D.q 2 ∨ x=D.q 3)
    rw [s2,s3,or_comm]
  · have s2 : C.q 2=D.q 2 := same 2
    have s3 : C.q 3=D.q 3 := same 3
    ext x;change (x=C.q 2 ∨ x=C.q 3) ↔ (x=D.q 2 ∨ x=D.q 3)
    rw [s2,s3]

/-- The physical wire directed from a marked pentagon to its partner. -/
def OppositeWire (q : Q) (p : Fin 5) := ∃ (C : Five (L:=L)) (x y : P L), Based C ∧
  x∈(crown C).opposite ∧ y∈(crown C).opposite ∧ x≠y ∧ x.1=q ∧ portTo L x y=p

include cubic no4 no8 no16 no32 in
/-- Marking both directions of every opposite wire loses at most one outgoing
port at each pentagon, even when the same ring is traversed several ways. -/
def oppositeMask : Erdos64PentagonMatching.Mask L where
  deleted z := OppositeWire (L:=L) z.1 z.2
  pent := by
    rintro z ⟨C,x,y,_,_,_,_,eq,_⟩;rw [←eq];exact x.2
  unique := by
    rintro q i j ⟨C,x,y,bc,cx,cy,xy,hx,wi⟩ ⟨D,s,t,bd,ds,dt,st,hs,wj⟩
    obtain rfl : x=s := Subtype.ext (hx.trans hs.symm)
    have supp : Set.range C.q=Set.range D.q := by
      by_contra ne
      exact Set.disjoint_left.mp (opposite_edges_disjoint cubic no4 no8 no16 no32 C D
        (based_count C bc) (based_count D bd) bc.2 bd.2 ne) cx ds
    rw [←same_opposite C D bc bd (square_free L cubic no8 no16) supp] at dt
    have partner : y=t := by
      change x=C.q 2 ∨ x=C.q 3 at cx
      change y=C.q 2 ∨ y=C.q 3 at cy
      change t=C.q 2 ∨ t=C.q 3 at dt
      rcases cx with h|h <;> rcases cy with k|k <;> rcases dt with m|m <;> grind
    subst t;exact wi.symm.trans wj


include cubic no4 no8 in
/-- Every traversal of a pure exceptional five-ring crosses one of its
marked outgoing ports. The first index and orientation are arbitrary. -/
theorem hits_pure_five (W : Passage L) (pat : W.pattern 4 1 0) :
    ∃ i, OppositeWire (L:=L) (W.q i) (W.ex' i) := by
  obtain ⟨m,q,a,b,ne,wire,regular⟩ := W
  let w : Passage L := ⟨m,q,a,b,ne,wire,regular⟩
  change w.pattern 4 1 0 at pat
  have sz := Erdos64MixedCount.total w.turn
  rw [pat.1,pat.2.1,pat.2.2] at sz
  change 4+1+0=m+1 at sz
  obtain rfl : m=4 := by omega
  let t (i : Fin 5) := (L.tile (q i)).turn (a i) (b i)
  have zb : count t .central=0 := pat.2.2
  have never : ∀ i,t i≠.central := by simpa [count] using zb
  have pent (i : Fin 5) : (L.tile (q i)).isPent := ((L.tile _).turn_pent _ _).mp (never i)
  let C : Five (L:=L) := {
    q := ⟨fun i => ⟨q i,pent i⟩,fun i j h => q.injective (congrArg Subtype.val h)⟩
    edge := fun i => ⟨b i,a (i+1),wire i⟩ }
  have out (i : Fin 5) : portTo L (C.q i) (C.q (i+1))=b i := port_exact L cubic no4 no8 (wire i)
  have en (i : Fin 5) : portTo L (C.q i) (C.q (i-1))=a i := by
    have e := L.wired_symm (wire (i-1));rw [sub_add_cancel] at e
    exact port_exact L cubic no4 no8 e
  have tr (i : Fin 5) : C.turn L i=t i := by
    change pentKind (portTo L (C.q i) (C.q (i-1))) (portTo L (C.q i) (C.q (i+1)))=(L.tile (q i)).turn (a i) (b i)
    rw [en,out,Tile.turn,if_pos (pent i)]
  have single : (Finset.univ.filter (fun i => t i=.distant)).card=1 := pat.2.1
  obtain ⟨tip,only⟩ := Finset.card_eq_one.mp single
  have uniqueB (i : Fin 5) : t i=.distant ↔ i=tip := by
    have e := Finset.ext_iff.mp only i;simpa using e
  let A := walkFrom C tip true
  have based : Based A := by
    constructor
    · rw [frame_turn,tr,uniqueB];change tip+0=tip;apply add_zero
    · intro i nz
      rw [frame_turn];apply (C.possible L _).resolve_right
      rw [tr,uniqueB];change tip+i≠tip
      intro h;exact nz (add_left_cancel (show tip+i=tip+0 by rw [add_zero];exact h))
  refine ⟨tip+2,A,A.q 2,A.q 3,based,.inl rfl,.inr rfl,A.q.injective.ne (by decide),rfl,?_⟩
  change portTo L (C.q (tip+2)) (C.q (tip+3))=b (tip+2)
  simpa only [add_assoc,show (2:Fin 5)+1=3 by decide] using out (tip+2)

include cubic no4 no8 no16 no32 in
/-- A single mask suffices simultaneously for all pure exceptional five-rings. -/
theorem pure_five_mask : ∃ M : Erdos64PentagonMatching.Mask L,
    (∀ q p, M.deleted (q,p) ↔ OppositeWire (L:=L) q p) ∧
    ∀ W : Passage L, W.pattern 4 1 0 → ∃ i, M.deleted (W.q i,W.ex' i) :=
  ⟨oppositeMask cubic no4 no8 no16 no32,fun _ _ => Iff.rfl,hits_pure_five cubic no4 no8⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Read a pure five-ring from a specified directed edge, preserving its distant count. -/
theorem read_edge (C : Five (L:=L)) (sq : SquareFree L.J) {x y : P L}
    (hx : x∈Set.range C.q) (hy : y∈Set.range C.q) (xy : L.J.Adj x y) :
    ∃ B : Five (L:=L), B.q 0=x ∧ B.q 1=y ∧ count (B.turn L) .distant=count (C.turn L) .distant := by
  obtain ⟨a,f,h,k⟩ := orient_edge C sq hx hy xy
  exact ⟨walkFrom C a f,h,k,frame_count C a f⟩

include cubic no4 no8 in
/-- Every cyclic labeling of the pentagons gives a passage with the same vertex map. -/
theorem five_passage (C : Five (L:=L)) (one : count (C.turn L) .distant=1) :
    ∃ W : Passage L, W.pattern 4 1 0 ∧ Set.range W.q=Set.range (fun i => (C.q i).1) :=
  ⟨passage cubic no4 no8 C,passage_pattern cubic no4 no8 C one,rfl⟩

include cubic no4 no8 no16 in
private theorem blocked_path (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1) (h2 : C.q 2=D.q 2)
    (out : ∀ j : Fin 5,3≤j.val → D.q j∉Set.range C.q)
    {x y : P L} (cx : x∈Set.range C.q) (dy : y∈Set.range D.q) (nx : x∉Set.range D.q) (ny : y∉Set.range C.q)
    (dc : Deep C x) (dd : Deep D y) (xy : L.J.Adj x y) : False := by
  have ends := path_ends cubic no4 no8 no16 C D bC bD h0 h1 h2 out
  have lastTwo (A B : Five (L:=L)) (a0 : A.q 0=B.q 0) (a1 : A.q 1=B.q 1) (a2 : A.q 2=B.q 2)
      {v : P L} (inside : v∈Set.range A.q) (outside : v∉Set.range B.q) : v=A.q 3 ∨ v=A.q 4 := by
    obtain ⟨i,rfl⟩ := inside;fin_cases i
    exacts [(outside ⟨0,a0.symm⟩).elim,(outside ⟨1,a1.symm⟩).elim,(outside ⟨2,a2.symm⟩).elim,.inl rfl,.inr rfl]
  have sq := square_free L cubic no8 no16
  have cross (A B : Five (L:=L)) (same : A.q 0=B.q 0) (ne : A.q 4≠B.q 4) (edge : L.J.Adj (A.q 3) (B.q 4)) : False :=
    ne (sq (A.q.injective.ne (by decide : (3:Fin 5)≠0)) (A.edge 3) (A.edge 4).symm edge (same ▸ (B.edge 4).symm))
  rcases lastTwo C D h0 h1 h2 cx nx with rfl|rfl <;> rcases lastTwo D C h0.symm h1.symm h2.symm dy ny with rfl|rfl
  · exact ends.2.elim (fun h => h (dc 2 (.inr (C.edge 2).symm))) (fun h => h (dd 2 (.inr (D.edge 2).symm)))
  · exact cross C D h0 (fun e => out 4 (by decide) ⟨4,e⟩) xy
  · exact cross D C h0.symm (fun e => out 4 (by decide) ⟨4,e.symm⟩) xy.symm
  · exact ends.1.elim (fun h => h (dc 0 (.inr (C.edge 4)))) (fun h => h (dd 0 (.inr (D.edge 4))))

include cubic no4 no8 no16 no32 in
private theorem aligned_edge_blocks (C D : Five (L:=L)) (bC : count (C.turn L) .distant≤1)
    (bD : count (D.turn L) .distant≤1) (h0 : C.q 0=D.q 0) (h1 : C.q 1=D.q 1)
    {x y : P L} (cx : x∈Set.range C.q) (dy : y∈Set.range D.q) (nx : x∉Set.range D.q) (ny : y∉Set.range C.q)
    (dc : Deep C x) (dd : Deep D y) (xy : L.J.Adj x y) : False := by
  have sq := square_free L cubic no8 no16
  have absent (i : Fin 5) (ne : C.q i≠D.q i) : D.q i∉Set.range C.q := by
    rintro ⟨j,eq⟩;obtain rfl := aligned C D sq h0 h1 eq;exact ne eq
  have n3 : C.q 3≠D.q 3 := by
    intro e
    have e2 := middle_eq C D sq 1 h1 e;have e4 := middle_eq C D sq 3 e h0
    obtain ⟨i,rfl⟩ := cx
    apply nx;refine ⟨i,?_⟩;fin_cases i;exacts [h0.symm,h1.symm,e2.symm,e.symm,e4.symm]
  have a3 := absent 3 n3
  by_cases e2 : C.q 2=D.q 2
  · have a4 := absent 4 (fun e => n3 (middle_eq C D sq 2 e2 e))
    apply blocked_path cubic no4 no8 no16 C D bC bD h0 h1 e2 _ cx dy nx ny dc dd xy
    intro j h;have eq : j=3 ∨ j=4 := by omega
    rcases eq with rfl|rfl;exact a3;exact a4
  have a2 := absent 2 e2
  by_cases e4 : C.q 4=D.q 4
  · let A := walkFrom C 1 false;let B := walkFrom D 1 false
    have ra : Set.range A.q=Set.range C.q := frame_range C 1 false
    have rb : Set.range B.q=Set.range D.q := frame_range D 1 false
    apply blocked_path cubic no4 no8 no16 A B (by simpa [A,frame_count] using bC) (by simpa [B,frame_count] using bD)
      h1 h0 e4 _ (ra ▸ cx) (rb ▸ dy) (rb ▸ nx) (ra ▸ ny) (frame_deep C 1 false dc) (frame_deep D 1 false dd) xy
    intro j hj;rw [ra];have eq : j=3 ∨ j=4 := by omega
    rcases eq with rfl|rfl;exact a3;exact a2
  apply edge_only cubic no4 no8 no16 no32 C D bC bD h0 h1
  intro j hj;have eq : j=2 ∨ j=3 ∨ j=4 := by omega
  rcases eq with rfl|rfl|rfl;exacts [a2,a3,absent 4 e4]

include cubic no4 no8 no16 no32 in
/-- Adjacent marked vertices private to two different pure rings force
their supports to meet in at most one pentagon. -/
theorem adjacent_marks_one_contact (C D : Five (L:=L)) (c : Based C) (d : Based D)
    {x y : P L} (cm : x∈(crown C).opposite) (dm : y∈(crown D).opposite)
    (nx : x∉Set.range D.q) (ny : y∉Set.range C.q) (xy : L.J.Adj x y)
    {u v : P L} (uc : u∈Set.range C.q) (ud : u∈Set.range D.q) (vc : v∈Set.range C.q) (vd : v∈Set.range D.q) : u=v := by
  have sq := square_free L cubic no8 no16
  have oppmem (A : Five (L:=L)) {p : P L} (h : p∈(crown A).opposite) : p∈Set.range A.q := by
    rcases (show p=A.q 2 ∨ p=A.q 3 from h) with e|e;exact ⟨2,e.symm⟩;exact ⟨3,e.symm⟩
  have block {s : P L} (sc : s∈Set.range C.q) (sd : s∈Set.range D.q) (us : L.J.Adj u s) : False := by
    obtain ⟨i,a,c0,c1⟩ := orient_edge C sq uc sc us
    obtain ⟨j,b,d0,d1⟩ := orient_edge D sq ud sd us
    let A := walkFrom C i a;let B := walkFrom D j b
    have ra : Set.range A.q=Set.range C.q := frame_range C i a
    have rb : Set.range B.q=Set.range D.q := frame_range D j b
    apply aligned_edge_blocks cubic no4 no8 no16 no32 A B _ _ (c0.trans d0.symm) (c1.trans d1.symm)
      (ra ▸ oppmem C cm) (rb ▸ oppmem D dm) (rb ▸ nx) (ra ▸ ny)
      (frame_deep C i a (opposite_deep C sq c.2 cm)) (frame_deep D j b (opposite_deep D sq d.2 dm)) xy
    · change count ((walkFrom C i a).turn L) .distant≤1;rw [frame_count,based_count C c]
    · change count ((walkFrom D j b).turn L) .distant≤1;rw [frame_count,based_count D d]
  by_contra diff
  by_cases uv : L.J.Adj u v
  · exact block vc vd uv
  obtain ⟨s,sc,us,vs⟩ := (crown C).middle uc vc diff uv
  obtain ⟨t,td,ut,vt⟩ := (crown D).middle ud vd diff uv
  exact block sc (sq diff us vs ut vt ▸ td) us

end
end Erdos64CrownMatching
