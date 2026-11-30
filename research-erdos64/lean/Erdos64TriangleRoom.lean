import Erdos64PrivateMarks
import Erdos64DisjointCrownsTriangle
import Erdos64LongSmall
import Erdos64LabeledLayout

/-! At most one pentagon of an ordinary triangle is marked by a pure
or mixed exceptional five-ring. Hence two pentagons remain entirely free. -/
namespace Erdos64TriangleRoom
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64TriangleRouting
open Erdos64RbbPacking Erdos64LongRings
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

structure Mixed (L : Layout Q G) where
  B : Erdos64LongDisjoint.Based L
  x : P L
  r : Fin 5
  C : Long L (B.q 0) x r
  mid : L.Wired (B.q 0,0) (x.1,r)
  first : x.1=B.q 1
  second : C.u.1=B.q 2

def Mixed.marked (M : Mixed L) (z : P L) : Prop := z=M.x ∨ z=M.C.u

theorem Mixed.mem (M : Mixed L) {z : P L} (h : M.marked z) : z.1∈Set.range M.B.q := by
  rcases h with rfl|rfl;exact ⟨1,M.first.symm⟩;exact ⟨2,M.second.symm⟩

def Occupied (L : Layout Q G) (z : P L) : Prop :=
  (∃ M : Mixed L,M.marked z) ∨ ∃ F : Five (L:=L),Based F ∧ z∈(crown F).opposite

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)

include cubic no4 no8 no16 no32 in
private theorem mixed_pair (T : Triangle L) (M N : Mixed L) {x y : P L}
    (tx : x∈T.vertices) (ty : y∈T.vertices) (mx : M.marked x) (ny : N.marked y) : x=y := by
  have same := Erdos64DisjointCrownsTriangle.one_dyad cubic no4 no8 no16 no32 M.B N.B T tx ty (M.mem mx) (N.mem ny)
  obtain ⟨first,second⟩ := agree cubic no4 no8 M.C N.C no16 no32 M.B.dyad same M.mid N.mid
  have my : M.marked y := ny.imp (fun e => e.trans first.symm) (fun e => e.trans second.symm)
  exact Erdos64LongTriangle.at_most_one cubic no4 no8 no16 M.B T tx ty (M.mem mx) (M.mem my)

private def Gate (T : Triangle L) (x : P L) (W : Passage L) : Prop :=
  (W.pattern 4 1 0 ∨ W.pattern 4 0 1) ∧
  (∃ i : Fin (W.m+1),W.turn i=.adjacent ∧ W.q i=x.1) ∧
  ∀ z∈T.vertices,z.1∈Set.range W.q → z=x

include cubic no4 no8 no16 in
private theorem pure_gate (T : Triangle L) (F : Five (L:=L)) (bf : Based F)
    {x : P L} (tx : x∈T.vertices) (fx : x∈Set.range F.q) :
    Gate T x (Erdos64LongFive.Pure.passage F cubic no4 no8) := by
  have one := based_count F bf
  obtain ⟨i,hi⟩ := fx
  refine ⟨.inl (Erdos64LongFive.Pure.passage_pattern F cubic no4 no8 one),
    ⟨i,?_,congrArg Subtype.val hi⟩,?_⟩
  · rw [congrFun (Erdos64LongFive.Pure.passage_turn F cubic no4 no8) i]
    exact Erdos64PureTriangle.contact_ordinary cubic no4 no8 no16 F one T i (hi ▸ tx)
  · rintro z tz ⟨j,hj⟩
    exact Erdos64PureTriangle.at_most_one cubic no4 no8 no16 F one T tz tx ⟨j,Subtype.ext hj⟩ ⟨i,hi⟩

include cubic no4 no8 no16 in
private theorem mixed_gate (T : Triangle L) (B : Erdos64LongDisjoint.Based L)
    {y : P L} (ty : y∈T.vertices) (by' : y.1∈Set.range B.q) : Gate T y B.passage := by
  obtain ⟨j,hj⟩ := by'
  have nz : j≠0 := by rintro rfl;exact B.dyad (hj ▸ y.2)
  exact ⟨.inr B.pattern,⟨j,(B.turn j).trans (if_neg nz),hj⟩,
    fun z tz bz => Erdos64LongTriangle.at_most_one cubic no4 no8 no16 B T tz ty bz ⟨j,hj⟩⟩

include cubic no4 no8 no32 in
private theorem disjoint_gates (T : Triangle L) (x y : P L) (W Z : Passage L)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (gw : Gate T x W) (gz : Gate T y Z)
    (apart : Disjoint (Set.range W.q) (Set.range Z.q)) : False := by
  obtain ⟨hw,⟨i,ow,wx⟩,sw⟩ := gw;obtain ⟨hz,⟨j,oz,zy⟩,sz⟩ := gz
  exact no32 (Erdos64DisjointCrownsTriangle.disjoint_crowns cubic no4 no8 W Z hw hz i j ow oz apart T x y wx zy tx ty sw sz)

include cubic no4 no8 no16 no32 in
private theorem mixed_pure (T : Triangle L) (B : Erdos64LongDisjoint.Based L) (F : Five (L:=L)) (bf : Based F)
    {x y : P L} (mx : x∈(crown F).opposite) (by' : y.1∈Set.range B.q)
    (tx : x∈T.vertices) (ty : y∈T.vertices) : x=y := by
  by_contra xy
  by_cases meet : ∃ z : P L,z∈Set.range F.q ∧ z.1∈Set.range B.q
  · exact Erdos64PrivateMarks.mixed_pure_touch cubic no4 no8 no16 no32 T B F bf mx by' tx ty xy meet
  apply disjoint_gates cubic no4 no8 no32 T x y _ _ tx ty
    (pure_gate cubic no4 no8 no16 T F bf tx (Erdos64PrivateMarks.opp_mem F mx))
    (mixed_gate cubic no4 no8 no16 T B ty by')
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ hb
  exact meet ⟨F.q i,⟨i,rfl⟩,hb⟩

include cubic no4 no8 no16 no32 in
private theorem pure_pair (T : Triangle L) (F D : Five (L:=L)) (bf : Based F) (bd : Based D)
    {x y : P L} (mx : x∈(crown F).opposite) (my : y∈(crown D).opposite)
    (tx : x∈T.vertices) (ty : y∈T.vertices) : x=y := by
  by_contra xy
  have fx := Erdos64PrivateMarks.opp_mem F mx
  have dy := Erdos64PrivateMarks.opp_mem D my
  by_cases meet : ∃ z : P L,z∈Set.range F.q ∧ z∈Set.range D.q
  · have nx : x∉Set.range D.q := fun h =>
      xy (Erdos64PureTriangle.at_most_one cubic no4 no8 no16 D (based_count D bd) T tx ty h dy)
    have ny : y∉Set.range F.q := fun h =>
      xy (Erdos64PureTriangle.at_most_one cubic no4 no8 no16 F (based_count F bf) T tx ty fx h)
    apply Erdos64PrivateMarks.pure_pair_touch cubic no4 no8 no16 no32 T F D bf bd mx my tx ty xy meet
    intro u v uc ud vc vd
    exact adjacent_marks_one_contact cubic no4 no8 no16 no32 F D bf bd mx my nx ny (T.adjacent tx ty xy) uc ud vc vd
  apply disjoint_gates cubic no4 no8 no32 T x y _ _ tx ty
    (pure_gate cubic no4 no8 no16 T F bf tx fx) (pure_gate cubic no4 no8 no16 T D bd ty dy)
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact meet ⟨F.q i,⟨i,rfl⟩,⟨j,Subtype.ext hj⟩⟩

include cubic no4 no8 no16 no32 in
theorem unique_occupied (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (hx : Occupied L x) (hy : Occupied L y) : x=y := by
  rcases hx with ⟨M,mx⟩|⟨F,bf,fx⟩ <;> rcases hy with ⟨N,ny⟩|⟨D,bd,dy⟩
  · exact mixed_pair cubic no4 no8 no16 no32 T M N tx ty mx ny
  · exact (mixed_pure cubic no4 no8 no16 no32 T M.B D bd dy (M.mem mx) ty tx).symm
  · exact mixed_pure cubic no4 no8 no16 no32 T N.B F bf fx (N.mem ny) tx ty
  · exact pure_pair cubic no4 no8 no16 no32 T F D bf bd fx dy tx ty

include cubic no4 no8 no16 no32 in
theorem two_free (T : Triangle L) : ∃ i j : Fin 3,i≠j ∧ ¬Occupied L (T.q i) ∧ ¬Occupied L (T.q j) := by
  by_cases any : ∃ k : Fin 3,Occupied L (T.q k)
  · obtain ⟨k,hk⟩ := any
    obtain ⟨i,j,ij,ik,jk⟩ := (by decide : ∀ k : Fin 3,∃ i j : Fin 3,i≠j ∧ i≠k ∧ j≠k) k
    have free (t : Fin 3) (ne : t≠k) : ¬Occupied L (T.q t) := fun h =>
      ne (T.q.injective (unique_occupied cubic no4 no8 no16 no32 T ⟨t,rfl⟩ ⟨k,rfl⟩ h hk))
    exact ⟨i,j,ij,free i ik,free j jk⟩
  exact ⟨0,1,by decide,fun h => any ⟨0,h⟩,fun h => any ⟨1,h⟩⟩

variable (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

def RawPure (x : Q) (j : Fin 5) := ∃ q a b,Word G p f q a b ![1,0,0,0,0] ∧ (q 2=x ∧ b 2=j ∨ q 3=x ∧ a 3=j)
def RawMixed (d x : Q) (j : Fin 5) := ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧
  (q 1=x ∧ b 1=j ∨ q 2=x ∧ a 2=j)

include cubic no4 no8 flag ports in
private theorem from_pure (z : P L) (k : Fin 5) (h : RawPure (G:=G) p f z.1 k) : Occupied L z := by
  obtain ⟨q,a,b,w,m⟩ := h
  obtain ⟨F,u,v,bf,ou,_,_,eq,_⟩ := raw_five cubic no4 no8 p f flag ports q a b w m
  have same : u=z := Subtype.ext eq
  exact .inr ⟨F,bf,same ▸ ou⟩

include cubic no4 no8 flag ports in
private theorem from_mixed (z : P L) (d : Q) (k : Fin 5) (h : RawMixed (G:=G) p f d z.1 k) : Occupied L z := by
  obtain ⟨q,a,b,w,m,_,hit⟩ := h
  obtain ⟨B,rfl⟩ := read_based p f flag ports q a b w
  obtain ⟨x,C,gx,gu,_,_,wire,_⟩ := read_long cubic no4 no8 p f flag ports B.q a b w m
  let M : Mixed L := ⟨B,x,a 1,C,wire,gx,gu⟩
  refine .inl ⟨M,?_⟩
  rcases hit with h|h
  · exact .inl (Subtype.ext (gx.trans h.1).symm)
  · exact .inr (Subtype.ext (gu.trans h.1).symm)

include cubic no4 no8 no16 no32 flag ports in
theorem raw_room :
    (∀ d x i j,RawMixed (G:=G) p f d x i → ¬RawPure (G:=G) p f x j) ∧
    ∀ q a b,Word G p f q a b ![0,0,0] → ∃ i j : Fin 3,i≠j ∧ ∀ k,
      ((∀ d,¬RawMixed (G:=G) p f d (q i) k) ∧ ¬RawPure (G:=G) p f (q i) k) ∧
      ((∀ d,¬RawMixed (G:=G) p f d (q j) k) ∧ ¬RawPure (G:=G) p f (q j) k) := by
  constructor
  · rintro d x i j ⟨q,a,b,w,_,_,hx⟩ ⟨s,e,g,v,hy⟩
    obtain ⟨B,rfl⟩ := read_based p f flag ports q a b w
    have py := raw_five cubic no4 no8 p f flag ports s e g v hy
    rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩
    exacts [Erdos64LongFive.Long.avoids_opposite cubic no4 no8 no16 no32 B.passage B.pattern 1 j py,
      Erdos64LongFive.Long.avoids_opposite cubic no4 no8 no16 no32 B.passage B.pattern 2 j py]
  · intro q a b w
    obtain ⟨T,vertices,_⟩ := Erdos64TriangleRouting.of_raw cubic no4 no8 p f flag ports q a b (raw_ordinary p f q a b w)
    obtain ⟨i,j,ij,fi,fj⟩ := two_free cubic no4 no8 no16 no32 T
    have free (t : Fin 3) (k : Fin 5) (h : ¬Occupied L (T.q t)) :
        (∀ d,¬RawMixed (G:=G) p f d (q t) k) ∧ ¬RawPure (G:=G) p f (q t) k := by
      rw [←vertices t]
      exact ⟨fun d m => h (from_mixed cubic no4 no8 p f flag ports _ d k m),
        fun m => h (from_pure cubic no4 no8 p f flag ports _ k m)⟩
    exact ⟨i,j,ij,fun k => ⟨free i k fi,free j k fj⟩⟩

end Erdos64TriangleRoom
