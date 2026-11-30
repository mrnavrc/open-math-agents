import Erdos64PentagonPolygons

/-! Ordinary triangles of isolated pentagons and compatible outgoing wire marks. -/
namespace Erdos64TriangleRouting
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64MixedSpectrum Erdos64ResetWalk Erdos64CrownOverlap Erdos64PentagonPolygons
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Three distinct pentagons connected in a triangle, with adjacent ports at each. -/
structure Triangle (L : Layout Q G) extends Polygon L 2 where
  ordinary : ∀ i,toPolygon.turn L i=.adjacent

namespace Triangle
variable (T : Triangle L)
def vertices : Set (P L) := Set.range T.q

private theorem neighbor (i j : Fin 3) (neq : i≠j) : L.J.Adj (T.q i) (T.q j) := by
  have directions : ∀ a b : Fin 3,a≠b → b=a+1 ∨ a=b+1 := by decide
  rcases directions i j neq with rfl|rfl;exacts [T.edge i,(T.edge j).symm]

theorem adjacent {x y : P L} (hx : x∈T.vertices) (hy : y∈T.vertices) (ne : x≠y) : L.J.Adj x y := by
  obtain ⟨i,rfl⟩ := hx;obtain ⟨j,rfl⟩ := hy
  exact T.neighbor i j (fun e => ne (congrArg T.q e))

theorem third_vertex {x y : P L} (hx : x∈T.vertices) (hy : y∈T.vertices) :
    ∃ z∈T.vertices,z≠x ∧ z≠y := by
  obtain ⟨i,rfl⟩ := hx;obtain ⟨j,rfl⟩ := hy
  have free : ∀ i j : Fin 3,∃ k : Fin 3,k≠i ∧ k≠j := by decide
  obtain ⟨k,ki,kj⟩ := free i j
  exact ⟨_,⟨k,rfl⟩,T.q.injective.ne ki,T.q.injective.ne kj⟩

/-- In a square-free graph two triangles sharing an edge have the same third vertex. -/
theorem two_shared (S : Triangle L) (sq : SquareFree L.J) {x y : P L} (ne : x≠y)
    (tx : x∈T.vertices) (ty : y∈T.vertices) (sx : x∈S.vertices) (sy : y∈S.vertices) :
    T.vertices=S.vertices := by
  have subset (A B : Triangle L) (ax : x∈A.vertices) (ay : y∈A.vertices)
      (bx : x∈B.vertices) (by' : y∈B.vertices) : A.vertices⊆B.vertices := by
    intro z az
    by_cases zx : z=x
    · exact zx ▸ bx
    by_cases zy : z=y
    · exact zy ▸ by'
    obtain ⟨w,bw,wx,wy⟩ := B.third_vertex bx by'
    have eq := sq ne (A.adjacent ax az (Ne.symm zx)) (A.adjacent ay az (Ne.symm zy))
      (B.adjacent bx bw wx.symm) (B.adjacent by' bw wy.symm)
    exact eq ▸ bw
  exact Set.Subset.antisymm (subset T S tx ty sx sy) (subset S T sx sy tx ty)

section
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)

include cubic no4 no8 in
noncomputable def passage (r : Fin 3) : Passage L where
  m := 2
  q := ⟨fun i => (T.q (r+i)).1,fun i j e => add_left_cancel (T.q.injective (Subtype.ext e))⟩
  en i := portTo L (T.q (r+i)) (T.q (r+i-1))
  ex' i := portTo L (T.q (r+i)) (T.q (r+i+1))
  ne i := distinct_ports L cubic no4 no8 (T.toPolygon.prev L _) (T.edge _) (T.q.injective.ne
    (by
      have neq : ∀ k : Fin 3,k-1≠k+1 := by decide
      exact neq (r+i)))
  wire i := by
    have e := port_wire L cubic no4 no8 (T.edge (r+i))
    change L.Wired ((T.q (r+i)).1,portTo L (T.q (r+i)) (T.q (r+i+1)))
      ((T.q (r+(i+1))).1,portTo L (T.q (r+(i+1))) (T.q (r+(i+1)-1)))
    simpa only [←add_assoc,add_sub_cancel_right] using e
  regular i h := (h (T.q (r+i)).2).elim

theorem passage_turn (r i : Fin 3) : (T.passage cubic no4 no8 r).turn i=.adjacent := by
  change (L.tile (T.q (r+i)).1).turn _ _=_
  simp only [Tile.turn,if_pos (T.q (r+i)).2]
  exact T.ordinary (r+i)

include cubic no4 no8 in
/-- A single shared pentagon gives an actual sixteen-cycle. Cut the two
triangles there, take four exterior vertices on one side and seven on the
other, and use all five vertices of the shared pentagon. -/
theorem singleton_cycle (S : Triangle L) {x : P L} (tx : x∈T.vertices) (sx : x∈S.vertices)
    (only : ∀ y,y∈T.vertices → y∈S.vertices → y=x) : cycleGraph 16 ⊑ G := by
  obtain ⟨r,rx⟩ := tx;obtain ⟨s,sx⟩ := sx
  let W := T.passage cubic no4 no8 r;let Z := S.passage cubic no4 no8 s
  have gate : W.q 0=Z.q 0 := by
    change (T.q (r+0)).1=(S.q (s+0)).1;rw [add_zero,add_zero,rx,sx]
  have apart (i : Fin 2) (j : Fin 2) : W.q i.succ≠Z.q j.succ := by
    intro e
    have eq : T.q (r+i.succ)=S.q (s+j.succ) := Subtype.ext e
    have back := only _ ⟨r+i.succ,rfl⟩ ⟨s+j.succ,eq.symm⟩
    have impossible := T.q.injective (back.trans rx.symm)
    exact Fin.succ_ne_zero i (add_left_cancel (show r+i.succ=r+0 by rw [add_zero];exact impossible))
  have tail (A : Triangle L) (t : Fin 3) :
      (fun i : Fin 2 => (A.passage cubic no4 no8 t).turn i.succ)=fun _ => .adjacent := by
    funext i;exact A.passage_turn cubic no4 no8 t i.succ
  have costs (A : Triangle L) (u : Fin 3) (k : ℕ) (ok : Attain 2 0 0 k) :
      let t := fun i : Fin 2 => (A.passage cubic no4 no8 u).turn i.succ
      Attain (count t .adjacent) (count t .distant) (count t .central) k := by
    dsimp only;rw [tail];simpa [count] using ok
  exact Erdos64SingleSplice.ordinary_splice_of_costs (n:=4) (r:=7) W Z cubic
    (by change 1≤2;decide) (by change 1≤2;decide) (T.passage_turn cubic no4 no8 r 0)
    (S.passage_turn cubic no4 no8 s 0) gate apart (costs T r 4 ⟨0,by decide,0,by decide,rfl⟩)
    (costs S s 7 ⟨1,by decide,0,by decide,rfl⟩)

include cubic no4 no8 in
/-- Ordinary triangles are vertex-disjoint unless their supports coincide. -/
theorem supports_disjoint (S : Triangle L) (no16 : ¬cycleGraph 16 ⊑ G) (different : T.vertices≠S.vertices) :
    Disjoint T.vertices S.vertices := by
  apply Set.disjoint_left.mpr;intro x tx sx
  apply no16 (T.singleton_cycle cubic no4 no8 S tx sx ?_)
  intro y ty sy;by_contra ne
  exact different (T.two_shared S (square_free L cubic no8 no16) (Ne.symm ne) tx ty sx sy)

end
end Triangle

/-- A support has room for a new edge when two of its vertices are free. -/
def Room (U : Q → Prop) (T : Triangle L) :=
  ∃ x∈T.vertices,∃ y∈T.vertices,x≠y ∧ ¬U x.1 ∧ ¬U y.1

/-- Pick an unordered edge once per triangle support. Different cyclic
parameterizations therefore remove the same port pair. -/
theorem triangle_mask [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (U : Q → Prop) (room : ∀ T : Triangle L, Room U T) :
    ∃ M : Erdos64PentagonMatching.Mask L, (∀ q i, M.deleted (q,i) → ¬U q) ∧
      ∀ T : Triangle L,∃ i : Fin 3,M.deleted ((T.q i).1,portTo L (T.q i) (T.q (i+1))) := by
  classical
  let I := {v : Set (P L) // ∃ T : Triangle L,T.vertices=v}
  have pick (v : I) : ∃ x∈v.1,∃ y∈v.1,x≠y ∧ ¬U x.1 ∧ ¬U y.1 := by
    obtain ⟨T,eq⟩ := v.2;rw [←eq];exact room T
  choose a ha b hb diff fa fb using pick
  have same {v w : I} {x : P L} (vx : x∈v.1) (wx : x∈w.1) : v=w := by
    obtain ⟨T,te⟩ := v.2;obtain ⟨S,se⟩ := w.2
    apply Subtype.ext;by_contra ne
    have different : T.vertices≠S.vertices := by simpa only [te,se] using ne
    exact Set.disjoint_left.mp (T.supports_disjoint cubic no4 no8 S no16 different)
      (te ▸ vx) (se ▸ wx)
  let removed (q : Q) (p : Fin 5) := ∃ v : I, ∃ x y : P L,
    ((x=a v ∧ y=b v) ∨ (x=b v ∧ y=a v)) ∧ x.1=q ∧ portTo L x y=p
  have free {q p} (h : removed q p) : ¬U q := by
    obtain ⟨v,x,y,⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl,_⟩ := h;exacts [fa v,fb v]
  let M : Erdos64PentagonMatching.Mask L := {
    deleted := fun z => removed z.1 z.2
    pent := by rintro z ⟨v,x,y,_,eq,_⟩;rw [←eq];exact x.2
    unique := by
      rintro q i j ⟨v,x,y,e,hx,wi⟩ ⟨w,z,t,h,hz,wj⟩
      obtain rfl : x=z := Subtype.ext (hx.trans hz.symm)
      have mem (s : I) (k l : P L) (hl : k=a s ∧ l=b s ∨ k=b s ∧ l=a s) : k∈s.1 :=
        hl.elim (fun h => h.1 ▸ ha s) (fun h => h.1 ▸ hb s)
      obtain rfl := same (mem v x y e) (mem w x t h)
      have eq : y=t := by rcases e with e|e <;> rcases h with h|h <;> have n:=diff v <;> grind
      subst t;exact wi.symm.trans wj }
  refine ⟨M,fun _ _ h => free h,?_⟩
  intro T
  let v : I := ⟨T.vertices,T,rfl⟩
  obtain ⟨i,ei⟩ := (show a v∈T.vertices from ha v)
  obtain ⟨j,ej⟩ := (show b v∈T.vertices from hb v)
  have ne : i≠j := fun e => diff v (ei.symm.trans ((congrArg T.q e).trans ej))
  have order : ∀ i j : Fin 3,i≠j → j=i+1 ∨ i=j+1 := by decide
  rcases order i j ne with rfl|rfl
  · exact ⟨i,v,T.q i,T.q (i+1),.inl ⟨ei,ej⟩,rfl,rfl⟩
  · exact ⟨j,v,T.q j,T.q (j+1),.inr ⟨ej,ei⟩,rfl,rfl⟩

end Erdos64TriangleRouting
