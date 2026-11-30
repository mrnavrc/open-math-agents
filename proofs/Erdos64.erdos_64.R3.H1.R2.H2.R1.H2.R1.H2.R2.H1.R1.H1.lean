import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Flatten
import Mathlib.Tactic

/-! Hexagon factors and power-of-two cycles. The alternating turns in the
first-return argument come from Gebendorfer, Theorem 2, September 2026.
The local two-ring argument below allows extra hexagons and extra edges. -/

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

/-- Two distinct ports of one color can be put at positions zero and two. -/
def frame (a : Fin 6) (rev : Bool) : Fin 6 ↪ Fin 6 where
  toFun i := if rev then a-i else a+i
  inj' := by cases rev <;> simp [Injective]

private lemma at_two {a b : Fin 6} (ne : a ≠ b) (col : a.val % 2 = b.val % 2) :
    ∃ rev, frame a rev 2 = b := by
  have h : a+2=b ∨ b+2=a := by
    simp only [Fin.ext_iff, Fin.val_add] at ne ⊢
    change (a.val+2)%6=b.val ∨ (b.val+2)%6=a.val
    omega
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,sub_eq_iff_eq_add.mpr h.symm⟩

private lemma frame_edge {V : Type*} {G : SimpleGraph V} (u : Fin 6 → V)
    (edge : ∀ i, G.Adj (u i) (u (i+1))) (a : Fin 6) (rev : Bool) (i : Fin 6) :
    G.Adj (u (frame a rev i)) (u (frame a rev (i+1))) := by
  cases rev
  · simpa [frame,add_assoc] using edge (a+i)
  · simpa [frame] using (show G.Adj (u (a-i)) (u (a-(i+1))) by
      convert (edge (a-(i+1))).symm using 2; abel)

/-- If same-colored ports on one hexagon feed the same other hexagon,
there is already a square or an eight-cycle. Both kinds of shared endpoints are covered. -/
theorem two_ring_obstruction {V : Type*} (G : SimpleGraph V) (u v : Fin 6 ↪ V)
    (apart : ∀ i j, u i ≠ v j)
    (ue : ∀ i, G.Adj (u i) (u (i+1))) (ve : ∀ i, G.Adj (v i) (v (i+1)))
    {a b x y : Fin 6} (ab : a ≠ b) (cp : a.val % 2 = b.val % 2)
    (cq : x.val % 2 = y.val % 2) (ax : G.Adj (u a) (v x)) (by_ : G.Adj (u b) (v y)) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  obtain ⟨rev,h⟩ := at_two ab cp
  let U := (frame a rev).trans u
  have u0 : U 0 = u a := by cases rev <;> simp [U,frame]
  have u2 : U 2 = u b := congrArg u h
  have du (i) : G.Adj (U i) (U (i+1)) := frame_edge u ue a rev i
  have d01 : G.Adj (U 0) (U 1) := du 0
  have d12 : G.Adj (U 1) (U 2) := du 1
  by_cases eq : x=y
  · subst y
    have dis (i) : U i ≠ v x := apart _ _
    have across : G.Adj (U 2) (v x) := u2 ▸ by_
    exact Or.inl (cycle_of_ring G [U 0,U 1,U 2,v x] (by simp)
      (by simp [dis]) (by simp [d01,d12,across])
      (by simpa [u0] using ax.symm))
  obtain ⟨back,h'⟩ := at_two eq cq
  let W := (frame x back).trans v
  have w0 : W 0 = v x := by cases back <;> simp [W,frame]
  have w2 : W 2 = v y := congrArg v h'
  have dw (i) : G.Adj (W i) (W (i+1)) := frame_edge v ve x back i
  have e23 : G.Adj (W 2) (W 3) := dw 2
  have e34 : G.Adj (W 3) (W 4) := dw 3
  have e45 : G.Adj (W 4) (W 5) := dw 4
  have e50 : G.Adj (W 5) (W 0) := dw 5
  have dis (i j) : U i ≠ W j := apart _ _
  have across : G.Adj (U 2) (W 2) := u2 ▸ w2 ▸ by_
  exact Or.inr (cycle_of_ring G [U 0,U 1,U 2,W 2,W 3,W 4,W 5,W 0] (by simp)
    (by simp [dis]) (by simp [d01,d12,across,e23,e34,e45,e50])
    (by simpa [u0,w0] using ax.symm))

/-- An even interval ending at least four short of twice its start reaches a power of two. -/
theorem power_in_even_interval {m : ℕ} (hm : 4 ≤ m) (even : Even m) :
    ∃ k : ℕ, 2 ≤ k ∧ m ≤ 2^k ∧ 2^k ≤ 2*m-4 := by
  let t := (m-1).log2
  have nz : m-1 ≠ 0 := by omega
  have lt := (Nat.le_log2 nz).mp (show t ≤ (m-1).log2 from le_rfl)
  have hi := (Nat.log2_lt nz).mp (show (m-1).log2 < t+1 from Nat.lt_succ_self _)
  have pos : 1 ≤ t := (Nat.le_log2 nz).mpr (by norm_num; omega)
  have even' : Even (2^t) := (even_two).pow_of_ne_zero (by omega)
  obtain ⟨z,hz⟩ := even
  obtain ⟨w,hw⟩ := even'
  refine ⟨t+1,by omega,by omega,?_⟩
  rw [pow_succ]; omega

/-- Consecutive possible detours reach the even power in the interval. -/
theorem dyadic_detours {m a b : ℕ} (large : 4 ≤ m) (em : Even m) (two : 1 ≤ b)
    (width : 2*m-4 ≤ m+4*a+2*b) :
    ∃ k i j : ℕ, 2 ≤ k ∧ i ≤ a ∧ j ≤ b ∧ m+4*i+2*j = 2^k := by
  obtain ⟨k,hk,lo,hi⟩ := power_in_even_interval large em
  have ek : Even (2^k) := even_two.pow_of_ne_zero (by omega)
  obtain ⟨s,hs⟩ := em
  obtain ⟨t,ht⟩ := ek
  let h := t-s
  have gap : h ≤ 2*a+b := by dsimp [h]; omega
  let i := min a (h/2)
  refine ⟨k,i,h-2*i,hk,min_le_left _ _,?_,?_⟩ <;> dsimp [i,h] at * <;> omega

/-- The unscheduled closing ports can coincide in a graph of higher degree.
In that case the closing ring contributes a single vertex and no detour. -/
theorem first_return_spectrum (A B d : ℕ) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (bal₁ : A ≤ B+1) (bal₂ : B ≤ A+1) (hd : d ≤ 3) :
    let m := 2*A+3*B+d+1
    let a := A + if d=1 then 1 else 0
    let b := B + if d=2 then 1 else 0
    Even m → ∃ k i j : ℕ, 2 ≤ k ∧ i ≤ a ∧ j ≤ b ∧ m+4*i+2*j=2^k ∧ 2^k ≤ 5*(A+B+1) := by
  dsimp only
  intro even
  have choose := power_in_even_interval (m:=2*A+3*B+d+1) (by omega) even
  obtain ⟨k,hk,lo,hi⟩ := choose
  have ek : Even (2^k) := even_two.pow_of_ne_zero (by omega)
  obtain ⟨s,hs⟩ := even
  obtain ⟨t,ht⟩ := ek
  let a := A + if d=1 then 1 else 0
  let b := B + if d=2 then 1 else 0
  have width : 2*(2*A+3*B+d+1)-4 ≤ (2*A+3*B+d+1)+4*a+2*b := by
    dsimp [a,b]; split_ifs <;> omega
  let i := min a ((t-s)/2)
  refine ⟨k,i,t-s-2*i,hk,min_le_left _ _,?_,?_,?_⟩ <;> dsimp [i,a,b] at * <;> split_ifs at * <;> omega

private theorem first_collision {Q : Type*} [Finite Q] (r : ℕ → Q) :
    ∃ s t : ℕ, s< t ∧ r s=r t ∧ Set.InjOn r (Set.Iio t) := by
  classical
  have rep : ∃ t, ∃ s< t, r s=r t := by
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
  change i< t at hi; change j< t at hj
  by_contra neq
  rcases lt_or_gt_of_ne neq with l|l
  · exact Nat.find_min rep hj ⟨i,l,e⟩
  · exact Nat.find_min rep hi ⟨j,l,e.symm⟩


section Rings
variable {Q : Type*} (G : SimpleGraph (Q × Fin 6))

def ring (q : Q) : Fin 6 ↪ Q × Fin 6 := ⟨fun i => (q,i),fun _ _ h => congrArg Prod.snd h⟩

def RingEdges := ∀ (q : Q) (i : Fin 6), G.Adj (q,i) (q,i+1)

def OppositeColors := ∀ ⦃x y : Q × Fin 6⦄, G.Adj x y → x.2.val % 2 ≠ y.2.val % 2

private theorem antipodal_square (edges : RingEdges G) (q : Q) (p : Fin 6)
    (chord : G.Adj (q,p) (q,p+3)) : cycleGraph 4 ⊑ G := by
  let f := (frame p false).trans (ring q)
  have e (i) : G.Adj (f i) (f (i+1)) := frame_edge (ring q) (edges q) p false i
  have e01 : G.Adj (f 0) (f 1) := e 0
  have e12 : G.Adj (f 1) (f 2) := e 1
  have e23 : G.Adj (f 2) (f 3) := e 2
  have e30 : G.Adj (f 3) (f 0) := by
    change G.Adj (q,p+3) (q,p+0)
    simpa only [add_zero] using chord.symm
  exact cycle_of_ring G [f 0,f 1,f 2,f 3] (by simp) (by simp) (by simp [e01,e12,e23]) (by simpa using e30)

/-- In a square-free bipartite graph of minimum degree three every port
has a neighbor outside its own ring. -/
private theorem external_neighbor_at [Fintype Q] [DecidableRel G.Adj]
    (edges : RingEdges G) (color : OppositeColors G) (no4 : ¬ cycleGraph 4 ⊑ G)
    (q : Q) (p : Fin 6) (deg : 3 ≤ G.degree (q,p)) :
    ∃ z : Q × Fin 6, z.1 ≠ q ∧ G.Adj (q,p) z := by
  classical
  by_contra! confined
  have sub : G.neighborFinset (q,p) ⊆ {(q,p+1),(q,p+5)} := by
    rintro ⟨r,j⟩ h
    have edge := (G.mem_neighborFinset _ _).mp h
    have eq : r=q := by by_contra ne; exact confined (r,j) ne edge
    subst r
    have col := color edge
    change p.val%2 ≠ j.val%2 at col
    have tri : j=p+1 ∨ j=p+3 ∨ j=p+5 := by
      simp only [Fin.ext_iff,Fin.val_add]; change j.val=(p.val+1)%6 ∨ j.val=(p.val+3)%6 ∨ j.val=(p.val+5)%6
      omega
    rcases tri with h|h|h
    · simp [h]
    · exact (no4 (antipodal_square G edges q p (h ▸ edge))).elim
    · simp [h]
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le (q,p+1) {(q,p+5)})
  rw [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_singleton] at bound
  omega

def turnLeft (p : Fin 6) (two : Bool) := if two then p+2 else p+1

def turnRight (p : Fin 6) (two : Bool) := if two then p+4 else p+5

private theorem turn_geometry (p : Fin 6) (two : Bool) :
    turnLeft p two ≠ turnRight p two ∧ (turnLeft p two).val%2=(turnRight p two).val%2 := by
  have hne₁ : p+1 ≠ p+5 := fun h => (by decide : (1 : Fin 6) ≠ 5) (add_left_cancel h)
  have hne₂ : p+2 ≠ p+4 := fun h => (by decide : (2 : Fin 6) ≠ 4) (add_left_cancel h)
  cases two
  · refine ⟨hne₁,?_⟩
    change (p.val+1)%6%2=(p.val+5)%6%2
    omega
  · refine ⟨hne₂,?_⟩
    change (p.val+2)%6%2=(p.val+4)%6%2
    omega

end Rings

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
      have next : a+1=b := Fin.ext (by simp [a,b,Fin.val_add,Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show 1< n by omega)])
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

section Arcs

def offset (a b : Fin 6) (rev : Bool) : Fin 6 := if rev then a-b else b-a

def distance (a b : Fin 6) : ℕ := min (offset a b false).val (offset a b true).val

private theorem offset_specs (a b : Fin 6) :
    distance a b ≤ 3 ∧ ((offset a b false).val+(offset a b true).val=6 ∨ a=b) := by
  simp only [distance,offset,if_false,if_true,Bool.false_eq_true,Fin.val_sub,Fin.ext_iff]
  omega

def backwards (a b : Fin 6) (long : Bool) : Bool :=
  if long then decide ((offset a b false).val < (offset a b true).val)
  else decide ((offset a b true).val < (offset a b false).val)

def gain (d : ℕ) : ℕ := if d=1 then 4 else if d=2 then 2 else 0

private theorem selected_length (a b : Fin 6) (long : Bool) :
    (offset a b (backwards a b long)).val = distance a b + if long then gain (distance a b) else 0 := by
  obtain ⟨bound,h⟩ := offset_specs a b
  by_cases eq : a=b
  · subst b; simp [offset,backwards,distance,gain]
  have sum := h.resolve_right eq
  have pos : 0 < (offset a b false).val ∧ 0 < (offset a b true).val := by
    simp only [offset,Bool.false_eq_true,if_false,if_true,Fin.val_sub,Fin.ext_iff] at *
    omega
  cases long
  · by_cases h : (offset a b true).val < (offset a b false).val <;> simp only [backwards,Bool.false_eq_true,if_false,h,decide_true,decide_false,distance,Nat.add_zero] <;> omega
  · have maxg (x y : ℕ) (hx : 0< x) (hy : 0< y) (sum : x+y=6) : max x y = min x y + gain (min x y) := by
      unfold gain; split_ifs <;> omega
    have goal := maxg _ _ pos.1 pos.2 sum
    change (offset a b (decide ((offset a b false).val < (offset a b true).val))).val = _
    rw [if_pos rfl]
    unfold distance
    rw [←goal]
    by_cases h : (offset a b false).val < (offset a b true).val <;> simp only [h,decide_true,decide_false] <;> omega

private theorem turn_distance (a : Fin 6) (two : Bool) {b : Fin 6}
    (turn : b=turnLeft a two ∨ b=turnRight a two) : distance a b = if two then 2 else 1 := by
  have shift (s : Fin 6) : distance a (a+s)=distance 0 s := by simp [distance,offset]
  cases two <;> rcases turn with rfl|rfl <;> simp only [turnLeft,turnRight,if_false,if_true,Bool.false_eq_true] <;> rw [shift] <;> decide

/-- Vertices along a directed hexagon arc, including both endpoints. -/
def arc {Q : Type*} (q : Q) (a b : Fin 6) (rev : Bool) : List (Q × Fin 6) :=
  List.ofFn fun i : Fin ((offset a b rev).val+1) =>
    (q,frame a rev ⟨i.val,by have := (offset a b rev).isLt; omega⟩)

private theorem arc_length {Q : Type*} (q : Q) (a b : Fin 6) (rev : Bool) :
    (arc q a b rev).length=(offset a b rev).val+1 := by simp [arc]

private theorem arc_live {Q : Type*} (q : Q) (a b : Fin 6) (rev : Bool) : arc q a b rev ≠ [] := by simp [arc]

private theorem arc_first {Q : Type*} (q : Q) (a b : Fin 6) (rev : Bool) :
    (arc q a b rev).head (arc_live q a b rev)=(q,a) := by cases rev <;> simp [arc,List.head_eq_getElem,frame]

private theorem arc_last {Q : Type*} (q : Q) (a b : Fin 6) (rev : Bool) :
    (arc q a b rev).getLast (arc_live q a b rev)=(q,b) := by
  unfold arc
  rw [List.getLast_ofFn_succ]
  change (q,frame a rev (offset a b rev))=(q,b)
  cases rev <;> simp [frame,offset]

private theorem arc_nodup {Q : Type*} (q : Q) (a b : Fin 6) (rev : Bool) : (arc q a b rev).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 6 => x.val) ((frame a rev).injective (congrArg Prod.snd h)))

private theorem arc_first_coordinate {Q : Type*} {q : Q} {a b : Fin 6} {rev : Bool} {v : Q × Fin 6}
    (hv : v ∈ arc q a b rev) : v.1=q := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  rfl

private theorem arc_chain {Q : Type*} (G : SimpleGraph (Q × Fin 6)) (edges : RingEdges G)
    (q : Q) (a b : Fin 6) (rev : Bool) : (arc q a b rev).IsChain G.Adj := by
  apply List.isChain_ofFn.mpr
  intro i hi
  have small := (offset a b rev).isLt
  let p : Fin 6 := ⟨i,by omega⟩
  have hn : p+1 = (⟨i+1,by omega⟩ : Fin 6) := Fin.ext (by change (i+1)%6=i+1; omega)
  exact hn ▸ frame_edge (ring q) (edges q) a rev p

end Arcs
/-- A simple ring cycle with its actual closing ports. Index zero is the
single free turn. -/
structure Route {Q : Type*} (G : SimpleGraph (Q × Fin 6)) (m : ℕ) where
  label : Fin (m+1) ↪ Q
  entry : Fin (m+1) → Fin 6
  exitPort : Fin (m+1) → Fin 6
  link (i : Fin (m+1)) : G.Adj (label i,exitPort i) (label (i+1),entry (i+1))
  start : ℕ
  scheduled (i : Fin m) : distance (entry i.succ) (exitPort i.succ) = if (start+i.val)%2=0 then 2 else 1

private theorem route_on_segment {Q : Type*} (G : SimpleGraph (Q × Fin 6))
    (r : ℕ → Q) (en ex : ℕ → Fin 6) {s t : ℕ} (phase : ℕ) (large : s+3 ≤ t)
    (close : r s=r t) (distinct : Set.InjOn r (Set.Iio t))
    (join : ∀ n, G.Adj (r n,ex n) (r (n+1),en (n+1)))
    (turn : ∀ n, s< n → n< t → distance (en n) (ex n)=if (n+phase)%2=0 then 2 else 1) :
    ∃ m, 2 ≤ m ∧ Nonempty (Route G m) := by
  let m := t-s-1
  have stop : s+m+1=t := by dsimp [m]; omega
  let idx (i : Fin (m+1)) := s+i.val
  have inside (i : Fin (m+1)) : idx i < t := by dsimp [idx]; have := i.isLt; omega
  let label : Fin (m+1) ↪ Q := ⟨fun i => r (idx i),fun i j eq => Fin.ext (Nat.add_left_cancel (distinct (inside i) (inside j) eq))⟩
  let entry (i : Fin (m+1)) := if i=0 then en t else en (idx i)
  refine ⟨m,by dsimp [m]; omega,⟨⟨label,entry,fun i => ex (idx i),?_,s+1+phase,?_⟩⟩⟩
  · intro i
    change G.Adj (r (idx i),ex (idx i)) (r (idx (i+1)),entry (i+1))
    by_cases last : i.val=m
    · have wrap : i+1=0 := by apply Fin.ext; simp [Fin.val_add,last,Nat.add_mod_mod]
      have idx0 : idx 0=s := by simp [idx]
      have h := join (idx i)
      have hpos : idx i+1=t := by simpa [idx,last] using stop
      rw [hpos,←close] at h
      simpa [label,entry,wrap,idx0] using h
    · have next : (i+1 : Fin (m+1)).val=i.val+1 := by
        have lt : i.val+1< m+1 := by have := i.isLt; omega
        simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt lt]
      have nz : i+1 ≠ 0 := by intro h; rw [h] at next; simp at next
      have inc : idx (i+1)=idx i+1 := by simp [idx,next,Nat.add_assoc]
      simpa [label,entry,nz,inc] using join (idx i)
  · intro i
    have inc : idx i.succ = s+1+i.val := by dsimp [idx]; omega
    have h := turn (idx i.succ) (by rw [inc]; omega) (inside i.succ)
    have phaseEq : idx i.succ+phase=s+1+phase+i.val := by omega
    simpa [entry,phaseEq] using h

private theorem Route.realize {Q : Type*} {G : SimpleGraph (Q × Fin 6)} {m : ℕ}
    (R : Route G m) (edges : RingEdges G) (long : Fin (m+1) → Bool) :
    let d i := distance (R.entry i) (R.exitPort i)
    let total := ∑ i, (d i + (if long i then gain (d i) else 0) + 1)
    3 ≤ total → cycleGraph total ⊑ G := by
  intro d total large
  let rev i := backwards (R.entry i) (R.exitPort i) (long i)
  let block i := arc (R.label i) (R.entry i) (R.exitPort i) (rev i)
  have size : (∑ i, (block i).length) = total := by
    apply Finset.sum_congr rfl
    intro i _
    rw [arc_length,selected_length]
  rw [← size] at large ⊢
  refine glue_blocks G block (fun _ => arc_live _ _ _ _) (fun _ => arc_nodup _ _ _ _)
    (fun _ => arc_chain G edges _ _ _ _) ?_ ?_ large
  · intro i j ne v hv hw
    exact ne (R.label.injective ((arc_first_coordinate hv).symm.trans (arc_first_coordinate hw)))
  · intro i; simpa only [block,arc_first,arc_last] using R.link i

/-- The counts of the two scheduled turns are the counts of consecutive odd
and even integers. These formulas work with either starting phase. -/
private lemma schedule_counts (s m : ℕ) :
    let a := (s+m)/2-s/2
    let b := m-a
    (∑ i : Fin m, if (s+i.val)%2=0 then 0 else 1 : ℕ)=a ∧
    (∑ i : Fin m, if (s+i.val)%2=0 then 1 else 0 : ℕ)=b ∧
    (∑ i : Fin m, if (s+i.val)%2=0 then 3 else 2 : ℕ)=2*a+3*b := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,ha,hb,hc]
    split_ifs <;> omega

private theorem Route.dyadic {Q : Type*} {G : SimpleGraph (Q × Fin 6)} {m : ℕ}
    (R : Route G m) (hm : 2 ≤ m) (edges : RingEdges G) (color : OppositeColors G) :
    ∃ k : ℕ, 2 ≤ k ∧ 2^k ≤ 5*(m+1) ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let d (i : Fin (m+1)) := distance (R.entry i) (R.exitPort i)
  let A := (R.start+m)/2-R.start/2
  let B := m-A
  have hb₁ : 1 ≤ A := by dsimp [A]; omega
  have hb₂ : 1 ≤ B := by dsimp [B,A]; omega
  have bal : A ≤ B+1 ∧ B ≤ A+1 := by dsimp [B,A]; omega
  let low := 2*A+3*B+d 0+1
  have hlow : 4 ≤ low := by dsimp [low]; omega
  obtain ⟨countA,countB,cost⟩ := schedule_counts R.start m
  let ones := univ.filter fun i => d i=1
  let twos := univ.filter fun i => d i=2
  have base : ∑ i, (d i+1) = low := by
    rw [Fin.sum_univ_succ]
    have term (i : Fin m) : d i.succ+1 = if (R.start+i.val)%2=0 then 3 else 2 := by
      simp only [d,R.scheduled]; split_ifs <;> rfl
    simp_rw [term]
    change _+_ = 2*A+3*B+d 0+1
    rw [cost]; dsimp [A,B]; omega
  have sz₁ : ones.card=A+if d 0=1 then 1 else 0 := by
    change (univ.filter _).card = _
    have eq (j : ℕ) : (univ.filter (fun i => d i=j)).card = ∑ i, (if d i=j then 1 else 0 : ℕ) := by simp
    rw [eq,Fin.sum_univ_succ]
    have term (i : Fin m) : (if d i.succ=1 then 1 else 0 : ℕ) = if (R.start+i.val)%2=0 then 0 else 1 := by
      simp only [d,R.scheduled]; split_ifs <;> omega
    simp_rw [term]; rw [countA]; omega
  have sz₂ : twos.card=B+if d 0=2 then 1 else 0 := by
    change (univ.filter _).card = _
    have eq (j : ℕ) : (univ.filter (fun i => d i=j)).card = ∑ i, (if d i=j then 1 else 0 : ℕ) := by simp
    rw [eq,Fin.sum_univ_succ]
    have term (i : Fin m) : (if d i.succ=2 then 1 else 0 : ℕ) = if (R.start+i.val)%2=0 then 1 else 0 := by
      simp only [d,R.scheduled]; split_ifs <;> omega
    simp_rw [term]; rw [countB]
    dsimp [A,B]; omega
  have plain := R.realize edges (fun _ => false)
  simp only [Bool.false_eq_true,if_false,Nat.add_zero] at plain
  change 3 ≤ ∑ i,(d i+1) → cycleGraph (∑ i,(d i+1)) ⊑ G at plain
  rw [base] at plain
  obtain ⟨_,w,_,len⟩ := (cycleGraph_isContained_iff (by omega : 2< low)).mp (plain (by omega))
  have bicol : G.Colorable 2 := ⟨⟨fun v => ⟨v.2.val%2,by omega⟩,fun adj eq => color adj (congrArg Fin.val eq)⟩⟩
  have even := two_colorable_iff_forall_loop_even.mp bicol _ w
  rw [len] at even
  obtain ⟨k,x,y,hk,hx,hy,hit,bound⟩ := first_return_spectrum A B (d 0) hb₁ hb₂ bal.1 bal.2 (offset_specs ..).1 even
  obtain ⟨X,hX,sizeX⟩ := Finset.exists_subset_card_eq (s:=ones) (sz₁ ▸ hx)
  obtain ⟨Y,hY,sizeY⟩ := Finset.exists_subset_card_eq (s:=twos) (sz₂ ▸ hy)
  let long i := decide (i ∈ X ∨ i ∈ Y)
  have gainEq (i : Fin (m+1)) : (if long i then gain (d i) else 0) = (if i∈X then 4 else 0)+(if i∈Y then 2 else 0) := by
    by_cases xi : i∈X <;> by_cases yi : i∈Y
    · have a := (mem_filter.mp (hX xi)).2; have b := (mem_filter.mp (hY yi)).2
      change d i=1 at a; change d i=2 at b; omega
    · have a := (mem_filter.mp (hX xi)).2; change d i=1 at a
      simp [long,gain,xi,yi,a]
    · have b := (mem_filter.mp (hY yi)).2; change d i=2 at b
      simp [long,gain,xi,yi,b]
    · simp [long,xi,yi]
  have length : (∑ i, (d i+(if long i then gain (d i) else 0)+1))=2^k := by
    simp_rw [fun i => Nat.add_right_comm (d i) (if long i then gain (d i) else 0) 1,gainEq]
    rw [Finset.sum_add_distrib,base,Finset.sum_add_distrib]
    simp [sizeX,sizeY]
    dsimp [low]; omega
  have cyc := R.realize edges long
  change 3 ≤ _ → _ at cyc
  change 3 ≤ (∑ i, (d i+(if long i then gain (d i) else 0)+1)) → cycleGraph (∑ i, (d i+(if long i then gain (d i) else 0)+1)) ⊑ G at cyc
  rw [length] at cyc
  have count : A+B=m := by dsimp [A,B]; omega
  exact ⟨k,hk,by simpa [count] using bound,cyc (by dsimp [low] at hlow; omega)⟩

private lemma path_color (f : Fin 6 → Fin 2) (flip : ∀ i : Fin 5, f i.castSucc ≠ f i.succ) (i : Fin 6) :
    (f i).val = ((f 0).val+i.val)%2 := by
  induction i using Fin.induction with
  | zero => simp [Nat.mod_eq_of_lt (f 0).isLt]
  | succ i ih =>
    have ne := flip i
    have different : (f i.castSucc).val ≠ (f i.succ).val := fun h => ne (Fin.ext h)
    simp only [Fin.val_succ,Fin.val_castSucc] at *
    have := (f i.succ).isLt; have := (f i.castSucc).isLt
    omega

private lemma ring_color (f : Fin 6 → Fin 2) (flip : ∀ i, f i ≠ f (i+1)) (i : Fin 6) :
    (f i).val = ((f 0).val+i.val)%2 := by
  apply path_color _ _ i
  intro j
  have step : (j.castSucc : Fin 6)+1=j.succ := by
    apply Fin.ext; change (j.val+1)%6=j.val+1; omega
  simpa only [←step] using flip j.castSucc

end Erdos64HexagonFactor

/- Hexagon factors with two possible degree defects. -/
namespace Erdos64HexagonFactor
open SimpleGraph Finset Function

namespace Defects
variable {Q : Type*} (G : SimpleGraph (Q × Fin 6))

private def Live (q : Q) (p : Fin 6) := ∃ z : Q × Fin 6, z.1≠q ∧ G.Adj (q,p) z

/-- Two distinct same-color ports cannot send edges to the same outside ring. -/
private theorem different_targets (edges : RingEdges G) (color : OppositeColors G)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {q : Q} {a b : Fin 6} {x y : Q × Fin 6} (ab : a≠b) (same : a.val%2=b.val%2)
    (outside : x.1≠q) (ax : G.Adj (q,a) x) (by_ : G.Adj (q,b) y) : x.1≠y.1 := by
  obtain ⟨r,i⟩ := x
  obtain ⟨t,j⟩ := y
  intro eq
  change r=t at eq
  subst t
  have one := color ax
  have two := color by_
  change a.val%2≠i.val%2 at one
  change b.val%2≠j.val%2 at two
  have hit := two_ring_obstruction G (ring q) (ring r)
    (fun _ _ h => outside (congrArg Prod.fst h).symm) (edges q) (edges r)
    ab same (show i.val%2=j.val%2 by omega) ax by_
  exact hit.elim no4 no8

/-- With both signs available, either turn can avoid a prescribed target. -/
private theorem choose_away (edges : RingEdges G) (color : OppositeColors G)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) {q : Q} (p : Fin 6) (two : Bool)
    (left : Live G q (turnLeft p two)) (right : Live G q (turnRight p two)) (target : Q) :
    ∃ (a : Fin 6) (z : Q × Fin 6), (a=turnLeft p two ∨ a=turnRight p two) ∧
      z.1≠q ∧ z.1≠target ∧ G.Adj (q,a) z := by
  obtain ⟨x,hx,ex⟩ := left
  obtain ⟨y,hy,ey⟩ := right
  by_cases back : x.1=target
  · have ab := turn_geometry p two
    have distinct := different_targets G edges color no4 no8 ab.1 ab.2 hx ex ey
    exact ⟨_,y,.inr rfl,hy,fun h => distinct (back.trans h.symm),ey⟩
  · exact ⟨_,x,.inl rfl,hx,back,ex⟩

private structure Dart where
  tail : Q × Fin 6
  head : Q × Fin 6
  adj : G.Adj tail head
  outside : head.1≠tail.1

/-- On a distance-two turn neither exit can point back to the incoming ring. -/
private theorem two_forward (edges : RingEdges G) (color : OppositeColors G)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (v : Dart G)
    {p : Fin 6} {z : Q × Fin 6} (choice : p=turnLeft v.head.2 true ∨ p=turnRight v.head.2 true)
    (edge : G.Adj (v.head.1,p) z) : z.1≠v.tail.1 := by
  have key : p≠v.head.2 ∧ p.val%2=v.head.2.val%2 := by
    rcases choice with rfl|rfl <;> simp only [turnLeft,turnRight,if_true,Fin.val_add] <;> omega
  exact (different_targets G edges color no4 no8 key.1.symm key.2.symm v.outside.symm v.adj.symm edge).symm

/-- The first marked ring is the root. At every other ring, a distance-two
turn avoids the second marked ring; at that ring a single live sign suffices. -/
private theorem transition (edges : RingEdges G) (color : OppositeColors G)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (root marked : Q)
    (healthy : ∀ q, q≠root → q≠marked → ∀ p, Live G q p)
    (usable : marked≠root → ∀ p, Live G marked (turnLeft p true) ∨ Live G marked (turnRight p true))
    (v : Dart G) (two : Bool) :
    ∃ w : Dart G, w.tail.1=v.head.1 ∧
      (v.head.1≠root → (two=true ∨ v.head.1≠marked) →
        w.head.1≠v.tail.1 ∧ distance v.head.2 w.tail.2=(if two then 2 else 1)) ∧
      (v.head.1≠root → two=true → w.head.1≠marked) := by
  by_cases rootHit : v.head.1=root
  · exact ⟨⟨v.head,v.tail,v.adj.symm,v.outside.symm⟩,rfl,fun h => (h rootHit).elim,fun h => (h rootHit).elim⟩
  by_cases markHit : v.head.1=marked
  · cases two with
    | false =>
      refine ⟨⟨v.head,v.tail,v.adj.symm,v.outside.symm⟩,rfl,?_,by simp⟩
      intro _ h
      rcases h with no|no
      · contradiction
      · exact (no markHit).elim
    | true =>
      have can := usable (markHit ▸ rootHit) v.head.2
      rw [←markHit] at can
      have pick : ∃ p, (p=turnLeft v.head.2 true ∨ p=turnRight v.head.2 true) ∧ Live G v.head.1 p := by
        rcases can with l|r
        · exact ⟨_,.inl rfl,l⟩
        · exact ⟨_,.inr rfl,r⟩
      obtain ⟨p,which,z,out,edge⟩ := pick
      exact ⟨⟨(v.head.1,p),z,edge,out⟩,rfl,fun _ _ =>
        ⟨two_forward G edges color no4 no8 v which edge,turn_distance _ _ which⟩,
        fun _ _ => markHit ▸ out⟩
  have live := healthy _ rootHit markHit
  cases two with
  | false =>
    obtain ⟨p,z,h,out,back,edge⟩ := choose_away G edges color no4 no8 v.head.2 false (live _) (live _) v.tail.1
    exact ⟨⟨(v.head.1,p),z,edge,out⟩,rfl,fun _ _ => ⟨back,turn_distance _ _ h⟩,by simp⟩
  | true =>
    obtain ⟨p,z,h,out,skip,edge⟩ := choose_away G edges color no4 no8 v.head.2 true (live _) (live _) marked
    exact ⟨⟨(v.head.1,p),z,edge,out⟩,rfl,fun _ _ =>
      ⟨two_forward G edges color no4 no8 v h edge,turn_distance _ _ h⟩,fun _ _ => skip⟩

private theorem protected_route [Finite Q] (edges : RingEdges G) (color : OppositeColors G)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (root marked : Q)
    (initial : ∃ p, Live G root p) (healthy : ∀ q, q≠root → q≠marked → ∀ p, Live G q p)
    (usable : marked≠root → ∀ p, Live G marked (turnLeft p true) ∨ Live G marked (turnRight p true)) :
    ∃ m, 2 ≤ m ∧ Nonempty (Route G m) := by
  classical
  choose advance source forward avoid using transition G edges color no4 no8 root marked healthy usable
  obtain ⟨p,z,out,edge⟩ := initial
  let w : ℕ → Dart G := Nat.rec ⟨(root,p),z,edge,out⟩ fun n v => advance v (decide (n%2=0))
  let r : ℕ → Q := fun | 0 => root | n+1 => (w n).head.1
  let en : ℕ → Fin 6 := fun | 0 => 0 | n+1 => (w n).head.2
  let ex (n : ℕ) := (w n).tail.2
  have fromRing (n : ℕ) : (w n).tail.1=r n := by
    cases n with
    | zero => rfl
    | succ n => exact source (w n) _
  have join (n : ℕ) : G.Adj (r n,ex n) (r (n+1),en (n+1)) := by
    rw [←fromRing]; exact (w n).adj
  obtain ⟨s,t,st,close,distinct⟩ := first_collision r
  have away (n : ℕ) (pos : 0< n) (lt : n< t) : r n≠root := by
    intro h
    have eq := distinct (show n∈Set.Iio t from lt) (show 0∈Set.Iio t from by change 0< t; omega) (show r n=r 0 from h)
    omega
  have active (n : ℕ) (lt : n+1< t) : (decide (n%2=0))=true ∨ (w n).head.1≠marked := by
    by_cases even : n%2=0
    · exact .inl (decide_eq_true even)
    · right
      cases n with
      | zero => contradiction
      | succ j =>
        have skip := avoid (w j) (decide (j%2=0)) (away (j+1) (by omega) (by omega)) (decide_eq_true (by omega))
        exact skip
  have onward (n : ℕ) (lt : n+1< t) : r (n+2)≠r n ∧
      distance (en (n+1)) (ex (n+1))=(if (n+1+1)%2=0 then 2 else 1) := by
    obtain ⟨back,turn⟩ := forward (w n) (decide (n%2=0)) (away (n+1) (by omega) lt) (active n lt)
    refine ⟨(fromRing n) ▸ back,?_⟩
    change distance (w n).head.2 (advance (w n) (decide (n%2=0))).tail.2=_
    simpa only [Bool.decide_coe,decide_eq_true_eq,show (n+1+1)%2=n%2 by omega] using turn
  have large : s+3 ≤ t := by
    by_contra! small
    have near : t=s+1 ∨ t=s+2 := by omega
    rcases near with e|e
    · have ne := (w s).outside
      rw [fromRing s] at ne
      exact ne (show r (s+1)=r s from e ▸ close.symm)
    · exact (onward s (by omega)).1 (e ▸ close.symm)
  apply route_on_segment G r en ex 1 large close distinct join
  intro n ns nt
  cases n with
  | zero => omega
  | succ n => exact (onward n nt).2

/-- The first ring contains the first defect. An ordinary ring has both
choices at each turn. On the second defect's ring at least one sign of a
distance-two turn remains live. -/
private theorem rings_two_defects [Fintype Q] [Nonempty Q] [DecidableRel G.Adj]
    (edges : RingEdges G) (color : OppositeColors G) (s t : Q × Fin 6)
    (deg : ∀ v, v≠s → v≠t → 3 ≤ G.degree v) :
    ∃ k : ℕ, 2 ≤ k ∧ 2^k≤5*Fintype.card Q ∧ cycleGraph (2^k) ⊑ G := by
  classical
  have size := Fintype.card_pos (α:=Q)
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,by norm_num; omega,four⟩
  have off (q : Q) (p : Fin 6) (hs : (q,p)≠s) (ht : (q,p)≠t) : Live G q p :=
    external_neighbor_at G edges color four q p (deg _ hs ht)
  have initial : ∃ p, Live G s.1 p := by
    have room : ∃ p : Fin 6, p≠s.2 ∧ p≠t.2 := by
      by_contra! stuck
      have sub : (univ : Finset (Fin 6)) ⊆ {s.2,t.2} := by
        intro i _
        by_cases h : i=s.2
        · simp [h]
        · simp [stuck i h]
      have cap := (card_le_card sub).trans (card_insert_le _ _)
      simp at cap
    obtain ⟨p,hs,ht⟩ := room
    exact ⟨p,off _ _ (fun h => hs (congrArg Prod.snd h)) (fun h => ht (congrArg Prod.snd h))⟩
  have witness := initial
  obtain ⟨_,z,out,_⟩ := witness
  let : Nontrivial Q := ⟨⟨_,_,out⟩⟩
  have two := Fintype.one_lt_card (α:=Q)
  by_cases eight : cycleGraph 8 ⊑ G
  · exact ⟨3,by decide,by norm_num; omega,eight⟩
  have healthy (q : Q) (hs : q≠s.1) (ht : q≠t.1) (p : Fin 6) : Live G q p :=
    off _ _ (fun h => hs (congrArg Prod.fst h)) (fun h => ht (congrArg Prod.fst h))
  have usable (sep : t.1≠s.1) (p : Fin 6) : Live G t.1 (turnLeft p true) ∨ Live G t.1 (turnRight p true) := by
    have first (a : Fin 6) : (t.1,a)≠s := by
      intro h
      have h' : (t.1,a).1=s.1 := congrArg Prod.fst h
      exact sep h'
    by_cases left : turnLeft p true=t.2
    · right
      apply off _ _ (first _)
      intro eq
      exact (turn_geometry p true).1 (left.trans (congrArg Prod.snd eq).symm)
    · exact .inl (off _ _ (first _) (fun h => left (congrArg Prod.snd h)))
  obtain ⟨m,hm,⟨R⟩⟩ := protected_route G edges color four eight s.1 t.1 initial healthy usable
  obtain ⟨k,hk,bound,cyc⟩ := R.dyadic hm edges color
  have card : m+1 ≤ Fintype.card Q := by simpa using Fintype.card_le_of_embedding R.label
  exact ⟨k,hk,by omega,cyc⟩

/-- A finite bipartite graph tiled by hexagons needs degree three everywhere
except at two arbitrary vertices. The resulting power is at most five times
the number of hexagons. -/
theorem hexagon_factor_two_defects {Q V : Type*} [Fintype Q] [Nonempty Q] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2)
    (s t : V) (floor : ∀ v, v≠s → v≠t → 3 ≤ G.degree v) (e : (Q × Fin 6) ≃ V)
    (ringEdges : ∀ q (i : Fin 6), G.Adj (e (q,i)) (e (q,i+1))) :
    ∃ k : ℕ, 2 ≤ k ∧ 2^k ≤ 5*Fintype.card Q ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨C⟩ := bip
  let shift (q : Q) : Fin 6 := ⟨(C (e (q,0))).val,by have := (C (e (q,0))).isLt; omega⟩
  let E := (Equiv.prodCongrRight fun q => Equiv.addRight (shift q)).trans e
  let F := G.comap E
  let : DecidableRel F.Adj := Classical.decRel _
  let iso : F ≃g G := SimpleGraph.Iso.comap E G
  have edges : RingEdges F := by
    intro q i
    change G.Adj (e (q,i+shift q)) (e (q,(i+1)+shift q))
    simpa only [add_right_comm] using ringEdges q (i+shift q)
  have coords (q : Q) (i : Fin 6) : (C (E (q,i))).val=i.val%2 := by
    change (C (e (q,i+shift q))).val=i.val%2
    have bit := ring_color (fun j => C (e (q,j))) (fun j => C.valid (ringEdges q j)) (i+shift q)
    rw [bit]
    change ((C (e (q,0))).val + (i.val+(C (e (q,0))).val)%6)%2=i.val%2
    omega
  have color : OppositeColors F := by
    rintro ⟨q,i⟩ ⟨r,j⟩ h eq
    apply C.valid (show G.Adj (E (q,i)) (E (r,j)) from h)
    apply Fin.ext
    rwa [coords,coords]
  have deg (v) (hs : v≠E.symm s) (ht : v≠E.symm t) : 3 ≤ F.degree v := by
    rw [←iso.degree_eq]
    exact floor (E v) (fun h => hs ((E.eq_symm_apply).mpr h)) (fun h => ht ((E.eq_symm_apply).mpr h))
  obtain ⟨k,hk,bound,cyc⟩ := rings_two_defects F edges color (E.symm s) (E.symm t) deg
  exact ⟨k,hk,bound,cyc.trans ⟨iso.toCopy⟩⟩


end Defects
end Erdos64HexagonFactor

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro V fin G dec c s t q e pos degree rings
  let : Nonempty (Fin q) := ⟨⟨0,pos⟩⟩
  have bip : G.Colorable 2 := ⟨G.recolorOfEquiv finTwoEquiv.symm c⟩
  simpa only [Fintype.card_fin] using
    Erdos64HexagonFactor.Defects.hexagon_factor_two_defects G bip s t degree e rings
