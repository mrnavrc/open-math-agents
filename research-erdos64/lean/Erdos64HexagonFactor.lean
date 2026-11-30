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


/-- A sequence of rings which never stays put or immediately doubles back
has a first return around at least three distinct rings. -/
theorem first_return {Q : Type*} [Finite Q] (r : ℕ → Q)
    (step : ∀ n, r n ≠ r (n+1)) (forward : ∀ n, r n ≠ r (n+2)) :
    ∃ s t : ℕ, s+3 ≤ t ∧ r s = r t ∧ Set.InjOn r (Set.Iio t) := by
  obtain ⟨s,t,hs,eq,distinct⟩ := first_collision r
  refine ⟨s,t,?_,eq,distinct⟩
  by_contra! h
  have near : t=s+1 ∨ t=s+2 := by omega
  rcases near with e|e
  · exact step s (e ▸ eq)
  · exact forward s (e ▸ eq)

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

theorem external_neighbor [Fintype Q] [DecidableRel G.Adj]
    (edges : RingEdges G) (color : OppositeColors G) (deg : ∀ z, 3 ≤ G.degree z)
    (no4 : ¬ cycleGraph 4 ⊑ G) (q : Q) (p : Fin 6) :
    ∃ z : Q × Fin 6, z.1 ≠ q ∧ G.Adj (q,p) z :=
  external_neighbor_at G edges color no4 q p (deg (q,p))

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

/-- Either sign of the prescribed turn is allowed. If both choices have
neighbors in the previous ring, `two_ring_obstruction` gives a small cycle. -/
theorem safe_exit (edges : RingEdges G) (color : OppositeColors G)
    (off : ∀ q p, ∃ z : Q × Fin 6, z.1 ≠ q ∧ G.Adj (q,p) z)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (prev cur : Q) (back : cur ≠ prev) (entry : Fin 6) (two : Bool) :
    ∃ (p : Fin 6) (z : Q × Fin 6), (p=turnLeft entry two ∨ p=turnRight entry two) ∧
      z.1 ≠ cur ∧ z.1 ≠ prev ∧ G.Adj (cur,p) z := by
  let a := turnLeft entry two
  let b := turnRight entry two
  obtain ⟨⟨r,x⟩,out₁,ex⟩ := off cur a
  obtain ⟨⟨s,y⟩,out₂,ey⟩ := off cur b
  by_cases hr : r=prev
  · by_cases hs : s=prev
    · subst r; subst s
      have ab := turn_geometry entry two
      have cx := color ex
      have cy := color ey
      change a.val%2 ≠ x.val%2 at cx
      change b.val%2 ≠ y.val%2 at cy
      have same : a.val%2=b.val%2 := ab.2
      have bad := two_ring_obstruction G (ring cur) (ring prev)
        (fun i j h => back (congrArg Prod.fst h)) (edges cur) (edges prev)
        ab.1 ab.2 (show x.val%2=y.val%2 by omega) ex ey
      exact (bad.elim no4 no8).elim
    · exact ⟨b,(s,y),.inr rfl,out₂,hs,ey⟩
  · exact ⟨a,(r,x),.inl rfl,out₁,hr,ex⟩

structure Arrival (Q : Type*) where
  prev : Q
  cur : Q
  port : Fin 6
  newRing : cur ≠ prev

/-- Extend the prescribed turns indefinitely before applying the first-return lemma. -/
theorem turn_walk [Nonempty Q] (edges : RingEdges G) (color : OppositeColors G)
    (off : ∀ q p, ∃ z : Q × Fin 6, z.1 ≠ q ∧ G.Adj (q,p) z)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    ∃ (r : ℕ → Q) (entry exitPort : ℕ → Fin 6),
      (∀ n, r n ≠ r (n+1)) ∧ (∀ n, r n ≠ r (n+2)) ∧
      (∀ n, G.Adj (r n,exitPort n) (r (n+1),entry (n+1))) ∧
      (∀ n, let two := decide (n%2=0)
            exitPort n=turnLeft (entry n) two ∨ exitPort n=turnRight (entry n) two) := by
  classical
  have pick (s : Arrival Q) (n : ℕ) := safe_exit G edges color off no4 no8 s.prev s.cur s.newRing s.port (decide (n%2=0))
  choose out dest hturn hcur hprev hedge using pick
  let q : Q := Classical.arbitrary Q
  obtain ⟨⟨z,p⟩,ne,_⟩ := off q 0
  let walk : ℕ → Arrival Q := Nat.rec ⟨q,z,p,ne⟩ fun n s => ⟨s.cur,(dest s n).1,(dest s n).2,hcur s n⟩
  exact ⟨fun n => (walk n).cur, fun n => (walk n).port, fun n => out (walk n) n,
    fun n => (hcur (walk n) n).symm,fun n => (hprev (walk (n+1)) (n+1)).symm,
    fun n => hedge (walk n) n, fun n => hturn (walk n) n⟩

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
  · have maxg (x y : ℕ) (hx : 0<x) (hy : 0<y) (sum : x+y=6) : max x y = min x y + gain (min x y) := by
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
    (r : ℕ → Q) (en ex : ℕ → Fin 6) {s t : ℕ} (phase : ℕ) (large : s+3≤t)
    (close : r s=r t) (distinct : Set.InjOn r (Set.Iio t))
    (join : ∀ n, G.Adj (r n,ex n) (r (n+1),en (n+1)))
    (turn : ∀ n, s<n → n<t → distance (en n) (ex n)=if (n+phase)%2=0 then 2 else 1) :
    ∃ m, 2≤ m ∧ Nonempty (Route G m) := by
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

private theorem route_exists {Q : Type*} [Finite Q] [Nonempty Q] (G : SimpleGraph (Q × Fin 6))
    (edges : RingEdges G) (color : OppositeColors G)
    (off : ∀ q p, ∃ z : Q × Fin 6, z.1 ≠ q ∧ G.Adj (q,p) z)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) : ∃ m, 2 ≤ m ∧ Nonempty (Route G m) := by
  obtain ⟨r,en,ex,step,fwd,join,turn⟩ := turn_walk G edges color off no4 no8
  obtain ⟨s,t,large,close,distinct⟩ := first_return r step fwd
  apply route_on_segment G r en ex 0 large close distinct join
  intro n _ _
  simpa using turn_distance (en n) (decide (n%2=0)) (turn n)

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
  obtain ⟨_,w,_,len⟩ := (cycleGraph_isContained_iff (by omega : 2<low)).mp (plain (by omega))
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

/-- Power-of-two cycles in a hexagon factor with its bipartition normalized. -/
theorem dyadic_hexagon_rings {Q : Type*} [Fintype Q] [Nonempty Q]
    (G : SimpleGraph (Q × Fin 6)) [DecidableRel G.Adj]
    (edges : RingEdges G) (color : OppositeColors G) (deg : ∀ v, 3 ≤ G.degree v) :
    ∃ k : ℕ, 2 ≤ k ∧ 2^k ≤ 5*Fintype.card Q ∧ cycleGraph (2^k) ⊑ G := by
  classical
  have size := Fintype.card_pos (α:=Q)
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,by norm_num; omega,four⟩
  have off := external_neighbor G edges color deg four
  obtain ⟨w,hq,_⟩ := off (Classical.arbitrary Q) 0
  let : Nontrivial Q := ⟨⟨_,_,hq⟩⟩
  have two := Fintype.one_lt_card (α:=Q)
  by_cases eight : cycleGraph 8 ⊑ G
  · exact ⟨3,by decide,by norm_num; omega,eight⟩
  obtain ⟨m,hm,⟨R⟩⟩ := route_exists G edges color off four eight
  obtain ⟨k,hk,bound,cyc⟩ := R.dyadic hm edges color
  have card : m+1 ≤ Fintype.card Q := by simpa using Fintype.card_le_of_embedding R.label
  exact ⟨k,hk,by omega,cyc⟩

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

/-- Every nonempty finite bipartite simple graph of minimum degree at least
three with a spanning factor of hexagons has a power-of-two cycle of length
at most five times the number of factor hexagons. The equivalence lists the
vertices in the cyclic order of the factor. Other edges are unrestricted. -/
theorem hexagon_factor {Q V : Type*} [Fintype Q] [Nonempty Q] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2)
    (floor : ∀ v, 3 ≤ G.degree v) (e : (Q × Fin 6) ≃ V)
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
  have deg (v) : 3 ≤ F.degree v := by rw [←iso.degree_eq]; exact floor _
  obtain ⟨k,hk,bound,cyc⟩ := dyadic_hexagon_rings F edges color deg
  exact ⟨k,hk,bound,cyc.trans ⟨iso.toCopy⟩⟩

end Erdos64HexagonFactor

/-! ## Hexagon packings with uncovered vertices

A singleton is one uncovered vertex. Contract each chosen hexagon to a block,
leaving singletons in place. Scheduled turns occur only on hexagon blocks. -/
namespace Erdos64HexagonFactor
namespace Packing
open SimpleGraph Finset Function

/-- The extra cost of a singleton is one. In the tight density case the
only even length that the interval estimate could miss is divisible by three. -/
theorem packing_spectrum_of_turns (A B u d : ℕ) (size : 2 ≤ A+B+u)
    (budget : u≤B+1) (ab : A ≤ B+1) (ba : B ≤ A+1) (hd : d≤3) :
    let m := 2*A+3*B+u+d+1
    let a := A + if d=1 then 1 else 0
    let b := B + if d=2 then 1 else 0
    Even m → ∃ k i j : ℕ, 2 ≤ k ∧ i≤a ∧ j≤b ∧ m+4*i+2*j=2^k := by
  intro m a b em
  obtain ⟨w,hw⟩ := em
  have large : 4≤ m := by dsimp [m] at *; omega
  by_cases small : m≤8
  · have cases : m=4 ∨ m=6 ∨ m=8 := by omega
    rcases cases with e|e|e
    · exact ⟨2,0,0,by decide,Nat.zero_le _,Nat.zero_le _,by omega⟩
    · exact ⟨3,0,1,by decide,Nat.zero_le _,by dsimp [m,b] at *; split_ifs <;> omega,by omega⟩
    · exact ⟨3,0,0,by decide,Nat.zero_le _,Nat.zero_le _,by omega⟩
  have active : 1 ≤ b := by dsimp [b,m] at *; split_ifs <;> omega
  obtain ⟨k,hk,lo,hi⟩ := power_in_even_interval large ⟨w,hw⟩
  have inside : 2^k ≤ m+4*a+2*b := by
    by_contra! gap
    have forced : B=A+1 ∧ u=A+1 ∧ d=3 ∧ 2^k=2*m-4 := by
      have ep : Even (2^k) := even_two.pow_of_ne_zero (show k ≠ 0 by omega)
      obtain ⟨z,hz⟩ := ep
      dsimp [m,a,b] at *; split_ifs at * <;> omega
    obtain ⟨hB,hu,hd',hp⟩ := forced
    have three : 3 ∣ 2^k := ⟨4*(A+1), by dsimp [m] at hp; omega⟩
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow three)
  obtain ⟨z,hz⟩ := (show Even (2^k) from even_two.pow_of_ne_zero (show k ≠ 0 by omega))
  let i := min a ((z-w)/2)
  refine ⟨k,i,z-w-2*i,hk,min_le_left _ _,?_,?_⟩ <;> dsimp [i] at * <;> omega

/-- Numerical density is a sufficient condition for the turn budget. -/
theorem packing_spectrum (A B u d : ℕ) (size : 2 ≤ A+B+u)
    (sparse : u ≤ 1 ∨ 2*u ≤ A+B+1) (ab : A ≤ B+1) (ba : B ≤ A+1) (hd : d≤3) :
    let m := 2*A+3*B+u+d+1
    let a := A + if d=1 then 1 else 0
    let b := B + if d=2 then 1 else 0
    Even m → ∃ k i j : ℕ, 2 ≤ k ∧ i≤a ∧ j≤b ∧ m+4*i+2*j=2^k :=
  packing_spectrum_of_turns A B u d size (by omega) ab ba hd

/-- The vertex set in packing coordinates. -/
abbrev Sites (Q S : Type*) := (Q × Fin 6) ⊕ S
abbrev Blocks (Q S : Type*) := Q ⊕ S

variable {Q S : Type*}

def block : Sites Q S → Blocks Q S := Sum.elim (fun z => .inl z.1) .inr

def port : Sites Q S → Fin 6 := Sum.elim Prod.snd (fun _ => 0)

def site : Blocks Q S → Fin 6 → Sites Q S
  | .inl q,p => .inl (q,p)
  | .inr v,_ => .inr v

@[simp] private theorem block_site (b : Blocks Q S) (p) : block (site b p)=b := by cases b <;> rfl
@[simp] private theorem recover (x : Sites Q S) : site (block x) (port x)=x := by cases x <;> rfl

private def RingIn (G : SimpleGraph (Sites Q S)) (q : Q) := ∀ p : Fin 6, G.Adj (.inl (q,p)) (.inl (q,p+1))
private def blockRing (q : Q) : Fin 6 ↪ Sites Q S := (ring q).trans (Function.Embedding.inl)

/-- Two distinct same-colored ports connected to a single exterior vertex give a square. -/
private theorem square_at_point {V : Type*} (G : SimpleGraph V) (F : Fin 6 ↪ V)
    (edges : ∀ i, G.Adj (F i) (F (i+1))) {a b : Fin 6} (ne : a≠b)
    (colors : a.val%2=b.val%2) {x : V} (outside : ∀ i, F i≠x)
    (ax : G.Adj (F a) x) (bx : G.Adj (F b) x) : cycleGraph 4 ⊑ G := by
  obtain ⟨rev,h⟩ := at_two ne colors
  let U := (frame a rev).trans F
  have u0 : U 0=F a := by cases rev <;> simp [U,frame]
  have u2 : U 2=F b := congrArg F h
  have path (p) : G.Adj (U p) (U (p+1)) := frame_edge F edges a rev p
  have a01 : G.Adj (U 0) (U 1) := path 0
  have a12 : G.Adj (U 1) (U 2) := path 1
  have last : G.Adj (U 2) x := u2 ▸ bx
  have dis (i) : U i≠x := outside _
  exact cycle_of_ring G [U 0,U 1,U 2,x] (by simp) (by simp [dis])
    (by simp [a01,a12,last]) (by simpa [u0] using ax.symm)

section Geometry
variable (G : SimpleGraph (Sites Q S)) (C : G.Coloring (Fin 2))
variable (norm : ∀ q p, (C (.inl (q,p))).val=p.val%2) (edges : ∀ q, RingIn G q)

private theorem same_end_color {v w x y : Sites Q S} (vx : G.Adj v x) (wy : G.Adj w y)
    (eq : (C v).val=(C w).val) : (C x).val=(C y).val := by
  have h₁ : (C v).val ≠ (C x).val := fun e => C.valid vx (Fin.ext e)
  have h₂ : (C w).val ≠ (C y).val := fun e => C.valid wy (Fin.ext e)
  have := (C v).isLt; have := (C x).isLt; have := (C y).isLt; omega

include norm edges

private theorem common_block {q : Q} {a b : Fin 6} {x y : Sites Q S}
    (ne : a≠b) (co : a.val%2=b.val%2) (same : block x=block y)
    (apart : block x≠.inl q) (ax : G.Adj (.inl (q,a)) x) (by_ : G.Adj (.inl (q,b)) y) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  cases x with
  | inl x =>
    obtain ⟨r,i⟩ := x
    cases y with
    | inr v => contradiction
    | inl y =>
      obtain ⟨s,j⟩ := y
      have eq : r=s := Sum.inl.inj same
      subst s
      have dis (i j) : blockRing (S:=S) q i ≠ blockRing r j := by
        intro h; apply apart; exact (congrArg block h).symm
      have col := same_end_color G C ax by_ (by simpa [norm] using co)
      rw [norm,norm] at col
      exact two_ring_obstruction G (blockRing q) (blockRing r) dis (edges q) (edges r) ne co col ax by_
  | inr x =>
    cases y with
    | inl v => contradiction
    | inr y =>
      obtain rfl : x=y := Sum.inr.inj same
      exact Or.inl (square_at_point G (blockRing q) (edges q) ne co (fun _ h => Sum.inl_ne_inr h) ax by_)

private theorem outside_ring [Fintype Q] [Fintype S] [DecidableRel G.Adj]
    (no4 : ¬ cycleGraph 4 ⊑ G) (q : Q) (p : Fin 6) (floor : 3 ≤ G.degree (.inl (q,p))) :
    ∃ x, block x≠.inl q ∧ G.Adj (.inl (q,p)) x := by
  classical
  by_contra! h
  have sub : G.neighborFinset (.inl (q,p)) ⊆ {Sum.inl (q,p+1),Sum.inl (q,p+5)} := by
    intro x hx
    have adj := (G.mem_neighborFinset _ _).mp hx
    have eq : block x=.inl q := by by_contra n; exact h x n adj
    cases x with
    | inr z => contradiction
    | inl v =>
      obtain ⟨r,j⟩ := v
      obtain rfl : r=q := Sum.inl.inj eq
      have col : p.val%2 ≠ j.val%2 := by rw [←norm r p,←norm r j]; exact fun e => C.valid adj (Fin.ext e)
      have poss : j=p+1 ∨ j=p+3 ∨ j=p+5 := by
        simp only [Fin.ext_iff,Fin.val_add]; change j.val=(p.val+1)%6 ∨ j.val=(p.val+3)%6 ∨ j.val=(p.val+5)%6; omega
      rcases poss with e|e|e
      · simp [e]
      · let F := G.comap (Sum.inl : Q × Fin 6 → Sites Q S)
        have h4 := antipodal_square F (fun s => edges s) r p (e ▸ adj)
        exact (no4 (h4.trans ⟨(SimpleGraph.Embedding.comap Function.Embedding.inl G).toCopy⟩)).elim
      · simp [e]
  have cap := (card_le_card sub).trans (card_insert_le _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree,card_singleton] at cap
  omega

/-- Only one neighbor of an uncovered vertex can belong to any given block. -/
private theorem separated_neighbors (no4 : ¬ cycleGraph 4 ⊑ G) (s : S) {x y : Sites Q S}
    (ex : G.Adj (.inr s) x) (ey : G.Adj (.inr s) y) (eq : block x=block y) : x=y := by
  cases x with
  | inr a =>
    cases y with
    | inl b => contradiction
    | inr b => exact congrArg Sum.inr (Sum.inr.inj eq)
  | inl a =>
    obtain ⟨q,i⟩ := a
    cases y with
    | inr b => contradiction
    | inl b =>
      obtain ⟨r,j⟩ := b
      obtain rfl : q=r := Sum.inl.inj eq
      by_cases ij : i=j
      · simp [ij]
      · have col := same_end_color G C ex ey rfl
        rw [norm,norm] at col
        exact (no4 (square_at_point G (blockRing _) (edges _) ij col (fun _ h => Sum.inl_ne_inr h) ex.symm ey.symm)).elim

variable [Fintype Q] [Fintype S] [DecidableRel G.Adj]
variable (bad : Sites Q S) (ringFloor : ∀ (q : Q) (p : Fin 6), .inl (q,p) ≠ bad → 3 ≤ G.degree (.inl (q,p)))
variable (pointFloor : ∀ s : S, 2 ≤ G.degree (.inr s))
variable (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include pointFloor no4

/-- At an uncovered point the arriving edge accounts for just one block.
A second neighbor lies in a different block by the square obstruction. -/
private theorem singleton_exit (s : S) (prev : Blocks Q S) :
    ∃ y, block y≠.inr s ∧ block y≠prev ∧ G.Adj (.inr s) y := by
  classical
  let N := G.neighborFinset (.inr s)
  have inj : Set.InjOn block (N : Set (Sites Q S)) := fun _ hx _ hy h =>
    separated_neighbors G C norm edges no4 s ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy) h
  have large : 2≤(N.image block).card := by
    rw [card_image_of_injOn inj]; exact (G.card_neighborFinset_eq_degree _).symm ▸ pointFloor s
  by_contra! stuck
  have sub : N.image block ⊆ {prev} := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have adj := (G.mem_neighborFinset _ _).mp hy
    have other : block y ≠ .inr s := by
      cases y with
      | inl z => exact Sum.inl_ne_inr
      | inr t => exact fun eq => G.ne_of_adj adj (congrArg Sum.inr (Sum.inr.inj eq).symm)
    exact mem_singleton.mpr (by_contra fun h => stuck y other h adj)
  have cap := card_le_card sub
  rw [card_singleton] at cap; omega

private def dist (k : Blocks Q S) (a b : Fin 6) := if k.isRight then 0 else distance a b

/-- A routing state records the actual incoming edge. A marked ring may be
entered on a distance-one turn when the previous block is a singleton. -/
private structure Transit (G : SimpleGraph (Sites Q S)) (bad : Sites Q S) where
  tail : Sites Q S
  head : Sites Q S
  edge : G.Adj tail head
  apart : block tail ≠ block head
  tick : ℕ
  safe : tick%2=0 ∨ block head≠block bad ∨ (block tail).isRight=true

include ringFloor no8
private theorem next_step (k : Blocks Q S) (prev : Sites Q S) (hne : block prev ≠ k)
    (p : Fin 6) (arrival : G.Adj prev (site k p)) (two : Bool)
    (safe : two=true ∨ k≠block bad ∨ (block prev).isRight=true) :
    ∃ out : Fin 6, ∃ y, block y≠k ∧ block y≠block prev ∧ G.Adj (site k out) y ∧
      dist k p out = (if k.isRight then 0 else if two then 2 else 1) ∧
      (k.isRight=false → two=true → block y≠block bad) := by
  cases k with
  | inr s =>
    obtain ⟨y,h,hn,ed⟩ := singleton_exit G C norm edges pointFloor no4 s (block prev)
    exact ⟨0,y,h,hn,ed,rfl,by simp⟩
  | inl q =>
    let good (a : Fin 6) := ∃ z, block z ≠ (.inl q : Blocks Q S) ∧ G.Adj (.inl (q,a)) z
    have live (a : Fin 6) (h : (.inl (q,a) : Sites Q S) ≠ bad) : good a :=
      outside_ring G C norm edges no4 q a (ringFloor q a h)
    have moved (a : Fin 6) (which : a=turnLeft p two ∨ a=turnRight p two) : a≠p := by
      intro eq
      have val := congrArg Fin.val eq
      rcases which with rfl|rfl <;> cases two <;> simp [turnLeft,turnRight,Fin.val_add] at val <;> omega
    have forward {a : Fin 6} {z : Sites Q S} (which : a=turnLeft p two ∨ a=turnRight p two)
        (ed : G.Adj (.inl (q,a)) z) (forced : two=true ∨ (block prev).isRight=true) :
        block z≠block prev := by
      intro eq
      rcases forced with isTwo|point
      · subst two
        have parity : p.val%2=a.val%2 := by
          rcases which with rfl|rfl <;> simp only [turnLeft,turnRight,if_true,Fin.val_add] <;> omega
        exact (common_block G C norm edges (moved a which).symm parity eq.symm hne arrival.symm ed).elim no4 no8
      · cases prev with
        | inl x => simp [block] at point
        | inr s =>
          have hit : z=.inr s := by cases z with
            | inl w => contradiction
            | inr t => exact congrArg Sum.inr (Sum.inr.inj eq)
          subst z
          have same := separated_neighbors G C norm edges no4 s arrival ed.symm (by rfl)
          exact moved a which (congrArg port same).symm
    let L := turnLeft p two
    let R := turnRight p two
    have geom : L≠R ∧ L.val%2=R.val%2 := turn_geometry p two
    have chooseAway (left : good L) (right : good R) (target : Blocks Q S) :
        ∃ a z, (a=L ∨ a=R) ∧ block z≠.inl q ∧ block z≠target ∧ G.Adj (.inl (q,a)) z := by
      obtain ⟨x,hx,ex⟩ := left
      obtain ⟨y,hy,ey⟩ := right
      by_cases xl : block x=target
      · refine ⟨R,y,.inr rfl,hy,?_,ey⟩
        exact fun yr => (common_block G C norm edges geom.1 geom.2 (xl.trans yr.symm) hx ex ey).elim no4 no8
      · exact ⟨L,x,.inl rfl,hx,xl,ex⟩
    by_cases marked : (.inl q : Blocks Q S)=block bad
    · have candidate : ∃ a, (a=L ∨ a=R) ∧ good a := by
        by_cases h : (.inl (q,L) : Sites Q S)=bad
        · refine ⟨R,.inr rfl,live _ (fun eq => geom.1 (congrArg port (h.trans eq.symm)))⟩
        · exact ⟨L,.inl rfl,live _ h⟩
      obtain ⟨a,which,z,ex,ed⟩ := candidate
      have force : two=true ∨ (block prev).isRight=true := safe.elim Or.inl (fun h => Or.inr (h.resolve_left (not_not_intro marked)))
      exact ⟨a,z,ex,forward which ed force,ed,turn_distance _ _ which,fun _ _ => marked ▸ ex⟩
    · have all (a : Fin 6) := live a (fun eq => marked (congrArg block eq))
      cases two with
      | true =>
        obtain ⟨a,z,h,ex,skip,ed⟩ := chooseAway (all _) (all _) (block bad)
        exact ⟨a,z,ex,forward h ed (.inl rfl),ed,turn_distance _ _ h,fun _ _ => skip⟩
      | false =>
        obtain ⟨a,z,h,ex,back,ed⟩ := chooseAway (all _) (all _) (block prev)
        exact ⟨a,z,ex,back,ed,turn_distance _ _ h,by simp⟩

private theorem stream (anchor : S) :
    ∃ (r : ℕ → Blocks Q S) (en ex : ℕ → Fin 6) (tick : ℕ → ℕ), r 0=.inr anchor ∧
      (∀ n, r n≠r (n+1)) ∧ (∀ n, r n≠r (n+2)) ∧
      (∀ n, G.Adj (site (r n) (ex n)) (site (r (n+1)) (en (n+1)))) ∧
      (∀ n, tick (n+1)=tick n+(if (r n).isRight then 0 else 1)) ∧
      (∀ n, dist (r n) (en n) (ex n) = if (r n).isRight then 0 else if tick n%2=0 then 2 else 1) := by
  classical
  have pick (v : Transit G bad) := next_step G C norm edges bad ringFloor pointFloor no4 no8
    (block v.head) v.tail v.apart (port v.head) (by simpa using v.edge) (decide (v.tick%2=0))
    (v.safe.imp_left (fun h => decide_eq_true h))
  choose out dest outside different edge turn skip using pick
  let advance (v : Transit G bad) : Transit G bad :=
    { tail := site (block v.head) (out v), head := dest v, edge := edge v
      apart := by simpa using (outside v).symm
      tick := v.tick+if (block v.head).isRight then 0 else 1
      safe := by
        rw [block_site]
        cases h : (block v.head).isRight with
        | true => exact .inr (.inr rfl)
        | false =>
          simp only [Bool.false_eq_true,if_false]
          by_cases phase : v.tick%2=0
          · exact .inr (.inl (skip v h (decide_eq_true phase)))
          · exact .inl (by omega) }
  obtain ⟨x,hx,_,start⟩ := singleton_exit G C norm edges pointFloor no4 anchor (.inr anchor)
  let w : ℕ → Transit G bad := Nat.rec ⟨x,.inr anchor,start.symm,hx,0,.inl rfl⟩ (fun _ v => advance v)
  refine ⟨fun n => block (w n).head,fun n => port (w n).head,fun n => out (w n),fun n => (w n).tick,rfl,
    fun n => (outside (w n)).symm,?_,?_,fun n => rfl,?_⟩
  · intro n; simpa [w,advance] using (different (w (n+1))).symm
  · intro n; exact (recover (dest (w n))).symm ▸ edge (w n)
  · intro n; simpa only [Bool.decide_coe,decide_eq_true_eq] using turn (w n)

end Geometry
/-- A first return. The label at index zero accounts for the unprescribed
closing turn. All positive indices avoid the initial uncovered vertex. -/
private structure Circuit (G : SimpleGraph (Sites Q S)) (anchor : Blocks Q S) (m : ℕ) where
  label : Fin (m+1) ↪ Blocks Q S
  enter : Fin (m+1) → Fin 6
  leave : Fin (m+1) → Fin 6
  link (i) : G.Adj (site (label i) (leave i)) (site (label (i+1)) (enter (i+1)))
  avoid (i : Fin m) : label i.succ ≠ anchor
  tick : ℕ → ℕ
  step (i : Fin m) : tick (i.val+1)=tick i.val+(if (label i.succ).isRight then 0 else 1)
  turn (i : Fin m) : dist (label i.succ) (enter i.succ) (leave i.succ) =
    if (label i.succ).isRight then 0 else if tick i.val%2=0 then 2 else 1

private def RouteStream (G : SimpleGraph (Sites Q S)) (anchor : Blocks Q S) : Prop :=
    ∃ (r : ℕ → Blocks Q S) (en ex : ℕ → Fin 6) (tick : ℕ → ℕ), r 0=anchor ∧
      (∀ n, r n≠r (n+1)) ∧ (∀ n, r n≠r (n+2)) ∧
      (∀ n, G.Adj (site (r n) (ex n)) (site (r (n+1)) (en (n+1)))) ∧
      (∀ n, tick (n+1)=tick n+(if (r n).isRight then 0 else 1)) ∧
      (∀ n, dist (r n) (en n) (ex n) = if (r n).isRight then 0 else if tick n%2=0 then 2 else 1)

private theorem stream_circuit [Fintype Q] [Fintype S] (G : SimpleGraph (Sites Q S))
    (anchor : Blocks Q S) (route : RouteStream G anchor) :
    ∃ m, 2≤ m ∧ Nonempty (Circuit G anchor m) := by
  obtain ⟨r,en,ex,tick,first,step,fwd,join,incr,turn⟩ := route
  obtain ⟨s,t,large,close,distinct⟩ := first_return r step fwd
  let m := t-s-1
  have stop : s+m+1=t := by dsimp [m]; omega
  let idx (i : Fin (m+1)) := s+i.val
  have inside (i : Fin (m+1)) : idx i < t := by dsimp [idx]; have := i.isLt; omega
  let label : Fin (m+1) ↪ Blocks Q S := ⟨fun i => r (idx i),fun i j e => Fin.ext (Nat.add_left_cancel (distinct (inside i) (inside j) e))⟩
  have el (j) : label j=r (idx j) := rfl
  let entry (i : Fin (m+1)) := if i=0 then en t else en (idx i)
  refine ⟨m,by dsimp [m]; omega,⟨⟨label,entry,fun i => ex (idx i),?_,?_,fun n => tick (s+1+n),?_,?_⟩⟩⟩
  · intro i
    change G.Adj (site (r (idx i)) (ex (idx i))) (site (r (idx (i+1))) (entry (i+1)))
    by_cases last : i.val=m
    · have wrap : i+1=0 := by apply Fin.ext; simp [Fin.val_add,last,Nat.add_mod_mod]
      have h := join (idx i)
      have hpos : idx i+1=t := by simpa [idx,last] using stop
      rw [hpos,←close] at h
      simpa [entry,wrap,idx] using h
    · have v : (i+1 : Fin (m+1)).val=i.val+1 := by
        have lt : i.val+1< m+1 := by have := i.isLt; omega
        simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt lt]
      have nz : i+1≠0 := by intro h; rw [h] at v; simp at v
      have inc : idx (i+1)=idx i+1 := by simp [idx,v,Nat.add_assoc]
      simpa [entry,nz,inc] using join (idx i)
  · intro i eq
    have zero := distinct (inside i.succ) (show 0<t by omega) (eq.trans first.symm)
    change s+(i.val+1)=0 at zero; omega
  · intro i
    have eq : idx i.succ=s+1+i.val := by dsimp [idx]; omega
    change tick (s+1+(i.val+1)) = tick (s+1+i.val)+ _
    simpa [el,eq,Nat.add_assoc] using incr (idx i.succ)
  · intro i
    have eq : idx i.succ=s+1+i.val := by dsimp [idx]; omega
    simpa [el,entry,eq] using turn (idx i.succ)

private theorem find_circuit [Fintype Q] [Fintype S] (G : SimpleGraph (Sites Q S)) [DecidableRel G.Adj]
    (C : G.Coloring (Fin 2)) (norm : ∀ q p, (C (.inl (q,p))).val=p.val%2) (edges : ∀ q,RingIn G q)
    (defect : Sites Q S) (ringFloor : ∀ (q : Q) (p : Fin 6), .inl (q,p) ≠ defect → 3 ≤ G.degree (.inl (q,p)))
    (pointFloor : ∀ s : S, 2 ≤ G.degree (.inr s))
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (anchor : S) :
    ∃ m, 2≤ m ∧ Nonempty (Circuit G (.inr anchor) m) :=
  stream_circuit G (.inr anchor) (stream G C norm edges defect ringFloor pointFloor no4 no8 anchor)

private def piece (k : Blocks Q S) (a b : Fin 6) (long : Bool) : List (Sites Q S) :=
  match k with
  | .inr s => [.inr s]
  | .inl q => (arc q a b (backwards a b long)).map Sum.inl

private theorem piece_live (k : Blocks Q S) (a b : Fin 6) (long : Bool) : piece k a b long ≠ [] := by
  cases k <;> simp [piece,arc_live]

private theorem piece_size (k : Blocks Q S) (a b : Fin 6) (long : Bool) :
    (piece k a b long).length=dist k a b+(if long then gain (dist k a b) else 0)+1 := by
  cases k <;> simp [piece,dist,arc_length,selected_length,gain]

private theorem piece_first (k : Blocks Q S) (a b : Fin 6) (long : Bool) :
    (piece k a b long).head (piece_live k a b long)=site k a := by
  cases k <;> simp [piece,site,arc_first]

private theorem piece_last (k : Blocks Q S) (a b : Fin 6) (long : Bool) :
    (piece k a b long).getLast (piece_live k a b long)=site k b := by
  cases k <;> simp [piece,site,arc_last]

private theorem piece_label (k : Blocks Q S) (a b : Fin 6) (long : Bool) {v : Sites Q S}
    (mem : v ∈ piece k a b long) : block v=k := by
  cases k with
  | inl q => obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem; exact congrArg Sum.inl (arc_first_coordinate h)
  | inr s => simp only [piece,List.mem_singleton] at mem; subst v; rfl

private theorem realize_blocks {G : SimpleGraph (Sites Q S)} {n : ℕ} [NeZero n]
    (label : Fin n ↪ Blocks Q S) (en ex : Fin n → Fin 6)
    (join : ∀ i, G.Adj (site (label i) (ex i)) (site (label (i+1)) (en (i+1))))
    (edges : ∀ q, RingIn G q) (long : Fin n → Bool) :
    let d i := dist (label i) (en i) (ex i)
    let len := ∑ i, (d i+(if long i then gain (d i) else 0)+1)
    3≤len → cycleGraph len ⊑ G := by
  intro d len large
  let path i := piece (label i) (en i) (ex i) (long i)
  have size : (∑ i,(path i).length)=len := Finset.sum_congr rfl (fun _ _ => piece_size ..)
  rw [←size] at large ⊢
  refine glue_blocks G path (fun _ => piece_live _ _ _ _) ?_ ?_ ?_ ?_ large
  · intro i; dsimp [path,piece]; split
    · simp
    · exact (arc_nodup ..).map Sum.inl_injective
  · intro i; dsimp [path,piece]; split
    · simp
    next q _ => exact (List.isChain_map _).mpr (arc_chain (G.comap (Sum.inl : Q × Fin 6 → Sites Q S)) edges q _ _ _)
  · intro i j ne x hx hy
    exact ne (label.injective ((piece_label _ _ _ _ hx).symm.trans (piece_label _ _ _ _ hy)))
  · intro i; simpa only [path,piece_last,piece_first] using join i

private theorem Circuit.realize {G : SimpleGraph (Sites Q S)} {s : Blocks Q S} {m : ℕ}
    (R : Circuit G s m) (edges : ∀ q,RingIn G q) (long : Fin (m+1) → Bool) :
    let d i := dist (R.label i) (R.enter i) (R.leave i)
    let len := ∑ i, (d i+(if long i then gain (d i) else 0)+1)
    3≤len → cycleGraph len ⊑ G :=
  realize_blocks R.label R.enter R.leave R.link edges long

/-- Count the alternating turns even when singleton blocks pause the schedule. -/
private theorem clock_counts (m : ℕ) (tick : ℕ → ℕ) (h : Fin m → Bool)
    (step : ∀ i : Fin m, tick (i.val+1)=tick i.val+(if h i then 0 else 1)) :
    let d i := if h i then 0 else if tick i.val%2=0 then 2 else 1
    tick 0≤tick m ∧ (∑ i, if d i=1 then 1 else 0 : ℕ) = tick m / 2 - tick 0 / 2 ∧
      (∑ i, if d i=2 then 1 else 0 : ℕ) = (tick m+1)/2 - (tick 0+1)/2 := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨mono,one,two⟩ := ih (fun i => h i.castSucc) (fun i => step i.castSucc)
    try simp only [Fin.val_castSucc] at one two
    simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,one,two]
    have last := step (Fin.last m)
    simp only [Fin.val_last] at last
    rw [last]
    cases eq : h (Fin.last m) <;> by_cases phase : tick m%2=0 <;> simp [phase] <;> omega

private def interiorHoles {G : SimpleGraph (Sites Q S)} {s : Blocks Q S} {m : ℕ} (R : Circuit G s m) : ℕ :=
  (univ.filter (fun i : Fin m => (R.label i.succ).isRight)).card

/-- A singleton consumes one unit of the entry-color indicator. Only a
distance-two turn can replenish it. Summing leaves one unit at the boundary. -/
private theorem Circuit.monochrome_budget {G : SimpleGraph (Sites Q S)} {s : Blocks Q S} {m : ℕ}
    (R : Circuit G s m) (C : G.Coloring (Fin 2))
    (norm : ∀ q p, (C (.inl (q,p))).val=p.val%2) (c : Fin 2)
    (mono : ∀ (i : Fin m) (t : S), R.label i.succ=.inr t → C (.inr t)=c) :
    interiorHoles R ≤ (∑ i : Fin m,
      if dist (R.label i.succ) (R.enter i.succ) (R.leave i.succ)=2 then 1 else 0 : ℕ)+1 := by
  classical
  let incoming (j : Fin (m+1)) := C (site (R.label j) (R.enter j))
  let w (j : Fin (m+1)) : ℕ := if incoming j=c then 1 else 0
  let d (j : Fin (m+1)) := dist (R.label j) (R.enter j) (R.leave j)
  let hole (j : Fin (m+1)) : ℕ := if (R.label j).isRight then 1 else 0
  have step (i : Fin m) : hole i.succ+w (i.succ+1) ≤
      (if d i.succ=2 then 1 else 0)+w i.succ := by
    have edge := C.valid (R.link i.succ)
    cases eq : R.label i.succ with
    | inr t =>
      have col := mono i t eq
      have entry : incoming i.succ=c := by simpa [incoming,eq,site] using col
      have next : incoming (i.succ+1)≠c := by simpa [incoming,eq,site,col,ne_comm] using edge
      simp [hole,d,dist,eq,w,entry,next]
    | inl q =>
      have turn := R.turn i
      change d i.succ = _ at turn
      have kind : d i.succ=2 ∨ d i.succ=1 := by
        simp only [eq,Sum.isRight_inl,Bool.false_eq_true,if_false] at turn
        split at turn <;> tauto
      rcases kind with two|one
      · simp [hole,eq,two,w]; split_ifs <;> omega
      · have ds : distance (R.enter i.succ) (R.leave i.succ)=1 := by simpa [d,dist,eq] using one
        have parity : (R.enter i.succ).val%2 ≠ (R.leave i.succ).val%2 := by
          simp only [distance,offset,if_false,if_true,Bool.false_eq_true,Fin.val_sub] at ds
          omega
        have inside : C (site (R.label i.succ) (R.enter i.succ)) ≠
            C (site (R.label i.succ) (R.leave i.succ)) := by
          intro h; apply parity; simpa [eq,site,norm] using congrArg Fin.val h
        have same : incoming (i.succ+1)=incoming i.succ := by
          apply Fin.ext
          have h := Fin.val_ne_of_ne inside
          have e := Fin.val_ne_of_ne edge
          dsimp [incoming]
          omega
        simp [hole,eq,w,same,one]
  have budget := Finset.sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [sum_add_distrib] at budget
  have telescope : ∑ j,w (j+1) = ∑ j,w j := Equiv.sum_comp (Equiv.addRight (1 : Fin (m+1))) w
  rw [Fin.sum_univ_succ (fun j => w (j+1)), Fin.sum_univ_succ w] at telescope
  have boundary : w (0+1) ≤ 1 := by simp [w]; split <;> omega
  have holes : (∑ i : Fin m,hole i.succ)=interiorHoles R := by simp [hole,interiorHoles]
  change interiorHoles R ≤ (∑ i : Fin m, if d i.succ=2 then 1 else 0 : ℕ)+1
  omega

private theorem Circuit.dyadic {G : SimpleGraph (Sites Q S)} {s : Blocks Q S} {m : ℕ}
    (R : Circuit G s m) (hm : 2≤ m) (C : G.Coloring (Fin 2)) (edges : ∀ q,RingIn G q)
    (sparse : (interiorHoles R≤1 ∨ 3*interiorHoles R≤ m+1) ∨
      interiorHoles R ≤ (∑ i : Fin m,
        if dist (R.label i.succ) (R.enter i.succ) (R.leave i.succ)=2 then 1 else 0 : ℕ)+1) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let d (i : Fin (m+1)) := dist (R.label i) (R.enter i) (R.leave i)
  let H (i : Fin m) := (R.label i.succ).isRight
  let a (i : Fin m) := if d i.succ=1 then 1 else 0
  let b (i : Fin m) := if d i.succ=2 then 1 else 0
  let z (i : Fin m) := if H i then 1 else 0
  let A := ∑ i,a i
  let B := ∑ i,b i
  let u := ∑ i,z i
  have holes : u=interiorHoles R := by simp [u,z,H,interiorHoles]
  have steps (i : Fin m) : d i.succ=if H i then 0 else if R.tick i.val%2=0 then 2 else 1 := R.turn i
  have sum₁ (i : Fin m) : a i+b i+z i=1 := by
    cases e : H i <;> by_cases phase : R.tick i.val%2=0 <;> simp [a,b,z,steps,e,phase]
  have sum₂ (i : Fin m) : d i.succ+1=2*a i+3*b i+z i := by
    cases e : H i <;> by_cases phase : R.tick i.val%2=0 <;> simp [a,b,z,steps,e,phase]
  have counts : A+B+u=m := by
    simp only [A,B,u,←sum_add_distrib,sum₁,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  obtain ⟨mono,one,two⟩ := clock_counts m R.tick H R.step
  have aa : A=R.tick m/2-R.tick 0/2 := by simpa only [A,a,steps] using one
  have bb : B=(R.tick m+1)/2-(R.tick 0+1)/2 := by simpa only [B,b,steps] using two
  let low := 2*A+3*B+u+d 0+1
  have lowEq : ∑ i,(d i+1) = low := by
    rw [Fin.sum_univ_succ]; simp_rw [sum₂]
    simp only [sum_add_distrib,←mul_sum]; dsimp [low,A,B,u]; omega
  have large : 3≤low := by dsimp [low]; omega
  have plain := R.realize edges (fun _ => false)
  simp only [Bool.false_eq_true,if_false,Nat.add_zero] at plain
  change 3≤∑ i,(d i+1) → cycleGraph (∑ i,(d i+1)) ⊑ G at plain
  rw [lowEq] at plain
  obtain ⟨_,w,_,len⟩ := (cycleGraph_isContained_iff (by omega : 2<low)).mp (plain large)
  have em := two_colorable_iff_forall_loop_even.mp (show G.Colorable 2 from ⟨C⟩) _ w
  rw [len] at em
  have hd : d 0≤3 := by
    dsimp only [d,dist]; split <;> first | omega | exact (offset_specs ..).1
  change (interiorHoles R≤1 ∨ 3*interiorHoles R≤ m+1) ∨ interiorHoles R≤B+1 at sparse
  rw [←holes] at sparse
  obtain ⟨k,x,y,hk,hx,hy,hit⟩ := packing_spectrum_of_turns A B u (d 0) (by omega) (by omega) (by omega) (by omega) hd em
  let ones := univ.filter fun i => d i=1
  let twos := univ.filter fun i => d i=2
  have cards (t : ℕ) : (univ.filter (fun i => d i=t)).card = (∑ i : Fin m,if d i.succ=t then 1 else 0 : ℕ)+(if d 0=t then 1 else 0) := by
    have e : (univ.filter (fun i => d i=t)).card = ∑ i, (if d i=t then 1 else 0 : ℕ) := by simp
    rw [e,Fin.sum_univ_succ,add_comm]
  obtain ⟨X,hX,sizeX⟩ := Finset.exists_subset_card_eq (s:=ones) ((cards 1) ▸ hx)
  obtain ⟨Y,hY,sizeY⟩ := Finset.exists_subset_card_eq (s:=twos) ((cards 2) ▸ hy)
  let long i := decide (i∈X ∨ i∈Y)
  have gainEq (i : Fin (m+1)) : (if long i then gain (d i) else 0) = (if i∈X then 4 else 0)+(if i∈Y then 2 else 0) := by
    by_cases xi : i∈X <;> by_cases yi : i∈Y
    · have e := (mem_filter.mp (hX xi)).2; have f := (mem_filter.mp (hY yi)).2
      change d i=1 at e; change d i=2 at f; omega
    · have e := (mem_filter.mp (hX xi)).2; change d i=1 at e; simp [long,gain,xi,yi,e]
    · have f := (mem_filter.mp (hY yi)).2; change d i=2 at f; simp [long,gain,xi,yi,f]
    · simp [long,xi,yi]
  have total : (∑ i,(d i+(if long i then gain (d i) else 0)+1))=2^k := by
    simp_rw [fun i => Nat.add_right_comm (d i) (if long i then gain (d i) else 0) 1,gainEq]
    rw [Finset.sum_add_distrib,lowEq,Finset.sum_add_distrib]
    simp [sizeX,sizeY]; dsimp [low]; omega
  have result := R.realize edges long
  change 3≤(∑ i,(d i+(if long i then gain (d i) else 0)+1)) → cycleGraph (∑ i,(d i+(if long i then gain (d i) else 0)+1)) ⊑ G at result
  rw [total] at result
  exact ⟨k,hk,result (by dsimp [low] at large; omega)⟩

/-- Two blocks have an edge between their vertices. -/
def Joined {V : Type*} (G : SimpleGraph V) (e : Sites Q S ≃ V) (i j : Blocks Q S) : Prop :=
  ∃ a b : Fin 6, G.Adj (e (site i a)) (e (site j b))

private theorem Joined.symm {V : Type*} {G : SimpleGraph V} {e : Sites Q S ≃ V} {i j : Blocks Q S}
    (h : Joined G e i j) : Joined G e j i := by obtain ⟨a,b,edge⟩ := h; exact ⟨b,a,edge.symm⟩

/-- In a bipartite counterexample, every packing and every choice of uncovered
starting vertex force a simple cycle of distinct blocks. Its positive positions
include at least two other uncovered vertices, and those positions alone
account for strictly more than one third of all blocks of the cycle. They
also include both colors of every fixed bipartition. -/
theorem colored_packing_obstruction_with_exception {V : Type*} [Fintype V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2))
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (defect : V) (ringFloor : ∀ q p, e (.inl (q,p)) ≠ defect → 3 ≤ G.degree (e (.inl (q,p))))
    (pointFloor : ∀ s, 2 ≤ G.degree (e (.inr s)))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (anchor : S) :
    ∃ m, 2≤ m ∧ ∃ f : Fin (m+1) ↪ Blocks Q S,
      (∀ i, Joined G e (f i) (f (i+1))) ∧ (∀ i : Fin m, f i.succ ≠ .inr anchor) ∧
      (∀ c : Fin 2, ∃ (i : Fin m) (t : S), f i.succ=.inr t ∧ C (e (.inr t))=c) ∧
      let u := (univ.filter (fun i : Fin m => (f i.succ).isRight)).card
      2≤u ∧ m+1<3*u := by
  classical
  let shift (q : Q) : Fin 6 := ⟨(C (e (.inl (q,0)))).val,by have := (C (e (.inl (q,0)))).isLt; omega⟩
  let E := ((Equiv.prodCongrRight fun q => Equiv.addRight (shift q)).sumCongr (Equiv.refl S)).trans e
  let F := G.comap E
  let : DecidableRel F.Adj := Classical.decRel _
  let iso : F ≃g G := SimpleGraph.Iso.comap E G
  let col : F.Coloring (Fin 2) := ⟨fun x => C (E x),fun h => C.valid h⟩
  have ed (q : Q) : RingIn F q := by
    intro p; change G.Adj (e (.inl (q,p+shift q))) (e (.inl (q,(p+1)+shift q)))
    simpa only [add_right_comm] using rings q (p+shift q)
  have normal (q : Q) (p : Fin 6) : (col (.inl (q,p))).val=p.val%2 := by
    change (C (e (.inl (q,p+shift q)))).val=p.val%2
    rw [ring_color (fun j => C (e (.inl (q,j)))) (fun j => C.valid (rings q j))]
    change ((C (e (.inl (q,0)))).val+(p.val+(C (e (.inl (q,0)))).val)%6)%2=p.val%2
    omega
  have rd (q : Q) (p : Fin 6) (hne : .inl (q,p) ≠ E.symm defect) : 3≤F.degree (.inl (q,p)) := by
    rw [←iso.degree_eq]
    exact ringFloor q (p+shift q) (fun eq => hne (E.eq_symm_apply.mpr eq))
  have sd (s : S) : 2≤F.degree (.inr s) := by
    rw [←iso.degree_eq]; exact pointFloor s
  have badF : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ F := by
    rintro ⟨k,h,c⟩; exact bad ⟨k,h,c.trans ⟨iso.toCopy⟩⟩
  obtain ⟨m,hm,⟨R⟩⟩ := find_circuit F col normal ed (E.symm defect) rd sd (fun h => badF ⟨2,by decide,h⟩) (fun h => badF ⟨3,by decide,h⟩) anchor
  have notSparse : ¬(interiorHoles R≤1 ∨ 3*interiorHoles R≤ m+1) := fun h => badF (R.dyadic hm col ed (.inl h))
  have portEq (b : Blocks Q S) (i : Fin 6) : ∃ j, E (site b i)=e (site b j) := by
    cases b with
    | inl q => exact ⟨i+shift q,rfl⟩
    | inr s => exact ⟨0,rfl⟩
  refine ⟨m,hm,R.label,?_,R.avoid,?_,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := portEq (R.label i) (R.leave i)
    obtain ⟨b,hb⟩ := portEq (R.label (i+1)) (R.enter (i+1))
    exact ⟨a,b,ha ▸ hb ▸ (show G.Adj _ _ from R.link i)⟩
  · intro c
    by_contra! missed
    have mono (i : Fin m) (t : S) (h : R.label i.succ=.inr t) : col (.inr t)=c+1 := by
      change C (e (.inr t))=c+1
      have ne := missed i t h
      simp only [Fin.ext_iff,Fin.val_add] at ne ⊢
      omega
    exact badF (R.dyadic hm col ed (.inr (R.monochrome_budget col normal (c+1) mono)))
  · change 2 ≤ interiorHoles R ∧ m+1<3*interiorHoles R
    omega

theorem colored_packing_obstruction_min_two {V : Type*} [Fintype V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2))
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (ringFloor : ∀ q p, 3 ≤ G.degree (e (.inl (q,p))))
    (pointFloor : ∀ s, 2 ≤ G.degree (e (.inr s)))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (anchor : S) :
    ∃ m, 2≤ m ∧ ∃ f : Fin (m+1) ↪ Blocks Q S,
      (∀ i, Joined G e (f i) (f (i+1))) ∧ (∀ i : Fin m, f i.succ ≠ .inr anchor) ∧
      (∀ c : Fin 2, ∃ (i : Fin m) (t : S), f i.succ=.inr t ∧ C (e (.inr t))=c) ∧
      let u := (univ.filter (fun i : Fin m => (f i.succ).isRight)).card
      2≤u ∧ m+1<3*u :=
  colored_packing_obstruction_with_exception G C e rings (e (.inr anchor)) (fun q p _ => ringFloor q p) pointFloor bad anchor

theorem colored_packing_obstruction {V : Type*} [Fintype V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2)) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (anchor : S) :
    ∃ m, 2≤ m ∧ ∃ f : Fin (m+1) ↪ Blocks Q S,
      (∀ i, Joined G e (f i) (f (i+1))) ∧ (∀ i : Fin m, f i.succ ≠ .inr anchor) ∧
      (∀ c : Fin 2, ∃ (i : Fin m) (t : S), f i.succ=.inr t ∧ C (e (.inr t))=c) ∧
      let u := (univ.filter (fun i : Fin m => (f i.succ).isRight)).card
      2≤u ∧ m+1<3*u :=
  colored_packing_obstruction_min_two G C e rings (fun _ _ => floor _) (fun s => (by decide : 2≤3).trans (floor _)) bad anchor

/-- The density obstruction without fixing a coloring. -/
theorem packing_obstruction {V : Type*} [Fintype V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (anchor : S) :
    ∃ m, 2≤ m ∧ ∃ f : Fin (m+1) ↪ Blocks Q S,
      (∀ i, Joined G e (f i) (f (i+1))) ∧ (∀ i : Fin m, f i.succ ≠ .inr anchor) ∧
      let u := (univ.filter (fun i : Fin m => (f i.succ).isRight)).card
      2≤u ∧ m+1<3*u := by
  obtain ⟨C⟩ := bip
  obtain ⟨m,hm,f,link,avoid,_,dense⟩ := colored_packing_obstruction G C floor e rings bad anchor
  exact ⟨m,hm,f,link,avoid,dense⟩

private theorem zero_holes {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S] [IsEmpty S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1)))) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  have ne : Nonempty Q := by
    rcases e.symm (Classical.arbitrary V) with x|s
    · exact ⟨x.1⟩
    · exact isEmptyElim s
  let E := (Equiv.sumEmpty (Q × Fin 6) S).symm.trans e
  obtain ⟨k,hk,_,c⟩ := hexagon_factor G bip floor E rings
  exact ⟨k,hk,c⟩

/-- Every packing in a counterexample leaves at least two vertices on each
side of every bipartition. -/
theorem two_uncovered_per_color_min_two {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2))
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (ringFloor : ∀ q p, 3 ≤ G.degree (e (.inl (q,p))))
    (pointFloor : ∀ s, 2 ≤ G.degree (e (.inr s)))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (c : Fin 2) :
    2 ≤ (univ.filter (fun t : S => C (e (.inr t))=c)).card := by
  classical
  cases isEmpty_or_nonempty S with
  | inl empty =>
    have floor (v : V) : 3 ≤ G.degree v := by
      obtain ⟨x,rfl⟩ := e.surjective v
      cases x with
      | inl z => exact ringFloor z.1 z.2
      | inr s => exact isEmptyElim s
    exact (bad (zero_holes G ⟨C⟩ floor e rings)).elim
  | inr nonempty =>
    have other (anchor : S) : ∃ t : S, t≠anchor ∧ C (e (.inr t))=c := by
      obtain ⟨m,_,f,_,avoid,colors,_⟩ := colored_packing_obstruction_min_two G C e rings ringFloor pointFloor bad anchor
      obtain ⟨i,t,h,col⟩ := colors c
      exact ⟨t,fun eq => avoid i (eq ▸ h),col⟩
    obtain ⟨s,_,hs⟩ := other (Classical.arbitrary S)
    obtain ⟨t,ts,ht⟩ := other s
    have sub : {t,s} ⊆ univ.filter (fun u : S => C (e (.inr u))=c) := by
      intro x hx; simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [hs,ht]
    simpa [ts] using card_le_card sub

theorem two_uncovered_per_color {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2)) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (c : Fin 2) :
    2 ≤ (univ.filter (fun t : S => C (e (.inr t))=c)).card :=
  two_uncovered_per_color_min_two G C e rings (fun _ _ => floor _) (fun s => (by decide : 2≤3).trans (floor _)) bad c

/-- One bipartition side may have any number of uncovered vertices when
the other has at most one. -/
theorem one_side_covered {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2)) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (c : Fin 2) (few : (univ.filter (fun t : S => C (e (.inr t))=c)).card≤1) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra bad
  have := two_uncovered_per_color G C floor e rings bad c
  omega

/-- In particular, any three uncovered vertices are allowed. -/
theorem at_most_three_uncovered {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (few : Fintype.card S≤3) : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨C⟩ := bip
  by_contra bad
  let P (t : S) := C (e (.inr t))=0
  have zero := two_uncovered_per_color G C floor e rings bad 0
  have one := two_uncovered_per_color G C floor e rings bad 1
  have co (t : S) : ¬ P t ↔ C (e (.inr t))=1 := by dsimp [P]; simp only [Fin.ext_iff]; omega
  have total := card_filter_add_card_filter_not (s:=univ) P
  simp only [co,card_univ] at total
  change 2 ≤ (univ.filter P).card at zero
  omega

/-- Two uncovered vertices can be placed anywhere in the graph. -/
theorem at_most_two_uncovered {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (few : Fintype.card S≤2) : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  cases isEmpty_or_nonempty S with
  | inl emp => exact zero_holes G bip floor e rings
  | inr ne =>
    let s := Classical.arbitrary S
    by_contra bad
    obtain ⟨m,_,f,_,avoid,two,_⟩ := packing_obstruction G bip floor e rings bad s
    let T := univ.filter (fun i : Fin m => (f i.succ).isRight)
    have witness (i : T) : ∃ a : S, f i.val.succ=.inr a := by
      have h := (mem_filter.mp i.property).2
      cases eq : f i.val.succ with
      | inl q => simp [eq] at h
      | inr a => exact ⟨a,rfl⟩
    choose a spec using witness
    have inj : Injective a := by
      intro i j eq; apply Subtype.ext
      exact Fin.succ_injective _ (f.injective ((spec i).trans (eq ▸ (spec j).symm)))
    have maps (i : T) : a i ∈ (univ.erase s : Finset S) := by
      simp only [mem_erase,mem_univ,and_true]; intro eq; exact avoid i (eq ▸ spec i)
    let emb : T ↪ (univ.erase s : Finset S) := ⟨fun i => ⟨a i,maps i⟩,fun _ _ eq => inj (congrArg Subtype.val eq)⟩
    have bound := Fintype.card_le_of_embedding emb
    simp only [Fintype.card_coe,card_erase_of_mem (mem_univ s),card_univ] at bound
    change 2≤T.card at two; omega

/-- Three successive positions on a cycle contain at most one marked position
if marks never lie one or two steps apart. Summing the windows counts each
mark exactly three times. -/
private theorem spacing_bound {n : ℕ} [NeZero n] (H : Fin n → Bool)
    (near : ∀ i, H i=true → H (i+1)=false)
    (far : ∀ i, H i=true → H ((i+1)+1)=false) :
    3*(univ.filter (fun i => H i)).card ≤ n := by
  let w (i : Fin n) : ℕ := if H i then 1 else 0
  have window (i : Fin n) : w i+w (i+1)+w ((i+1)+1) ≤ 1 := by
    cases e : H i with
    | true => simp [w,e,near i e,far i e]
    | false =>
      cases f : H (i+1)
      · simp [w,e,f]; split <;> omega
      · simp [w,e,f,near (i+1) f]
  have shift (g : Fin n → ℕ) : ∑ i,g (i+1) = ∑ i,g i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g
  have bound := Finset.sum_le_sum (s:=univ) (fun i _ => window i)
  rw [sum_add_distrib,sum_add_distrib,shift w,shift (fun i => w (i+1)),shift w] at bound
  simp [w] at bound
  omega

/-- Any number of uncovered vertices is allowed if they form an independent
set and each chosen hexagon is adjacent to at most one of them. -/
theorem separated_uncovered {V : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2) (floor : ∀ v, 3≤G.degree v)
    (e : Sites Q S ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (indep : ∀ s t : S, ¬Joined G e (.inr s) (.inr t))
    (separate : ∀ (q : Q) (s t : S), Joined G e (.inl q) (.inr s) → Joined G e (.inl q) (.inr t) → s=t) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  cases isEmpty_or_nonempty S with
  | inl emp => exact zero_holes G bip floor e rings
  | inr ne =>
    by_contra bad
    obtain ⟨m,hm,f,link,_,_,dense⟩ := packing_obstruction G bip floor e rings bad (Classical.arbitrary S)
    let H (i : Fin (m+1)) := (f i).isRight
    have witness {i} (h : H i=true) : ∃ s : S, f i=.inr s := by
      cases eq : f i with
      | inl q => simp [H,eq] at h
      | inr s => exact ⟨s,rfl⟩
    have near (i : Fin (m+1)) (hi : H i=true) : H (i+1)=false := by
      cases h : H (i+1) with
      | false => rfl
      | true =>
        obtain ⟨s,hs⟩ := witness hi; obtain ⟨t,ht⟩ := witness h
        exact (indep s t (hs ▸ ht ▸ link i)).elim
    have diff (i : Fin (m+1)) : i≠i+1+1 := by
      intro eq
      have e : i+0=i+(1+1) := by simpa only [add_zero,add_assoc] using eq
      have h := congrArg (fun x : Fin (m+1) => x.val) (add_left_cancel e)
      simp [Fin.val_add,Nat.mod_eq_of_lt (show 2< m+1 by omega),Nat.mod_eq_of_lt (show 1< m+1 by omega)] at h
    have far (i : Fin (m+1)) (hi : H i=true) : H (i+1+1)=false := by
      cases h : H (i+1+1) with
      | false => rfl
      | true =>
        obtain ⟨s,hs⟩ := witness hi; obtain ⟨t,ht⟩ := witness h
        cases mid : f (i+1) with
        | inr z => exact (indep s z (hs ▸ mid ▸ link i)).elim
        | inl q =>
          have eq := separate q s t (mid ▸ hs ▸ (link i).symm) (mid ▸ ht ▸ link (i+1))
          exact (diff i (f.injective (hs.trans (eq ▸ ht.symm)))).elim
    have upper := spacing_bound H near far
    have inc : (univ.filter (fun i : Fin m => H i.succ)).card ≤ (univ.filter (fun i => H i)).card := by
      apply Finset.card_le_card_of_injOn Fin.succ
      · intro i h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · exact (Fin.succ_injective _).injOn
    change m+1<3*(univ.filter (fun i : Fin m => H i.succ)).card at dense
    omega

end Packing
end Erdos64HexagonFactor

/-! ## Hexagon factors with two possible degree defects -/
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
    ∃ m, 2≤ m ∧ Nonempty (Route G m) := by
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
  have away (n : ℕ) (pos : 0<n) (lt : n<t) : r n≠root := by
    intro h
    have eq := distinct (show n∈Set.Iio t from lt) (show 0∈Set.Iio t from by change 0<t; omega) (show r n=r 0 from h)
    omega
  have active (n : ℕ) (lt : n+1<t) : (decide (n%2=0))=true ∨ (w n).head.1≠marked := by
    by_cases even : n%2=0
    · exact .inl (decide_eq_true even)
    · right
      cases n with
      | zero => contradiction
      | succ j =>
        have skip := avoid (w j) (decide (j%2=0)) (away (j+1) (by omega) (by omega)) (decide_eq_true (by omega))
        exact skip
  have onward (n : ℕ) (lt : n+1<t) : r (n+2)≠r n ∧
      distance (en (n+1)) (ex (n+1))=(if (n+1+1)%2=0 then 2 else 1) := by
    obtain ⟨back,turn⟩ := forward (w n) (decide (n%2=0)) (away (n+1) (by omega) lt) (active n lt)
    refine ⟨(fromRing n) ▸ back,?_⟩
    change distance (w n).head.2 (advance (w n) (decide (n%2=0))).tail.2=_
    simpa only [Bool.decide_coe,decide_eq_true_eq,show (n+1+1)%2=n%2 by omega] using turn
  have large : s+3≤t := by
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
    (deg : ∀ v, v≠s → v≠t → 3≤G.degree v) :
    ∃ k : ℕ, 2≤k ∧ 2^k≤5*Fintype.card Q ∧ cycleGraph (2^k) ⊑ G := by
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

/-- Removing a single monochromatic edge preserves every specified hexagon.
The other five edges form an odd path between the edge's endpoints. -/
theorem surviving_hexagon {V : Type*} (G : SimpleGraph V) (s t : V)
    (C : (G.deleteEdges {s(s,t)}).Coloring (Fin 2)) (same : C s=C t)
    (f : Fin 6 ↪ V) (edges : ∀ i, G.Adj (f i) (f (i+1))) (i : Fin 6) :
    (G.deleteEdges {s(s,t)}).Adj (f i) (f (i+1)) := by
  refine deleteEdges_adj.mpr ⟨edges i,?_⟩
  intro removed
  change s(f i,f (i+1))=s(s,t) at removed
  let u (j : Fin 6) := f (i+1+j)
  have inj : Injective u := fun _ _ h => add_left_cancel (f.injective h)
  have a : u 5=f i := by simp [u,add_assoc]
  have b : u 0=f (i+1) := by simp [u]
  have key : s(u 5,u 0)=s(s,t) := by simpa only [a,b] using removed
  have equal : C (u 5)=C (u 0) := by
    rcases Sym2.eq_iff.mp key with h|h
    · simpa only [h.1,h.2] using same
    · simpa only [h.1,h.2] using same.symm
  have path (j : Fin 5) : C (u j.castSucc)≠C (u j.succ) := by
    apply C.valid
    apply deleteEdges_adj.mpr
    constructor
    · have step : (i+1+j.castSucc)+1=i+1+j.succ := by
        rw [add_assoc]; congr 1
        apply Fin.ext; change (j.val+1)%6=j.val+1; omega
      simpa only [u,step] using edges (i+1+j.castSucc)
    · intro h
      change s(u j.castSucc,u j.succ)=s(s,t) at h
      rcases Sym2.eq_iff.mp (h.trans key.symm) with h|h
      · have e := congrArg Fin.val (inj h.1)
        change j.val=5 at e
        omega
      · have e := congrArg Fin.val (inj h.1)
        have k := congrArg Fin.val (inj h.2)
        change j.val=0 at e; change j.val+1=5 at k
        omega
  have parity := path_color (fun j => C (u j)) path 5
  change (C (u 5)).val=((C (u 0)).val+5)%2 at parity
  rw [equal] at parity
  have := (C (u 0)).isLt
  omega

/-- A graph of minimum degree three tiled by hexagons satisfies the
conjecture if deleting a single edge permits a bipartition. The same
five-times-the-number-of-hexagons bound holds. -/
theorem one_edge_from_bipartite {Q V : Type*} [Fintype Q] [Nonempty Q] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V)
    (bip : (G.deleteEdges {s(s,t)}).Colorable 2) (floor : ∀ v, 3≤G.degree v)
    (e : (Q × Fin 6) ≃ V) (rings : ∀ q (i : Fin 6), G.Adj (e (q,i)) (e (q,i+1))) :
    ∃ k : ℕ, 2≤k ∧ 2^k≤5*Fintype.card Q ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨C⟩ := bip
  let J := G.deleteEdges {s(s,t)}
  by_cases same : C s=C t
  · have deg (v : V) (vs : v≠s) (vt : v≠t) : 3≤J.degree v := by
      have eq : J.neighborFinset v=G.neighborFinset v := by
        ext x; simp [J,deleteEdges_adj,vs,vt]
      change 3≤(J.neighborFinset v).card
      rw [eq]; exact floor _
    have kept (q : Q) (i : Fin 6) : J.Adj (e (q,i)) (e (q,i+1)) :=
      surviving_hexagon G s t C same ((ring q).trans e.toEmbedding) (rings q) i
    obtain ⟨k,hk,bound,cycle⟩ := hexagon_factor_two_defects J ⟨C⟩ s t deg e kept
    exact ⟨k,hk,bound,cycle.trans ⟨Copy.ofLE _ _ (G.deleteEdges_le _)⟩⟩
  · have valid {v w : V} (h : G.Adj v w) : C v≠C w := by
      by_cases key : s(v,w)=s(s,t)
      · rcases Sym2.eq_iff.mp key with ends|ends
        · simpa only [ends.1,ends.2] using same
        · simpa only [ends.1,ends.2] using Ne.symm same
      · exact C.valid (deleteEdges_adj.mpr ⟨h,key⟩)
    exact hexagon_factor G ⟨Coloring.mk C (fun h => valid h)⟩ floor e rings


/-- In the bounded two-defect reduction a hexagon factor forces a 32-cycle
once 4, 8 and 16 are excluded. The argument works for every order below 78. -/
theorem thirty_two_of_hexagon_factor {Q V : Type*} [Fintype Q] [Nonempty Q] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.Colorable 2) (s t : V)
    (floor : ∀ v, v≠s → v≠t → 3≤G.degree v) (e : (Q × Fin 6) ≃ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (q,i)) (e (q,i+1))) (small : Fintype.card V<78)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  obtain ⟨k,hk,bound,cycle⟩ := hexagon_factor_two_defects G bip s t floor e rings
  have size := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_fin] at size
  have under : 2^k<64 := by omega
  have exp : k<6 := by
    by_contra! high
    have contra : (2 : ℕ)^6≤2^k := Nat.pow_le_pow_right (by decide) high
    omega
  have possibilities : k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases possibilities with rfl|rfl|rfl|rfl
  · exact (no4 cycle).elim
  · exact (no8 cycle).elim
  · exact (no16 cycle).elim
  · exact cycle

end Defects
end Erdos64HexagonFactor

/-! ## Selected attachments between hexagons and exterior vertices -/
namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function
variable {Q S : Type*}

/-- The bipartite graph of selected ring-to-exterior attachments. -/
def incidence (A : Q → S → Prop) : SimpleGraph (Q ⊕ S) where
  Adj
    | .inl q, .inr s => A q s
    | .inr s, .inl q => A q s
    | _, _ => False
  symm := ⟨by rintro (q|s) (r|t) <;> simp⟩
  loopless := ⟨by rintro (q|s) <;> simp⟩

private def contactPort (p : Q → S → Fin 6) : Blocks Q S → Blocks Q S → Fin 6
  | .inl q, .inr s => p q s
  | _, _ => 0

private theorem parity_distance_two {a b : Fin 6} (ne : a≠b) (parity : a.val%2=b.val%2) :
    distance a b=2 := by
  simp only [distance,offset,if_true,if_false,Bool.false_eq_true,Fin.val_sub] at *
  omega

/-- A simple incidence cycle of length n lifts to every even length from 2n
to 3n. Each ring uses different ports of one parity for different neighbors.
The ambient graph may have other edges and vertices, and need not be bipartite. -/
theorem incidence_spectrum {V : Type*} (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (A : Q → S → Prop) (p : Q → S → Fin 6)
    (contact : ∀ q s, A q s → G.Adj (e (.inl (q,p q s))) (e (.inr s)))
    (proper : ∀ q s t, A q s → A q t → s≠t →
      p q s≠p q t ∧ (p q s).val%2=(p q t).val%2)
    {n : ℕ} (hn : 3≤n) (cyc : cycleGraph n ⊑ incidence A) (j : ℕ) (hj : 2*j≤n) :
    cycleGraph (2*n+2*j) ⊑ G := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨F⟩ := cyc
  let label := F.toEmbedding
  have edge (i : Fin n) : (incidence A).Adj (label i) (label (i+1)) := by
    apply F.toHom.map_rel'
    obtain ⟨k,h⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    subst n
    exact cycleGraph_adj.mpr (.inr (by simp))
  let en (i : Fin n) := contactPort p (label i) (label (i-1))
  let ex (i : Fin n) := contactPort p (label i) (label (i+1))
  let H := G.comap e
  have ringH (q : Q) : RingIn H q := rings q
  have join (i : Fin n) : H.Adj (site (label i) (ex i)) (site (label (i+1)) (en (i+1))) := by
    have h := edge i
    change G.Adj (e (site (label i) (contactPort p (label i) (label (i+1)))))
      (e (site (label (i+1)) (contactPort p (label (i+1)) (label (i+1-1)))))
    rw [add_sub_cancel_right]
    cases l : label i with
    | inl q =>
      cases r : label (i+1) with
      | inl k => simp [l,r,incidence] at h
      | inr t => exact contact q t (by simpa only [l,r,incidence] using h)
    | inr s =>
      cases r : label (i+1) with
      | inl k => exact (contact k s (by simpa only [l,r,incidence] using h)).symm
      | inr t => simp [l,r,incidence] at h
  let T := univ.filter fun i : Fin n => (label i).isLeft
  let w (i : Fin n) : ℕ := if (label i).isLeft then 1 else 0
  have exchange (i : Fin n) : w i+w (i+1)=1 := by
    have h := edge i
    cases a : label i <;> cases b : label (i+1) <;> simp_all [incidence,w]
  have sumW : (∑ i,w i)=T.card := by simp [w,T]
  have shift : (∑ i,w (i+1))=∑ i,w i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) w
  have half : 2*T.card=n := by
    have total := Finset.sum_congr (s₁:=univ) rfl (fun i _ => exchange i)
    simp only [sum_add_distrib,shift,sumW,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at total
    omega
  have neighbors (i : Fin n) : i-1≠i+1 := by
    intro eq
    have h : (0:Fin n)=1+1 := by
      apply add_left_cancel (a:=i)
      calc i+0 = (i-1)+1 := by abel
           _ = i+(1+1) := by rw [eq,add_assoc]
    have v := congrArg Fin.val h
    simp only [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)] at v
    rw [Nat.mod_eq_of_lt (by omega : 1+1<n)] at v
    omega
  let d i := dist (label i) (en i) (ex i)
  have turns (i : Fin n) : d i=2*w i := by
    cases l : label i with
    | inr s => simp [d,dist,w,l]
    | inl q =>
      have prev := edge (i-1)
      rw [sub_add_cancel] at prev
      have next := edge i
      cases a : label (i-1) with
      | inl k => simp [l,a,incidence] at prev
      | inr s =>
        cases b : label (i+1) with
        | inl k => simp [l,b,incidence] at next
        | inr t =>
          have diff : s≠t := by
            intro eq
            exact neighbors i (label.injective (a.trans (eq ▸ b.symm)))
          have cond := proper q s t (by simpa only [a,l,incidence] using prev)
            (by simpa only [b,l,incidence] using next) diff
          simpa [d,dist,w,l,en,ex,contactPort,a,b] using parity_distance_two cond.1 cond.2
  obtain ⟨L,sub,size⟩ := Finset.exists_subset_card_eq (s:=T) (show j≤T.card by omega)
  let long (i : Fin n) := decide (i∈L)
  have cost (i : Fin n) : (if long i then gain (d i) else 0)=(if i∈L then 2 else 0) := by
    by_cases mem : i∈L
    · have left := (mem_filter.mp (sub mem)).2
      simp [long,mem,turns,w,left,gain]
    · simp [long,mem]
  have len : (∑ i,(d i+(if long i then gain (d i) else 0)+1))=2*n+2*j := by
    simp_rw [cost,turns]
    simp only [sum_add_distrib,←mul_sum,sumW,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    simp [size]; omega
  have lift := realize_blocks label en ex join ringH long
  change 3≤(∑ i,(d i+(if long i then gain (d i) else 0)+1)) →
    cycleGraph (∑ i,(d i+(if long i then gain (d i) else 0)+1)) ⊑ H at lift
  rw [len] at lift
  exact (lift (by omega)).trans ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩


/-- A power-of-two cycle in the incidence graph doubles to a power-of-two
cycle in the original graph. -/
theorem double_incidence_cycle {V : Type*} (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (A : Q → S → Prop) (p : Q → S → Fin 6)
    (contact : ∀ q s, A q s → G.Adj (e (.inl (q,p q s))) (e (.inr s)))
    (proper : ∀ q s t, A q s → A q t → s≠t →
      p q s≠p q t ∧ (p q s).val%2=(p q t).val%2)
    {k : ℕ} (hk : 2 ≤ k) (cycle : cycleGraph (2^k) ⊑ incidence A) :
    cycleGraph (2^(k+1)) ⊑ G := by
  have bound : (2 : ℕ)^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have hit := incidence_spectrum G e rings A p contact proper (by omega : 3 ≤ 2^k) cycle 0 (by simp)
  have eq : (2:ℕ)^(k+1)=2*2^k+2*0 := by rw [pow_succ]; omega
  rw [eq]; exact hit

/-- In a counterexample of minimum order every selected incidence graph
is 2-degenerate. The descent applies even to nonbipartite ambient graphs. -/
theorem incidence_degenerate_of_minimal {Q S V : Type} [Fintype Q] [Nonempty Q] [Fintype S] [Fintype V]
    (G : SimpleGraph V) (e : Sites Q S ↪ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (A : Q → S → Prop) [DecidableRel (incidence A).Adj] (p : Q → S → Fin 6)
    (contact : ∀ q s, A q s → G.Adj (e (.inl (q,p q s))) (e (.inr s)))
    (proper : ∀ q s t, A q s → A q t → s≠t →
      p q s≠p q t ∧ (p q s).val%2=(p q t).val%2)
    (bad : ¬∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → (∀ v, 3 ≤ H.degree v) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (U : Finset (Q ⊕ S)) (inhabited : U.Nonempty) :
    ∃ v : U, ((incidence A).induce (U : Set _)).degree v ≤ 2 := by
  classical
  by_contra! floor
  have : Nonempty U := by obtain ⟨v,h⟩ := inhabited; exact ⟨⟨v,h⟩⟩
  have cap := Fintype.card_le_of_embedding e
  change Fintype.card ((Q × Fin 6) ⊕ S) ≤ _ at cap
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at cap
  have total := Finset.card_le_univ U
  rw [Fintype.card_sum] at total
  have root := Fintype.card_pos (α:=Q)
  have less : Fintype.card (U : Set (Q ⊕ S)) < Fintype.card V := by
    have eq : Fintype.card (U : Set (Q ⊕ S))=U.card := by simp
    omega
  obtain ⟨k,hk,cycle⟩ := smaller _ ((incidence A).induce (U : Set _)) less floor
  have up : cycleGraph (2^k) ⊑ incidence A :=
    cycle.trans ⟨(SimpleGraph.Embedding.induce (G:=incidence A) (U : Set _)).toCopy⟩
  exact bad ⟨k+1,by omega,double_incidence_cycle G e rings A p contact proper hk up⟩

end Erdos64HexagonFactor.Packing

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset

/-- The marked port can lie on a ring. All other degree-two vertices can
be anywhere outside the packing. In a counterexample both colors must
still occur at least twice outside every such packing. -/
theorem two_uncovered_per_color_with_exception {V Q S : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2)) (e : Sites Q S ≃ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (defect : V) (ringFloor : ∀ q p, e (.inl (q,p))≠defect → 3 ≤ G.degree (e (.inl (q,p))))
    (pointFloor : ∀ s, 2 ≤ G.degree (e (.inr s)))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (c : Fin 2) :
    2 ≤ (univ.filter (fun t : S => C (e (.inr t))=c)).card := by
  classical
  cases isEmpty_or_nonempty S with
  | inl empty =>
    have : Nonempty Q := by
      rcases e.symm defect with z|s
      · exact ⟨z.1⟩
      · exact isEmptyElim s
    let E := (Equiv.sumEmpty (Q × Fin 6) S).symm.trans e
    have floor (v : V) (ne : v≠defect) (_ : v≠defect) : 3 ≤ G.degree v := by
      obtain ⟨z,rfl⟩ := E.surjective v
      exact ringFloor z.1 z.2 ne
    obtain ⟨k,hk,_,hit⟩ := Defects.hexagon_factor_two_defects G ⟨C⟩ defect defect floor E rings
    exact (bad ⟨k,hk,hit⟩).elim
  | inr nonempty =>
    have other (anchor : S) : ∃ t : S, t≠anchor ∧ C (e (.inr t))=c := by
      obtain ⟨m,_,f,_,avoid,colors,_⟩ :=
        colored_packing_obstruction_with_exception G C e rings defect ringFloor pointFloor bad anchor
      obtain ⟨i,t,h,col⟩ := colors c
      exact ⟨t,fun eq => avoid i (eq ▸ h),col⟩
    obtain ⟨s,_,hs⟩ := other (Classical.arbitrary S)
    obtain ⟨t,ts,ht⟩ := other s
    have sub : {t,s} ⊆ univ.filter (fun u : S => C (e (.inr u))=c) := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · simp [ht]
      · obtain rfl := mem_singleton.mp h
        simp [hs]
    simpa [ts] using card_le_card sub

end Erdos64HexagonFactor.Packing

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function
variable {Q S : Type*}

private abbrev ringSite (q : Q) (a : Fin 6) : Sites Q S := .inl (q,a)
private def Around (a b : Fin 6) : Prop := b=a+1 ∨ a=b+1

private theorem around_edge {G : SimpleGraph (Sites Q S)} (edge : ∀ q, RingIn G q)
    (q : Q) {a b : Fin 6} (h : Around a b) : G.Adj (ringSite q a) (ringSite q b) := by
  rcases h with h|h
  · exact h ▸ edge q a
  · exact h ▸ (edge q b).symm

/-- A distance-one exit on the next ring can go back to the specified block. -/
private def BackOne (G : SimpleGraph (Sites Q S)) (back : Blocks Q S) : Sites Q S → Prop
  | .inr _ => False
  | .inl (r,i) => ∃ j z, Around i j ∧ block z=back ∧ G.Adj (ringSite r j) z

section
variable (G : SimpleGraph (Sites Q S)) (C : G.Coloring (Fin 2))
variable (norm : ∀ q p, (C (ringSite q p)).val=p.val%2) (edges : ∀ q, RingIn G q)
variable (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
include norm edges no4

/-- A three-edge external path through adjacent ports of another ring
must lead to the antipode. The other two opposite-color ends give squares. -/
private theorem return_diameter {q r : Q} (qr : q≠r) {a b i j : Fin 6}
    (ax : G.Adj (ringSite q a) (ringSite r i)) (next : Around i j)
    (by_ : G.Adj (ringSite r j) (ringSite q b)) : b=a+3 := by
  have xy := around_edge edges r next
  have flip {x y : Sites Q S} (h : G.Adj x y) : (C x).val ≠ (C y).val :=
    fun eq => C.valid h (Fin.ext eq)
  have e₁ := flip ax
  have e₂ := flip xy
  have e₃ := flip by_
  rw [norm,norm] at e₁ e₂ e₃
  have odd : b.val%2≠a.val%2 := by omega
  have choices : b=a+3 ∨ Around a b := by
    simp only [Around,Fin.ext_iff,Fin.val_add]
    change b.val=(a.val+3)%6 ∨ b.val=(a.val+1)%6 ∨ a.val=(b.val+1)%6
    omega
  refine choices.resolve_right (fun near => no4 ?_)
  have ab : a≠b := fun eq => odd (congrArg (fun n : Fin 6 => n.val%2) eq.symm)
  have ij : i≠j := fun eq => xy.ne (congrArg (ringSite r) eq)
  exact cycle_of_ring G [ringSite q a,ringSite r i,ringSite r j,ringSite q b] (by simp)
    (by simp [ringSite,qr,qr.symm,ab,ij]) (by simp [ax,xy,by_])
    (by simpa using (around_edge edges q near).symm)

private theorem detour_of_back {q : Q} {a : Fin 6} {y : Sites Q S}
    (out : block y≠.inl q) (edge : G.Adj (ringSite q a) y) (ret : BackOne G (.inl q) y) :
    ∃ (r : Q) (i j : Fin 6), y=ringSite r i ∧ q≠r ∧
      G.Adj (ringSite r i) (ringSite r j) ∧ G.Adj (ringSite r j) (ringSite q (a+3)) := by
  rcases y with ⟨r,i⟩|s
  · obtain ⟨j,z,around,eq,ed⟩ := ret
    rcases z with ⟨s,b⟩|t
    · have sq : s=q := Sum.inl.inj eq
      subst s
      have qr : q≠r := fun h => out (congrArg Sum.inl h.symm)
      have diam := return_diameter G C norm edges no4 qr edge around ed
      exact ⟨r,i,j,rfl,qr,around_edge edges r around,diam ▸ ed⟩
    · contradiction
  · exact ret.elim

include no8

/-- Two different ports of the same parity cannot both send links that
allow an adjacent-port return. The external paths of length three would
bridge two different diameters, which two ring edges join into an octagon. -/
private theorem incompatible_returns {q : Q} {a b : Fin 6} {x y : Sites Q S}
    (ab : a≠b) (same : a.val%2=b.val%2) (ox : block x≠.inl q) (oy : block y≠.inl q)
    (ax : G.Adj (ringSite q a) x) (by_ : G.Adj (ringSite q b) y) :
    BackOne G (.inl q) x → ¬ BackOne G (.inl q) y := by
  intro rx ry
  obtain ⟨r,i,j,rfl,qr,ij,jA⟩ := detour_of_back G C norm edges no4 ox ax rx
  obtain ⟨s,k,l,rfl,qs,kl,lB⟩ := detour_of_back G C norm edges no4 oy by_ ry
  have rs : r≠s := fun eq =>
    (common_block G C norm edges (x:=ringSite r i) (y:=ringSite s k) ab same (congrArg Sum.inl eq) ox ax by_).elim no4 no8
  have across {u v : Fin 6} (ne : u≠v) (co : u.val%2=v.val%2) :
      Around (u+3) v := by
    simp only [Around,Fin.ext_iff,Fin.val_add] at ne ⊢
    change v.val=((u.val+3)%6+1)%6 ∨ (u.val+3)%6=(v.val+1)%6
    omega
  have e₁ := around_edge edges q (across ab same)
  have e₂ := around_edge edges q (across ab.symm same.symm)
  have separate (u v : Fin 6) (co : u.val%2=v.val%2) : u≠v+3 := by
    intro eq; have h := congrArg Fin.val eq; change u.val=(v.val+3)%6 at h; omega
  have ij' : i≠j := fun eq => ij.ne (congrArg (ringSite r) eq)
  have kl' : k≠l := fun eq => kl.ne (congrArg (ringSite s) eq)
  have d₁ := separate a a rfl
  have d₂ := separate a b same
  have d₃ := separate b a same.symm
  have d₄ := separate b b rfl
  exact no8 (cycle_of_ring G [ringSite q a,ringSite r i,ringSite r j,ringSite q (a+3),
      ringSite q b,ringSite s k,ringSite s l,ringSite q (b+3)] (by simp)
    (by simp [ringSite,qr,qs,rs,qr.symm,qs.symm,ab,ij',kl',d₁,d₂,d₃.symm,d₄])
    (by simp [ax,ij,jA,e₁,by_,kl,lB]) (by simpa using e₂))

end
end Erdos64HexagonFactor.Packing

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function
variable {Q S : Type*}

private def OneExit (G : SimpleGraph (Sites Q S)) (prev : Blocks Q S) : Sites Q S → Prop
  | .inr _ => True
  | .inl (r,i) => ∃ a z, (a=turnLeft i false ∨ a=turnRight i false) ∧
      block z≠.inl r ∧ block z≠prev ∧ G.Adj (ringSite r a) z

private def HasLink (G : SimpleGraph (Sites Q S)) (q : Q) (a : Fin 6) :=
  ∃ z, block z≠.inl q ∧ G.Adj (ringSite q a) z

private theorem around_choice {a b : Fin 6} (h : b=turnLeft a false ∨ b=turnRight a false) :
    Around a b := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · right; apply Fin.ext; change a.val=((a.val+5)%6+1)%6; omega

section
variable (G : SimpleGraph (Sites Q S)) (C : G.Coloring (Fin 2))
variable (norm : ∀ q p, (C (ringSite q p)).val=p.val%2) (edges : ∀ q, RingIn G q)
variable (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
variable (livePair : ∀ q a b, a≠b → a.val%2=b.val%2 → HasLink G q a ∨ HasLink G q b)
variable (repair : ∀ (q r : Q) (a d i j u : Fin 6), q≠r → a≠d → a.val%2=d.val%2 →
  Around i j → Around i u → j≠u → G.Adj (ringSite q a) (ringSite r i) →
  G.Adj (ringSite q (a+3)) (ringSite r j) → HasLink G q d ∨ HasLink G r u)
include norm edges no4 no8

private theorem two_good (r : Q) (i : Fin 6) (back : Blocks Q S)
    (left : HasLink G r (turnLeft i false)) (right : HasLink G r (turnRight i false)) :
    OneExit G back (ringSite r i) := by
  obtain ⟨x,hx,ex⟩ := left
  obtain ⟨y,hy,ey⟩ := right
  by_cases xl : block x=back
  · refine ⟨_,y,.inr rfl,hy,?_,ey⟩
    have h := turn_geometry i false
    exact fun yr => (common_block G C norm edges h.1 h.2 (xl.trans yr.symm) hx ex ey).elim no4 no8
  · exact ⟨_,x,.inl rfl,hx,xl,ex⟩

include livePair
omit norm edges no4 no8 in
private theorem safe_of_no_back (back : Blocks Q S) (y : Sites Q S) (safe : ¬BackOne G back y) :
    OneExit G back y := by
  rcases y with ⟨r,i⟩|s
  · have h := turn_geometry i false
    have existsPort : ∃ a, (a=turnLeft i false ∨ a=turnRight i false) ∧ HasLink G r a := by
      rcases livePair r _ _ h.1 h.2 with l|r
      · exact ⟨_,.inl rfl,l⟩
      · exact ⟨_,.inr rfl,r⟩
    obtain ⟨a,which,z,away,link⟩ := existsPort
    exact ⟨a,z,which,away,fun eq => safe ⟨a,z,around_choice which,eq,link⟩,link⟩
  · trivial

include repair
/-- If the other sign is dead, an adjacent return on the receiving ring
certifies that the other adjacent exit there must be live. -/
private theorem safe_with_dead_alternative {q : Q} {a d : Fin 6} {y : Sites Q S}
    (ne : a≠d) (same : a.val%2=d.val%2) (dead : ¬HasLink G q d)
    (out : block y≠.inl q) (ed : G.Adj (ringSite q a) y) : OneExit G (.inl q) y := by
  by_cases ret : BackOne G (.inl q) y
  · rcases y with ⟨r,i⟩|s
    · obtain ⟨j,z,around,eq,back⟩ := ret
      rcases z with ⟨t,b⟩|s
      · have tq : t=q := Sum.inl.inj eq
        subst t
        have qr : q≠r := fun h => out (congrArg Sum.inl h.symm)
        have diam := return_diameter G C norm edges no4 qr ed around back
        have prev : G.Adj (ringSite q (a+3)) (ringSite r j) := diam ▸ back.symm
        have hit (u : Fin 6) (choice : u=turnLeft i false ∨ u=turnRight i false) : HasLink G r u := by
          by_cases ju : j=u
          · exact ju ▸ (show HasLink G r j from ⟨ringSite q b,fun eq => qr (Sum.inl.inj eq),back⟩)
          · exact (repair q r a d i j u qr ne same around (around_choice choice) ju ed prev).resolve_left dead
        exact two_good G C norm edges no4 no8 r i (.inl q) (hit _ (.inl rfl)) (hit _ (.inr rfl))
      · contradiction
    · trivial
  · exact safe_of_no_back G livePair _ _ ret

private theorem two_exit {q : Q} (p : Fin 6) (prev : Sites Q S) (sep : block prev≠.inl q)
    (incoming : G.Adj prev (ringSite q p)) :
    ∃ a z, (a=turnLeft p true ∨ a=turnRight p true) ∧ block z≠.inl q ∧
      block z≠block prev ∧ G.Adj (ringSite q a) z ∧ OneExit G (.inl q) z := by
  let L := turnLeft p true
  let R := turnRight p true
  have geom : L≠R ∧ L.val%2=R.val%2 := turn_geometry p true
  have complete {a : Fin 6} {z : Sites Q S} (ch : a=L ∨ a=R) (out : block z≠.inl q)
      (ed : G.Adj (ringSite q a) z) (safe : OneExit G (.inl q) z) :
      ∃ a z, (a=L ∨ a=R) ∧ block z≠.inl q ∧ block z≠block prev ∧ G.Adj (ringSite q a) z ∧ OneExit G (.inl q) z := by
    have avoid : p≠a ∧ p.val%2=a.val%2 := by
      rcases ch with rfl|rfl <;> constructor
      · intro eq; have e := congrArg Fin.val eq; change p.val=(p.val+2)%6 at e; omega
      · change p.val%2=(p.val+2)%6%2; omega
      · intro eq; have e := congrArg Fin.val eq; change p.val=(p.val+4)%6 at e; omega
      · change p.val%2=(p.val+4)%6%2; omega
    exact ⟨a,z,ch,out,fun eq => (common_block G C norm edges avoid.1 avoid.2 eq.symm sep incoming.symm ed).elim no4 no8,ed,safe⟩
  by_cases l : HasLink G q L
  · obtain ⟨x,hx,ex⟩ := l
    by_cases r : HasLink G q R
    · obtain ⟨y,hy,ey⟩ := r
      by_cases blocked : BackOne G (.inl q) x
      · have openY := incompatible_returns G C norm edges no4 no8 geom.1 geom.2 hx hy ex ey blocked
        exact complete (.inr rfl) hy ey (safe_of_no_back G livePair _ _ openY)
      · exact complete (.inl rfl) hx ex (safe_of_no_back G livePair _ _ blocked)
    · exact complete (.inl rfl) hx ex (safe_with_dead_alternative G C norm edges no4 no8 livePair repair geom.1 geom.2 r hx ex)
  · obtain ⟨y,hy,ey⟩ := (livePair q L R geom.1 geom.2).resolve_left l
    exact complete (.inr rfl) hy ey (safe_with_dead_alternative G C norm edges no4 no8 livePair repair geom.1.symm geom.2.symm l hy ey)

end

private structure Passing (G : SimpleGraph (Sites Q S)) where
  tail : Sites Q S
  head : Sites Q S
  edge : G.Adj tail head
  apart : block tail≠block head
  tick : ℕ
  safe : tick%2=0 ∨ OneExit G (block tail) head

end Erdos64HexagonFactor.Packing

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function
variable {Q S : Type*}

private theorem switching_stream [Fintype Q] [Fintype S] (G : SimpleGraph (Sites Q S)) [DecidableRel G.Adj]
    (C : G.Coloring (Fin 2)) (norm : ∀ q p, (C (ringSite q p)).val=p.val%2) (edges : ∀ q, RingIn G q)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (pt : ∀ s : S, 2 ≤ G.degree (.inr s))
    (livePair : ∀ q a b, a≠b → a.val%2=b.val%2 → HasLink G q a ∨ HasLink G q b)
    (repair : ∀ (q r : Q) (a d i j u : Fin 6), q≠r → a≠d → a.val%2=d.val%2 →
      Around i j → Around i u → j≠u → G.Adj (ringSite q a) (ringSite r i) →
      G.Adj (ringSite q (a+3)) (ringSite r j) → HasLink G q d ∨ HasLink G r u)
    (anchor : Blocks Q S) : RouteStream G anchor := by
  classical
  have next (v : Passing G) :
      ∃ a y, block y≠block v.head ∧ block y≠block v.tail ∧
        G.Adj (site (block v.head) a) y ∧
        dist (block v.head) (port v.head) a =
          (if (block v.head).isRight then 0 else if v.tick%2=0 then 2 else 1) ∧
        ((v.tick+(if (block v.head).isRight then 0 else 1))%2=0 ∨ OneExit G (block v.head) y) := by
    rcases v with ⟨prev,head,ed,sep,tick,safe⟩
    rcases head with ⟨q,p⟩|s
    · by_cases phase : tick%2=0
      · obtain ⟨a,z,ch,out,back,link,can⟩ := two_exit G C norm edges no4 no8 livePair repair p prev sep ed
        exact ⟨a,z,out,back,link,by simpa [dist,block,port,phase] using turn_distance p true ch,.inr can⟩
      · obtain ⟨a,z,ch,out,back,link⟩ := safe.resolve_left phase
        refine ⟨a,z,out,back,link,by simpa [dist,block,port,phase] using turn_distance p false ch,.inl ?_⟩
        change (tick+1)%2=0; omega
    · obtain ⟨z,out,back,link⟩ := singleton_exit G C norm edges pt no4 s (block prev)
      refine ⟨0,z,out,back,link,rfl,.inr (safe_of_no_back G livePair _ _ ?_)⟩
      rcases z with ⟨r,i⟩|t
      · rintro ⟨j,w,around,eq,e'⟩
        have hit : w=.inr s := by
          cases w with
          | inl _ => contradiction
          | inr w => exact congrArg Sum.inr (Sum.inr.inj eq)
        subst w
        have same := separated_neighbors G C norm edges no4 s link e'.symm (by rfl)
        exact (around_edge edges r around).ne same
      · exact id
  choose out dest apart forward edge turn ready using next
  let advance (v : Passing G) : Passing G :=
    ⟨site (block v.head) (out v),dest v,edge v,by simpa using (apart v).symm,
      v.tick+(if (block v.head).isRight then 0 else 1),by simpa only [block_site] using ready v⟩
  have start : ∃ (x z : Sites Q S), block x=anchor ∧ block z≠anchor ∧ G.Adj z x := by
    cases anchor with
    | inr s =>
      obtain ⟨z,out,_,link⟩ := singleton_exit G C norm edges pt no4 s (.inr s)
      exact ⟨.inr s,z,rfl,out,link.symm⟩
    | inl q =>
      rcases livePair q 0 2 (by decide) (by decide) with h|h <;>
        obtain ⟨z,out,link⟩ := h
      · exact ⟨ringSite q 0,z,rfl,out,link.symm⟩
      · exact ⟨ringSite q 2,z,rfl,out,link.symm⟩
  obtain ⟨x,z,hx,hz,start⟩ := start
  let w : ℕ → Passing G := Nat.rec ⟨z,x,start,hx ▸ hz,0,.inl rfl⟩ fun _ v => advance v
  refine ⟨fun n => block (w n).head,fun n => port (w n).head,fun n => out (w n),fun n => (w n).tick,hx,
    fun n => (apart (w n)).symm,?_,?_,fun n => rfl,?_⟩
  · intro n; simpa [w,advance] using (forward (w (n+1))).symm
  · intro n; exact (recover (dest (w n))).symm ▸ edge (w n)
  · intro n; exact turn (w n)

/-- Two vertices of degree at most two on the same alternating triple of a packed hexagon. -/
def SameRingDefects {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Q × Fin 6 → V) : Prop :=
  ∃ q a b, a≠b ∧ a.val%2=b.val%2 ∧ G.degree (f (q,a))≤2 ∧ G.degree (f (q,b))≤2

/-- A pair of rings with two links and a deficient port at each critical
exit. The endpoints on the first ring are antipodes. On the second ring
the links use i,j and the other neighbor u of i is deficient. -/
def DoubleLinkDefects {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Q × Fin 6 → V) : Prop :=
  ∃ (q r : Q) (a d i j u : Fin 6), q≠r ∧ a≠d ∧ a.val%2=d.val%2 ∧
    (j=i+1 ∨ i=j+1) ∧ (u=i+1 ∨ i=u+1) ∧ j≠u ∧
    G.Adj (f (q,a)) (f (r,i)) ∧ G.Adj (f (q,a+3)) (f (r,j)) ∧
    G.degree (f (q,d))≤2 ∧ G.degree (f (r,u))≤2

end Erdos64HexagonFactor.Packing


namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function

/-- Even arbitrarily many degree-two vertices are allowed. Unless their
locations have one of the two displayed local patterns, a dyadic-free
packing must miss at least two vertices of every bipartition color. -/
theorem two_uncovered_or_local_defects {V Q S : Type*} [Fintype V] [Nonempty V] [Fintype Q] [Fintype S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2)) (e : Sites Q S ≃ V)
    (rings : ∀ q (i : Fin 6), G.Adj (e (.inl (q,i))) (e (.inl (q,i+1))))
    (pointFloor : ∀ s, 2 ≤ G.degree (e (.inr s)))
    (bad : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) (color : Fin 2) :
    2 ≤ (univ.filter (fun t : S => C (e (.inr t))=color)).card ∨
    SameRingDefects G (fun z => e (.inl z)) ∨ DoubleLinkDefects G (fun z => e (.inl z)) := by
  classical
  let shift (q : Q) : Fin 6 := ⟨(C (e (.inl (q,0)))).val,by have := (C (e (.inl (q,0)))).isLt; omega⟩
  let E := ((Equiv.prodCongrRight fun q => Equiv.addRight (shift q)).sumCongr (Equiv.refl S)).trans e
  let F := G.comap E
  let : DecidableRel F.Adj := Classical.decRel _
  let iso : F ≃g G := SimpleGraph.Iso.comap E G
  let col : F.Coloring (Fin 2) := ⟨fun x => C (E x),fun h => C.valid h⟩
  have ed (q : Q) : RingIn F q := by
    intro p; change G.Adj (e (.inl (q,p+shift q))) (e (.inl (q,(p+1)+shift q)))
    simpa only [add_right_comm] using rings q (p+shift q)
  have normal (q : Q) (p : Fin 6) : (col (.inl (q,p))).val=p.val%2 := by
    change (C (e (.inl (q,p+shift q)))).val=p.val%2
    rw [ring_color (fun j => C (e (.inl (q,j)))) (fun j => C.valid (rings q j))]
    change ((C (e (.inl (q,0)))).val+(p.val+(C (e (.inl (q,0)))).val)%6)%2=p.val%2
    omega
  by_cases localOne : SameRingDefects G (fun z => e (.inl z))
  · exact .inr (.inl localOne)
  by_cases localTwo : DoubleLinkDefects G (fun z => e (.inl z))
  · exact .inr (.inr localTwo)
  left
  have badF : ¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ F := by
    rintro ⟨k,hk,cy⟩; exact bad ⟨k,hk,cy.trans ⟨iso.toCopy⟩⟩
  have no4 : ¬cycleGraph 4 ⊑ F := fun h => badF ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ F := fun h => badF ⟨3,by decide,h⟩
  have pt (s : S) : 2 ≤ F.degree (.inr s) := by rw [←iso.degree_eq]; exact pointFloor _
  have rolled {u v : Fin 6} (salt : Fin 6) (co : u.val%2=v.val%2) :
      (u+salt).val%2=(v+salt).val%2 := by simp only [Fin.val_add]; omega
  have consecutive {i j : Fin 6} (salt : Fin 6) (h : Around i j) :
      j+salt=(i+salt)+1 ∨ i+salt=(j+salt)+1 := by
    rcases h with h|h
    · left; rw [h]; abel
    · right; rw [h]; abel
  have missing (q : Q) (a : Fin 6) (dead : ¬HasLink F q a) :
      G.degree (e (.inl (q,a+shift q)))≤2 := by
    have low : ¬3≤F.degree (ringSite q a) := fun high => dead (outside_ring F col normal ed no4 q a high)
    have eq := iso.degree_eq (ringSite q a)
    change G.degree (e (.inl (q,a+shift q)))=F.degree (ringSite q a) at eq
    omega
  have pairs (q : Q) (a b : Fin 6) (ne : a≠b) (co : a.val%2=b.val%2) :
      HasLink F q a ∨ HasLink F q b := by
    by_contra! h
    exact localOne ⟨q,a+shift q,b+shift q,fun eq => ne (add_right_cancel eq),rolled _ co,
      missing _ _ h.1,missing _ _ h.2⟩
  have repair (q r : Q) (a d i j u : Fin 6) (qr : q≠r) (ad : a≠d) (co : a.val%2=d.val%2)
      (ij : Around i j) (iu : Around i u) (ju : j≠u) (cross : F.Adj (ringSite q a) (ringSite r i))
      (returnEdge : F.Adj (ringSite q (a+3)) (ringSite r j)) : HasLink F q d ∨ HasLink F r u := by
    by_contra! h
    refine localTwo ⟨q,r,a+shift q,d+shift q,i+shift r,j+shift r,u+shift r,qr,
      fun eq => ad (add_right_cancel eq),rolled _ co,consecutive _ ij,consecutive _ iu,
      fun eq => ju (add_right_cancel eq),cross,?_,missing _ _ h.1,missing _ _ h.2⟩
    change G.Adj (e (.inl (q,(a+shift q)+3))) (e (.inl (r,j+shift r)))
    rw [add_right_comm a (shift q) 3]; exact returnEdge
  have witness (anchor : Blocks Q S) : ∃ t : S, (.inr t : Blocks Q S)≠anchor ∧ C (e (.inr t))=color := by
    obtain ⟨m,hm,⟨R⟩⟩ := stream_circuit F anchor (switching_stream F col normal ed no4 no8 pt pairs repair anchor)
    by_contra! missed
    have mono (i : Fin m) (t : S) (eq : R.label i.succ=.inr t) : col (.inr t)=color+1 := by
      have different := missed t (eq ▸ R.avoid i)
      change C (e (.inr t))=color+1
      simp only [Fin.ext_iff,Fin.val_add] at different ⊢
      omega
    exact badF (R.dyadic hm col ed (.inr (R.monochrome_budget col normal (color+1) mono)))
  obtain ⟨s,_,hs⟩ := witness (block (e.symm (Classical.arbitrary V)))
  obtain ⟨t,h,ht⟩ := witness (.inr s)
  have ne : t≠s := fun eq => h (congrArg Sum.inr eq)
  have sub : {t,s} ⊆ univ.filter (fun u : S => C (e (.inr u))=color) := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · simp [ht]
    · obtain rfl := mem_singleton.mp hv; simp [hs]
  simpa [ne] using card_le_card sub

end Erdos64HexagonFactor.Packing

namespace Erdos64HexagonFactor.Packing
open SimpleGraph Finset Function

/-- Each obstruction contains two distinct low-degree vertices joined by
a simple four-edge path. Adding their edge therefore exhibits a pentagon. -/
theorem four_path_of_local_defects {V Q : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Q × Fin 6 ↪ V) (ringEdges : ∀ q (i : Fin 6), G.Adj (f (q,i)) (f (q,i+1)))
    (bad : SameRingDefects G f ∨ DoubleLinkDefects G f) :
    ∃ (x y : V), x≠y ∧ G.degree x≤2 ∧ G.degree y≤2 ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length=4 ∧
      ∃ q r : Q, ∀ z ∈ p.support, ∃ i : Fin 6, z=f (q,i) ∨ z=f (r,i) := by
  have build {x a b c y : V} (lx : G.degree x≤2) (ly : G.degree y≤2)
      (nd : [x,a,b,c,y].Nodup) (path : [x,a,b,c,y].IsChain G.Adj)
      (packed : ∃ q r : Q, ∀ z ∈ [x,a,b,c,y], ∃ i : Fin 6, z=f (q,i) ∨ z=f (r,i)) :
      ∃ (x y : V), x≠y ∧ G.degree x≤2 ∧ G.degree y≤2 ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length=4 ∧
      ∃ q r : Q, ∀ z ∈ p.support, ∃ i : Fin 6, z=f (q,i) ∨ z=f (r,i) := by
    let p := Walk.ofSupport [x,a,b,c,y] (by simp) path
    refine ⟨x,y,?_,lx,ly,p,?_,?_,?_⟩
    · exact fun eq => nd.notMem (by simp [eq])
    · apply (Walk.isPath_def p).mpr
      change (Walk.ofSupport [x,a,b,c,y] _ path).support.Nodup
      rw [Walk.support_ofSupport]; exact nd
    · rfl
    · obtain ⟨q,r,allMem⟩ := packed
      refine ⟨q,r,fun z hz => allMem z ?_⟩
      change z ∈ (Walk.ofSupport [x,a,b,c,y] _ path).support at hz
      rwa [Walk.support_ofSupport] at hz
  rcases bad with ⟨q,a,b,ab,co,la,lb⟩|⟨q,r,a,d,i,j,u,qr,ad,co,_,iu,_,cross,_,ld,lu⟩
  · obtain ⟨rev,h⟩ := at_two ab co
    let U := ((frame a rev).trans (ring q)).trans f
    have u0 : U 0=f (q,a) := by cases rev <;> simp [U,frame,ring] <;> rfl
    have u2 : U 2=f (q,b) := congrArg (fun i => f (q,i)) h
    have ed (k : Fin 6) : G.Adj (U k) (U (k+1)) := frame_edge _ (ringEdges q) a rev k
    have e23 : G.Adj (U 2) (U 3) := ed 2
    have e34 : G.Adj (U 3) (U 4) := ed 3
    have e45 : G.Adj (U 4) (U 5) := ed 4
    have e50 : G.Adj (U 5) (U 0) := ed 5
    apply build (u2 ▸ lb : G.degree (U 2)≤2) (u0 ▸ la : G.degree (U 0)≤2)
      (a:=U 3) (b:=U 4) (c:=U 5)
    · simp
    · simp [e23,e34,e45,e50]
    · refine ⟨q,q,?_⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,.inl rfl⟩
  · obtain ⟨rev,h⟩ := at_two ad.symm co.symm
    let U := ((frame d rev).trans (ring q)).trans f
    have u0 : U 0=f (q,d) := by cases rev <;> simp [U,frame,ring] <;> rfl
    have u2 : U 2=f (q,a) := congrArg (fun i => f (q,i)) h
    have ed (k : Fin 6) : G.Adj (U k) (U (k+1)) := frame_edge _ (ringEdges q) d rev k
    have e01 : G.Adj (U 0) (U 1) := ed 0
    have e12 : G.Adj (U 1) (U 2) := ed 1
    have e2i : G.Adj (U 2) (f (r,i)) := u2 ▸ cross
    have eiu : G.Adj (f (r,i)) (f (r,u)) := by
      rcases iu with iu|iu
      · exact iu ▸ ringEdges r i
      · exact iu ▸ (ringEdges r u).symm
    have dis (k l : Fin 6) : U k ≠ f (r,l) := fun eq => qr (congrArg Prod.fst (f.injective eq))
    have iu' : i≠u := fun eq => eiu.ne (congrArg (fun k => f (r,k)) eq)
    apply build (u0 ▸ ld : G.degree (U 0)≤2) lu (a:=U 1) (b:=U 2) (c:=f (r,i))
    · simp [dis,iu']
    · simp [e01,e12,e2i,eiu]
    · refine ⟨q,r,?_⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact ⟨_,.inl rfl⟩ | exact ⟨_,.inr rfl⟩

/-- When there are only two possible defects, the path has exactly those
endpoints. This yields a direct hypothesis for the bounded project step. -/
theorem terminal_path_of_local_defects {V Q : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Q × Fin 6 ↪ V) (rings : ∀ q (i : Fin 6), G.Adj (f (q,i)) (f (q,i+1)))
    (s t : V) (floor : ∀ v, v≠s → v≠t → 3≤G.degree v)
    (bad : SameRingDefects G f ∨ DoubleLinkDefects G f) :
    G.degree s≤2 ∧ G.degree t≤2 ∧ ∃ p : G.Walk s t, p.IsPath ∧ p.length=4 ∧
      ∃ q r : Q, ∀ z ∈ p.support, ∃ i : Fin 6, z=f (q,i) ∨ z=f (r,i) := by
  obtain ⟨x,y,ne,lx,ly,w,path,len,q,r,packed⟩ := four_path_of_local_defects G f rings bad
  have ends {z : V} (low : G.degree z≤2) : z=s ∨ z=t := by
    by_contra! h; have := floor z h.1 h.2; omega
  rcases ends lx with rfl|rfl <;> rcases ends ly with h|h
  · exact (ne h.symm).elim
  · subst t; exact ⟨lx,ly,w,path,len,q,r,packed⟩
  · subst s; exact ⟨ly,lx,w.reverse,path.reverse,by simpa using len,q,r,fun z hz => packed z (by simpa using hz)⟩
  · exact (ne h.symm).elim

end Erdos64HexagonFactor.Packing
