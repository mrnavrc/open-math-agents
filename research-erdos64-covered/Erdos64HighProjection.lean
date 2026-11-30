import Mathlib

/-! The once-subdivided graph on the high-degree vertices of a minimal
Erdős–Gyárfás counterexample constrains its number of cubic vertices. -/

/- The following cycle-doubling lemmas are carried over from Erdos64Parity. -/
namespace Erdos64HighProjection.Subdivision
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]
/-- The graph on the branch vertices supplied by rows of size two. -/
def pairedGraph (P : B → Finset A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ b, x ∈ P b ∧ y ∈ P b
  symm := ⟨by rintro x y ⟨h,b,hx,hy⟩; exact ⟨h.symm,b,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- With no square in the incidence graph, each used row at a given vertex gives
exactly one neighbor of that vertex, and different rows give different neighbors. -/
theorem paired_degree (P : B → Finset A) (pairs : ∀ b, (P b).card = 0 ∨ (P b).card = 2)
    (uniqueRow : ∀ x y : A, x ≠ y → ∀ b c, x ∈ P b → y ∈ P b → x ∈ P c → y ∈ P c → b = c)
    (x : A) : open Classical in (pairedGraph P).degree x = (univ.filter (fun b => x ∈ P b)).card := by
  classical
  let rows := univ.filter (fun b => x ∈ P b)
  have other (b : B) (hb : b ∈ rows) : ∃! y, x ≠ y ∧ y ∈ P b := by
    have hx := (Finset.mem_filter.mp hb).2
    have pos := Finset.card_pos.mpr (show (P b).Nonempty from ⟨x,hx⟩)
    obtain ⟨u,v,ne,h⟩ := Finset.card_eq_two.mp ((pairs b).resolve_left (by omega))
    rw [h] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨v, ⟨ne, .inr rfl⟩, fun y hy => hy.2.resolve_left (Ne.symm hy.1)⟩
    · exact ⟨u, ⟨ne.symm, .inl rfl⟩, fun y hy => hy.2.resolve_right (Ne.symm hy.1)⟩
  let f (b : B) (hb : b ∈ rows) := (other b hb).choose
  have hf (b : B) (hb : b ∈ rows) := (other b hb).choose_spec
  symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij f
  · intro b hb
    exact ((pairedGraph P).mem_neighborFinset _ _).mpr
      ⟨(hf b hb).1.1, b, (mem_filter.mp hb).2, (hf b hb).1.2⟩
  · intro b hb c hc eq
    apply uniqueRow x (f b hb) (hf b hb).1.1 b c (mem_filter.mp hb).2 (hf b hb).1.2
      (mem_filter.mp hc).2
    exact eq ▸ (hf c hc).1.2
  · intro y hy
    obtain ⟨hne,b,hxb,hyb⟩ := ((pairedGraph P).mem_neighborFinset _ _).mp hy
    have hb : b ∈ rows := mem_filter.mpr ⟨mem_univ _,hxb⟩
    exact ⟨b, hb, ((hf b hb).2 y ⟨hne,hyb⟩).symm⟩

open SimpleGraph

/- The cyclic indexing follows the Left to Solve HaarTwoQuotient reduction
(PR 6558) and its subsequent subdivision lemma. Here the branch vertices
and pair midpoints embed disjointly in an arbitrary ambient graph. -/
lemma adj_mod {n : ℕ} (hn : 2≤n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j.val = (i.val+1)%n ∨ i.val = (j.val+1)%n := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  rw [cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  simp only [Fin.ext_iff,Fin.val_add,Fin.val_one,add_comm 1]
  tauto

lemma cycle_from_period {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (p : ℕ → V) (stepEdge : ∀ k,G.Adj (p k) (p (k+1))) (last : p m=p 0)
    (distinct : ∀ i j, i < m → j < m → p i=p j → i=j) : cycleGraph m ⊑ G := by
  have along (i j : Fin m) (h : j.val=(i.val+1)%m) : G.Adj (p i.val) (p j.val) := by
    rw [h]
    by_cases hk : i.val+1 < m
    · rw [Nat.mod_eq_of_lt hk]; exact stepEdge _
    · have eq : i.val+1=m := by omega
      rw [eq,Nat.mod_self,←last,←congrArg p eq]; exact stepEdge _
  exact ⟨⟨⟨fun i => p i.val,fun {i j} h =>
    ((adj_mod hm i j).mp h).elim (along i j) (fun k => (along j i k).symm)⟩,
    fun i j h => Fin.ext (distinct i j i.isLt j.isLt h)⟩⟩

theorem subdivided_cycle {X E V : Type*} (B : SimpleGraph X) (G : SimpleGraph V)
    (vertex : X ↪ V) (middle : E ↪ V) (separate : ∀ x e, vertex x ≠ middle e) (l r : E → X)
    (covers : ∀ x y,B.Adj x y → ∃ z,(x=l z ∧ y=r z) ∨ (x=r z ∧ y=l z))
    (hl : ∀ z,G.Adj (vertex (l z)) (middle z))
    (hr : ∀ z,G.Adj (vertex (r z)) (middle z))
    {n : ℕ} (hn : 3≤n) (cycle : cycleGraph n ⊑ B) : cycleGraph (2*n) ⊑ G := by
  classical
  obtain ⟨f⟩ := cycle
  let idx (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ (by omega)⟩
  let next (i : Fin n) := idx (i.val+1)
  have succIdx (k : ℕ) : next (idx k)=idx (k+1) := by
    apply Fin.ext
    exact Nat.mod_add_mod k n 1
  have e (i : Fin n) := covers (f i) (f (next i))
    (f.toHom.map_adj ((adj_mod (by omega) i (next i)).mpr (.inl rfl)))
  choose z hz using e
  have step (i : Fin n) : G.Adj (vertex (f i)) (middle (z i)) ∧
      G.Adj (vertex (f (next i))) (middle (z i)) := by
    rcases hz i with ⟨e,e'⟩|⟨e,e'⟩ <;> rw [e,e'] <;>
      first | exact ⟨hl _,hr _⟩ | exact ⟨hr _,hl _⟩
  have inc (i : Fin n) : (next i).val=i.val+1 ∨ (next i).val=0 ∧ i.val+1=n := by
    by_cases hi : i.val+1<n
    · exact .inl (Nat.mod_eq_of_lt hi)
    · have h : i.val+1=n := by omega
      exact .inr ⟨by simp [next,idx,h],h⟩
  have notflip (i : Fin n) : next (next i) ≠ i := by
    intro eq
    have ev := congrArg Fin.val eq
    rcases inc i with h|h <;> rcases inc (next i) with t|t <;> omega
  have zi : Function.Injective z := by
    intro i j eq
    have x := hz i
    have y := hz j
    rw [eq] at x
    have alt : f i=f j ∨ (f (next i)=f j ∧ f (next j)=f i) := by grind
    rcases alt with same|⟨sj,si⟩
    · exact f.injective same
    · have e1 := f.injective sj
      have e2 := f.injective si
      exact (notflip i ((congrArg next e1).trans e2)).elim
  let p (k : ℕ) : V := if k%2=0 then vertex (f (idx (k/2))) else
    middle (z (idx (k/2)))
  apply cycle_from_period G (2*n) (by omega) p
  · intro k
    by_cases ke : k%2=0
    · have ne : (k+1)%2≠0 := by omega
      simpa [p,ke,ne,show (k+1)/2=k/2 by omega] using (step (idx (k/2))).1
    · have even : (k+1)%2=0 := by omega
      simpa [p,ke,even,show (k+1)/2=k/2+1 by omega,succIdx] using (step (idx (k/2))).2.symm
  · simp [p,idx]
  · intro i j hi hj eq
    have house (i j : ℕ) (hi : i<2*n) (hj : j<2*n) (eq : idx (i/2)=idx (j/2)) : i/2=j/2 := by
      simpa [idx,Nat.mod_eq_of_lt (show i/2<n by omega),Nat.mod_eq_of_lt (show j/2<n by omega)]
        using congrArg Fin.val eq
    by_cases ei : i%2=0 <;> by_cases ej : j%2=0 <;> simp only [p,ei,ej,if_true,if_false,Function.Embedding.apply_eq_iff_eq] at eq
    · have := house _ _ hi hj (f.injective eq)
      omega
    · exact (separate _ _ eq).elim
    · exact (separate _ _ eq.symm).elim
    · have := house _ _ hi hj (zi eq)
      omega



omit [Fintype A] [Fintype B] in
/-- Each cycle in the graph of pairs lifts to a simple cycle of doubled length. -/
theorem paired_cycle {V : Type*} (G : SimpleGraph V) (P : B → Finset A)
    (vertex : A ↪ V) (middle : B ↪ V) (separate : ∀ x b, vertex x ≠ middle b)
    (pairs : ∀ b, (P b).card = 0 ∨ (P b).card = 2)
    (inc : ∀ a b, a ∈ P b → G.Adj (vertex a) (middle b))
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ pairedGraph P) :
    cycleGraph (2*n) ⊑ G := by
  classical
  let E := { b : B // (P b).card = 2 }
  have ends (b : E) := Finset.card_eq_two.mp b.property
  choose l r ne eq using ends
  apply subdivided_cycle (pairedGraph P) G vertex
    ((Function.Embedding.subtype _).trans middle) (fun a b => separate a b.val) l r ?_ ?_ ?_ hn cycle
  · rintro x y ⟨xy,b,hx,hy⟩
    have pos := Finset.card_pos.mpr (show (P b).Nonempty from ⟨x,hx⟩)
    let e : E := ⟨b,(pairs b).resolve_left (by omega)⟩
    refine ⟨e,?_⟩
    change x ∈ P e.val at hx
    change y ∈ P e.val at hy
    rw [eq e] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    grind
  · intro e
    apply inc (l e) e.val
    simp [eq e]
  · intro e
    apply inc (r e) e.val
    simp [eq e]


end Erdos64HighProjection.Subdivision

namespace Erdos64HighProjection
open SimpleGraph Finset Function Subdivision

/-- Deleting a vertex from an induced graph discards exactly its incident edges. -/
theorem remove_vertex_edges {A : Type*} [Fintype A] [DecidableEq A] (J : SimpleGraph A)
    [DecidableRel J.Adj] (x : A) :
    (J.induce (↑(univ.erase x) : Set A)).edgeFinset.card+J.degree x=J.edgeFinset.card := by
  classical
  rw [←J.card_filter_edgeFinset_toFinset_subset,←J.card_incidenceFinset_eq_degree,J.incidenceFinset_eq_filter]
  have remove (e : Sym2 A) : e.toFinset⊆univ.erase x ↔ x∉e := by
    constructor
    · intro sub mem
      exact (mem_erase.mp (sub ((Sym2.mem_toFinset).mpr mem))).1 rfl
    · intro miss a mem
      exact mem_erase.mpr ⟨fun eq => miss (eq ▸ Sym2.mem_toFinset.mp mem),mem_univ _⟩
  simp_rw [remove]
  rw [add_comm]
  exact card_filter_add_card_filter_not ..

/-- A graph once-subdivided inside a minimum-order counterexample cannot
have a subgraph of minimum degree three. -/
theorem paired_sparse {A B V : Type} [Fintype A] [Fintype B] [Fintype V] (G : SimpleGraph V)
    (vertex : A ↪ V) (middle : B ↪ V) (apart : ∀ a b,vertex a≠middle b)
    (P : B → Finset A) (pairs : ∀ b,(P b).card=0 ∨ (P b).card=2)
    (inc : ∀ a b,a∈P b → G.Adj (vertex a) (middle b))
    (small : Fintype.card A < Fintype.card V)
    (bad : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (minimal : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      Fintype.card T < Fintype.card V → (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K)
    (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj] (incl : K ⊑ pairedGraph P) :
    ∃ t,K.degree t≤2 := by
  by_contra! floor
  have cap := Fintype.card_le_of_injective _ incl.some.injective
  obtain ⟨k,hk,cycle⟩ := minimal T K (lt_of_le_of_lt cap small) floor
  have power : (2:ℕ)^2≤2^k := Nat.pow_le_pow_right (by decide) hk
  have out := paired_cycle G P vertex middle apart pairs inc (by omega : 3≤2^k) (cycle.trans incl)
  exact bad ⟨k+1,by omega,by rw [pow_succ, Nat.mul_comm (2^k)];exact out⟩


/-- In an incidence structure with column degrees at most two, the number
of twice-used columns equals the edge count of the high-vertex projection. -/
theorem incidence_accounting {A B : Type} [Fintype A] [Fintype B] (T : B → Finset A)
    (cap : ∀ b,(T b).card≤2) (simple : ∀ x y : A,x≠y → ∀ b c,x∈T b → y∈T b → x∈T c → y∈T c → b=c) :
    open Classical in
    let P (b : B) := if (T b).card=2 then T b else ∅
    (∑ b,(T b).card)+(univ.filter (fun b => (T b).card=0)).card =
      Fintype.card B + (pairedGraph P).edgeFinset.card := by
  classical
  intro P
  have cases' (b : B) : (P b).card=0 ∨ (P b).card=2 := by
    by_cases h : (T b).card=2 <;> simp [P,h]
  have sub (b : B) : P b⊆T b := by by_cases h : (T b).card=2 <;> simp [P,h]
  have deg (x : A) := paired_degree P cases' (fun u v ne b c h j k l =>
    simple u v ne b c (sub _ h) (sub _ j) (sub _ k) (sub _ l)) x
  have twice : 2*(pairedGraph P).edgeFinset.card=∑ b,(P b).card := by
    rw [←SimpleGraph.sum_degrees_eq_twice_card_edges];simp_rw [deg]
    calc
      _ = ∑ b,(univ.filter (fun x => x∈P b)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=univ) (t:=univ) (fun x b => x∈P b)
      _ = _ := by simp
  have point (b : B) : 2*((T b).card+(if (T b).card=0 then 1 else 0))=2+(P b).card := by
    have bound := cap b
    rcases (by omega : (T b).card=0 ∨ (T b).card=1 ∨ (T b).card=2) with h|h|h <;> simp [P,h]
  have tot := Finset.sum_congr (s₁:=univ) rfl (fun b _ => point b)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at tot
  rw [card_filter]
  omega


/-- Two distinct vertices of a square-free graph have at most one common neighbor. -/
theorem square_free_common {A : Type*} (J : SimpleGraph A) (no4 : ¬cycleGraph 4 ⊑ J)
    {x y b c : A} (xy : x≠y) (xb : J.Adj x b) (yb : J.Adj y b) (xc : J.Adj x c) (yc : J.Adj y c) : b=c := by
  by_contra diff
  let l := [x,b,y,c]
  have nd : l.Nodup := by simp [l,xb.ne,xy,xc.ne,Ne.symm yb.ne,diff,yc.ne]
  let q : Fin 4 ↪ A := ⟨l.get,nd.injective_get⟩
  have edges (i : Fin 4) : J.Adj (q i) (q (i+1)) := by
    fin_cases i;exacts [xb,yb.symm,yc,xc.symm]
  apply no4;refine ⟨⟨⟨q,?_⟩,q.injective⟩⟩
  intro i j e
  have along (i j : Fin 4) (h : j.val=(i.val+1)%4) : J.Adj (q i) (q j) := by
    have eq : j=i+1 := Fin.ext h
    exact eq ▸ edges i
  exact ((adj_mod (by decide : 2≤4) i j).mp e).elim (along i j) (fun h => (along j i h).symm)

/-- Degree bound from counting length-two paths out of one vertex. -/
theorem square_free_edges_at {A : Type*} [Fintype A] (J : SimpleGraph A) [DecidableRel J.Adj]
    (no4 : ¬cycleGraph 4 ⊑ J) (v : A) :
    let n := Fintype.card A
    let d := J.degree v
    2*J.edgeFinset.card ≤ 2*d+n-1+(n-1-d)^2 := by
  classical
  let N := J.neighborFinset v
  let U := univ.erase v
  let X := U \ N
  have sub : N⊆U := by
    intro x h;exact mem_erase.mpr ⟨Ne.symm ((J.mem_neighborFinset v x).mp h).ne,mem_univ _⟩
  have ncard : N.card=J.degree v := J.card_neighborFinset_eq_degree _
  have ucard : U.card=Fintype.card A-1 := by simp [U]
  have xcard : X.card=Fintype.card A-1-J.degree v := by
    change (U \ N).card=_
    rw [card_sdiff_of_subset sub,ucard,ncard]
  have unique (y : A) (h : y≠v) : (N.filter (fun u => J.Adj u y)).card≤1 := by
    apply card_le_one.mpr;intro b hb c hc
    exact square_free_common J no4 h.symm ((J.mem_neighborFinset _ _).mp (mem_filter.mp hb).1)
      (mem_filter.mp hb).2.symm ((J.mem_neighborFinset _ _).mp (mem_filter.mp hc).1) (mem_filter.mp hc).2.symm
  have atV : (N.filter (fun u => J.Adj u v))=N := by
    apply filter_true_of_mem;intro u hu;exact ((J.mem_neighborFinset _ _).mp hu).symm
  have nsum : (∑ u ∈ N,J.degree u) ≤ J.degree v+U.card := by
    calc
      _ = ∑ y,(N.filter (fun u => J.Adj u y)).card := by
        simpa only [bipartiteAbove,bipartiteBelow,←J.neighborFinset_eq_filter,J.card_neighborFinset_eq_degree]
          using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=N) (t:=univ) J.Adj
      _ = (N.filter (fun u => J.Adj u v)).card+∑ y∈U,(N.filter (fun u => J.Adj u y)).card := by
        rw [add_comm,Finset.sum_erase_add _ _ (mem_univ v)]
      _ ≤ J.degree v+U.card := by
        rw [atV,ncard];apply Nat.add_le_add_left
        simpa using sum_le_sum (fun y hy => unique y (mem_erase.mp hy).1)
  have out (y : A) (hy : y∈X) : J.degree y≤X.card := by
    have yu := (mem_sdiff.mp hy).1
    have yn := (mem_sdiff.mp hy).2
    have yv := (mem_erase.mp yu).1
    have no_v : ¬J.Adj y v := fun h => yn ((J.mem_neighborFinset _ _).mpr h.symm)
    have subset' : J.neighborFinset y⊆(N.filter (fun u => J.Adj u y))∪X.erase y := by
      intro b hb
      have e := (J.mem_neighborFinset _ _).mp hb
      by_cases bn : b∈N
      · exact mem_union_left _ (mem_filter.mpr ⟨bn,e.symm⟩)
      · refine mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,bn⟩⟩)
        rintro rfl;exact no_v e
    have est := (card_le_card subset').trans (card_union_le ..)
    have one := unique y yv
    rw [J.card_neighborFinset_eq_degree,card_erase_of_mem hy] at est
    have pos := card_pos.mpr (show X.Nonempty from ⟨y,hy⟩)
    omega
  have rest : (∑ y ∈ X,J.degree y)≤X.card^2 := by
    simpa [pow_two] using (sum_le_sum (s:=X) (fun y hy => out y hy))
  have split : (∑ y∈U,J.degree y)=(∑ y∈X,J.degree y)+(∑ y∈N,J.degree y) :=
    (sum_sdiff sub).symm
  have all := Finset.sum_erase_add univ (fun y => J.degree y) (mem_univ v)
  change (∑ y∈U,J.degree y)+J.degree v=_ at all
  rw [split,J.sum_degrees_eq_twice_card_edges] at all
  rw [ucard] at nsum;rw [xcard] at rest
  have pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨v⟩
  omega


/-- The order-six bound for graphs without a four-cycle. -/
theorem six_edges {A : Type*} [Fintype A] (J : SimpleGraph A) [DecidableRel J.Adj]
    (no4 : ¬cycleGraph 4 ⊑ J) (six : Fintype.card A=6) : J.edgeFinset.card≤7 := by
  by_cases high : ∃ v,3≤J.degree v
  · obtain ⟨v,hv⟩ := high
    have cap := J.degree_lt_card_verts v;rw [six] at cap
    have bound := square_free_edges_at J no4 v;change 2*_≤2*_+_-1+(_-1-_)^2 at bound
    rw [six] at bound
    have cases' : J.degree v=3 ∨ J.degree v=4 ∨ J.degree v=5 := by omega
    rcases cases' with d|d|d <;> rw [d] at bound <;> norm_num at bound <;> omega
  · have low (v : A) : J.degree v≤2 := by by_contra! h;exact high ⟨v,h⟩
    have bound := sum_le_sum (s:=univ) (fun v _ => low v)
    rw [J.sum_degrees_eq_twice_card_edges] at bound
    simp [six] at bound
    omega

/-- Extending an extremal bound from an induced subgraph of a given size
loses at most two edges per vertex. -/
theorem peel_bound {A : Type} [Fintype A] (J : SimpleGraph A) [DecidableRel J.Adj]
    (sparse : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      K ⊑ J → ∃ t,K.degree t≤2) {k b : ℕ}
    (base : ∀ (T : Type) [Fintype T] (K : SimpleGraph T) [DecidableRel K.Adj],
      K ⊑ J → Fintype.card T=k → K.edgeFinset.card≤b) (large : k≤Fintype.card A) :
    J.edgeFinset.card≤b+2*(Fintype.card A-k) := by
  classical
  generalize eq : Fintype.card A=m at large ⊢
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases same : m=k
    · have h := base A J (IsContained.refl J) (eq.trans same);simpa [same] using h
    have nonempty : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x,hx⟩ := sparse A J (IsContained.refl J)
    let T := univ.erase x
    let K := J.induce (↑T : Set A)
    have sz : Fintype.card (T : Set A)=m-1 := by simp [T,eq]
    have sub : K ⊑ J := ⟨(SimpleGraph.Embedding.induce (G:=J) (T : Set A)).toCopy⟩
    have more := ih (m-1) (by omega) K (fun U _ _ H _ incl => sparse U H (incl.trans sub))
      (fun U _ H _ incl => base U H (incl.trans sub)) sz (by omega)
    have rm := remove_vertex_edges J x
    change K.edgeFinset.card + J.degree x = J.edgeFinset.card at rm
    omega

/-- A square-free 2-degenerate graph on at least six vertices has at most
`2n-5` edges. -/
theorem sparse_square_free_count {A : Type} [Fintype A] (J : SimpleGraph A) [DecidableRel J.Adj]
    (sparse : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      K ⊑ J → ∃ t,K.degree t≤2) (no4 : ¬cycleGraph 4 ⊑ J) (large : 6≤Fintype.card A) :
    J.edgeFinset.card+5≤2*Fintype.card A := by
  have bound := peel_bound J sparse (k:=6) (b:=7) (fun _ _ K _ sub six =>
    six_edges K (fun e => no4 (e.trans sub)) six) large
  omega

/-- The high-vertex projection strengthens the incidence count of Ducoffe
and Dumitru, Theorem 3.7, when there are at least six high vertices. -/
theorem incidence_surplus {A B V : Type} [Fintype A] [Fintype B] [Fintype V] (G : SimpleGraph V)
    (vertex : A ↪ V) (middle : B ↪ V) (apart : ∀ a b,vertex a≠middle b)
    (T : B → Finset A) (cap : ∀ b,(T b).card≤2) (inc : ∀ a b,a∈T b → G.Adj (vertex a) (middle b))
    (large : 6≤Fintype.card A) (small : Fintype.card A<Fintype.card V)
    (bad : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (minimal : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      Fintype.card T < Fintype.card V → (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K) :
    open Classical in (∑ b,(T b).card)+(univ.filter (fun b => (T b).card=0)).card+5≤Fintype.card B+2*Fintype.card A := by
  classical
  let P (b : B) := if (T b).card=2 then T b else ∅
  have pairs (b : B) : (P b).card=0 ∨ (P b).card=2 := by
    by_cases h : (T b).card=2 <;> simp [P,h]
  have sub (b : B) : P b⊆T b := by by_cases h : (T b).card=2 <;> simp [P,h]
  have hit := paired_cycle G P vertex middle apart pairs (fun a b h => inc a b (sub b h)) (n:=4)
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => bad ⟨2,by decide,h⟩
  have square : ¬cycleGraph 4 ⊑ pairedGraph P := fun h => bad ⟨3,by decide,hit (by decide : 3≤4) h⟩
  have low := paired_sparse G vertex middle apart P pairs (fun a b h => inc a b (sub b h)) small bad minimal
  have bound := sparse_square_free_count (pairedGraph P) low square large
  have eq := incidence_accounting T cap (fun x y ne b c xb yb xc yc =>
    middle.injective (square_free_common G no4 (vertex.injective.ne ne) (inc x b xb) (inc y b yb) (inc x c xc) (inc y c yc)))
  change (_:ℕ)+_=_+(pairedGraph P).edgeFinset.card at eq
  omega


abbrev High {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {x : V // 4≤G.degree x}

abbrev Cubic {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {x : V // G.degree x=3}

/-- Double-count the edges from high vertices to cubic vertices. -/
theorem high_incidence_sum {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (critical : ∀ x y,G.Adj x y → G.degree x=3 ∨ G.degree y=3) :
    open Classical in (∑ b : Cubic G,(univ.filter (fun a : High G => G.Adj a.1 b.1)).card)=
      ∑ a : High G,G.degree a.1 := by
  classical
  have atH (a : High G) :
      (univ.filter (fun b : Cubic G => G.Adj a.1 b.1)).card=G.degree a.1 := by
    rw [←G.card_neighborFinset_eq_degree]
    apply card_bij (fun b _ => b.1)
    · intro b h;exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
    · intro u _ v _ h;exact Subtype.ext h
    · intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      have cv := (critical a.1 v e).resolve_left (by have := a.2;omega)
      exact ⟨⟨v,cv⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  simp_rw [←atH]
  exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=univ) (t:=univ)
    (fun (a : High G) (b : Cubic G) => G.Adj a.1 b.1)).symm

/-- Split the high-degree sum at the baseline degree four. -/
theorem high_degree_sum {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (High G)*4+(∑ a : High G,(G.degree a.1-4))=∑ a : High G,G.degree a.1 := by
  have point (a : High G) : 4+(G.degree a.1-4)=G.degree a.1 := by have := a.2;omega
  have all := Finset.sum_congr (s₁:=univ) rfl (fun a _ => point a)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at all
  exact all

/-- If there are six or more high vertices in a minimal counterexample, its
number of cubic vertices exceeds twice its number of high vertices by at
least five. The hypotheses on neighbors are the usual deletion-critical
properties of a vertex-, then edge-minimal counterexample. -/
theorem five_extra_cubic {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (critical : ∀ x y,G.Adj x y → G.degree x=3 ∨ G.degree y=3)
    (neighbor : ∀ x,∃ y,G.Adj x y ∧ G.degree y=3)
    (large : 6≤Fintype.card (High G))
    (bad : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (minimal : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      Fintype.card T < Fintype.card V → (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K) :
    open Classical in
    2*Fintype.card (High G)+5+
      (Finset.univ.filter (fun b : Cubic G => ∀ a : High G,¬G.Adj a.1 b.1)).card+
      (∑ a : High G,(G.degree a.1-4)) ≤ Fintype.card (Cubic G) := by
  classical
  let T (b : Cubic G) := univ.filter (fun a : High G => G.Adj a.1 b.1)
  have apart (a : High G) (b : Cubic G) : a.1≠b.1 := by
    intro e;have bound := a.2;rw [e,b.2] at bound;omega
  have cap (b : Cubic G) : (T b).card≤2 := by
    obtain ⟨y,by',hy⟩ := neighbor b.1
    have incl : (T b).map (.subtype _) ⊆ (G.neighborFinset b.1).erase y := by
      intro v hv;obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      exact mem_erase.mpr ⟨apart a ⟨y,hy⟩,(G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2.symm⟩
    have est := card_le_card incl
    rw [card_map,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr by'),G.card_neighborFinset_eq_degree,b.2] at est
    exact est
  have hcard : Fintype.card (High G)<Fintype.card V := by
    obtain ⟨a⟩ : Nonempty (High G) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y,_,hy⟩ := neighbor a.1
    apply Fintype.card_lt_of_injective_not_surjective _ (Subtype.val_injective : Injective (Subtype.val : High G → V))
    intro surj;obtain ⟨u,eu⟩ := surj y
    exact apart u ⟨y,hy⟩ eu
  have counts := incidence_surplus G (.subtype _) (.subtype _) apart T cap
    (fun _ _ h => (mem_filter.mp h).2) large hcard bad minimal
  have sum : (∑ b,(T b).card)=∑ a : High G,G.degree a.1 := high_incidence_sum G critical
  have zero (b : Cubic G) : (T b).card=0 ↔ ∀ a : High G,¬G.Adj a.1 b.1 := by simp [T]
  simp_rw [zero] at counts
  rw [sum] at counts
  change (∑ a : High G,G.degree a.1)+(univ.filter (fun b : Cubic G => ∀ a : High G,¬G.Adj a.1 b.1)).card+5≤
    Fintype.card (Cubic G)+2*Fintype.card (High G) at counts
  have all := high_degree_sum G
  omega


/-- The order and size minimization hypotheses imply the two deletion-critical
neighbor properties used in the incidence proof. -/
theorem critical_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (floor : ∀ v,3≤G.degree v) (bad : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (minimal : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      Fintype.card T < Fintype.card V → (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K)
    (edges : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],K.edgeFinset.card<G.edgeFinset.card →
      (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K) :
    (∀ x y,G.Adj x y → G.degree x=3 ∨ G.degree y=3) ∧ (∀ x,∃ y,G.Adj x y ∧ G.degree y=3) := by
  classical
  constructor
  · intro a b adj
    by_contra! h
    let K := G.deleteEdges {s(a,b)}
    have size : K.edgeFinset.card<G.edgeFinset.card := by
      have erased : K.edgeFinset=G.edgeFinset.erase s(a,b) := by
        ext e;simp [K,edgeSet_deleteEdges,and_comm]
      rw [erased];exact card_erase_lt_of_mem (G.mem_edgeFinset.mpr adj)
    have enough (v : V) : 3≤K.degree v := by
      have row : K.neighborFinset v=if v=a then (G.neighborFinset v).erase b else
          if v=b then (G.neighborFinset v).erase a else G.neighborFinset v := by
        ext z;split_ifs <;> simp only [K,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,mem_erase] <;> grind
      change 3≤(K.neighborFinset v).card;rw [row]
      have hfloor := floor v
      split_ifs with va vb
      · subst v;rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr adj),G.card_neighborFinset_eq_degree];omega
      · subst v;rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr adj.symm),G.card_neighborFinset_eq_degree];omega
      · exact hfloor
    obtain ⟨k,hk,hit⟩ := edges K size enough
    exact bad ⟨k,hk,hit.trans (IsContained.of_le (G.deleteEdges_le _))⟩
  · intro x
    let S : Set V := {v | v≠x}
    let K := G.induce S
    obtain ⟨z,hz⟩ := (G.degree_pos_iff_exists_adj x).mp (by have := floor x;omega)
    have n : Nonempty S := ⟨⟨z,hz.ne.symm⟩⟩
    have size : Fintype.card S<Fintype.card V :=
      Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b:=x) (by rintro ⟨v,e⟩;exact v.2 e)
    have defect : ∃ v : S,K.degree v≤2 := by
      by_contra! h
      obtain ⟨k,hk,hit⟩ := minimal S K size h
      exact bad ⟨k,hk,hit.trans ⟨(SimpleGraph.Embedding.induce (G:=G) S).toCopy⟩⟩
    obtain ⟨v,hv⟩ := defect
    have row : (K.neighborFinset v).map (.subtype _)=(G.neighborFinset v.1).erase x := by
      rw [SimpleGraph.map_neighborFinset_induce];ext z;simp [S,and_comm]
    have count := congrArg Finset.card row
    rw [card_map,card_neighborFinset_eq_degree] at count
    have hfloor := floor v.1
    by_cases mem : x∈G.neighborFinset v.1
    · rw [card_erase_of_mem mem,card_neighborFinset_eq_degree] at count
      exact ⟨v.1,((G.mem_neighborFinset _ _).mp mem).symm,by omega⟩
    · rw [erase_eq_of_notMem mem,card_neighborFinset_eq_degree] at count;omega

/-- An unrestricted lexicographically minimal Erdős–Gyárfás counterexample
with at least six high vertices has at least five surplus cubic vertices,
beyond twice the number of high vertices. Each cubic vertex with no high
neighbor and each unit of degree above four improve the bound by one. -/
theorem minimal_high_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (floor : ∀ v,3≤G.degree v) (large : 6≤Fintype.card (High G))
    (bad : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (minimal : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      Fintype.card T < Fintype.card V → (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K)
    (edges : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],K.edgeFinset.card<G.edgeFinset.card →
      (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K) :
    open Classical in
    2*Fintype.card (High G)+5+
      (Finset.univ.filter (fun b : Cubic G => ∀ a : High G,¬G.Adj a.1 b.1)).card+
      (∑ a : High G,(G.degree a.1-4)) ≤ Fintype.card (Cubic G) := by
  obtain ⟨edge,near⟩ := critical_neighbors G floor bad minimal edges
  exact five_extra_cubic G edge near large bad minimal

/-- A square-free graph of minimum degree three has at least seven vertices. -/
theorem square_free_min_order {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (floor : ∀ v,3≤G.degree v) (no4 : ¬cycleGraph 4 ⊑ G) :
    7≤Fintype.card V := by
  classical
  let v : V := Classical.arbitrary _
  have du := G.degree_lt_card_verts v
  have dl := floor v
  have tot := Finset.sum_le_sum (s:=univ) (fun x _ => floor x)
  rw [G.sum_degrees_eq_twice_card_edges] at tot
  simp only [sum_const,card_univ,smul_eq_mul] at tot
  have ub := square_free_edges_at G no4 v
  change 2*G.edgeFinset.card≤2*G.degree v+Fintype.card V-1+(Fintype.card V-1-G.degree v)^2 at ub
  by_contra! h
  generalize dn : G.degree v=d at du dl ub
  generalize nn : Fintype.card V=n at du tot ub h
  have ns : n=4 ∨ n=5 ∨ n=6 := by omega
  have ds : d=3 ∨ d=4 ∨ d=5 := by omega
  rcases ns with rfl|rfl|rfl <;> rcases ds with rfl|rfl|rfl <;> omega

section Consequences
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (floor : ∀ v,3≤G.degree v)
    (bad : ¬∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ G)
    (minimal : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T) [DecidableRel K.Adj],
      Fintype.card T < Fintype.card V → (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K)
    (edges : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],K.edgeFinset.card<G.edgeFinset.card →
      (∀ t,3≤K.degree t) → ∃ k : ℕ,2≤k ∧ cycleGraph (2^k) ⊑ K)

include floor bad minimal edges

/-- In a nonempty minimal counterexample, deleting one cubic vertex leaves
at least six vertices and a square-free 2-degenerate graph. -/
theorem minimal_edge_bound [Nonempty V] :
    G.edgeFinset.card+4≤2*Fintype.card V := by
  classical
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => bad ⟨2,by decide,h⟩
  have size := square_free_min_order G floor no4
  obtain ⟨_,near⟩ := critical_neighbors G floor bad minimal edges
  obtain ⟨v,_,dv⟩ := near (Classical.arbitrary V)
  let S := univ.erase v
  let K := G.induce (↑S : Set V)
  have inc : K ⊑ G := ⟨(SimpleGraph.Embedding.induce (G:=G) (S : Set V)).toCopy⟩
  have n : Fintype.card (S : Set V)=Fintype.card V-1 := by simp [S]
  have cap := sparse_square_free_count K (fun T _ _ J _ sub => by
    by_contra! floorJ
    have bound := Fintype.card_le_of_injective _ sub.some.injective
    obtain ⟨k,hk,cycle⟩ := minimal T J (by omega) floorJ
    exact bad ⟨k,hk,(cycle.trans sub).trans inc⟩)
    (fun h => no4 (h.trans inc)) (by omega)
  have eq := remove_vertex_edges G v
  change K.edgeFinset.card+G.degree v=G.edgeFinset.card at eq
  omega

/-- The order-independent cubic bound, including the total degree surplus
above four at high vertices. -/
theorem minimal_cubic_bound [Nonempty V] :
    8+(∑ a : High G,(G.degree a.1-4)) ≤ Fintype.card (Cubic G) := by
  classical
  let L := {v : V // ¬4≤G.degree v}
  have sizes : Fintype.card L=Fintype.card (Cubic G) := by
    apply Fintype.card_congr (Equiv.subtypeEquivProp ?_)
    funext x;apply propext;have := floor x;omega
  have n := Fintype.sum_subtype_add_sum_subtype (fun v => 4≤G.degree v) (fun _ => (1:ℕ))
  change (∑ _ : High G,1)+(∑ _ : L,1)=∑ _ : V,1 at n
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at n
  have split := Fintype.sum_subtype_add_sum_subtype (fun v => 4≤G.degree v) (fun v => G.degree v)
  change (∑ a : High G,G.degree a.1)+(∑ b : L,G.degree b.1)=∑ x : V,G.degree x at split
  have small (b : L) : G.degree b.1=3 := by have := b.2;have := floor b.1;omega
  simp_rw [small] at split
  rw [G.sum_degrees_eq_twice_card_edges] at split
  simp only [sum_const,card_univ,smul_eq_mul] at split
  have eq := high_degree_sum G
  have est := minimal_edge_bound G floor bad minimal edges
  omega

/-- At least ten cubic vertices have a unique high neighbor when there are
six high vertices. Every unit of high-degree surplus requires one more. -/
theorem minimal_private_cubic_bound (large : 6≤Fintype.card (High G)) :
    open Classical in
    10+(∑ a : High G,(G.degree a.1-4)) ≤
      (univ.filter (fun b : Cubic G => (univ.filter (fun a : High G => G.Adj a.1 b.1)).card=1)).card := by
  classical
  let T (b : Cubic G) := univ.filter (fun a : High G => G.Adj a.1 b.1)
  obtain ⟨critical,near⟩ := critical_neighbors G floor bad minimal edges
  have count := five_extra_cubic G critical near large bad minimal
  have sum : (∑ b,(T b).card)=∑ a : High G,G.degree a.1 := high_incidence_sum G critical
  have eq := high_degree_sum G
  have zero (b : Cubic G) : (T b).card=0 ↔ ∀ a : High G,¬G.Adj a.1 b.1 := by simp [T]
  have row (b : Cubic G) : 2≤2*(if (T b).card=0 then 1 else 0)+(if (T b).card=1 then 1 else 0)+(T b).card := by
    split_ifs <;> omega
  have rows := Finset.sum_le_sum (s:=univ) (fun b _ => row b)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,smul_eq_mul] at rows
  rw [sum,←card_filter,←card_filter] at rows
  simp_rw [zero] at rows
  change _≤(univ.filter (fun b : Cubic G => (T b).card=1)).card
  omega

end Consequences

#print axioms minimal_high_bound
#print axioms minimal_edge_bound
#print axioms minimal_cubic_bound
#print axioms minimal_private_cubic_bound
end Erdos64HighProjection
