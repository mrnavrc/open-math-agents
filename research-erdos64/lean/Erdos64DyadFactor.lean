import Erdos64HexagonFactor
import Mathlib.Tactic

/-! Power-of-two cycles in cubic graphs with a factor of theta(2,3,3) graphs.
The central port on the short arm allows four different route lengths. -/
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
