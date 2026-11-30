import Erdos64MixedNetwork

/-! The simple graph of isolated pentagons in a mixed cubic layout. -/
namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64MixedRings Erdos64MixedSpectrum Erdos64MixedPieces
open Erdos64MixedLocal Erdos64MixedPartition

variable {Q V : Type*} {G : SimpleGraph V}

def Layout.Joins (L : Layout Q G) (q r : Q) := ∃ i j : Fin 5,L.Wired (q,i) (r,j)

theorem Layout.joins_symm (L : Layout Q G) {q r} (h : L.Joins q r) : L.Joins r q := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,L.wired_symm h⟩

theorem Layout.joins_ne (L : Layout Q G) {q r} (h : L.Joins q r) : q≠r := by
  obtain ⟨i,j,h⟩ := h
  exact h.1

def Layout.J (L : Layout Q G) : SimpleGraph {q // (L.tile q).isPent} where
  Adj q r := L.Joins q.val r.val
  symm := ⟨fun _ _ h => L.joins_symm h⟩
  loopless := ⟨fun _ h => L.joins_ne h rfl⟩

/-- Orient each piece from its incoming port to its outgoing port. -/
def Layout.ring (L : Layout Q G) {n : ℕ} [NeZero n] (q : Fin n ↪ Q)
    (en ex' : Fin n → Fin 5) (w : ∀ i,L.Wired (q i,ex' i) (q (i+1),en (i+1))) : Ring G n where
  piece i := (L.tile (q i)).carrier
  entry i := (L.tile (q i)).point (en i)
  exit i := (L.tile (q i)).point (ex' i)
  apart i j h := L.apart (q i) (q j) (q.injective.ne h)
  link i := (w i).2

/-- Two distinct external links close any pair of compatible internal paths. -/
theorem Layout.two_lift (L : Layout Q G) {q r : Q} {i j k l : Fin 5}
    (w : L.Wired (q,i) (r,j)) (w' : L.Wired (q,k) (r,l)) {a b : ℕ}
    (p : (L.tile q).Path i k a) (p' : (L.tile r).Path l j b) (large : 3≤a+b) :
    cycleGraph (a+b) ⊑ G := by
  let f : Fin 2 ↪ Q := ⟨![q,r],by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (w.1 h).elim
    · exact (w.1 h.symm).elim
    · rfl⟩
  let e : Fin 2 → Fin 5 := ![i,l]
  let o : Fin 2 → Fin 5 := ![k,j]
  have hw (s : Fin 2) : L.Wired (f s,o s) (f (s+1),e (s+1)) := by
    fin_cases s
    exacts [w',L.wired_symm w]
  apply (L.ring f e o hw).lift ![a,b] _ (by simp [Fin.sum_univ_two]) large
  intro s;fin_cases s
  exacts [p,p']

private theorem kinds (i j : Fin 5) : pentKind i j=.adjacent ∨ pentKind i j=.distant := by
  unfold pentKind;split <;> simp

theorem Layout.other_ports [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {q r : Q} {i j k l : Fin 5}
    (w : L.Wired (q,i) (r,j)) (w' : L.Wired (q,k) (r,l)) (ne : i≠k) : l≠j := by
  rintro rfl
  exact ne (congrArg Prod.snd (L.wired_unique cubic (L.wired_symm w) (L.wired_symm w')))

theorem Layout.pent_simple [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {q r : Q} (pq : (L.tile q).isPent) (pr : (L.tile r).isPent) {i j k l : Fin 5}
    (w : L.Wired (q,i) (r,j)) (w' : L.Wired (q,k) (r,l)) : i=k := by
  by_contra ne
  obtain ⟨a,b,ha,hb,h|h⟩ := two_pentagons (kinds i k) (kinds l j)
  all_goals
    have orig := L.two_lift w w' ((L.tile q).pent_paths pq ne ha)
      ((L.tile r).pent_paths pr (L.other_ports cubic w w' ne) hb) (by omega)
    rw [h] at orig
  exacts [no4 orig,no8 orig]

theorem Layout.no_triple [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no8 : ¬cycleGraph 8 ⊑ G)
    {q r : Q} (pq : (L.tile q).isPent) {i j k i' j' k' : Fin 5}
    (wi : L.Wired (q,i) (r,i')) (wj : L.Wired (q,j) (r,j')) (wk : L.Wired (q,k) (r,k'))
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : False := by
  have avoid {u v u' v' : Fin 5} (ne : u≠v) (a : L.Wired (q,u) (r,u'))
      (b : L.Wired (q,v) (r,v')) (far : pentKind u v=.distant) : False := by
    obtain ⟨s,t,hs,ht,sum⟩ := distant_makes_eight
      ((L.tile r).four_or_five (L.other_ports cubic a b ne))
    rw [←far] at hs
    have orig := L.two_lift a b ((L.tile q).pent_paths pq ne hs) ht (by omega)
    exact no8 (sum ▸ orig)
  rcases nonadjacent_pair i j k ij ik jk with h|h|h
  exacts [avoid ij wi wj h,avoid ik wi wk h,avoid jk wj wk h]

/-- Choose the incident pair of physical wires along a circuit in the quotient. -/
theorem Layout.assign_ports [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {n : ℕ} [NeZero n] (q : Fin n ↪ Q)
    (distinct : ∀ i : Fin n,i-1≠i+1) (edges : ∀ i,L.Joins (q i) (q (i+1))) :
    ∃ en ex' : Fin n → Fin 5,(∀ i,en i≠ex' i) ∧
      ∀ i,L.Wired (q i,ex' i) (q (i+1),en (i+1)) := by
  choose x y w using edges
  refine ⟨fun i => y (i-1),x,?_,fun i => by simpa using w i⟩
  intro i eq
  have prev : L.Wired (q i,y (i-1)) (q (i-1),x (i-1)) := by simpa using L.wired_symm (w (i-1))
  change y (i-1)=x i at eq
  rw [eq] at prev
  exact distinct i (q.injective (congrArg Prod.fst (L.wired_unique cubic prev (w i))))

/-- Every four-cycle of pentagons lifts to an octagon or a sixteen-cycle. -/
theorem Layout.lift_square [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (q : Fin 4 ↪ Q)
    (pent : ∀ i,(L.tile (q i)).isPent) (edges : ∀ i,L.Joins (q i) (q (i+1))) :
    cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  classical
  obtain ⟨a,b,ab,w⟩ := L.assign_ports cubic q (by intro i;fin_cases i <;> decide) edges
  let turn (i : Fin 4) := pentKind (a i) (b i)
  have cover : (univ.filter (fun i => turn i=.adjacent)) ∪
      (univ.filter (fun i => turn i=.distant))=univ := by
    ext i;simp [turn,kinds]
  have dis : Disjoint (univ.filter (fun i => turn i=.adjacent))
      (univ.filter (fun i => turn i=.distant)) := Finset.disjoint_left.mpr (by simp +contextual)
  have size : count turn .adjacent+count turn .distant=4 := by
    unfold count;rw [←card_union_of_disjoint dis,cover];simp
  have zero : count turn .central=0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff]
    intro i _;rcases kinds (a i) (b i) with h|h <;> simp [turn,h]
  have lift {n : ℕ} (hn : 3≤n) (h : Attain (count turn .adjacent) (count turn .distant) 0 n) :
      cycleGraph n ⊑ G := by
    rw [←zero] at h
    obtain ⟨f,hf,sum⟩ := weights turn h
    exact (L.ring q a b w).lift f (fun i => (L.tile (q i)).pent_paths (pent i) (ab i) (hf i)) sum hn
  rcases four_pentagons size with h|h
  exacts [.inl (lift (by decide) h),.inr (lift (by decide) h)]

theorem Layout.square [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    {a b s t : Q} (pa : (L.tile a).isPent) (pb : (L.tile b).isPent)
    (ps : (L.tile s).isPent) (pt : (L.tile t).isPent) (ab : a≠b)
    (as' : L.Joins a s) (bs : L.Joins b s) (at' : L.Joins a t) (bt : L.Joins b t) : s=t := by
  by_contra st
  let l := [a,s,b,t]
  have nd : l.Nodup := by
    simp [l,ab,st,L.joins_ne as',(L.joins_ne bs).symm,L.joins_ne at',L.joins_ne bt]
  let f : Fin 4 ↪ Q := ⟨l.get,nd.injective_get⟩
  have pent (i : Fin 4) : (L.tile (f i)).isPent := by
    fin_cases i
    exacts [pa,ps,pb,pt]
  have links (i : Fin 4) : L.Joins (f i) (f (i+1)) := by
    fin_cases i
    exacts [as',L.joins_symm bs,bt,L.joins_symm at']
  exact (L.lift_square cubic f pent links).elim no8 no16

theorem Layout.J_square [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    {a b s t} (ab : a≠b) (h₁ : L.J.Adj a s) (h₂ : L.J.Adj b s)
    (h₃ : L.J.Adj a t) (h₄ : L.J.Adj b t) : s=t :=
  Subtype.ext (L.square cubic no8 no16 a.property b.property s.property t.property
    (fun e => ab (Subtype.ext e)) h₁ h₂ h₃ h₄)

theorem Tile.represents (T : Tile G) (p : T.isPent) :
    ∃ c : (cycleGraph 5).Copy G,Set.range c=T.carrier ∧ Isolated c := by
  cases T with
  | pent c iso => exact ⟨c,rfl,iso⟩
  | theta f h => exact p.elim

theorem Layout.labels (L : Layout Q G) :
    ∃ c : {q // (L.tile q).isPent} → (cycleGraph 5).Copy G,
      Injective (fun i => Set.range (c i)) ∧ ∀ i,Isolated (c i) := by
  choose c spec iso using fun q : {q // (L.tile q).isPent} => (L.tile q.val).represents q.property
  refine ⟨c,?_,iso⟩
  intro q r eq
  apply Subtype.ext
  by_contra ne
  change Set.range (c q)=Set.range (c r) at eq
  rw [spec,spec] at eq
  exact Set.disjoint_left.mp (L.apart _ _ ne) ((L.tile q.val).mem 0) (eq ▸ (L.tile q.val).mem 0)

end Erdos64MixedNetwork
