import Erdos64MixedPentagons

/-! Extract the physical wires of the mixed pentagon/dyad partition in a cubic graph. -/
namespace Erdos64MixedNetwork
open SimpleGraph Function Finset Erdos64DyadFactor Erdos64DyadFactor.Node
open Erdos64PentagonClusters Erdos64MixedPartition Erdos64MixedRings Erdos64MixedPieces
open Erdos64MixedSpectrum Erdos64MixedLocal
variable {V : Type*} {G : SimpleGraph V}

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


def portIndex : Port → Fin 5
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def numbering : Fin 5 ≃ Port where
  toFun := ![none,some (false,false),some (false,true),some (true,false),some (true,true)]
  invFun := portIndex
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by
    obtain _|⟨w,b⟩ := j
    · rfl
    · cases w <;> cases b <;> rfl

inductive Tile (G : SimpleGraph V) where
  | pent (c : (cycleGraph 5).Copy G) (isolated : Isolated c)
  | theta (f : Node ↪ V) (edges : ∀ x y,Edge x y → G.Adj (f x) (f y))

def Tile.carrier : Tile G → Set V
  | .pent c _ => Set.range c
  | .theta f _ => Set.range f

def Tile.point : Tile G → Fin 5 ↪ V
  | .pent c _ => ⟨c,c.injective⟩
  | .theta f _ => (numbering.toEmbedding.trans ⟨port,port_inj⟩).trans f

def Tile.isPent : Tile G → Prop
  | .pent .. => True
  | .theta .. => False

theorem Tile.mem (T : Tile G) (i : Fin 5) : T.point i∈T.carrier := by
  cases T <;> exact ⟨_,rfl⟩

private theorem pent_edges (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i+1)) := c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))

private theorem pent_prev (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i-1)) := by simpa using (pent_edges c (i-1)).symm

private theorem distinct_neighbors (i : Fin 5) : i+1≠i-1 := by fin_cases i <;> decide

/-- A port has two distinct prescribed neighbors, both inside its own piece. -/
theorem Tile.neighbors (T : Tile G) (i : Fin 5) :
    ∃ a b : V,a∈T.carrier ∧ b∈T.carrier ∧ a≠b ∧ G.Adj (T.point i) a ∧ G.Adj (T.point i) b := by
  cases T with
  | pent c iso =>
    exact ⟨_,_,⟨i+1,rfl⟩,⟨i-1,rfl⟩,c.injective.ne (distinct_neighbors i),pent_edges c i,pent_prev c i⟩
  | theta f edge =>
    let p := numbering i
    exact ⟨_,_,⟨n1 p,rfl⟩,⟨n2 p,rfl⟩,f.injective.ne (internal_ne p),
      edge _ _ ((inner p _).mpr (.inl rfl)),edge _ _ ((inner p _).mpr (.inr rfl))⟩

theorem Tile.outside_unique [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (T : Tile G) (i : Fin 5) {x y : V} (hx : x∉T.carrier) (hy : y∉T.carrier)
    (ax : G.Adj (T.point i) x) (ay : G.Adj (T.point i) y) : x=y := by
  obtain ⟨a,b,ha,hb,ab,sa,sb⟩ := T.neighbors i
  have xa : x≠a := fun e => hx (e ▸ ha)
  have xb : x≠b := fun e => hx (e ▸ hb)
  have ya : y≠a := fun e => hy (e ▸ ha)
  have yb : y≠b := fun e => hy (e ▸ hb)
  exact (((three_neighbors (cubic _).le ab xa.symm xb.symm sa sb ax ay).resolve_left ya).resolve_left yb).symm

private theorem pole_neighbors [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (f : Node ↪ V) (edges : ∀ a b, Edge a b → G.Adj (f a) (f b))
    {i : Bool} {v : V} (h : G.Adj (f (pole i)) v) :
    v=f mid ∨ v=f (side false i) ∨ v=f (side true i) :=
  three_neighbors (cubic _).le (by simp) (by simp) (by simp)
    (edges _ _ (show Edge (pole i) mid from trivial))
    (edges _ _ (show Edge (pole i) (side false i) from rfl))
    (edges _ _ (show Edge (pole i) (side true i) from rfl)) h

/-- An edge leaving a piece cannot start at a degree-three pole. -/
theorem Tile.boundary [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (T : Tile G) {x y : V} (hx : x∈T.carrier) (hy : y∉T.carrier) (xy : G.Adj x y) :
    ∃ i,x=T.point i := by
  cases T with
  | pent c iso => obtain ⟨i,rfl⟩ := hx;exact ⟨i,rfl⟩
  | theta f edges =>
    obtain ⟨n,rfl⟩ := hx
    cases n with
    | mid => exact ⟨0,rfl⟩
    | side w b => refine ⟨portIndex (some (w,b)),?_⟩;cases w <;> cases b <;> rfl
    | pole i =>
      rcases pole_neighbors cubic f edges xy with h|h|h <;> exact (hy ⟨_,h.symm⟩).elim

structure Layout (Q : Type*) (G : SimpleGraph V) where
  tile : Q → Tile G
  apart : ∀ q r, q≠r → Disjoint (tile q).carrier (tile r).carrier
  cover : ∀ x, ∃ q,x∈(tile q).carrier

/-- Produce an actual labeled, disjoint layout from vertexwise pentagon coverage. -/
theorem layout_exists {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (low : ∀ x,G.degree x≤3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x,∃ c : (cycleGraph 5).Copy G,x∈Set.range c) :
    ∃ (Q : Type) (_ : Fintype Q), Nonempty (Layout Q G) := by
  classical
  let Q := {S : Set V // Piece G S}
  have represent (q : Q) : ∃ T : Tile G,T.carrier=q.val := by
    rcases q.property with ⟨D,h⟩|⟨c,iso,h⟩
    · exact ⟨.theta (label D) (label_edges D),(label_range D).trans h⟩
    · exact ⟨.pent c iso,h⟩
  choose T spec using represent
  refine ⟨Q,inferInstance,⟨T,?_,?_⟩⟩
  · intro q r ne
    rw [spec,spec]
    apply Set.disjoint_left.mpr
    intro x hq hr
    obtain ⟨S,_,uniq⟩ := partition low no4 no8 cover x
    exact ne (Subtype.ext ((uniq q.val ⟨q.property,hq⟩).trans (uniq r.val ⟨r.property,hr⟩).symm))
  · intro x
    obtain ⟨S,hS,hx⟩ := exists_piece low no4 no8 cover x
    let q : Q := ⟨S,hS⟩
    exact ⟨q,by rw [spec];exact hx⟩

variable {Q : Type*}

def Layout.loc (L : Layout Q G) (z : Q × Fin 5) := (L.tile z.1).point z.2

theorem Layout.loc_inj (L : Layout Q G) : Injective L.loc := by
  rintro ⟨q,i⟩ ⟨r,j⟩ eq
  have qr : q=r := by
    by_contra ne
    exact Set.disjoint_left.mp (L.apart q r ne) ((L.tile q).mem i)
      (show L.loc (q,i)∈(L.tile r).carrier by rw [eq];exact (L.tile r).mem j)
  subst r
  exact Prod.ext rfl ((L.tile q).point.injective eq)

def Layout.Wired (L : Layout Q G) (z w : Q × Fin 5) := z.1≠w.1 ∧ G.Adj (L.loc z) (L.loc w)

theorem Layout.wired_symm (L : Layout Q G) {z w} (h : L.Wired z w) : L.Wired w z :=
  ⟨h.1.symm,h.2.symm⟩

theorem Layout.wired_unique [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {z u v} (hu : L.Wired z u) (hv : L.Wired z v) : u=v := by
  have outside {w} (h : L.Wired z w) : L.loc w∉(L.tile z.1).carrier :=
    fun k => Set.disjoint_left.mp (L.apart _ _ h.1) k ((L.tile w.1).mem w.2)
  exact L.loc_inj ((L.tile z.1).outside_unique cubic z.2 (outside hu) (outside hv) hu.2 hv.2)

noncomputable def Layout.mate (L : Layout Q G) (z : Q × Fin 5) : Q × Fin 5 := by
  classical
  exact if h : ∃ w,L.Wired z w then h.choose else z

theorem Layout.mate_of_wire [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {z w} (h : L.Wired z w) : L.mate z=w := by
  classical
  rw [Layout.mate,dif_pos (show ∃ w,L.Wired z w from ⟨w,h⟩)]
  exact L.wired_unique cubic (Exists.choose_spec _) h

theorem Layout.mate_involutive [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) : Involutive L.mate := by
  classical
  intro z
  by_cases h : ∃ w,L.Wired z w
  · obtain ⟨w,hw⟩ := h
    rw [L.mate_of_wire cubic hw,L.mate_of_wire cubic (L.wired_symm hw)]
  · have fix : L.mate z=z := by rw [Layout.mate,dif_neg h]
    rw [fix,fix]

theorem Layout.wire_of_cross (L : Layout Q G) {z : Q × Fin 5}
    (h : z.1≠(L.mate z).1) : L.Wired z (L.mate z) := by
  classical
  by_cases ex : ∃ w,L.Wired z w
  · rw [Layout.mate,dif_pos ex];exact ex.choose_spec
  · have fix : L.mate z=z := by rw [Layout.mate,dif_neg ex]
    exact (h (congrArg Prod.fst fix.symm)).elim

theorem Layout.wire_of_outside [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) {z : Q × Fin 5} {v : V} (adj : G.Adj (L.loc z) v)
    (out : v∉(L.tile z.1).carrier) : ∃ w, L.Wired z w ∧ L.loc w=v := by
  obtain ⟨r,hr⟩ := L.cover v
  have ne : z.1≠r := by rintro e;exact out (e ▸ hr)
  have miss : L.loc z∉(L.tile r).carrier :=
    fun h => Set.disjoint_left.mp (L.apart _ _ ne) ((L.tile z.1).mem z.2) h
  obtain ⟨i,hi⟩ := (L.tile r).boundary cubic hr miss adj.symm
  exact ⟨(r,i),⟨ne,by simpa only [←hi,Layout.loc] using adj⟩,hi.symm⟩


theorem close_path {S : Set V} {x y : V} {n : ℕ} (r : InPiece G S x y n)
    (edge : G.Adj y x) (large : 3 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨l,len,nd,chain,h,t,_⟩ := r
  rw [←len]
  apply Erdos64HexagonFactor.cycle_of_ring G l (by omega) nd chain
  intro live
  have he : l.head live=x := by simpa [List.head?_eq_some_head live] using h
  have te : l.getLast live=y := by simpa [List.getLast?_eq_some_getLast live] using t
  rwa [he,te]

abbrev Tile.Path (T : Tile G) (i j : Fin 5) (n : ℕ) :=
  InPiece G T.carrier (T.point i) (T.point j) n

theorem Tile.pent_paths (T : Tile G) (p : T.isPent) {i j : Fin 5} (ne : i≠j)
    {n : ℕ} (cost : (pentKind i j).cost n) : T.Path i j n := by
  cases T with
  | pent c iso => exact pentagon_paths (show Fin 5 ↪ V from ⟨c,c.injective⟩) (pent_edges c) i j ne n cost
  | theta f edges => exact p.elim

theorem Tile.dyad_paths (T : Tile G) (p : ¬T.isPent) {i j : Fin 5} (ne : i≠j)
    {n : ℕ} (cost : (shape (numbering i) (numbering j)).cost n) : T.Path i j n := by
  cases T with
  | pent c iso => exact (p trivial).elim
  | theta f edges => exact Erdos64MixedPieces.dyad_paths f edges _ _ (numbering.injective.ne ne) n cost

theorem Tile.central_paths (T : Tile G) (p : ¬T.isPent) {i j : Fin 5}
    (reg : Regular (numbering i) (numbering j)) {n : ℕ} (cost : Turn.central.cost n) : T.Path i j n := by
  cases T with
  | pent c iso => exact (p trivial).elim
  | theta f edges => exact regular_dyad_paths f edges _ _ reg n cost

theorem Tile.four_or_five (T : Tile G) {i j : Fin 5} (ne : i≠j) :
    T.Path i j 4 ∨ T.Path i j 5 := by
  by_cases p : T.isPent
  · by_cases far : j-i=1 ∨ j-i=4
    · right;apply T.pent_paths p ne;rw [pentKind,if_pos far];exact Or.inr rfl
    · left;apply T.pent_paths p ne;rw [pentKind,if_neg far];exact Or.inr rfl
  · rcases closing_four_five (shape (numbering i) (numbering j)) with h|h
    · exact Or.inl (T.dyad_paths p ne h)
    · exact Or.inr (T.dyad_paths p ne h)

private theorem pent_exit [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    ∃ v,G.Adj (c i) v ∧ v∉Set.range c := by
  obtain ⟨v,⟨cv,forward,back⟩,_⟩ := remaining_neighbor (cubic _) (c.injective.ne (distinct_neighbors i))
    (pent_edges c i) (pent_prev c i)
  refine ⟨v,cv,?_⟩
  rintro ⟨j,rfl⟩
  have ne : i≠j := fun eq => cv.ne (eq ▸ rfl)
  have far : ¬(j-i=1 ∨ j-i=4) := by
    rintro (h|h)
    · apply forward;exact congrArg c ((sub_eq_iff_eq_add.mp h).trans (add_comm ..))
    · apply back;apply congrArg c
      have minus : (4 : Fin 5)= -1 := rfl
      rw [minus] at h
      rw [sub_eq_iff_eq_add.mp h];abel
  have cost : (pentKind i j).cost 4 := by rw [pentKind,if_neg far];exact Or.inr rfl
  exact no4 (close_path (pentagon_paths (show Fin 5 ↪ V from ⟨c,c.injective⟩) (pent_edges c) i j ne 4 cost)
    cv.symm (by decide))

noncomputable def Layout.dest (L : Layout Q G) (q : Q) (i : Fin 5) := (L.mate (q,i)).1

theorem Layout.pent_cross [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) {q} (p : (L.tile q).isPent)
    (i : Fin 5) : L.dest q i≠q := by
  have ex : ∃ v,G.Adj (L.loc (q,i)) v ∧ v∉(L.tile q).carrier := by
    change ∃ v,G.Adj ((L.tile q).point i) v ∧ v∉(L.tile q).carrier
    cases h : L.tile q with
    | pent c iso => exact pent_exit cubic no4 c i
    | theta f edges => rw [h] at p;exact p.elim
  obtain ⟨v,adj,out⟩ := ex
  obtain ⟨w,h,_⟩ := L.wire_of_outside cubic adj out
  change (L.mate (q,i)).1≠q
  rw [L.mate_of_wire cubic h];exact h.1.symm

private theorem dyad_spare [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (f : Node ↪ V) (edges : ∀ a b,Edge a b → G.Adj (f a) (f b))
    (p : Port) : (∃ v,G.Adj (f (port p)) v ∧ v∉Set.range f) ∨
      ∃ w b, p=some (w,b) ∧ G.Adj (f (side w b)) (f (side (!w) b)) := by
  obtain ⟨v,⟨adj,na,nb⟩,_⟩ := remaining_neighbor (cubic _) (f.injective.ne (internal_ne p))
    (edges _ _ ((inner p _).mpr (.inl rfl))) (edges _ _ ((inner p _).mpr (.inr rfl)))
  by_cases outside : v∉Set.range f
  · exact .inl ⟨v,adj,outside⟩
  push Not at outside
  obtain ⟨a,rfl⟩ := outside
  have extra : ¬Edge (port p) a := by
    rw [inner];rintro (rfl|rfl)
    exacts [na rfl,nb rfl]
  have represented : ∃ r : Port,a=port r := by
    cases a with
    | mid => exact ⟨none,rfl⟩
    | side w b => exact ⟨some (w,b),rfl⟩
    | pole b =>
      rcases pole_neighbors cubic f edges adj.symm with h|h|h
      all_goals rw [f.injective h] at extra;exact (extra (by trivial)).elim
  obtain ⟨r,rfl⟩ := represented
  have ne : p≠r := fun e => adj.ne (e ▸ rfl)
  have avoid {n : ℕ} (size : n=4) (path : InPiece G (Set.range f) (f (port p)) (f (port r)) n) :
      False := by subst n;exact no4 (close_path path adj.symm (by decide))
  have apart : ¬Regular p r := fun reg => avoid rfl
    (regular_dyad_paths f edges p r reg 4 (Or.inr (Or.inl rfl)))
  obtain ⟨⟨w,i⟩,rfl⟩ : ∃ z,p=some z := Option.ne_none_iff_exists'.mp (by
    rintro rfl;exact apart (.inl ⟨rfl,ne.symm⟩))
  obtain ⟨⟨z,j⟩,rfl⟩ : ∃ k,r=some k := Option.ne_none_iff_exists'.mp (by
    rintro rfl;exact apart (.inr ⟨rfl,ne⟩))
  have wing : w≠z := by
    rintro rfl
    have diff : i≠j := by rintro rfl;exact ne rfl
    exact extra ⟨rfl,diff⟩
  have align : i=j := by
    by_contra ij
    exact avoid rfl (Erdos64MixedPieces.dyad_paths f edges _ _ ne 4
      (by simp [shape,wing,ij,ClosingDyad.cost]))
  have opp : z=(!w) := by cases z <;> cases w <;> simp_all
  subst z;subst j
  exact .inr ⟨w,i,rfl,adj⟩

private theorem dyad_exits [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (f : Node ↪ V) (edges : ∀ a b,Edge a b → G.Adj (f a) (f b)) :
    (∃ v,G.Adj (f mid) v ∧ v∉Set.range f) ∧
    ∃ p : Port,p≠none ∧ ∃ v,G.Adj (f (port p)) v ∧ v∉Set.range f := by
  constructor
  · rcases dyad_spare cubic no4 f edges none with h|⟨_,_,eq,_⟩
    · exact h
    · cases eq
  · by_contra missing
    have chord (b : Bool) : G.Adj (f (side false b)) (f (side true b)) := by
      rcases dyad_spare cubic no4 f edges (some (false,b)) with h|⟨w,j,eq,adj⟩
      · exact (missing ⟨_,by simp,h⟩).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact adj
    have limb (w : Bool) : G.Adj (f (side w false)) (f (side w true)) :=
      edges _ _ (show Edge _ _ from ⟨rfl,by decide⟩)
    exact no4 (Erdos64HexagonFactor.cycle_of_ring G
      [f (side false false),f (side false true),f (side true true),f (side true false)]
      (by simp) (by simp) (by simp [limb false,chord true,(limb true).symm])
      (by simpa using (chord false).symm))

theorem Layout.dyad_turn [Fintype V] [DecidableRel G.Adj] (L : Layout Q G)
    (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) {q} (kind : ¬(L.tile q).isPent)
    (i : Fin 5) : ∃ j,Regular (numbering i) (numbering j) ∧ L.dest q j≠q := by
  have choose : ∃ j,Regular (numbering i) (numbering j) ∧
      ∃ v,G.Adj (L.loc (q,j)) v ∧ v∉(L.tile q).carrier := by
    change ∃ j,Regular (numbering i) (numbering j) ∧
      ∃ v,G.Adj ((L.tile q).point j) v ∧ v∉(L.tile q).carrier
    cases h : L.tile q with
    | pent c iso => rw [h] at kind;exact (kind trivial).elim
    | theta f edges =>
      obtain ⟨central,p,hp,free⟩ := dyad_exits cubic no4 f edges
      by_cases mid : numbering i=none
      · exact ⟨numbering.symm p,Or.inl ⟨mid,by simpa using hp⟩,
          by change ∃ v,G.Adj (f (port (numbering (numbering.symm p)))) v ∧ v∉Set.range f;simpa using free⟩
      · exact ⟨0,Or.inr ⟨rfl,mid⟩,central⟩
  obtain ⟨j,reg,v,hv,out⟩ := choose
  obtain ⟨w,wire,_⟩ := L.wire_of_outside cubic hv out
  refine ⟨j,reg,?_⟩
  change (L.mate (q,j)).1≠q
  rw [L.mate_of_wire cubic wire];exact wire.1.symm

end Erdos64MixedNetwork
