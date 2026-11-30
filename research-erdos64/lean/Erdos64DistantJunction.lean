import Erdos64OrdinaryJunction

/-! Four-vertex splices at a common pentagon with at least one distant turn. -/
namespace Erdos64SingleSplice
open SimpleGraph Function Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum Erdos64ResetWalk
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

private def NextTo (i j : Fin 5) := j=i+1 ∨ i=j+1
private theorem flip {i j : Fin 5} (h : NextTo i j) : NextTo j i := h.symm

private theorem nonneighbors {i j : Fin 5} (ne : j≠i) (far : ¬NextTo i j) : j=i+2 ∨ j=i+3 := by
  have eq : j=i+(j-i) := by abel
  generalize j-i=t at eq
  have steps : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases steps with rfl|rfl|rfl|rfl|rfl
  · simp_all
  · exact (far (.inl eq)).elim
  · exact .inl eq
  · exact .inr eq
  · exact (far (.inr (by rw [eq,add_assoc];simp))).elim

/-- The nonneighbors of a pentagon vertex, other than the vertex itself,
form an adjacent pair. -/
private theorem opposite_pair {i a b : Fin 5} (ai : a≠i) (bi : b≠i) (ab : a≠b)
    (na : ¬NextTo i a) (nb : ¬NextTo i b) : NextTo a b := by
  rcases nonneighbors ai na with rfl|rfl <;> rcases nonneighbors bi nb with rfl|rfl
  · exact (ab rfl).elim
  · exact .inl (by rw [add_assoc];rfl)
  · exact .inr (by rw [add_assoc];rfl)
  · exact (ab rfl).elim

private theorem distant_far {i j : Fin 5} (d : pentKind i j=.distant) : ¬NextTo i j := by
  rintro (rfl|rfl)
  · simp [pentKind] at d
  · simp [pentKind,show -(1:Fin 5)=4 by decide] at d

/-- For a distant pair and any two remaining ports, the bipartite graph
of adjacent pairs has a perfect matching. Each of the four ports has a
neighbor on the other side. -/
private theorem match_distant {a b c d : Fin 5} (ab : a≠b) (cd : c≠d)
    (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) (far : ¬NextTo a b) :
    (NextTo b c ∧ NextTo d a) ∨ (NextTo b d ∧ NextTo c a) := by
  have right (x : Fin 5) (xa : x≠a) (xb : x≠b) : NextTo x a ∨ NextTo x b := by
    by_contra! h;exact far (opposite_pair xa.symm xb.symm ab h.1 h.2)
  have left (i j : Fin 5) (ji : j≠i) (nj : ¬NextTo i j) (ci : c≠i) (di : d≠i)
      (cj : c≠j) (dj : d≠j) : NextTo i c ∨ NextTo i d := by
    by_contra! miss
    have jn := nonneighbors ji nj;have cn := nonneighbors ci miss.1;have dn := nonneighbors di miss.2
    rcases jn with h|h <;> rcases cn with h'|h' <;> rcases dn with h''|h'' <;> grind
  have ac := left a b ab.symm far ca da cb db
  have bc := left b a ab (fun h => far (flip h)) cb db ca da
  have c' := right c ca cb;have d' := right d da db
  by_cases e : NextTo b c
  · by_cases f : NextTo d a
    · exact .inl ⟨e,f⟩
    · exact .inr ⟨flip (d'.resolve_left f),flip (ac.resolve_right (fun v => f (flip v)))⟩
  · exact .inr ⟨bc.resolve_left e,c'.resolve_right (fun h => e (flip h))⟩

private theorem two_vertices {x y : V} (e : G.Adj x y) : InPiece G {x,y} x y 2 := by
  refine ⟨[x,y],rfl,by simp [e.ne],by simp [e],rfl,rfl,?_⟩;simp

private theorem cross_four_edges {S T : Set V} {a b c d : V} {n r : ℕ}
    (p : Outside G S a b n) (q : Outside G T c d r)
    (bc : G.Adj b c) (da : G.Adj d a) (st : Disjoint S T)
    (sf : Disjoint S {a,b,c,d}) (tf : Disjoint T {a,b,c,d})
    (ab : a≠b) (cd : c≠d) (ca : c≠a) (db : d≠b) : cycleGraph (n+r+4) ⊑ G := by
  have incJ : ({b,c} : Set V)⊆{a,b,c,d} := by rintro x (rfl|rfl) <;> simp
  have incK : ({d,a} : Set V)⊆{a,b,c,d} := by rintro x (rfl|rfl) <;> simp
  have apart : Disjoint ({b,c} : Set V) {d,a} := by
    apply Set.disjoint_left.mpr;rintro x (rfl|rfl) (e|e)
    exacts [db e.symm,ab e.symm,cd e,ca e]
  exact splice (s:=2) (t:=2) p q (two_vertices bc) (two_vertices da) st
    (sf.mono_right incJ) (sf.mono_right incK) (tf.mono_right incJ) (tf.mono_right incK) apart (by omega)

/-- A distant original pair makes the crossing that uses four vertices
available for any positions of the other two ports. -/
theorem distant_cross {S T : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b c d : Fin 5} (far : pentKind a b=.distant ∨ pentKind c d=.distant)
    (ab : a≠b) (cd : c≠d) (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) {n r : ℕ}
    (p : Outside G S (f a) (f b) n) (q : Outside G T (f c) (f d) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+4) ⊑ G := by
  have edge {i j : Fin 5} (h : NextTo i j) : G.Adj (f i) (f j) := by
    rcases h with rfl|rfl;exacts [edges i,(edges j).symm]
  have cross : (NextTo b c ∧ NextTo d a) ∨ (NextTo b d ∧ NextTo c a) := by
    rcases far with far|far
    · exact match_distant ab cd ca cb da db (distant_far far)
    · rcases match_distant cd ab ca.symm da.symm cb.symm db.symm (distant_far far) with h|h
      exacts [.inl ⟨h.2,h.1⟩,.inr ⟨flip h.1,flip h.2⟩]
  have subset (u v w z : Fin 5) : ({f u,f v,f w,f z} : Set V)⊆Set.range f := by
    rintro x (rfl|rfl|rfl|rfl);exacts [⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨z,rfl⟩]
  rcases cross with ⟨h,k⟩|⟨h,k⟩
  · exact cross_four_edges p q (edge h) (edge k) st (sf.mono_right (subset _ _ _ _))
      (tf.mono_right (subset _ _ _ _)) (f.injective.ne ab) (f.injective.ne cd) (f.injective.ne ca) (f.injective.ne db)
  · exact cross_four_edges p q.symm (edge h) (edge k) st (sf.mono_right (subset _ _ _ _))
      (tf.mono_right (subset _ _ _ _)) (f.injective.ne ab) (f.injective.ne cd.symm) (f.injective.ne da) (f.injective.ne cb)

/-- Contributions outside the selected first tile of a passage. -/
abbrev TailCost (W : Passage L) (n : ℕ) :=
  let t := fun i : Fin W.m => W.turn i.succ
  Attain (count t .adjacent) (count t .distant) (count t .central) n

private theorem cut_counts (W : Passage L) {a b d : ℕ} (h : W.pattern a b d) {g : Turn} (e : W.turn 0=g) :
    let t := fun i : Fin W.m => W.turn i.succ
    count t .adjacent=a-(if g=.adjacent then 1 else 0) ∧
    count t .distant=b-(if g=.distant then 1 else 0) ∧
    count t .central=d-(if g=.central then 1 else 0) := by
  let t := fun i : Fin W.m => W.turn i.succ
  have eq : W.turn=Fin.cons g t := funext (fun i => Fin.cases e (fun _ => rfl) i)
  obtain ⟨ca,cb,cd⟩ := h
  rw [eq,Erdos64MixedNetwork.count_cons] at ca cb cd
  dsimp only;change count t _=_ ∧ count t _=_ ∧ count t _=_
  omega

theorem tail_realizes (W : Passage L) {a b d k : ℕ} (h : W.pattern a b d) {g : Turn} (e : W.turn 0=g)
    (ok : Fits (a-(if g=.adjacent then 1 else 0)) (b-(if g=.distant then 1 else 0))
      (d-(if g=.central then 1 else 0)) k) : TailCost W k := by
  obtain ⟨x,y,z⟩ := cut_counts W h e;unfold TailCost;dsimp only;rw [x,y,z];exact realize ok

/-- The four-vertex crossing lifts to the original graph from any ordinary
or distant turn on the other passage. -/
theorem distant_splice_of_costs [Fintype V] [DecidableRel G.Adj]
    (W Z : Passage L) (cubic : ∀ x,G.degree x=3) {n r : ℕ} (wm : 1≤W.m) (zm : 1≤Z.m)
    (far : W.turn 0=.distant ∨ Z.turn 0=.distant)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ)
    (wn : TailCost W n) (zr : TailCost Z r) : cycleGraph (n+r+4) ⊑ G := by
  have isPent (A : Passage L) (h : A.turn 0=.distant) := ((L.tile _).turn_pent (A.en 0) (A.ex' 0)).mp
    (show A.turn 0≠.central from fun e => by rw [h] at e;cases e)
  have p : (L.tile (W.q 0)).isPent := far.elim (isPent W) (fun h => same ▸ isPent Z h)
  have pz : (L.tile (Z.q 0)).isPent := same ▸ p
  have phys : pentKind (W.en 0) (W.ex' 0)=.distant ∨ pentKind (Z.en 0) (Z.ex' 0)=.distant := by
    simpa [Passage.turn,Tile.turn,p,pz] using far
  have edges (i) : G.Adj ((L.tile (W.q 0)).point i) ((L.tile (W.q 0)).point (i+1)) := by
    cases h : L.tile (W.q 0) with
    | pent c iso => exact c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))
    | theta f e => rw [h] at p;exact p.elim
  have diff (k u : Fin 5) (kZ : k=Z.en 0 ∨ k=Z.ex' 0) (uW : u=W.en 0 ∨ u=W.ex' 0) : k≠u := by
    rintro rfl
    obtain ⟨i,a⟩ := gate_neighbor W cubic wm k uW
    obtain ⟨j,b⟩ := gate_neighbor Z cubic zm k kZ
    rw [←same] at b;exact apart i j (a.symm.trans b)
  have q := (cut Z zm r zr).symm
  have tf := exterior_disjoint_gate Z
  rw [←same] at q tf
  exact distant_cross _ edges phys (W.ne 0) (Z.ne 0) (diff _ _ (.inl rfl) (.inl rfl))
    (diff _ _ (.inl rfl) (.inr rfl)) (diff _ _ (.inr rfl) (.inl rfl)) (diff _ _ (.inr rfl) (.inr rfl))
    (cut W wm n wn).symm q (exteriors_disjoint W Z apart) (exterior_disjoint_gate W) tf

/-- An RBB triangle sharing a single pentagon with any of the four exceptional
rings forces a sixteen- or thirty-two-cycle. The index zero is the shared pentagon. -/
theorem rbb_singleton [Fintype V] [DecidableRel G.Adj] (W Z : Passage L) (cubic : ∀ x,G.degree x=3)
    (bb : W.pattern 0 2 1) (pent : (L.tile (W.q 0)).isPent) (other : Erdos64PentagonMatching.Exceptional Z)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  have noncentral (A : Passage L) (h : (L.tile (A.q 0)).isPent) : A.turn 0≠.central :=
    ((L.tile _).turn_pent _ _).mpr h
  have nonzero (A : Passage L) (t : Turn) (h : count A.turn t=0) : A.turn 0≠t := by
    have no : ∀ i,A.turn i≠t := by simpa [count] using h
    exact no 0
  have wf : W.turn 0=.distant := by
    have n := noncentral W pent;have na := nonzero W .adjacent bb.1
    cases e : W.turn 0 <;> simp_all
  have nz := noncentral Z (same ▸ pent)
  have enough (A : Passage L) {a b d : ℕ} (h : A.pattern a b d) (big : 2≤a+b+d) : 1≤A.m := by
    have size := Erdos64MixedCount.total A.turn
    obtain ⟨x,y,z⟩ := h;omega
  have use {n r : ℕ} (hm : 1≤Z.m) (u : TailCost W n) (v : TailCost Z r) :=
    distant_splice_of_costs W Z cubic (enough W bb (by decide)) hm (.inl wf) same apart u v
  have w6 : TailCost W 6 := tail_realizes W bb wf (by unfold Fits lo hi;decide)
  have w8 : TailCost W 8 := tail_realizes W bb wf (by unfold Fits lo hi;decide)
  have w9 : TailCost W 9 := tail_realizes W bb wf (by unfold Fits lo hi;decide)
  rcases other with s|s|s|s
  · have no := nonzero Z .adjacent s.1
    have g : Z.turn 0=.distant := by cases e : Z.turn 0 <;> simp_all
    exact .inl (use (enough Z s (by decide)) w6 (tail_realizes (k:=6) Z s g (by unfold Fits lo hi;decide)))
  · have no := nonzero Z .distant s.2.1
    have g : Z.turn 0=.adjacent := by cases e : Z.turn 0 <;> simp_all
    exact .inr (use (enough Z s (by decide)) w9 (tail_realizes (k:=19) Z s g (by unfold Fits lo hi;decide)))
  · have no := nonzero Z .distant s.2.1
    have g : Z.turn 0=.adjacent := by cases e : Z.turn 0 <;> simp_all
    exact .inl (use (enough Z s (by decide)) w8 (tail_realizes (k:=4) Z s g (by unfold Fits lo hi;decide)))
  · cases e : Z.turn 0 with
    | adjacent => exact .inr (use (enough Z s (by decide)) w9 (tail_realizes (k:=19) Z s e (by unfold Fits lo hi;decide)))
    | distant => exact .inr (use (enough Z s (by decide)) w8 (tail_realizes (k:=20) Z s e (by unfold Fits lo hi;decide)))
    | central => exact (nz e).elim

end Erdos64SingleSplice
