import Erdos64RbbMarks

/-! Disjointness for exceptional rings through different regular theta pieces. -/
namespace Erdos64LongDisjoint
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64MixedTriangleContact Erdos64DyadFactor Erdos64MixedSpectrum Erdos64SingleSplice
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def body (L : Layout Q G) (s : Set Q) : Set V := {v | ∃ q∈s,v∈(L.tile q).carrier}

theorem body_disjoint {s t : Set Q} (h : Disjoint s t) : Disjoint (body L s) (body L t) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨q,hq,p⟩ ⟨r,hr,u⟩
  have ne : q≠r := fun e => Set.disjoint_left.mp h hq (e ▸ hr)
  exact Set.disjoint_left.mp (L.apart _ _ ne) p u

theorem body_tile {s : Set Q} {q : Q} (h : q∉s) : Disjoint (body L s) (L.tile q).carrier := by
  apply Set.disjoint_left.mpr
  rintro v ⟨r,hr,p⟩ u
  exact Set.disjoint_left.mp (L.apart r q (fun e => h (e ▸ hr))) p u

/-- An open arc includes its wires at the two endpoint pentagons. Its interior
consists of one regular theta piece and at most two adjacent pentagon turns. -/
structure Arc (L : Layout Q G) (x y : Q) where
  n : ℕ
  lower : 1 ≤ n
  upper : n ≤ 3
  inside : Set Q
  freshX : x∉inside
  freshY : y∉inside
  s : Fin 5
  t : Fin 5
  enter : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (x,s) q
  leave : ∃ q : Q × Fin 5,q.1∈inside ∧ L.Wired (y,t) q
  route : ∀ k,Attain (n-1) 0 1 k →
    Outside G (body L inside) ((L.tile x).point s) ((L.tile y).point t) k

def Arc.flip {x y : Q} (A : Arc L x y) : Arc L y x :=
  ⟨A.n,A.lower,A.upper,A.inside,A.freshY,A.freshX,A.t,A.s,A.leave,A.enter,fun k h => (A.route k h).symm⟩

/-- The two independent unit choices from the theta pieces fill the gaps
between successive multiples of three. -/
theorem arc_lengths {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (low : 2*(n+m)+2 ≤ k) (high : k ≤ 5*(n+m)+4) :
    ∃ r s, Attain (n-1) 0 1 r ∧ Attain (m-1) 0 1 s ∧ r+s=k := by
  let z := k-(2*(n+m)+2)
  let a := min n (z/3)
  let b := z/3-a
  let u := min 1 (z%3)
  let v := z%3-u
  refine ⟨lo (n-1) 0 1+3*a+u,lo (m-1) 0 1+3*b+v,⟨a,?_,u,?_,rfl⟩,⟨b,?_,v,?_,rfl⟩,?_⟩
  all_goals dsimp [a,b,u,v,z,lo];omega

/-- Join two internally disjoint dyad arcs at both endpoint pentagons. -/
theorem two_arcs [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    {x y : Q} (ne : x≠y) (px : (L.tile x).isPent) (py : (L.tile y).isPent)
    (A B : Arc L x y) (apart : Disjoint A.inside B.inside) : cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  have different {q : Q} {a b : Fin 5} (u : ∃ r : Q×Fin 5,r.1∈A.inside ∧ L.Wired (q,a) r)
      (v : ∃ r : Q×Fin 5,r.1∈B.inside ∧ L.Wired (q,b) r) : a≠b := by
    rintro rfl;obtain ⟨r,hr,wr⟩ := u;obtain ⟨s,hs,ws⟩ := v
    obtain rfl := L.wired_unique cubic wr ws;exact Set.disjoint_left.mp apart hr hs
  have short {q : Q} (p : (L.tile q).isPent) {i j : Fin 5} (h : i≠j) :
      ∃ k,2 ≤ k ∧ k ≤ 3 ∧ (L.tile q).Path i j k := by
    by_cases close : j-i=1 ∨ j-i=4
    · exact ⟨2,by decide,by decide,(L.tile q).pent_paths p h (by rw [pentKind,if_pos close];exact .inl rfl)⟩
    · exact ⟨3,by decide,by decide,(L.tile q).pent_paths p h (by rw [pentKind,if_neg close];exact .inl rfl)⟩
  obtain ⟨u,ul,uh,xp⟩ := short px (Ne.symm (different A.enter B.enter))
  obtain ⟨v,vl,vh,yp⟩ := short py (different A.leave B.leave)
  have get {N : ℕ} (lo' : 2*(A.n+B.n)+2+u+v ≤ N) (hi' : N ≤ 5*(A.n+B.n)+4+u+v) : cycleGraph N ⊑ G := by
    obtain ⟨r,s,ar,bs,sum⟩ := arc_lengths (k:=N-u-v) A.lower B.lower (by omega) (by omega)
    have h := splice (A.route r ar) (B.route s bs).symm yp xp (body_disjoint apart)
      (body_tile A.freshY) (body_tile A.freshX) (body_tile B.freshY) (body_tile B.freshX)
      (L.apart y x ne.symm) (by omega)
    rwa [show r+s+v+u=N by omega] at h
  have := A.lower;have := A.upper;have := B.lower;have := B.upper
  by_cases small : A.n+B.n ≤ 4
  · exact .inl (get (by omega) (by omega))
  · exact .inr (get (by omega) (by omega))

/-- The orientation starts at the regular theta piece. -/
structure Based (L : Layout Q G) where
  q : Fin 5 ↪ Q
  a : Fin 5 → Fin 5
  b : Fin 5 → Fin 5
  ne : ∀ i,a i≠b i
  wire : ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1))
  dyad : ¬(L.tile (q 0)).isPent
  reg : Regular (numbering (a 0)) (numbering (b 0))
  pent : ∀ i,i≠0 → (L.tile (q i)).isPent
  near : ∀ i,i≠0 → pentKind (a i) (b i)=.adjacent

namespace Based
variable (F : Based L)

def passage : Passage L := {
  m:=4, q:=F.q, en:=F.a, ex':=F.b, ne:=F.ne, wire:=F.wire
  regular:=fun i h => by by_cases z : i=0;subst i;exact F.reg;exact (h (F.pent i z)).elim }

theorem turn (i : Fin 5) : F.passage.turn i=if i=0 then .central else .adjacent := by
  by_cases e : i=0
  · subst i;change (L.tile (F.q 0)).turn _ _=_;simp [Tile.turn,F.dyad]
  · change (L.tile (F.q i)).turn _ _=_;simp only [Tile.turn,if_pos (F.pent i e),if_neg e];exact F.near i e

theorem pattern : F.passage.pattern 4 0 1 := by
  have eq : F.passage.turn=(![.central,.adjacent,.adjacent,.adjacent,.adjacent] : Fin 5 → Turn) := by
    apply funext;intro i
    change Fin 5 at i
    exact (F.turn i).trans ((by decide : ∀ i : Fin 5,(if i=0 then Turn.central else .adjacent)=
      ![.central,.adjacent,.adjacent,.adjacent,.adjacent] i) i)
  unfold Passage.pattern;rw [eq]
  let f : Fin 5 → Turn := ![.central,.adjacent,.adjacent,.adjacent,.adjacent]
  exact (by decide : count f .adjacent=4 ∧ count f .distant=0 ∧ count f .central=1)

theorem second [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3) (no32 : ¬cycleGraph 32 ⊑ G)
    (Z : Based L) {i j : Fin 5} (oi : i≠0) (oj : j≠0) (touch : F.q i=Z.q j) :
    ∃ u v,F.q u=Z.q v ∧ u≠i := by
  by_contra! h
  let A := startAt F.passage i;let B := startAt Z.passage j
  have a0 : A.turn 0=.adjacent := by
    change F.passage.turn (i+(0:Fin 5))=_;rw [add_zero,F.turn,if_neg oi]
  have b0 : B.turn 0=.adjacent := by
    change Z.passage.turn (j+(0:Fin 5))=_;rw [add_zero,Z.turn,if_neg oj]
  apply no32 (shared_ordinary_forces_32 A B cubic (.inr (start_pattern _ _ F.pattern))
    (.inr (start_pattern _ _ Z.pattern)) a0 b0 (by change F.q (i+0)=Z.q (j+0);simpa using touch) ?_)
  intro u v e
  change Fin 4 at u v
  have eq := h (i+u.succ) (j+v.succ) e
  exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact eq))

/-- The arc from the later marked pentagon to the earlier one through the
theta piece. Its other pentagons lie strictly outside the marked interval. -/
theorem arc (l r : Fin 5) (lr : l < r) (lp : l≠0) :
    ∃ A : Arc L (F.q r) (F.q l), ∀ q∈A.inside,∃ i : Fin 5,(i < l ∨ r < i) ∧ F.q i=q := by
  classical
  let n := 4+l.val-r.val
  have lu : 1 ≤ l.val := by by_contra! h;exact lp (Fin.ext (by omega))
  have rr := r.isLt;have ll := l.isLt
  have lt : l.val < r.val := lr
  have nl : 1 ≤ n := by dsimp [n];omega
  have nu : n ≤ 3 := by dsimp [n];omega
  let _ : NeZero n := ⟨by omega⟩
  let idx (i : Fin n) : Fin 5 := ⟨(r.val+i.val+1)%5,by omega⟩
  let tail : Fin n := ⟨n-1,by omega⟩
  have inj : Injective idx := by
    intro i j eq;have e := congrArg Fin.val eq
    change (r.val+i.val+1)%5=(r.val+j.val+1)%5 at e
    apply Fin.ext;have := i.isLt;have := j.isLt;omega
  have interval (i : Fin n) : idx i < l ∨ r < idx i := by
    change (r.val+i.val+1)%5 < l.val ∨ r.val < (r.val+i.val+1)%5
    have := i.isLt;dsimp [n] at this;omega
  have first : r+1=idx 0 := by apply Fin.ext;simp [idx,Fin.val_add]
  have last : idx tail+1=l := by
    apply Fin.ext;change ((r.val+(n-1)+1)%5+1)%5=l.val;dsimp [n];omega
  have next (i : Fin n) (h : i.val+1 < n) : idx i+1=idx (i+1) := by
    apply Fin.ext
    have nbig : 1 < n := by omega
    have one : (1 : Fin n).val=1 := Nat.mod_eq_of_lt nbig
    simp only [idx,Fin.val_add,Fin.val_one,one]
    rw [Nat.mod_eq_of_lt h];omega
  let q (i : Fin n) := F.q (idx i)
  let inside := Set.range q
  have avoid (i : Fin n) : q i≠F.q l ∧ q i≠F.q r := by
    have outside := interval i
    exact ⟨F.q.injective.ne (by rcases outside with h|h <;> omega),
      F.q.injective.ne (by rcases outside with h|h <;> omega)⟩
  have fwire := F.wire r;rw [first] at fwire
  have lwire := F.wire (idx tail);rw [last] at lwire
  let A (i : Fin n) := (L.tile (q i)).carrier
  let entry (i : Fin n) := (L.tile (q i)).point (F.a (idx i))
  let exit' (i : Fin n) := (L.tile (q i)).point (F.b (idx i))
  have union : body L inside=⋃ i,A i := by
    ext z;constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩;exact Set.mem_iUnion.mpr ⟨i,h⟩
    · rintro hz;obtain ⟨i,h⟩ := Set.mem_iUnion.mp hz;exact ⟨q i,⟨i,rfl⟩,h⟩
  have paths (k : ℕ) (att : Attain (n-1) 0 1 k) :
      Outside G (body L inside) ((L.tile (F.q r)).point (F.b r)) ((L.tile (F.q l)).point (F.a l)) k := by
    let t (i : Fin n) := F.passage.turn (idx i)
    let c : Fin n := ⟨4-r.val,by dsimp [n];omega⟩
    have ic : idx c=0 := by apply Fin.ext;change (r.val+(4-r.val)+1)%5=0;omega
    have one : count t .central=1 := by
      apply Finset.card_eq_one.mpr;refine ⟨c,?_⟩
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,t,F.turn]
      by_cases eq : idx i=0
      · simp [inj (eq.trans ic.symm),ic]
      · have d : i≠c := fun a => eq (a ▸ ic)
        simp [eq,d]
    have zero : count t .distant=0 := by
      simp only [count,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro i _;change F.passage.turn (idx i)≠.distant;rw [F.turn];split <;> decide
    have size := Erdos64MixedCount.total t
    have na : count t .adjacent=n-1 := by omega
    obtain ⟨weights',cost,sum⟩ := weights t (n:=k) (by rwa [na,zero,one])
    have block (i : Fin n) : InPiece G (A i) (entry i) (exit' i) (weights' i) :=
      (L.tile (q i)).turn_path (F.ne _) (F.passage.regular _) (cost i)
    have dis (i j : Fin n) (ij : i≠j) : Disjoint (A i) (A j) := L.apart _ _ (F.q.injective.ne (inj.ne ij))
    have links (i : Fin n) (h : i.val+1 < n) : G.Adj (exit' i) (entry (i+1)) := by
      have u := F.wire (idx i);rw [next i h] at u;exact u.2
    refine ⟨entry 0,exit' tail,fwire.2,?_,lwire.2⟩
    rw [union,←sum];exact path_blocks A entry exit' weights' block dis links
  refine ⟨⟨n,nl,nu,inside,?_,?_,F.b r,F.a l,?_,?_,paths⟩,?_⟩
  · rintro ⟨i,e⟩;exact (avoid i).2 e
  · rintro ⟨i,e⟩;exact (avoid i).1 e
  · exact ⟨_,⟨0,rfl⟩,fwire⟩
  · exact ⟨_,⟨tail,rfl⟩,L.wired_symm lwire⟩
  · rintro _ ⟨i,rfl⟩;exact ⟨idx i,interval i,rfl⟩

/-- The vertex sets of exceptional four-pentagon rings with different theta
pieces are disjoint, already under just the 16- and 32-cycle exclusions. -/
theorem disjoint [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G) (Z : Based L) (different : F.q 0≠Z.q 0) :
    Disjoint (Set.range F.q) (Set.range Z.q) := by
  classical
  have off (A B : Based L) (ab : A.q 0≠B.q 0) (i : Fin 5) : A.q 0≠B.q i := by
    intro e;by_cases z : i=0
    · exact ab (z ▸ e)
    · exact A.dyad (e ▸ B.pent i z)
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  have oi : i≠0 := fun e => off F Z different j (e ▸ hj.symm)
  have oj : j≠0 := fun e => off Z F different.symm i (e ▸ hj)
  obtain ⟨u,v,uv,ui⟩ := F.second cubic no32 Z oi oj hj.symm
  let S := Finset.univ.filter (fun t : Fin 5 => F.q t∈Set.range Z.q)
  have mem (t : Fin 5) : t∈S ↔ F.q t∈Set.range Z.q := by simp [S]
  have im := (mem i).mpr ⟨j,hj⟩;have um := (mem u).mpr ⟨v,uv.symm⟩
  have nn : S.Nonempty := ⟨i,im⟩
  let l := S.min' nn;let r := S.max' nn
  have lm : l∈S := S.min'_mem nn;have rm : r∈S := S.max'_mem nn
  have bound (z : Fin 5) (hz : z∈S) : l ≤ z ∧ z ≤ r := ⟨S.min'_le z hz,S.le_max' z hz⟩
  have lr : l < r := by have := bound i im;have := bound u um;exact lt_of_le_of_ne (bound l lm).2 (by intro eq;exact ui (by omega))
  obtain ⟨s,sl⟩ := (mem l).mp lm;obtain ⟨t,tr⟩ := (mem r).mp rm
  have lp : l≠0 := fun e => off F Z different s (e ▸ sl.symm)
  have rp : r≠0 := fun e => off F Z different t (e ▸ tr.symm)
  have sp : s≠0 := fun e => off Z F different.symm l (e ▸ sl)
  have tp : t≠0 := fun e => off Z F different.symm r (e ▸ tr)
  have st : s≠t := fun e => lr.ne (F.q.injective (sl.symm.trans ((congrArg Z.q e).trans tr)))
  obtain ⟨A,rangeA⟩ := F.arc l r lr lp
  have exclude (q : Q) (h : q∈A.inside) : q∉Set.range Z.q := by
    obtain ⟨k,bk,rfl⟩ := rangeA q h
    intro e;have b := bound k ((mem k).mpr e);omega
  have use {g h : Q} (B : Arc L g h) (g' : g=F.q r) (h' : h=F.q l) (rangeB : B.inside⊆Set.range Z.q) : False := by
    subst g;subst h
    have sep : Disjoint A.inside B.inside := Set.disjoint_left.mpr (fun z hz h' => exclude z hz (rangeB h'))
    exact (two_arcs cubic (F.q.injective.ne lr.ne.symm) (F.pent r rp) (F.pent l lp) A B sep).elim no16 no32
  rcases lt_or_gt_of_ne st with less|less
  · obtain ⟨B,h⟩ := Z.arc s t less sp
    apply use B tr sl
    intro q hq;obtain ⟨k,_,e⟩ := h q hq;exact ⟨_,e⟩
  · obtain ⟨B,h⟩ := Z.arc t s less tp
    apply use B.flip tr sl
    intro q hq;obtain ⟨k,_,e⟩ := h q hq;exact ⟨_,e⟩

end Based
/-- Rotate to the unique theta piece. The set of piece labels is preserved. -/
theorem present (W : Passage L) (pattern : W.pattern 4 0 1) :
    ∃ F : Based L,Set.range F.q=Set.range W.q := by
  obtain ⟨m,q,a,b,ne,wire,reg⟩ := W
  let W : Passage L := ⟨m,q,a,b,ne,wire,reg⟩
  change W.pattern 4 0 1 at pattern
  have size := Erdos64MixedCount.total W.turn
  rw [pattern.1,pattern.2.1,pattern.2.2] at size
  change 4+0+1=m+1 at size
  obtain rfl : m=4 := by omega
  obtain ⟨k,single⟩ := Finset.card_eq_one.mp pattern.2.2
  change Fin 5 at k
  have mid (i : Fin 5) : W.turn i=.central ↔ i=k := by simpa using Finset.ext_iff.mp single i
  have noB : ∀ i,W.turn i≠.distant := by simpa [count] using pattern.2.1
  have pent (i : Fin 5) : (L.tile (q i)).isPent ↔ i≠k :=
    ((L.tile _).turn_pent (a i) (b i)).symm.trans (not_congr (mid i))
  have p (i : Fin 5) (ne : i≠0) : (L.tile (q (k+i))).isPent :=
    (pent _).mpr (fun e => ne (add_left_cancel (show k+i=k+0 by rw [add_zero];exact e)))
  let C : Based L := {
    q := ⟨fun i => q (k+i),fun _ _ h => add_left_cancel (q.injective h)⟩
    a := fun i => a (k+i), b := fun i => b (k+i), ne := fun _ => ne _
    wire := fun i => by
      change L.Wired (q (k+i),b (k+i)) (q (k+(i+1)),a (k+(i+1)))
      simpa only [add_assoc] using wire (k+i)
    dyad := by change ¬(L.tile (q (k+0))).isPent;rw [add_zero];exact fun h => (pent k).mp h rfl
    reg := by
      change Regular (numbering (a (k+0))) (numbering (b (k+0)))
      rw [add_zero];exact reg k (fun h => (pent k).mp h rfl)
    pent := p
    near := by
      intro i neq
      have h := noB (k+i)
      change (L.tile (q (k+i))).turn (a (k+i)) (b (k+i))≠.distant at h
      rw [Tile.turn,if_pos (p _ neq)] at h
      unfold pentKind at h ⊢;split <;> simp_all }
  refine ⟨C,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩;exact ⟨k+i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i-k,congrArg q (show k+(i-k)=i by abel)⟩

/-- Two arbitrary cyclic listings of RAAAA rings with distinct theta pieces
have disjoint supports in the piece layout. -/
theorem different_thetas [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G) (W Z : Passage L)
    (ww : W.pattern 4 0 1) (zz : Z.pattern 4 0 1)
    (different : ∀ i j,¬(L.tile (W.q i)).isPent → ¬(L.tile (Z.q j)).isPent → W.q i≠Z.q j) :
    Disjoint (Set.range W.q) (Set.range Z.q) := by
  obtain ⟨A,aw⟩ := present W ww;obtain ⟨B,bz⟩ := present Z zz
  have w : A.q 0∈Set.range W.q := aw ▸ Set.mem_range_self 0
  have z : B.q 0∈Set.range Z.q := bz ▸ Set.mem_range_self 0
  obtain ⟨i,ei⟩ := w;obtain ⟨j,ej⟩ := z
  have ne := different i j (ei ▸ A.dyad) (ej ▸ B.dyad)
  rw [ei,ej] at ne
  rw [←aw,←bz];exact A.disjoint cubic no16 no32 B ne

end Erdos64LongDisjoint
