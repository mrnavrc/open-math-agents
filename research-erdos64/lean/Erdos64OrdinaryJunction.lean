import Erdos64CutRing

/-! A single shared ordinary pentagon can be spliced for any labeling or orientation. -/
namespace Erdos64SingleSplice
open SimpleGraph Function Erdos64MixedSpectrum Erdos64MixedPieces Erdos64MixedRings Erdos64MixedNetwork Erdos64ResetWalk
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def SamePair {X : Type*} (a b x y : X) := a=x ∧ b=y ∨ a=y ∧ b=x

private theorem shift3 (a x : Fin 5) (p : x≠a) (q : x≠a+1) :
    x=a+2 ∨ x=a+3 ∨ x=a+4 := by
  have e : x=a+(x-a) := by abel
  generalize h : x-a=k at e
  fin_cases k <;> simp_all

/-- In the four vertices left by omitting one point of a pentagon there is a
unique perfect matching of adjacent ports. Normalize the first pair to a,a+1. -/
private theorem other_edge (a k l : Fin 5) (ak : k≠a) (al : l≠a) (bk : k≠a+1) (bl : l≠a+1)
    (kl : k≠l) (near : pentKind k l=.adjacent) :
    SamePair k l (a+2) (a+3) ∨ SamePair k l (a+3) (a+4) := by
  rcases shift3 a k ak bk with rfl|rfl|rfl <;> rcases shift3 a l al bl with rfl|rfl|rfl <;>
    simp_all [SamePair,pentKind,add_sub_add_left_eq_sub]

private def frame (a : Fin 5) (forward : Bool) : Fin 5 ↪ Fin 5 where
  toFun i := if forward then a+i else a-i
  inj' := by cases forward <;> intro x y h <;> simp_all

private theorem frame_step (f : Fin 5 ↪ V) (edge : ∀ i,G.Adj (f i) (f (i+1)))
    (a : Fin 5) (fw : Bool) (i : Fin 5) :
    G.Adj ((frame a fw).trans f i) ((frame a fw).trans f (i+1)) := by
  cases fw
  · change G.Adj (f (a-i)) (f (a-(i+1)))
    have h := (edge (a-(i+1))).symm
    rwa [show a-(i+1)+1=a-i by abel] at h
  · change G.Adj (f (a+i)) (f (a+(i+1)))
    simpa [add_assoc] using edge (a+i)

private theorem Outside.ordered {S : Set V} (f : Fin 5 ↪ V) {a b u v : Fin 5} {n : ℕ}
    (p : Outside G S (f a) (f b) n) (same : SamePair a b u v) : Outside G S (f u) (f v) n := by
  rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [p,p.symm]

private theorem ordered_cross {S T : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    (a k l : Fin 5) (ak : k≠a) (al : l≠a) (bk : k≠a+1) (bl : l≠a+1)
    (kl : k≠l) (near : pentKind k l=.adjacent) {n r : ℕ}
    (p : Outside G S (f a) (f (a+1)) n) (q : Outside G T (f k) (f l) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+5) ⊑ G := by
  have restrict {U : Set V} (dis : Disjoint U (Set.range f)) (e : Fin 5 ↪ Fin 5) :
      Disjoint U (Set.range (e.trans f)) := dis.mono_right (by rintro x ⟨i,rfl⟩;exact ⟨_,rfl⟩)
  rcases other_edge a k l ak al bk bl kl near with h|h
  · let e := frame a true
    have op : Outside G S ((e.trans f) 0) ((e.trans f) 1) n := by simpa [e,frame] using p
    exact adjacent_cross (e.trans f) (frame_step f edges _ _) op (q.ordered f h) st (restrict sf e) (restrict tf e)
  · let e := frame (a+1) false
    have op : Outside G S ((e.trans f) 0) ((e.trans f) 1) n := by simpa [e,frame] using p.symm
    have oq := (q.ordered f h).symm
    have left : a+1-2=a+4 := by
      calc a+1-2=a+((1:Fin 5)-2) := by abel
           _ = _ := congrArg (fun t : Fin 5 => a+t) (by decide : (1:Fin 5)-2=4)
    have right : a+1-3=a+3 := by
      calc a+1-3=a+((1:Fin 5)-3) := by abel
           _ = _ := congrArg (fun t : Fin 5 => a+t) (by decide : (1:Fin 5)-3=3)
    have ok : Outside G T ((e.trans f) 2) ((e.trans f) 3) r := by simpa [e,frame,left,right] using oq
    exact adjacent_cross (e.trans f) (frame_step f edges _ _) op ok st (restrict sf e) (restrict tf e)

/-- The ordinary-ordinary splice increases the exterior vertex count by precisely five. -/
theorem ordinary_cross {S T : Set V} (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b k l : Fin 5} (ab : pentKind a b=.adjacent) (kl : pentKind k l=.adjacent) (ne : k≠l)
    (ka : k≠a) (kb : k≠b) (la : l≠a) (lb : l≠b) {n r : ℕ}
    (p : Outside G S (f a) (f b) n) (q : Outside G T (f k) (f l) r)
    (st : Disjoint S T) (sf : Disjoint S (Set.range f)) (tf : Disjoint T (Set.range f)) :
    cycleGraph (n+r+5) ⊑ G := by
  have d : b-a=1 ∨ b-a=4 := by by_contra no;simp [pentKind,no] at ab
  rcases d with d|d
  · have eq : b=a+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp d
    subst b;exact ordered_cross f edges a k l ka la kb lb ne kl p q st sf tf
  · have eq : a=b+1 := by
      calc a=b-(b-a) := by abel
           _ = b+1 := by rw [d,sub_eq_add_neg,show -(4:Fin 5)=1 by decide]
    subst a;exact ordered_cross f edges b k l kb lb ka la ne kl p.symm q st sf tf

theorem exteriors_disjoint (W Z : Passage L) (disjoint : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ) :
    Disjoint (exterior W) (exterior Z) := by
  apply Set.disjoint_left.mpr
  intro x w z
  obtain ⟨i,wi⟩ := Set.mem_iUnion.mp w
  obtain ⟨j,zj⟩ := Set.mem_iUnion.mp z
  exact Set.disjoint_left.mp (L.apart _ _ (disjoint i j)) wi zj

theorem exterior_disjoint_gate (W : Passage L) :
    Disjoint (exterior W) (Set.range (L.tile (W.q 0)).point) := by
  apply Set.disjoint_left.mpr
  rintro x wx ⟨k,rfl⟩
  obtain ⟨i,wi⟩ := Set.mem_iUnion.mp wx
  exact Set.disjoint_left.mp (L.apart _ _ (W.q.injective.ne (Fin.succ_ne_zero i))) wi ((L.tile (W.q 0)).mem k)

theorem gate_neighbor [Fintype V] [DecidableRel G.Adj] (W : Passage L) (cubic : ∀ x,G.degree x=3)
    (hm : 1≤W.m) (u : Fin 5) (side : u=W.en 0 ∨ u=W.ex' 0) :
    ∃ i : Fin W.m, L.dest (W.q 0) u=W.q i.succ := by
  let _ : NeZero W.m := ⟨by omega⟩
  let tail : Fin W.m := ⟨W.m-1,by omega⟩
  have one : (0 : Fin (W.m+1))+1=(0 : Fin W.m).succ := by
    apply Fin.ext;simp [Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
  have wrap : tail.succ+1=0 := by
    apply Fin.ext;simp [tail,Fin.val_add,show W.m-1+1=W.m by omega,Nat.mod_eq_of_lt (show 1<W.m+1 by omega)]
  rcases side with rfl|rfl
  · have h := W.wire tail.succ
    rw [wrap] at h
    exact ⟨tail,congrArg Prod.fst (L.mate_of_wire cubic (L.wired_symm h))⟩
  · have h := W.wire 0
    rw [one] at h
    exact ⟨0,congrArg Prod.fst (L.mate_of_wire cubic h)⟩

private theorem pair_costs (W : Passage L) (five : W.pattern 4 1 0 ∨ W.pattern 4 0 1)
    (ordinary : W.turn 0=.adjacent) :
    let t := fun i : Fin W.m => W.turn i.succ
    1≤W.m ∧ Attain (count t .adjacent) (count t .distant) (count t .central) 12 ∧
      Attain (count t .adjacent) (count t .distant) (count t .central) 15 := by
  dsimp only
  let t := fun i : Fin W.m => W.turn i.succ
  have decomp : W.turn=Fin.cons .adjacent t := by
    funext i;exact Fin.cases ordinary (fun _ => rfl) i
  have size := Erdos64MixedCount.total W.turn
  rcases five with ⟨a,b,d⟩|⟨a,b,d⟩
  all_goals
    constructor
    · omega
    · rw [decomp,Erdos64MixedNetwork.count_cons] at a b d
      simp only [↓reduceIte,reduceCtorEq,zero_add] at a b d
      constructor <;> apply realize <;> change Fits (count t _) (count t _) (count t _) _
      all_goals unfold Fits lo hi;omega

/-- Cutting two passages at an ordinary shared pentagon and connecting their
external paths through its five vertices realizes the sum of the two exterior
costs plus five. -/
theorem ordinary_splice_of_costs [Fintype V] [DecidableRel G.Adj]
    (W Z : Passage L) (cubic : ∀ x,G.degree x=3) {n r : ℕ} (wm : 1≤W.m) (zm : 1≤Z.m)
    (ow : W.turn 0=.adjacent) (oz : Z.turn 0=.adjacent)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ)
    (wn : let t := fun i : Fin W.m => W.turn i.succ
          Attain (count t .adjacent) (count t .distant) (count t .central) n)
    (zr : let t := fun i : Fin Z.m => Z.turn i.succ
          Attain (count t .adjacent) (count t .distant) (count t .central) r) :
    cycleGraph (n+r+5) ⊑ G := by
  have p : (L.tile (W.q 0)).isPent := ((L.tile _).turn_pent _ _).mp
    (show W.turn 0≠.central from fun h => by rw [ow] at h;cases h)
  have pz : (L.tile (Z.q 0)).isPent := same ▸ p
  have wa : pentKind (W.en 0) (W.ex' 0)=.adjacent := by simpa [Passage.turn,Tile.turn,p] using ow
  have za : pentKind (Z.en 0) (Z.ex' 0)=.adjacent := by simpa [Passage.turn,Tile.turn,pz] using oz
  have edges (i) : G.Adj ((L.tile (W.q 0)).point i) ((L.tile (W.q 0)).point (i+1)) := by
    cases h : L.tile (W.q 0) with
    | pent c iso => exact c.toHom.map_adj (cycleGraph_adj.mpr (.inr (by abel)))
    | theta f e => rw [h] at p;exact p.elim
  have diff (k u : Fin 5) (kZ : k=Z.en 0 ∨ k=Z.ex' 0) (uW : u=W.en 0 ∨ u=W.ex' 0) : k≠u := by
    rintro rfl
    obtain ⟨i,a⟩ := gate_neighbor W cubic wm k uW
    obtain ⟨j,b⟩ := gate_neighbor Z cubic zm k kZ
    rw [←same] at b
    exact apart i j (a.symm.trans b)
  have q := (cut Z zm r zr).symm
  have tf := exterior_disjoint_gate Z
  rw [←same] at q tf
  exact ordinary_cross _ edges wa za (Z.ne 0) (diff _ _ (.inl rfl) (.inl rfl))
    (diff _ _ (.inl rfl) (.inr rfl)) (diff _ _ (.inr rfl) (.inl rfl)) (diff _ _ (.inr rfl) (.inr rfl))
    (cut W wm n wn).symm q (exteriors_disjoint W Z apart) (exterior_disjoint_gate W) tf

/-- Two exceptional five-rings sharing just their index-zero pentagon at ordinary
turns force an actual 32-cycle, for both the pure and mixed five-ring. -/
theorem shared_ordinary_forces_32 [Fintype V] [DecidableRel G.Adj]
    (W Z : Passage L) (cubic : ∀ x,G.degree x=3)
    (fw : W.pattern 4 1 0 ∨ W.pattern 4 0 1) (fz : Z.pattern 4 1 0 ∨ Z.pattern 4 0 1)
    (ow : W.turn 0=.adjacent) (oz : Z.turn 0=.adjacent)
    (same : W.q 0=Z.q 0) (apart : ∀ (i : Fin W.m) (j : Fin Z.m), W.q i.succ≠Z.q j.succ) : cycleGraph 32 ⊑ G := by
  obtain ⟨wm,w12,_⟩ := pair_costs W fw ow
  obtain ⟨zm,_,z15⟩ := pair_costs Z fz oz
  exact ordinary_splice_of_costs W Z cubic wm zm ow oz same apart w12 z15

/-- Two disjoint edges on a pentagon can be read as positions 0--1 and
2--3 in cyclic order, up to reversing either designated pair. -/
theorem ordinary_pair_frame (f : Fin 5 ↪ V) (edges : ∀ i,G.Adj (f i) (f (i+1)))
    {a b k l : Fin 5} (ab : pentKind a b=.adjacent) (kl : pentKind k l=.adjacent) (ne : k≠l)
    (ka : k≠a) (kb : k≠b) (la : l≠a) (lb : l≠b) :
    ∃ g : Fin 5 ↪ V,(∀ i,G.Adj (g i) (g (i+1))) ∧ Set.range g⊆Set.range f ∧
      SamePair (f a) (f b) (g 0) (g 1) ∧ SamePair (f k) (f l) (g 2) (g 3) := by
  have oriented (x : Fin 5) (kx : k≠x) (lx : l≠x) (ky : k≠x+1) (ly : l≠x+1) :
      ∃ g : Fin 5 ↪ V,(∀ i,G.Adj (g i) (g (i+1))) ∧ Set.range g⊆Set.range f ∧
        SamePair (f x) (f (x+1)) (g 0) (g 1) ∧ SamePair (f k) (f l) (g 2) (g 3) := by
    rcases other_edge x k l kx lx ky ly ne kl with h|h
    · let g := (frame x true).trans f
      refine ⟨g,frame_step f edges x true,?_,?_,?_⟩
      · rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩
      · exact .inl ⟨by change f x=f (x+0);simp,rfl⟩
      · rcases h with ⟨u,v⟩|⟨u,v⟩;exact .inl ⟨congrArg f u,congrArg f v⟩;exact .inr ⟨congrArg f u,congrArg f v⟩
    · let g := (frame (x+1) false).trans f
      have lft : x+1-2=x+4 := by
        calc x+1-2=x+((1:Fin 5)-2) := by abel
             _ = _ := congrArg (x+·) (by decide : (1:Fin 5)-2=4)
      have rgt : x+1-3=x+3 := by
        calc x+1-3=x+((1:Fin 5)-3) := by abel
             _ = _ := congrArg (x+·) (by decide : (1:Fin 5)-3=3)
      refine ⟨g,frame_step f edges (x+1) false,?_,?_,?_⟩
      · rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩
      · exact .inr ⟨by change f x=f (x+1-1);simp,by change f (x+1)=f (x+1-0);simp⟩
      · change SamePair (f k) (f l) (f (x+1-2)) (f (x+1-3));rw [lft,rgt]
        rcases h with ⟨u,v⟩|⟨u,v⟩;exact .inr ⟨congrArg f u,congrArg f v⟩;exact .inl ⟨congrArg f u,congrArg f v⟩
  have d : b-a=1 ∨ b-a=4 := by by_contra no;simp [pentKind,no] at ab
  rcases d with d|d
  · have eq : b=a+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp d
    subst b;exact oriented _ ka la kb lb
  · have eq : a=b+1 := by
      calc a=b-(b-a) := by abel
           _ = b+1 := by rw [d,sub_eq_add_neg,show -(4:Fin 5)=1 by decide]
    subst a;obtain ⟨g,edges,sub,pair,last⟩ := oriented _ kb lb ka la
    refine ⟨g,edges,sub,?_,last⟩
    rcases pair with ⟨h,j⟩|⟨h,j⟩;exact .inr ⟨j,h⟩;exact .inl ⟨j,h⟩

end Erdos64SingleSplice
