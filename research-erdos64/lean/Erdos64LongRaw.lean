import Erdos64RbbFlat
import Erdos64LongRings

/-! Read the selected edge of a midpoint-oriented four-pentagon chain
directly from the port labels of the reduction. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64DyadFactor
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}
variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)

omit [Fintype V] [DecidableRel G.Adj] in
theorem long_labels (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) :
    p (q 0)=false ∧ ∀ i,i≠0 → p (q i)=true ∧ pentKind (a i) (b i)=.adjacent := by
  constructor
  · have h : Erdos64RbbPacking.label (p (q 0)) (a 0) (b 0)=2 := (w 0).1
    cases z : p (q 0)
    · rfl
    · simp [Erdos64RbbPacking.label,z] at h;split at h <;> contradiction
  · intro i ne
    have h := (w i).1
    rw [(by decide : ∀ i : Fin 5,i≠0 → (![2,0,0,0,0] : Fin 5 → Fin 3) i=0) i ne] at h
    have pn : p (q i)=true := by cases z : p (q i);simp [Erdos64RbbPacking.label,z] at h;rfl
    refine ⟨pn,?_⟩;unfold pentKind;simp only [Erdos64RbbPacking.label,pn,if_true] at h
    split_ifs with near
    · rfl
    · rw [if_neg near] at h;contradiction

omit [Fintype V] [DecidableRel G.Adj] in
include ports in
theorem long_wires (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) (i : Fin 5) :
    L.Wired (q i,b i) (q (i+1),a (i+1)) := by
  refine ⟨q.injective.ne (by simp),?_⟩
  change G.Adj ((L.tile _).point _) ((L.tile _).point _)
  rw [ports,ports];exact (w i).2.2.2

include cubic no4 no8 flag ports in
theorem read_long (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) (mid : b 0=0) :
    ∃ (x : P L) (C : Long L (q 0) x (a 1)), x.1=q 1 ∧ C.u.1=q 2 ∧ portTo L x C.u=b 1 ∧
      portTo L C.u x=a 2 ∧ L.Wired (q 0,0) (x.1,a 1) ∧ ¬(L.tile (q 0)).isPent := by
  obtain ⟨pd,pa⟩ := long_labels p f q a b w
  have dy : ¬(L.tile (q 0)).isPent := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
  let Pn (i : Fin 5) (h : i≠0) : P L := ⟨q i,(flag _).mpr (pa i h).1⟩
  let x := Pn 1 (by decide)
  let u := Pn 2 (by decide)
  let v := Pn 3 (by decide)
  let z := Pn 4 (by decide)
  have ws := long_wires p f ports q a b w
  have e1 : L.Wired (x.1,b 1) (u.1,a 2) := ws 1
  have e2 : L.Wired (u.1,b 2) (v.1,a 3) := ws 2
  have e3 : L.Wired (v.1,b 3) (z.1,a 4) := ws 3
  have xu := port_exact L cubic no4 no8 e1
  have ux := port_exact L cubic no4 no8 (L.wired_symm e1)
  have uv := port_exact L cubic no4 no8 e2
  have vu := port_exact L cubic no4 no8 (L.wired_symm e2)
  have vz := port_exact L cubic no4 no8 e3
  have zv := port_exact L cubic no4 no8 (L.wired_symm e3)
  have nd (i j : Fin 5) (hi : i≠0) (hj : j≠0) : Pn i hi=Pn j hj ↔ i=j :=
    ⟨fun h => q.injective (congrArg Subtype.val h),fun e => by subst j;rfl⟩
  let C : Long L (q 0) x (a 1) := {
    u := u, v := v, w := z, distinct := by simp [x,u,v,z,nd]
    xu := ⟨_,_,e1⟩, uv := ⟨_,_,e2⟩, vw := ⟨_,_,e3⟩, h := a 0, t := b 4, last := ws 4
    ax := by rw [xu];exact (pa 1 (by decide)).2
    au := by unfold turnAt;rw [ux,uv];exact (pa 2 (by decide)).2
    av := by unfold turnAt;rw [vu,vz];exact (pa 3 (by decide)).2
    aw := by rw [zv];exact (pa 4 (by decide)).2 }
  have first : L.Wired (q 0,0) (x.1,a 1) := by
    have edge : L.Wired (q 0,b 0) (x.1,a 1) := ws 0
    rwa [mid] at edge
  exact ⟨x,C,rfl,rfl,xu,ux,first,dy⟩

omit [Fintype V] [DecidableRel G.Adj] in
include flag ports in
theorem read_passage (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) :
    ∃ W : Passage L, W.pattern 4 0 1 ∧ Set.range W.q=Set.range q ∧
      ∀ i : Fin (W.m+1),W.turn i=.central ↔ W.q i=q 0 := by
  obtain ⟨pd,pa⟩ := long_labels p f q a b w
  have dy : ¬(L.tile (q 0)).isPent := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
  let W : Passage L := {
    m := 4, q := q, en := a, ex' := b, ne := fun i => (w i).2.1
    wire := long_wires p f ports q a b w
    regular := by
      intro i hn
      have pf : p (q i)=false := by cases e : p (q i);rfl;exact (hn ((flag _).mpr e)).elim
      rcases (w i).2.2.1 pf with u|v
      · exact .inl ⟨congrArg numbering u,numbering.injective.ne (fun e => (w i).2.1 (u.trans e.symm))⟩
      · exact .inr ⟨congrArg numbering v,numbering.injective.ne (fun e => (w i).2.1 (e.trans v.symm))⟩ }
  let word : Fin 5 → Turn := ![.central,.adjacent,.adjacent,.adjacent,.adjacent]
  have turns : W.turn=word := by
    funext i;change (L.tile (q i)).turn (a i) (b i)=word i
    by_cases z : i=0
    · subst i;simp [Tile.turn,dy,word]
    · have h := pa i z
      rw [Tile.turn,if_pos ((flag _).mpr h.1),h.2]
      exact (by decide : ∀ i : Fin 5,i≠0 → Turn.adjacent=word i) i z
  refine ⟨W,?_,rfl,?_⟩
  · unfold Passage.pattern;rw [turns]
    exact (by decide : count word .adjacent=4 ∧ count word .distant=0 ∧ count word .central=1)
  · intro i;rw [turns];change word i=.central ↔ q i=q 0;rw [q.injective.eq_iff]
    exact (by decide : ∀ i : Fin 5,word i=.central ↔ i=0) i
include cubic no4 no8 in
theorem agree {d e : Q} {x y : P L} {r t : Fin 5} (C : Long L d x r) (D : Long L e y t)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G) (dyad : ¬(L.tile d).isPent)
    (same : d=e) (one : L.Wired (d,0) (x.1,r)) (two : L.Wired (e,0) (y.1,t)) : x=y ∧ C.u=D.u := by
  subst e
  have pair := L.wired_unique cubic one two
  obtain rfl : x=y := Subtype.ext (congrArg Prod.fst pair)
  obtain rfl : r=t := congrArg Prod.snd pair
  exact ⟨rfl,C.first_unique D cubic no4 no8 no16 no32 dyad⟩

include cubic no4 no8 flag ports in
theorem marked_at_dyad (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (d z : Q) (i j : Fin 5)
    (h : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=i ∨ q 2=z ∧ a 2=i))
    (k : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=j ∨ q 2=z ∧ a 2=j)) : i=j := by
  obtain ⟨q,a,b,w,m,dt,hit⟩ := h;obtain ⟨s,e,g,v,n,du,get⟩ := k
  obtain ⟨x,C,cx,cu,ct,cb,cw,dy⟩ := read_long cubic no4 no8 p f flag ports q a b w m
  obtain ⟨y,D,dx,du',dt',db,dw,_⟩ := read_long cubic no4 no8 p f flag ports s e g v n
  obtain ⟨xx,uu⟩ := agree cubic no4 no8 C D no16 no32 dy (dt.trans du.symm) cw dw
  obtain rfl := xx
  rw [←cx,←cu,←ct,←cb] at hit
  rw [←dx,←du',←dt',←db,←uu] at get
  have ne : x.1≠C.u.1 := fun e => C.xu.ne (Subtype.ext e)
  rcases hit with h|h <;> rcases get with k|k <;> grind
end Erdos64LongRings
