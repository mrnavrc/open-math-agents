import Erdos64LongDisjoint

/-! An ordinary pentagon triangle and a regular four-pentagon theta ring
have at most one quotient vertex in common. -/
namespace Erdos64LongTriangle
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64MixedSpectrum
open Erdos64TriangleRouting Erdos64LongDisjoint Erdos64SingleSplice
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

private theorem direct_splice {B X Y : Set V} {a b c d : V} {k m n : ℕ}
    (outside : Outside G B a b k) (yp : InPiece G Y b c m) (wire : G.Adj c d) (xp : InPiece G X d a n)
    (by' : Disjoint B Y) (bx : Disjoint B X) (yx : Disjoint Y X) (large : 3≤k+m+n) :
    cycleGraph (k+m+n) ⊑ G := by
  obtain ⟨u,v,au,path,vb⟩ := outside
  let R : Ring G 3 := {
    piece := ![B,Y,X],entry := ![u,b,d],exit := ![v,c,a]
    apart := by
      intro i j ne;fin_cases i <;> fin_cases j
      all_goals first
        | exact (ne rfl).elim
        | exact by'
        | exact by'.symm
        | exact bx
        | exact bx.symm
        | exact yx
        | exact yx.symm
    link := by intro i;fin_cases i;exacts [vb,wire,au] }
  apply R.lift ![k,m,n] _ _ large
  · intro i;fin_cases i;exacts [path,yp,xp]
  · simp [Fin.sum_univ_succ];omega

/-- Fill the two junction pentagons and the arc through the theta. At arc
length two we use the triangle edge. Otherwise its third pentagon contributes
one adjacent turn. -/
private theorem budget (n : ℕ) (lower : 1≤n) (upper : n≤3) (p q : Turn)
    (hp : p=.adjacent ∨ p=.distant) (hq : q=.adjacent ∨ q=.distant) :
    ∃ k i j c,Attain (n-1) 0 1 k ∧ p.cost i ∧ q.cost j ∧
      (if n=2 then c=0 else Turn.adjacent.cost c) ∧ k+c+j+i=16 := by
  have one : n=1 ∨ n=2 ∨ n=3 := by omega
  rcases one with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  all_goals simp only [Nat.reduceEqDiff, Nat.reduceSub, if_false, if_true]
  exacts [
    ⟨7,2,2,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inr rfl,rfl⟩,
    ⟨6,2,3,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inr rfl,rfl⟩,
    ⟨6,3,2,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inr rfl,rfl⟩,
    ⟨4,3,4,5,realize (by unfold Fits lo hi;decide),.inl rfl,.inr rfl,.inr rfl,rfl⟩,
    ⟨12,2,2,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,rfl,rfl⟩,
    ⟨11,2,3,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,rfl,rfl⟩,
    ⟨11,3,2,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,rfl,rfl⟩,
    ⟨9,3,4,0,realize (by unfold Fits lo hi;decide),.inl rfl,.inr rfl,rfl,rfl⟩,
    ⟨10,2,2,2,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inl rfl,rfl⟩,
    ⟨8,2,4,2,realize (by unfold Fits lo hi;decide),.inl rfl,.inr rfl,.inl rfl,rfl⟩,
    ⟨8,4,2,2,realize (by unfold Fits lo hi;decide),.inr rfl,.inl rfl,.inl rfl,rfl⟩,
    ⟨8,3,3,2,realize (by unfold Fits lo hi;decide),.inl rfl,.inl rfl,.inl rfl,rfl⟩]

theorem triangle_turn (T : Triangle L) {x z y : P L}
    (tx : x∈T.vertices) (tz : z∈T.vertices) (ty : y∈T.vertices)
    (xz : x≠z) (xy : x≠y) (zy : z≠y) : turnAt L y z x=.adjacent := by
  obtain ⟨i,rfl⟩ := tx;obtain ⟨j,rfl⟩ := tz;obtain ⟨u,rfl⟩ := ty
  have h := (by decide : ∀ i j u : Fin 3,i≠j → i≠u → j≠u →
    (i=j+1 ∧ u=j-1) ∨ (i=j-1 ∧ u=j+1)) i j u (fun e => xz (congrArg T.q e))
    (fun e => xy (congrArg T.q e)) (fun e => zy (congrArg T.q e))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact T.ordinary j
  · exact (turn_symm _ _ _).trans (T.ordinary j)

/-- If the interior of a theta-containing arc misses all three pentagons of
a triangle, the triangle closes the arc to a sixteen-cycle. -/
theorem arc_triangle [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (T : Triangle L) (x y : P L) (tx : x∈T.vertices) (ty : y∈T.vertices) (xy : x≠y)
    (A : Arc L x.1 y.1) (clear : ∀ z∈T.vertices,z.1∉A.inside) : cycleGraph 16 ⊑ G := by
  obtain ⟨z,tz,zx,zy⟩ := T.third_vertex tx ty
  let jx := if A.n=2 then y else z
  let jy := if A.n=2 then x else z
  have xj : L.J.Adj x jx := by
    by_cases h : A.n=2
    · simpa only [jx,if_pos h] using T.adjacent tx ty xy
    · simpa only [jx,if_neg h] using T.adjacent tx tz zx.symm
  have yj : L.J.Adj y jy := by
    by_cases h : A.n=2
    · simpa only [jy,if_pos h] using T.adjacent ty tx xy.symm
    · simpa only [jy,if_neg h] using T.adjacent ty tz zy.symm
  have vary {v : Q} {p : Fin 5} (w : ∃ t : Q × Fin 5,t.1∈A.inside ∧ L.Wired (v,p) t)
      {u : Q} {i j : Fin 5} (h : L.Wired (v,i) (u,j)) (fresh : u∉A.inside) : p≠i := by
    rintro rfl;obtain ⟨t,mt,ht⟩ := w
    have eq : t.1=u := congrArg Prod.fst (L.wired_unique cubic ht h);exact fresh (eq ▸ mt)
  let px := portTo L x jx;let py := portTo L y jy
  have nx : A.s≠px := vary A.enter (port_wire L cubic no4 no8 xj) (clear jx (by unfold jx;split <;> assumption))
  have ny : A.t≠py := vary A.leave (port_wire L cubic no4 no8 yj) (clear jy (by unfold jy;split <;> assumption))
  have al (a b : Fin 5) : pentKind a b=.adjacent ∨ pentKind a b=.distant := by unfold pentKind;split <;> simp
  obtain ⟨k,i,j,c,ok,xc,yc,cc,total⟩ := budget A.n A.lower A.upper _ _ (al px A.s) (al A.t py)
  have xp := (L.tile x.1).pent_paths x.2 nx.symm xc
  have yp := (L.tile y.1).pent_paths y.2 ny yc
  have by' := body_tile (L:=L) A.freshY
  have bx := body_tile (L:=L) A.freshX
  have yx := L.apart y.1 x.1 (fun e => xy (Subtype.ext e.symm))
  by_cases direct : A.n=2
  · have c0 : c=0 := by simpa only [if_pos direct] using cc
    have edge : L.Wired (y.1,py) (x.1,px) := by
      simpa only [py,px,jx,jy,if_pos direct] using port_wire L cubic no4 no8 (T.adjacent ty tx xy.symm)
    have ts : k+j+i=16 := by omega
    exact ts ▸ direct_splice (A.route k ok) yp edge.2 xp by' bx yx (by omega)
  · have zc : Turn.adjacent.cost c := by simpa only [if_neg direct] using cc
    have yz := T.adjacent ty tz zy.symm;have zx' := T.adjacent tz tx zx
    have wyz : L.Wired (y.1,py) (z.1,portTo L z y) := by
      simpa only [py,jy,if_neg direct] using port_wire L cubic no4 no8 yz
    have wzx : L.Wired (z.1,portTo L z x) (x.1,px) := by
      simpa only [px,jx,if_neg direct] using port_wire L cubic no4 no8 zx'
    have nz := distinct_ports L cubic no4 no8 yz.symm zx' xy.symm
    have turn : pentKind (portTo L z y) (portTo L z x)=.adjacent := triangle_turn T tx tz ty zx.symm xy zy
    have mid : Outside G (L.tile z.1).carrier ((L.tile y.1).point py) ((L.tile x.1).point px) c :=
      ⟨_,_,wyz.2,(L.tile z.1).pent_paths z.2 nz (turn ▸ zc),wzx.2⟩
    exact total ▸ splice (A.route k ok) mid yp xp (body_tile (clear z tz)) by' bx
      (L.apart _ _ (fun e => zy (Subtype.ext e))) (L.apart _ _ (fun e => zx (Subtype.ext e))) yx (by omega)

/-- Two common pentagons would determine an exterior arc between the first
and last contacts. This arc contains the theta and avoids the triangle. -/
theorem at_most_one [Fintype V] [DecidableRel G.Adj] (cubic : ∀ v,G.degree v=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (F : Based L) (T : Triangle L) {x y : P L} (tx : x∈T.vertices) (ty : y∈T.vertices)
    (fx : x.1∈Set.range F.q) (fy : y.1∈Set.range F.q) : x=y := by
  classical
  by_contra xy
  obtain ⟨i,hi⟩ := fx;obtain ⟨j,hj⟩ := fy
  let U := Finset.univ.filter (fun k : Fin 5 => ∃ z∈T.vertices,F.q k=z.1)
  have mem (k : Fin 5) : k∈U ↔ ∃ z∈T.vertices,F.q k=z.1 := by simp [U]
  have im := (mem i).mpr ⟨x,tx,hi⟩;have jm := (mem j).mpr ⟨y,ty,hj⟩
  have ne : i≠j := fun e => xy (Subtype.ext (hi.symm.trans ((congrArg F.q e).trans hj)))
  have nn : U.Nonempty := ⟨i,im⟩
  let l := U.min' nn;let r := U.max' nn
  have lm : l∈U := U.min'_mem nn;have rm : r∈U := U.max'_mem nn
  have bound (z : Fin 5) (hz : z∈U) : l≤z ∧ z≤r := ⟨U.min'_le z hz,U.le_max' z hz⟩
  have lr : l<r := by have := bound i im;have := bound j jm;omega
  obtain ⟨a,ma,ea⟩ := (mem r).mp rm;obtain ⟨b,mb,eb⟩ := (mem l).mp lm
  have lp : l≠0 := fun h => F.dyad (show (L.tile (F.q 0)).isPent from (h ▸ eb) ▸ b.2)
  obtain ⟨A,inside⟩ := F.arc l r lr lp
  have clear (z : P L) (tz : z∈T.vertices) : z.1∉A.inside := by
    intro hz;obtain ⟨k,bk,e⟩ := inside z.1 hz
    have b := bound k ((mem k).mpr ⟨z,tz,e⟩);omega
  have met {u v : Q} (B : Arc L u v) (hu : u=a.1) (hv : v=b.1) (clr : ∀ z∈T.vertices,z.1∉B.inside) : False := by
    subst u;subst v
    have ab : a≠b := fun e => lr.ne.symm (F.q.injective (ea.trans ((congrArg Subtype.val e).trans eb.symm)))
    exact no16 (arc_triangle cubic no4 no8 T a b ma mb ab B clr)
  exact met A ea eb clear

end Erdos64LongTriangle
