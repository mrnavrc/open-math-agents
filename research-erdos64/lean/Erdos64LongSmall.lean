import Erdos64LongRaw
import Erdos64LongDisjoint
import Erdos64LongSmallSame

/-! No exceptional triangle with a theta piece meets a four-pentagon
theta ring at a pentagon. -/
namespace Erdos64LongRings
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64CrownMatching Erdos64RbbPacking Erdos64DyadFactor
open Erdos64LongDisjoint Erdos64SingleSplice Erdos64MixedSpectrum
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

theorem corner_arc (C : Corner L) : ∃ A : Arc L C.x.1 C.y.1,A.inside={C.d} := by
  let I : Set Q := {C.d}
  have eq : body L I=(L.tile C.d).carrier := by
    ext v;constructor
    · rintro ⟨q,hq,p⟩;obtain rfl : q=C.d := hq;exact p
    · exact fun h => ⟨C.d,rfl,h⟩
  have miss (p : P L) : p.1∉I := fun e => C.dyad ((show p.1=C.d from e) ▸ p.2)
  have ex := L.wired_symm C.first
  have ey := L.wired_symm C.last
  refine ⟨⟨1,by decide,by decide,I,miss C.x,miss C.y,C.u,C.v,⟨(C.d,0),Set.mem_singleton _,ex⟩,⟨(C.d,C.h),Set.mem_singleton _,C.last⟩,?_⟩,rfl⟩
  rintro k ⟨a,ha,b,hb,sum⟩
  have cost : Turn.central.cost k := by
    change k=3 ∨ k=4 ∨ k=6 ∨ k=7
    dsimp [lo] at sum;omega
  refine ⟨_,_,ex.2,?_,ey.2⟩
  rw [eq]
  exact (L.tile C.d).central_paths C.dyad (.inl ⟨rfl,numbering.injective.ne C.peripheral⟩) cost

theorem small_separate [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (F : Erdos64LongDisjoint.Based L) (C : Corner L) (diff : C.d≠F.q 0)
    {z t : P L} (endpt : C.paired z t) : z.1∉Set.range F.q := by
  rintro ⟨j,hj⟩
  have off (i : Fin 5) : C.d≠F.q i := by
    by_cases v : i=0
    · simpa only [v] using diff
    · exact fun e => C.dyad (e ▸ F.pent i v)
  obtain ⟨i,hi⟩ := C.mem_order endpt
  obtain ⟨u,v,eq,other⟩ := second_contact cubic no16 no32 (C.passage cubic no4 no8) F.passage (C.pattern cubic no4 no8)
    (.inr (.inl F.pattern)) (i:=i) (j:=j) (show (L.tile (C.order i)).isPent from hi ▸ z.2) (hi.trans hj.symm)
  change C.order u=F.q v at eq;change C.order u≠C.order i at other
  have tmem : t.1∈Set.range F.q := by
    rcases C.endpoints endpt u with d|e|e
    · exact (off v (d.symm.trans eq)).elim
    · exact (other (e.trans hi.symm)).elim
    · exact ⟨v,eq.symm.trans e⟩
  have both : C.x.1∈Set.range F.q ∧ C.y.1∈Set.range F.q := by
    have zm : z.1∈Set.range F.q := ⟨j,hj⟩
    rcases endpt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨zm,tmem⟩;exact ⟨tmem,zm⟩
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := both
  have sp : s≠0 := by rintro rfl;exact F.dyad (hs ▸ C.x.2)
  have tp : t≠0 := by rintro rfl;exact F.dyad (ht ▸ C.y.2)
  have xy : C.x.1≠C.y.1 := fun e => C.link.ne (Subtype.ext e)
  have st : s≠t := fun e => xy (hs.symm.trans ((congrArg F.q e).trans ht))
  obtain ⟨A,aset⟩ := corner_arc C
  have use {p q : Q} (B : Arc L p q) (e : p=C.x.1) (g : q=C.y.1) (bd : B.inside⊆Set.range F.q) : False := by
    subst p;subst q
    have sep : Disjoint A.inside B.inside := by
      rw [aset];apply Set.disjoint_left.mpr
      rintro _ rfl hb;obtain ⟨k,eq⟩ := bd hb;exact off k eq.symm
    exact (two_arcs cubic xy C.x.2 C.y.2 A B sep).elim no16 no32
  rcases lt_or_gt_of_ne st with sfirst|tfirst
  · obtain ⟨B,h⟩ := F.arc s t sfirst sp
    apply use B.flip hs ht
    intro q hz;obtain ⟨k,_,e⟩ := h q hz;exact ⟨k,e⟩
  · obtain ⟨B,h⟩ := F.arc t s tfirst tp
    apply use B hs ht
    intro q hz;obtain ⟨k,_,e⟩ := h q hz;exact ⟨k,e⟩

theorem read_based (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (q : Fin 5 ↪ Q) (a b : Fin 5 → Fin 5) (w : Word G p f q a b ![2,0,0,0,0]) :
    ∃ B : Erdos64LongDisjoint.Based L,B.q=q := by
  obtain ⟨pd,pa⟩ := long_labels p f q a b w
  refine ⟨{ q := q, a := a, b := b, ne := fun i => (w i).2.1, wire := long_wires p f ports q a b w
            dyad := fun h => Bool.noConfusion (pd.symm.trans ((flag _).mp h))
            reg := ?_, pent := fun i ni => (flag _).mpr (pa i ni).1, near := fun i ni => (pa i ni).2 },rfl⟩
  rcases (w 0).2.2.1 pd with u|v
  · exact .inl ⟨congrArg numbering u,numbering.injective.ne (fun e => (w 0).2.1 (u.trans e.symm))⟩
  · exact .inr ⟨congrArg numbering v,numbering.injective.ne (fun e => (w 0).2.1 (e.trans v.symm))⟩

theorem raw_disjoint [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (d e z : Q) (i j : Fin 5) (diff : d≠e)
    (h : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=i ∨ q 2=z ∧ a 2=i))
    (k : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=e ∧ (q 1=z ∧ b 1=j ∨ q 2=z ∧ a 2=j)) : False := by
  obtain ⟨q,a,b,w,_,dh,hh⟩ := h;obtain ⟨s,a',b',w',_,eh,kk⟩ := k
  obtain ⟨B,hB⟩ := read_based p f flag ports q a b w
  obtain ⟨D,hD⟩ := read_based p f flag ports s a' b' w'
  have sep := B.disjoint cubic no16 no32 D (by rwa [hB,hD,dh,eh])
  rw [hB,hD] at sep
  have mem {v : Fin 5 ↪ Q} {a b : Fin 5 → Fin 5} {i : Fin 5} (t : v 1=z ∧ b 1=i ∨ v 2=z ∧ a 2=i) : z∈Set.range v := by
    rcases t with ⟨e,_⟩|⟨e,_⟩;exact ⟨1,e⟩;exact ⟨2,e⟩
  exact Set.disjoint_left.mp sep (mem hh) (mem kk)

theorem raw_avoids_small [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (p : Q → Bool) (f : Q → Fin 5 ↪ V)
    (flag : ∀ q,(L.tile q).isPent ↔ p q=true) (ports : ∀ q i,(L.tile q).point i=f q i)
    (d z : Q) (i j : Fin 5)
    (h : ∃ q a b,Word G p f q a b ![2,0,0,0,0] ∧ b 0=0 ∧ q 0=d ∧ (q 1=z ∧ b 1=i ∨ q 2=z ∧ a 2=i))
    (k : ∃ q a b,Word G p f q a b ![2,1,1] ∧ (q 1=z ∧ b 1=j ∨ q 2=z ∧ a 2=j)) : False := by
  obtain ⟨q,a,b,w,m,dt,hit⟩ := h;obtain ⟨s,e,g,v,get⟩ := k
  obtain ⟨x,C,cx,cu,ct,cb,cw,dy⟩ := read_long cubic no4 no8 p f flag ports q a b w m
  obtain ⟨small,y,t,paired,hy,_⟩ := raw_triangle_wire cubic no4 no8 p f flag ports s e g v get
  by_cases same : q 0=small.d
  · exact C.no_corner small cubic no4 no8 no16 cw same
  obtain ⟨F,eq⟩ := read_based p f flag ports q a b w
  apply small_separate cubic no4 no8 no16 no32 F small (by rw [eq];exact Ne.symm same) paired
  rw [eq,hy];rcases hit with ⟨e,_⟩|⟨e,_⟩;exact ⟨1,e⟩;exact ⟨2,e⟩

end Erdos64LongRings
