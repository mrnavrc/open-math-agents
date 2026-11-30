import Erdos64MixedTriangleContact
import Erdos64CrownMatching

/-! The pentagon-to-pentagon edges of regular mixed triangles form a matching. -/
namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64MixedTriangleContact Erdos64CrownMatching Erdos64DyadFactor
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- Read the triangle starting at the midpoint port of the dyad. -/
structure Corner (L : Layout Q G) where
  d : Q
  dyad : ¬(L.tile d).isPent
  x : P L
  y : P L
  link : L.J.Adj x y
  u : Fin 5
  v : Fin 5
  h : Fin 5
  peripheral : h≠0
  first : L.Wired (d,0) (x.1,u)
  last : L.Wired (y.1,v) (d,h)
  farX : pentKind u (portTo L x y)=.distant
  farY : pentKind (portTo L y x) v=.distant

/-- Consecutive external wires with different destinations use different ports. -/
theorem compatible_ports [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    {n : ℕ} [NeZero n] (q : Fin n ↪ Q) (a b : Fin n → Fin 5)
    (wire : ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1))) (apart : ∀ i : Fin n,i-1≠i+1) : ∀ i,a i≠b i := by
  intro i eq
  have p := L.wired_symm (wire (i-1));rw [sub_add_cancel,eq] at p
  exact apart i (q.injective (congrArg Prod.fst (L.wired_unique cubic p (wire i))))

/-- Each of two distant pentagon turns can complement a four- or five-vertex
path in a neighboring piece to eight vertices. -/
theorem two_distant_square [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (q : Fin 4 ↪ Q) (a b : Fin 4 → Fin 5) (w : ∀ i,L.Wired (q i,b i) (q (i+1),a (i+1)))
    (p1 : (L.tile (q 1)).isPent) (p3 : (L.tile (q 3)).isPent)
    (f1 : pentKind (a 1) (b 1)=.distant) (f3 : pentKind (a 3) (b 3)=.distant) : cycleGraph 16 ⊑ G := by
  have ne := compatible_ports cubic q a b w (by decide)
  have any (i : Fin 4) : ∃ k,(k=4 ∨ k=5) ∧ (L.tile (q i)).Path (a i) (b i) k := by
    rcases (L.tile _).four_or_five (ne i) with h|h;exact ⟨4,.inl rfl,h⟩;exact ⟨5,.inr rfl,h⟩
  obtain ⟨s,hs,rs⟩ := any 0;obtain ⟨t,ht,rt⟩ := any 2
  have one := (L.tile _).pent_paths p1 (ne 1) (n:=8-s) (by rw [f1];change 8-s=3 ∨ 8-s=4;omega)
  have three := (L.tile _).pent_paths p3 (ne 3) (n:=8-t) (by rw [f3];change 8-t=3 ∨ 8-t=4;omega)
  apply (L.ring q a b w).lift ![s,8-s,t,8-t] _ _ (by decide)
  · intro i;fin_cases i;exacts [rs,one,rt,three]
  · simp [Fin.sum_univ_succ];omega

namespace Corner
variable (C : Corner L)
def paired (z t : P L) := z=C.x ∧ t=C.y ∨ z=C.y ∧ t=C.x

theorem midpoint_unique [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (D : Corner L) (same : C.d=D.d) : C.x=D.x := by
  have e := D.first;rw [←same] at e
  exact Subtype.ext (congrArg Prod.fst (L.wired_unique cubic C.first e))

/-- A fixed dyad can support only one marked pentagon edge. A pair of
different peripheral neighbors would give a 16-cycle. -/
theorem same_dyad [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (D : Corner L) (same : C.d=D.d) : C.x=D.x ∧ C.y=D.y := by
  have mx := C.midpoint_unique cubic D same
  refine ⟨mx,?_⟩;by_contra diff
  have xc : C.x.1≠C.y.1 := fun e => C.link.ne (Subtype.ext e)
  have xd : C.x.1≠D.y.1 := fun e => D.link.ne (mx ▸ Subtype.ext e)
  have yz : C.y.1≠D.y.1 := fun e => diff (Subtype.ext e)
  have missing (z : P L) : C.d≠z.1 := fun e => C.dyad (e ▸ z.2)
  let l := [C.d,C.y.1,C.x.1,D.y.1]
  have nd : l.Nodup := by simp [l,missing,xc.symm,xd,yz]
  let q : Fin 4 ↪ Q := ⟨l.get,nd.injective_get⟩
  obtain ⟨yc,xc',wireC⟩ := C.link.symm
  obtain ⟨xd',yd,wireD⟩ := D.link
  let a : Fin 4 → Fin 5 := ![D.h,C.v,xc',yd]
  let b : Fin 4 → Fin 5 := ![C.h,yc,xd',D.v]
  have ws (i : Fin 4) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    · exact L.wired_symm C.last
    · exact wireC
    · change L.Wired (C.x.1,xd') (D.y.1,yd);rw [mx];exact wireD
    · change L.Wired (D.y.1,D.v) (C.d,D.h);rw [same];exact D.last
  have fyc : yc=portTo L C.y C.x := (port_exact L cubic no4 no8 wireC).symm
  have fyd : yd=portTo L D.y D.x := (port_exact L cubic no4 no8 (L.wired_symm wireD)).symm
  apply no16 (two_distant_square cubic q a b ws C.y.2 D.y.2 ?_ ?_)
  · change pentKind C.v yc=.distant;rw [fyc,kind_symm];exact C.farY
  · change pentKind yd D.v=.distant;rw [fyd];exact D.farY

def order : Fin 3 ↪ Q := by
  let l := [C.d,C.x.1,C.y.1]
  have miss (p : P L) : C.d≠p.1 := fun e => C.dyad (e ▸ p.2)
  have diff : C.x.1≠C.y.1 := fun e => C.link.ne (Subtype.ext e)
  have nd : l.Nodup := by simp [l,miss,diff]
  exact ⟨l.get,nd.injective_get⟩

noncomputable def arrive : Fin 3 → Fin 5 := ![C.h,C.u,portTo L C.y C.x]
noncomputable def leave : Fin 3 → Fin 5 := ![0,portTo L C.x C.y,C.v]

noncomputable def passage [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) : Passage L := by
  have wire (i : Fin 3) : L.Wired (C.order i,C.leave i) (C.order (i+1),C.arrive (i+1)) := by
    fin_cases i
    exacts [C.first,port_wire L cubic no4 no8 C.link,C.last]
  exact { m := 2, q := C.order, en := C.arrive, ex' := C.leave,
          wire := wire, ne := compatible_ports cubic _ _ _ wire (by decide)
          regular := by
            intro i hn;fin_cases i
            · exact .inr ⟨rfl,numbering.injective.ne C.peripheral⟩
            · exact (hn C.x.2).elim
            · exact (hn C.y.2).elim }

theorem pattern [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) : (C.passage cubic no4 no8).pattern 0 2 1 := by
  have eq : (C.passage cubic no4 no8).turn=(![.central,.distant,.distant] : Fin 3 → Turn) := by
    funext i;fin_cases i
    · change (L.tile C.d).turn _ _=.central;simp [Tile.turn,C.dyad]
    · change (L.tile C.x.1).turn C.u (portTo L C.x C.y)=.distant
      simpa only [Tile.turn,if_pos C.x.2] using C.farX
    · change (L.tile C.y.1).turn (portTo L C.y C.x) C.v=.distant
      simpa only [Tile.turn,if_pos C.y.2] using C.farY
  unfold Passage.pattern;rw [eq]
  let f : Fin 3 → Turn := ![.central,.distant,.distant]
  exact (by decide : count f .adjacent=0 ∧ count f .distant=2 ∧ count f .central=1)

theorem endpoints {z t : P L} (h : C.paired z t) (i : Fin 3) :
    C.order i=C.d ∨ C.order i=z.1 ∨ C.order i=t.1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem mem_order {z t : P L} (h : C.paired z t) : z.1∈Set.range C.order := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩;exact ⟨1,rfl⟩;exact ⟨2,rfl⟩

end Corner

theorem second_contact [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (W Z : Passage L) (bb : W.pattern 0 2 1) (other : Erdos64PentagonMatching.Exceptional Z)
    {i : Fin (W.m+1)} {j : Fin (Z.m+1)} (pent : (L.tile (W.q i)).isPent)
    (contact : W.q i=Z.q j) : ∃ u v,W.q u=Z.q v ∧ W.q u≠W.q i := by
  by_contra! h
  let R := startAt W i;let T := startAt Z j
  have eq : R.q 0=T.q 0 := by change W.q (i+0)=Z.q (j+0);simpa using contact
  have pp : (L.tile (R.q 0)).isPent := (congrArg (fun k : Fin (W.m+1) => (L.tile (W.q k)).isPent) (add_zero i)).mpr pent
  have apart (u : Fin W.m) (v : Fin Z.m) : R.q u.succ≠T.q v.succ := by
    intro e
    have same := W.q.injective (h (i+u.succ) (j+v.succ) e)
    exact Fin.succ_ne_zero u (add_left_cancel (show i+u.succ=i+0 by rw [add_zero];exact same))
  have keep : Erdos64PentagonMatching.Exceptional T := by
    rcases other with p|p|p|p
    exacts [.inl (start_pattern Z j p),.inr (.inl (start_pattern Z j p)),
      .inr (.inr (.inl (start_pattern Z j p))),.inr (.inr (.inr (start_pattern Z j p)))]
  exact (Erdos64SingleSplice.rbb_singleton R T cubic (start_pattern W i bb) pp keep eq apart).elim no16 no32

namespace Corner
variable (C : Corner L)
theorem partner_unique [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (D : Corner L) {z t v : P L} (hc : C.paired z t) (hd : D.paired z v) : t=v := by
  by_cases same : C.d=D.d
  · obtain ⟨x,y⟩ := C.same_dyad cubic no4 no8 no16 D same
    rcases hc with ⟨h,k⟩|⟨h,k⟩ <;> rcases hd with ⟨u,w⟩|⟨u,w⟩ <;> grind
  obtain ⟨i,hi⟩ := C.mem_order hc;obtain ⟨j,hj⟩ := D.mem_order hd
  have pp : (L.tile (C.order i)).isPent := hi ▸ z.2
  obtain ⟨u,w,eq,other⟩ := second_contact cubic no16 no32 (C.passage cubic no4 no8) (D.passage cubic no4 no8)
    (C.pattern cubic no4 no8) (.inl (D.pattern cubic no4 no8)) (i:=i) (j:=j) pp (hi.trans hj.symm)
  change C.order u=D.order w at eq;change C.order u≠C.order i at other
  have notC (p : P L) : C.d≠p.1 := fun e => C.dyad (e ▸ p.2)
  have notD (p : P L) : D.d≠p.1 := fun e => D.dyad (e ▸ p.2)
  have c := C.endpoints hc u;have d := D.endpoints hd w
  have := notC v;have := notC z;have := notD t;have := notD z
  apply Subtype.ext;grind

end Corner
end Erdos64RbbPacking
