import Erdos64RbbMarks

namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64MixedTriangleContact Erdos64CrownMatching Erdos64DyadFactor
open Erdos64TriangleRouting Erdos64PentagonMatching
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

def TriangleWire (L : Layout Q G) (q : Q) (j : Fin 5) : Prop :=
  ∃ (C : Corner L) (z t : P L), C.paired z t ∧ z.1=q ∧ portTo L z t=j

variable [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
include cubic no4 no8 no16 no32 in
def triangleWireMask : Mask L where
  deleted z := TriangleWire L z.1 z.2
  pent := by rintro q ⟨_,z,_,_,e,_⟩;rw [←e];exact z.2
  unique := by
    rintro q i j ⟨C,z,t,hc,e,rfl⟩ ⟨D,s,v,hd,g,rfl⟩
    obtain rfl : z=s := Subtype.ext (e.trans g.symm)
    rw [C.partner_unique cubic no4 no8 no16 no32 D hc hd]

include cubic no4 no8 no16 in
theorem avoids_triangle (T : Triangle L) (i : Fin 3) (p : Fin 5) : ¬TriangleWire L (T.q i).1 p := by
  rintro ⟨C,z,t,h,eq,_⟩
  obtain ⟨k,hk⟩ := C.mem_order h
  exact rbb_avoids_ordinary_triangle cubic no4 no8 no16 (C.passage cubic no4 no8) (C.pattern cubic no4 no8) T k i (hk.trans eq)

include cubic no4 no8 no16 no32 in
theorem avoids_opposite {q : Q} {i j : Fin 5} (h : TriangleWire L q i) : ¬OppositeWire (L:=L) q j := by
  obtain ⟨C,z,t,hc,eq,_⟩ := h
  rintro ⟨F,u,v,base,opp,_,_,f,_⟩
  obtain rfl : z=u := Subtype.ext (eq.trans f.symm)
  apply C.avoids_five cubic no4 no8 no16 no32 F (based_count F base) hc
  rcases (show z=F.q 2 ∨ z=F.q 3 from opp) with h|h
  exacts [⟨2,h.symm⟩,⟨3,h.symm⟩]

include cubic no4 no8 in
/-- In either cyclic orientation the marked wire occurs as a departure. -/
theorem hit_triangle (W : Passage L) (bb : W.pattern 0 2 1) : ∃ i,TriangleWire L (W.q i) (W.ex' i) := by
  obtain ⟨m,q,a,b,ne,wire,regular⟩ := W
  let W : Passage L := ⟨m,q,a,b,ne,wire,regular⟩
  change W.pattern 0 2 1 at bb
  have sz := Erdos64MixedCount.total W.turn
  rw [bb.1,bb.2.1,bb.2.2] at sz
  change 0+2+1=m+1 at sz
  obtain rfl : m=2 := by omega
  obtain ⟨k,only⟩ := Finset.card_eq_one.mp bb.2.2
  have centre (i : Fin 3) : W.turn i=.central ↔ i=k := by simpa using Finset.ext_iff.mp only i
  have piece (i : Fin 3) : (L.tile (W.q i)).isPent ↔ i≠k :=
    ((L.tile _).turn_pent (W.en i) (W.ex' i)).symm.trans (not_congr (centre i))
  have dyad : ¬(L.tile (W.q k)).isPent := fun h => (piece k).mp h rfl
  let x : P L := ⟨W.q (k+1),(piece _).mpr (by simp)⟩
  let y : P L := ⟨W.q (k-1),(piece _).mpr (by simp)⟩
  have miss : ∀ i,W.turn i≠.adjacent := by simpa [count] using bb.1
  have distant (i : Fin 3) (pn : (L.tile (W.q i)).isPent) : pentKind (W.en i) (W.ex' i)=.distant := by
    have e : W.turn i=pentKind (W.en i) (W.ex' i) := by simp only [Passage.turn,Tile.turn,if_pos pn]
    have m := miss i;rw [e] at m;unfold pentKind at m ⊢;split <;> simp_all
  have xy := W.wire (k+1)
  have offset := (by decide : ∀ i : Fin 3,i+1+1=i-1) k
  rw [offset] at xy
  have yk := W.wire (k-1);rw [sub_add_cancel] at yk
  have adj : L.J.Adj x y := ⟨_,_,xy⟩
  have out : portTo L x y=W.ex' (k+1) := port_exact L cubic no4 no8 xy
  have inn : portTo L y x=W.en (k-1) := port_exact L cubic no4 no8 (L.wired_symm xy)
  have fx : pentKind (W.en (k+1)) (portTo L x y)=.distant := by rw [out];exact distant _ x.2
  have fy : pentKind (portTo L y x) (W.ex' (k-1))=.distant := by rw [inn];exact distant _ y.2
  rcases W.regular k dyad with ⟨en,nex⟩|⟨ex,nen⟩
  · have ze : W.en k=0 := numbering.injective en
    have pe : W.ex' k≠0 := fun h => nex (congrArg numbering h)
    rw [ze] at yk
    let C : Corner L := ⟨W.q k,dyad,y,x,adj.symm,W.ex' (k-1),W.en (k+1),W.ex' k,pe,
      L.wired_symm yk,L.wired_symm (W.wire k),(kind_symm _ _).trans fy,(kind_symm _ _).trans fx⟩
    exact ⟨k+1,C,x,y,.inr ⟨rfl,rfl⟩,rfl,out⟩
  · have ze : W.ex' k=0 := numbering.injective ex
    have pe : W.en k≠0 := fun h => nen (congrArg numbering h)
    have kx := W.wire k;rw [ze] at kx
    let C : Corner L := ⟨W.q k,dyad,x,y,adj,W.en (k+1),W.ex' (k-1),W.en k,pe,kx,yk,fx,fy⟩
    exact ⟨k+1,C,x,y,.inl ⟨rfl,rfl⟩,rfl,out⟩
end Erdos64RbbPacking
