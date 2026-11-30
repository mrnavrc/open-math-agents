import Erdos64RbbPacking

/-! The pentagon wires of regular mixed triangles avoid the exceptional pure rings. -/
namespace Erdos64RbbPacking
open SimpleGraph Function Finset Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedSpectrum
open Erdos64ResetWalk Erdos64PentagonPolygons Erdos64MixedTriangleContact Erdos64CrownMatching Erdos64DyadFactor
open Erdos64TriangleRouting Erdos64PentagonMatching
variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

namespace Corner
variable (C : Corner L)
private def bit (t : Turn) : ℕ := if t=.distant then 1 else 0
private theorem small (t : Turn) : bit t≤1 := by unfold bit;split <;> decide
private theorem sum_bits {n : ℕ} (f : Fin n → Turn) : count f .distant=∑ i,bit (f i) := by
  simp only [count,card_filter,bit]

/-- Replacing the shared edge by the arc through the dyad preserves three
interior turns. At most three pentagons of the new six-piece ring are distant. -/
theorem five_detour [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (B : Five (L:=L)) (one : count (B.turn L) .distant=1)
    (hy : B.q 0=C.y) (hx : B.q 1=C.x) : cycleGraph 16 ⊑ G := by
  let l := [C.d,(B.q 1).1,(B.q 2).1,(B.q 3).1,(B.q 4).1,(B.q 0).1]
  have miss (i : Fin 5) : C.d≠(B.q i).1 := fun e => C.dyad (e ▸ (B.q i).2)
  have sep (i j : Fin 5) : (B.q i).1=(B.q j).1 ↔ i=j :=
    ⟨fun e => B.q.injective (Subtype.ext e),fun e => by rw [e]⟩
  have nd : l.Nodup := by simp [l,miss,sep]
  let q : Fin 6 ↪ Q := ⟨l.get,nd.injective_get⟩
  let back (i : Fin 5) := portTo L (B.q i) (B.q (i-1))
  let next (i : Fin 5) := portTo L (B.q i) (B.q (i+1))
  have side (i : Fin 5) : L.Wired ((B.q i).1,next i) ((B.q (i+1)).1,back (i+1)) := by
    simpa [next,back] using port_wire L cubic no4 no8 (B.edge i)
  let a : Fin 6 → Fin 5 := ![C.h,C.u,back 2,back 3,back 4,back 0]
  let b : Fin 6 → Fin 5 := ![0,next 1,next 2,next 3,next 4,C.v]
  have wire (i : Fin 6) : L.Wired (q i,b i) (q (i+1),a (i+1)) := by
    fin_cases i
    · change L.Wired (C.d,0) ((B.q 1).1,C.u);rw [hx];exact C.first
    · exact side 1
    · exact side 2
    · exact side 3
    · exact side 4
    · change L.Wired ((B.q 0).1,C.v) (C.d,C.h);rw [hy];exact C.last
  let W : Passage L := {
    m := 5, q := q, en := a, ex' := b, ne := compatible_ports cubic _ _ _ wire (by decide)
    wire := wire, regular := by
      intro i hn;fin_cases i
      exacts [.inr ⟨rfl,numbering.injective.ne C.peripheral⟩,(hn (B.q 1).2).elim,(hn (B.q 2).2).elim,
        (hn (B.q 3).2).elim,(hn (B.q 4).2).elim,(hn (B.q 0).2).elim] }
  have center : W.turn 0=.central := by change (L.tile C.d).turn _ _=_;simp [Tile.turn,C.dyad]
  have middle (k : Fin 6) (j : Fin 5) (e : W.q k=(B.q j).1) (u : W.en k=back j) (v : W.ex' k=next j) :
      W.turn k=B.turn L j := by
    unfold Passage.turn;rw [e,u,v];simp only [Tile.turn,if_pos (B.q j).2];rfl
  have central : count W.turn .central=1 := by
    apply Finset.card_eq_one.mpr;refine ⟨0,?_⟩
    ext i;change (i∈Finset.univ.filter (fun i : Fin 6 => W.turn i=.central)) ↔ i∈({0}:Finset (Fin 6))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    have p (k : Fin 6) (j : Fin 5) (e : W.q k=(B.q j).1) : W.turn k≠.central :=
      ((L.tile _).turn_pent _ _).mpr (e ▸ (B.q j).2)
    fin_cases i
    · exact ⟨fun _ => rfl,fun _ => center⟩
    · exact iff_of_false (p 1 1 rfl) (by decide : (1:Fin 6)≠0)
    · exact iff_of_false (p 2 2 rfl) (by decide : (2:Fin 6)≠0)
    · exact iff_of_false (p 3 3 rfl) (by decide : (3:Fin 6)≠0)
    · exact iff_of_false (p 4 4 rfl) (by decide : (4:Fin 6)≠0)
    · exact iff_of_false (p 5 0 rfl) (by decide : (5:Fin 6)≠0)
  have bound : count W.turn .distant≤3 := by
    rw [sum_bits] at one ⊢
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at one ⊢
    change bit (B.turn L 0)+(bit (B.turn L 1)+(bit (B.turn L 2)+(bit (B.turn L 3)+bit (B.turn L 4))))=1 at one
    change bit (W.turn 0)+(bit (W.turn 1)+(bit (W.turn 2)+(bit (W.turn 3)+(bit (W.turn 4)+bit (W.turn 5)))))≤3
    rw [center,middle 2 2 rfl rfl rfl,middle 3 3 rfl rfl rfl,middle 4 4 rfl rfl rfl]
    have zero : bit .central=0 := rfl
    have := small (W.turn 1);have := small (W.turn 5);omega
  have n := Erdos64MixedCount.total W.turn
  change count W.turn .adjacent+count W.turn .distant+count W.turn .central=6 at n
  apply W.lift ⟨rfl,rfl,central⟩ _ (by decide)
  apply realize;unfold Fits lo hi;by_cases h : count W.turn .distant=0 <;> omega

theorem avoids_five [Fintype V] [DecidableRel G.Adj] (cubic : ∀ x,G.degree x=3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (F : Five (L:=L)) (one : count (F.turn L) .distant=1) {z t : P L} (h : C.paired z t) :
    z∉Set.range F.q := by
  intro contact
  obtain ⟨W,pat,range_eq⟩ := five_passage cubic no4 no8 F one
  have lift_mem (s : P L) : s.1∈Set.range W.q ↔ s∈Set.range F.q := by
    rw [range_eq];constructor
    · rintro ⟨i,e⟩;exact ⟨i,Subtype.ext e⟩
    · rintro ⟨i,rfl⟩;exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := C.mem_order h;obtain ⟨j,hj⟩ := (lift_mem z).mpr contact
  obtain ⟨u,v,eq,other⟩ := second_contact cubic no16 no32 (C.passage cubic no4 no8) W (C.pattern cubic no4 no8)
    (.inr (.inr (.inr pat))) (i:=i) (j:=j) (show (L.tile (C.order i)).isPent from hi ▸ z.2) (hi.trans hj.symm)
  change C.order u=W.q v at eq;change C.order u≠C.order i at other
  have mem : C.order u∈Set.range W.q := ⟨v,eq.symm⟩
  have p : (L.tile (C.order u)).isPent := by
    rw [range_eq] at mem;obtain ⟨k,e⟩ := mem;rw [←e];exact (F.q k).2
  have mt : t∈Set.range F.q := by
    rcases C.endpoints h u with d|a|b
    · exact (C.dyad (d ▸ p)).elim
    · exact (other (a.trans hi.symm)).elim
    · exact (lift_mem t).mp (b ▸ mem)
  have both : C.x∈Set.range F.q ∧ C.y∈Set.range F.q := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨contact,mt⟩;exact ⟨mt,contact⟩
  obtain ⟨B,hy,hx,bcount⟩ := read_edge F (square_free L cubic no8 no16) both.2 both.1 C.link.symm
  exact no16 (C.five_detour cubic no4 no8 B (bcount.trans one) hy hx)
end Corner

end Erdos64RbbPacking
