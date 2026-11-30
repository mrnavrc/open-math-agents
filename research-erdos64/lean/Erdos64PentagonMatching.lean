import Erdos64ResetFiltered

/-! Avoiding one deleted port at each pentagon of a cubic layout. -/
namespace Erdos64PentagonMatching
open SimpleGraph Function Erdos64MixedNetwork Erdos64MixedPieces Erdos64MixedRings Erdos64MixedLocal
open Erdos64DyadFactor Erdos64ResetWalk Erdos64MixedSpectrum

variable {Q V : Type*} {G : SimpleGraph V} {L : Layout Q G}

/-- We only need a bound on the number of deleted ports at the *source* of an edge. -/
structure Mask (L : Layout Q G) where
  deleted : Q × Fin 5 → Prop
  pent : ∀ z, deleted z → (L.tile z.1).isPent
  unique : ∀ q i j, deleted (q,i) → deleted (q,j) → i=j

/-- An incoming port is restricted only on a double link. -/
def Mask.bad (M : Mask L) (z : Q × Fin 5) : Prop :=
  (L.tile z.1).isPent ∧ ∃ j r, z.2≠j ∧ L.dest z.1 z.2=L.dest z.1 j ∧
    pentKind z.2 j=.adjacent ∧ M.deleted (z.1,r) ∧ pentKind z.2 r=.adjacent

def Mask.allowed (M : Mask L) (e : Q × Fin 5) := ¬M.deleted e ∧ ¬M.bad (L.mate e)

private theorem choices (i : Fin 5) (far : Bool) :
    ∃ j k : Fin 5,i≠j ∧ i≠k ∧ j≠k ∧ pentKind i j=pentTurn far ∧ pentKind i k=pentTurn far := by
  cases far
  · exact ⟨i+1,i+4,by simp,by simp,fun h => (by decide : (1 : Fin 5)≠4) (add_left_cancel h),
      by simp [pentKind,pentTurn],by simp [pentKind,pentTurn]⟩
  · exact ⟨i+2,i+3,by simp,by simp,fun h => (by decide : (2 : Fin 5)≠3) (add_left_cancel h),
      by simp [pentKind,pentTurn],by simp [pentKind,pentTurn]⟩

section
variable [Fintype V] [DecidableRel G.Adj] (L) (cubic : ∀ x,G.degree x=3)
  (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)

include cubic no8

/-- The two ports of any double link at a pentagon must be adjacent. -/
theorem double_adj {q d : Q} (pq : (L.tile q).isPent) {i j u v : Fin 5}
    (w : L.Wired (q,i) (d,u)) (w' : L.Wired (q,j) (d,v)) (ne : i≠j) :
    pentKind i j=.adjacent := by
  by_contra n
  have far : pentKind i j=.distant := by unfold pentKind at *;split at * <;> simp_all
  obtain ⟨a,b,ha,hb,sum⟩ := distant_makes_eight ((L.tile d).four_or_five (L.other_ports cubic w w' ne))
  rw [←far] at ha
  exact no8 (sum ▸ L.two_lift w w' ((L.tile q).pent_paths pq ne ha) hb (by omega))

theorem double_peripheral {q d : Q} (pq : (L.tile q).isPent) (dd : ¬(L.tile d).isPent)
    {i j u v : Fin 5} (w : L.Wired (q,i) (d,u)) (w' : L.Wired (q,j) (d,v)) (ne : i≠j) :
    numbering u≠none ∧ numbering v≠none := by
  have uv : v≠u := L.other_ports cubic w w' ne
  have kind := double_adj L cubic no8 pq w w' ne
  have impossible (r : Regular (numbering v) (numbering u)) : False := by
    have left : (L.tile q).Path i j 2 := (L.tile q).pent_paths pq ne (by rw [kind];exact Or.inl rfl)
    have right : (L.tile d).Path v u 6 := (L.tile d).central_paths dd r (Or.inr (Or.inr (Or.inl rfl)))
    exact no8 (L.two_lift (a:=2) (b:=6) w w' left right (by decide))
  have distinct := numbering.injective.ne uv
  constructor
  · intro hu;exact impossible (.inr ⟨hu,fun hv => distinct (hv.trans hu.symm)⟩)
  · intro hv;exact impossible (.inl ⟨hv,fun hu => distinct (hv.trans hu.symm)⟩)

include no4

theorem Mask.pent_exit_allowed (M : Mask L) {q : Q} (p : (L.tile q).isPent) (j : Fin 5)
    (keep : ¬M.deleted (q,j)) : M.allowed (q,j) := by
  refine ⟨keep,?_⟩
  let z := L.mate (q,j)
  have back : L.dest z.1 z.2=q := congrArg Prod.fst (L.mate_involutive cubic (q,j))
  rintro ⟨pent,k,r,ne,eq,_,_,_⟩
  change z.2≠k at ne
  exact ne (L.same_pent_dest cubic no4 no8 pent (by change (L.tile (L.dest z.1 z.2)).isPent;rw [back];exact p) eq)

/-- On a double link whose first port is restricted, the other is always permitted. -/
theorem Mask.partner (M : Mask L) {q : Q} {i j : Fin 5}
    (p : (L.tile q).isPent) (ne : i≠j) (same : L.dest q i=L.dest q j)
    (bad : M.bad (q,i)) : ¬M.bad (q,j) := by
  obtain ⟨_,k,r,ik,eq,_,mr,ar⟩ := bad
  rintro ⟨_,h,s,jh,eq',_,ms,as'⟩
  have wi := L.dest_wire (L.pent_cross cubic no4 p i)
  have wj := L.dest_wire (L.pent_cross cubic no4 p j)
  rw [←same] at wj
  have adj := double_adj L cubic no8 p wi wj ne
  obtain rfl := M.unique q r s mr ms
  exact (parallel_pair i j r adj).elim (fun n => n ar) (fun n => n as')

theorem Mask.pent_continue (M : Mask L) {q : Q} (p : (L.tile q).isPent) (i : Fin 5)
    (good : ¬M.bad (q,i)) (far : Bool) :
    ∃ j, M.allowed (q,j) ∧ j≠i ∧ pentKind i j=pentTurn far ∧ L.dest q j≠L.dest q i := by
  classical
  obtain ⟨j,k,ij,ik,jk,hj,hk⟩ := choices i far
  have wi := L.dest_wire (L.pent_cross cubic no4 p i)
  have no_two_back (ja : L.dest q j=L.dest q i) (ka : L.dest q k=L.dest q i) : False := by
    have wj := L.dest_wire (L.pent_cross cubic no4 p j)
    have wk := L.dest_wire (L.pent_cross cubic no4 p k)
    rw [ja] at wj;rw [ka] at wk
    exact L.no_triple cubic no8 p wi wj wk ij ik jk
  have mixed (u r : Fin 5) (iu : i≠u) (ku : pentKind i u=pentTurn far) (kr : pentKind i r=pentTurn far)
      (back : L.dest q u=L.dest q i) (removed : M.deleted (q,r)) : False := by
    have wu := L.dest_wire (L.pent_cross cubic no4 p u)
    rw [back] at wu
    have adj := double_adj L cubic no8 p wi wu iu
    exact good ⟨p,u,r,iu,back.symm,adj,removed,kr.trans (ku.symm.trans adj)⟩
  have pick : (¬M.deleted (q,j) ∧ L.dest q j≠L.dest q i) ∨ (¬M.deleted (q,k) ∧ L.dest q k≠L.dest q i) := by
    by_contra! h
    by_cases dj : M.deleted (q,j)
    · have dk := fun d => jk (M.unique _ _ _ dj d)
      exact mixed k j ik hk hj (h.2 dk) dj
    · have jb := h.1 dj
      by_cases dk : M.deleted (q,k)
      · exact mixed j k ij hj hk jb dk
      · exact no_two_back jb (h.2 dk)
  rcases pick with s|s
  exacts [⟨j,M.pent_exit_allowed L cubic no4 no8 p j s.1,ij.symm,hj,s.2⟩,
    ⟨k,M.pent_exit_allowed L cubic no4 no8 p k s.1,ik.symm,hk,s.2⟩]

theorem Mask.dyad_continue (M : Mask L) {d : Q} (dd : ¬(L.tile d).isPent) (i : Fin 5) :
    ∃ j, M.allowed (d,j) ∧ Regular (numbering i) (numbering j) ∧ L.dest d j≠d := by
  classical
  obtain ⟨j,reg,cross⟩ := L.dyad_turn cubic no4 dd i
  have keep (v : Fin 5) : ¬M.deleted (d,v) := fun h => dd (M.pent _ h)
  by_cases bad : M.bad (L.mate (d,j))
  · let z := L.mate (d,j)
    have back : L.dest z.1 z.2=d := congrArg Prod.fst (L.mate_involutive cubic (d,j))
    have incoming : M.bad (z.1,z.2) := bad
    obtain ⟨p,k,r,ne,same,_,_,_⟩ := bad
    change (L.tile z.1).isPent at p
    change z.2≠k at ne
    change L.dest z.1 z.2=L.dest z.1 k at same
    have next : L.dest z.1 k=d := same.symm.trans back
    let v := (L.mate (z.1,k)).2
    have w : L.Wired (z.1,z.2) (d,j) := L.wired_symm (L.wire_of_cross cross.symm)
    have wk : L.Wired (z.1,k) (d,v) := by
      have h := L.dest_wire (L.pent_cross cubic no4 p k)
      rwa [next] at h
    have ends := double_peripheral L cubic no8 p dd w wk ne
    have mid : numbering i=none := reg.elim And.left (fun h => (ends.1 h.1).elim)
    have pair := L.mate_of_wire cubic (L.wired_symm wk)
    have good : ¬M.bad (z.1,k) := M.partner L cubic no4 no8 p ne same incoming
    refine ⟨v,⟨keep _,by rwa [pair]⟩,.inl ⟨mid,ends.2⟩,?_⟩
    change (L.mate (d,v)).1≠d
    rw [pair];exact wk.1
  · exact ⟨j,⟨keep j,bad⟩,reg,cross⟩

theorem Mask.local_rule [Nonempty Q] (M : Mask L) : Nonempty (LocalRule L M.allowed) := by
  classical
  have initial : ∃ z,M.allowed z ∧ L.dest z.1 z.2≠z.1 := by
    let q := Classical.arbitrary Q
    by_cases p : (L.tile q).isPent
    · have free : ∃ i,¬M.deleted (q,i) := by
        by_cases m : M.deleted (q,0)
        · exact ⟨1,fun n => (by decide : (0 : Fin 5)≠1) (M.unique _ _ _ m n)⟩
        · exact ⟨0,m⟩
      obtain ⟨i,hi⟩ := free
      exact ⟨(q,i),M.pent_exit_allowed L cubic no4 no8 p _ hi,L.pent_cross cubic no4 p i⟩
    · obtain ⟨j,ok,_,wire⟩ := M.dyad_continue L cubic no4 no8 p 0
      exact ⟨(q,j),ok,wire⟩
  obtain ⟨z,valid,out⟩ := initial
  refine ⟨⟨z,valid,out,?_⟩⟩
  intro prev ok _ far
  let e := L.mate prev
  have back : L.dest e.1 e.2=prev.1 := congrArg Prod.fst (L.mate_involutive cubic prev)
  by_cases p : (L.tile e.1).isPent
  · obtain ⟨j,aj,ne,kind,avoid⟩ := M.pent_continue L cubic no4 no8 p e.2 ok.2 far
    exact ⟨j,aj,ne,L.pent_cross cubic no4 p j,fun n => (n p).elim,fun _ => ⟨kind,back ▸ avoid⟩⟩
  · obtain ⟨j,aj,reg,out⟩ := M.dyad_continue L cubic no4 no8 p e.2
    have ne : j≠e.2 := by rintro rfl;rcases reg with ⟨a,b⟩|⟨a,b⟩ <;> exact b a
    exact ⟨j,aj,ne,out,fun _ => reg,fun yes => (p yes).elim⟩

end

def Exceptional (W : Passage L) := W.pattern 0 2 1 ∨ W.pattern 4 0 1 ∨ W.pattern 3 0 0 ∨ W.pattern 4 1 0

/-- A transversal with at most one deleted outgoing wire per pentagon is sufficient. -/
theorem Mask.forces [Finite Q] [Nonempty Q] [Fintype V] [DecidableRel G.Adj]
    (M : Mask L) (cubic : ∀ x,G.degree x=3)
    (hits : ∀ W : Passage L,Exceptional W → ∃ i,M.deleted (W.q i,W.ex' i)) :
    ∃ k : ℕ,2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra avoid
  have no4 : ¬cycleGraph 4 ⊑ G := fun h => avoid ⟨2,by decide,h⟩
  have no8 : ¬cycleGraph 8 ⊑ G := fun h => avoid ⟨3,by decide,h⟩
  obtain ⟨rule⟩ := M.local_rule L cubic no4 no8
  obtain ⟨W,pat,valid⟩ := rule.forces cubic avoid
  obtain ⟨i,removed⟩ := hits W pat
  exact (valid i).1 removed

end Erdos64PentagonMatching
