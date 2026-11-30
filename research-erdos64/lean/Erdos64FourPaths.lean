import Erdos64HexagonFactor

/-! Four-edge paths in graphs without squares or octagons. -/
namespace Erdos64FourPaths
open SimpleGraph Erdos64HexagonFactor
variable {V : Type*} {G : SimpleGraph V} {s t : V}

/-- Internal vertices are ordered from the specified first endpoint. -/
@[ext] structure FourPath (G : SimpleGraph V) (s t : V) where
  first : V
  middle : V
  last : V
  left : G.Adj s first
  leftMid : G.Adj first middle
  midRight : G.Adj middle last
  right : G.Adj last t
  distinct : [s,first,middle,last,t].Nodup

def FourPath.reverse (p : FourPath G s t) : FourPath G t s :=
  ⟨p.last,p.middle,p.first,p.right.symm,p.midRight.symm,p.leftMid.symm,p.left.symm,
    by change [s,p.first,p.middle,p.last,t].reverse.Nodup; exact List.nodup_reverse.mpr p.distinct⟩

private theorem unique_middle (no4 : ¬cycleGraph 4 ⊑ G) {a b x y : V}
    (ab : a≠b) (ax : G.Adj a x) (xb : G.Adj x b) (ay : G.Adj a y) (yb : G.Adj y b) : x=y := by
  by_contra xy
  exact no4 (cycle_of_ring G [a,x,b,y] (by simp)
    (by simp [ab,xy,ax.ne,xb.ne,ay.ne,yb.ne.symm]) (by simp [ax,xb,yb.symm]) (by simpa using ay.symm))

theorem determined (no4 : ¬cycleGraph 4 ⊑ G) (p q : FourPath G s t)
    (x : p.first=q.first) (y : p.last=q.last) : p=q := by
  have nd := p.distinct
  have ne : p.first≠p.last := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd; exact nd.2.1.2.1
  apply FourPath.ext x _ y
  exact unique_middle no4 ne p.leftMid p.midRight (x ▸ q.leftMid) (y ▸ q.midRight)

private theorem last_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (p : FourPath G s t) : ¬G.Adj s p.last := by
  intro extra
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.1.2.1 (unique_middle no4 nd.2.1.2.1 p.left.symm extra p.leftMid p.midRight)

/-- Two paths with distinct first edges and distinct last edges would give
an octagon. Triangle-freeness is only needed at the two endpoints. -/
private theorem overlap_of_middle (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (avoidS : ∀ p : FourPath G s t, ¬G.Adj s p.middle)
    (avoidT : ∀ p : FourPath G s t, ¬G.Adj t p.middle)
    (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last := by
  by_contra! sep
  have nd := p.distinct
  have nq := q.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd nq
  have m : p.middle≠q.middle := by
    intro h
    exact sep.1 (unique_middle no4 nd.1.2.1 p.left p.leftMid q.left (h ▸ q.leftMid))
  have cross (a b : FourPath G s t) : a.first≠b.last :=
    fun h => last_not_neighbor no4 b (h ▸ a.left)
  have leftM (a b : FourPath G s t) : a.first≠b.middle :=
    fun h => avoidS b (h ▸ a.left)
  have lastM (a b : FourPath G s t) : a.last≠b.middle :=
    fun h => avoidT b (h ▸ a.right.symm)
  apply no8 (cycle_of_ring G [s,p.first,p.middle,p.last,t,q.last,q.middle,q.first] (by simp) ?_
    (by simp [p.left,p.leftMid,p.midRight,p.right,q.right.symm,q.midRight.symm,q.leftMid.symm])
    (by simpa using q.left.symm))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
  grind

theorem overlap (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (atS : ∀ {a b}, G.Adj s a → G.Adj s b → ¬G.Adj a b)
    (atT : ∀ {a b}, G.Adj t a → G.Adj t b → ¬G.Adj a b)
    (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last :=
  overlap_of_middle no4 no8 (fun r h => atS r.left h r.leftMid)
    (fun r h => atT r.right.symm h r.midRight.symm) p q

/-- In a square-free graph all pentagons are induced. -/
private theorem middle_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (st : G.Adj s t)
    (p : FourPath G s t) : ¬G.Adj s p.middle := by
  intro sm
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  exact nd.2.2.1.2 (unique_middle no4 nd.1.2.2.1 sm p.midRight st p.right.symm)

/-- Two pentagons sharing an edge must share one of its adjacent edges.
There is no degree, girth, bipartition, finiteness or packing hypothesis. -/
theorem pentagon_overlap (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (st : G.Adj s t) (p q : FourPath G s t) : p.first=q.first ∨ p.last=q.last :=
  overlap_of_middle no4 no8 (middle_not_neighbor no4 st)
    (fun r => middle_not_neighbor no4 st.symm r.reverse) p q

/-- The entire family shares an edge at one of the endpoints. -/
theorem common_edge (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (atS : ∀ {a b}, G.Adj s a → G.Adj s b → ¬G.Adj a b)
    (atT : ∀ {a b}, G.Adj t a → G.Adj t b → ¬G.Adj a b) (p : FourPath G s t) :
    (∀ q : FourPath G s t, q.first=p.first) ∨ (∀ q : FourPath G s t, q.last=p.last) := by
  by_cases all : ∀ q : FourPath G s t, q.first=p.first
  · exact .inl all
  push Not at all
  obtain ⟨q,neq⟩ := all
  have eq := (overlap no4 no8 atS atT q p).resolve_left neq
  right
  intro r
  rcases overlap no4 no8 atS atT r p with h|h
  · exact ((overlap no4 no8 atS atT r q).resolve_left (fun e => neq (e.symm.trans h))).trans eq
  · exact h

private theorem first_not_neighbor (no4 : ¬cycleGraph 4 ⊑ G) (p : FourPath G s t) :
    ¬G.Adj t p.first := last_not_neighbor no4 p.reverse

private theorem two_neighbors [Fintype V] [DecidableRel G.Adj] {w a b x : V}
    (low : G.degree w≤2) (ab : a≠b) (a' : G.Adj w a) (b' : G.Adj w b) (x' : G.Adj w x) :
    x=a ∨ x=b := by
  classical
  have pair : ({a,b} : Finset V) = G.neighborFinset w := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.insert_subset_iff, G.mem_neighborFinset] using And.intro a' b'
    · simpa [Finset.card_pair ab] using low
  have hx := (G.mem_neighborFinset _ _).mpr x'
  simpa [←pair] using hx

/-- These are counts of unoriented triangles and pentagons through the
edge obtained by adjoining s t. Each pentagon has a unique traversal in
the old graph starting at s and ending at t. -/
def Signature (G : SimpleGraph V) (s t : V) : Prop :=
  ((∃! z, G.Adj s z ∧ G.Adj t z) ∧ ∃! _p : FourPath G s t, True) ∨
  ((¬∃ z, G.Adj s z ∧ G.Adj t z) ∧ ∃ p q : FourPath G s t, p≠q ∧
    (p.first=q.first ∨ p.last=q.last) ∧ ∀ r, r=p ∨ r=q)

private theorem single [Fintype V] [DecidableRel G.Adj] (no4 : ¬cycleGraph 4 ⊑ G)
    (ds : G.degree s≤2) (dt : G.degree t≤2) (p : FourPath G s t) {z : V}
    (sz : G.Adj s z) (tz : G.Adj t z) : Signature G s t := by
  left
  have nd := p.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  refine ⟨⟨z,⟨sz,tz⟩,fun a h => unique_middle no4 nd.1.2.2.2 h.1 h.2.symm sz tz.symm⟩,
    ⟨p,trivial,fun q _ => determined no4 q p ?_ ?_⟩⟩
  · have sep (r : FourPath G s t) : r.first≠z := fun h => first_not_neighbor no4 r (h ▸ tz)
    exact (two_neighbors ds (sep p) p.left sz q.left).resolve_right (sep q)
  · have sep (r : FourPath G s t) : r.last≠z := fun h => last_not_neighbor no4 r (h ▸ sz)
    exact (two_neighbors dt (sep p) p.right.symm tz q.right.symm).resolve_right (sep q)

private theorem double [Fintype V] [DecidableRel G.Adj] (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (atS : ∀ {a b}, G.Adj s a → G.Adj s b → ¬G.Adj a b)
    (atT : ∀ {a b}, G.Adj t a → G.Adj t b → ¬G.Adj a b)
    (ds : G.degree s≤2) (p q : FourPath G s t) (sep : p.first≠q.first) : Signature G s t := by
  have lastEq := (common_edge no4 no8 atS atT p).resolve_left (fun h => sep (h q).symm)
  right
  constructor
  · rintro ⟨z,sz,tz⟩
    rcases two_neighbors ds sep p.left q.left sz with h|h
    · exact first_not_neighbor no4 p (h ▸ tz)
    · exact first_not_neighbor no4 q (h ▸ tz)
  · refine ⟨p,q,fun h => sep (congrArg FourPath.first h),.inr (lastEq q).symm,fun r => ?_⟩
    rcases two_neighbors ds sep p.left q.left r.left with h|h
    · exact .inl (determined no4 _ _ h (lastEq r))
    · exact .inr (determined no4 _ _ h ((lastEq r).trans (lastEq q).symm))

theorem Signature.symm (h : Signature G s t) : Signature G t s := by
  have rev {x y : V} (p : FourPath G x y) : p.reverse.reverse=p := rfl
  rcases h with ⟨⟨z,hz,hz'⟩,p,_,uniq⟩|⟨none,p,q,ne,shared,all⟩
  · left
    exact ⟨⟨z,⟨hz.2,hz.1⟩,fun w hw => hz' w ⟨hw.2,hw.1⟩⟩,p.reverse,trivial,
      fun r _ => (rev r).symm.trans (congrArg FourPath.reverse (uniq r.reverse trivial))⟩
  · right
    refine ⟨fun ⟨z,hz⟩ => none ⟨z,⟨hz.2,hz.1⟩⟩,p.reverse,q.reverse,
      fun eq => ne (congrArg FourPath.reverse eq),shared.elim Or.inr Or.inl,fun r => ?_⟩
    rcases all r.reverse with h|h
    · exact .inl ((rev r).symm.trans (congrArg FourPath.reverse h))
    · exact .inr ((rev r).symm.trans (congrArg FourPath.reverse h))

theorem independent_neighbors (c : G.Coloring Bool) (s : V) {a b : V}
    (sa : G.Adj s a) (sb : G.Adj s b) : ¬G.Adj a b := by
  intro ab
  have x := c.valid sa
  have y := c.valid sb
  have z := c.valid ab
  cases h : c s <;> cases i : c a <;> cases j : c b <;> simp_all

private theorem orient {a b : Fin 6} (ab : a≠b) (co : a.val%2=b.val%2) :
    ∃ rev, frame a rev 2=b := by
  have h : a+2=b ∨ b+2=a := by
    simp only [Fin.ext_iff,Fin.val_add] at ab ⊢
    change (a.val+2)%6=b.val ∨ (b.val+2)%6=a.val
    omega
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,sub_eq_iff_eq_add.mpr h.symm⟩

private theorem step {u : Fin 6 → V} (edge : ∀ i, G.Adj (u i) (u (i+1)))
    (a : Fin 6) (rev : Bool) (i : Fin 6) :
    G.Adj (u (frame a rev i)) (u (frame a rev (i+1))) := by
  cases rev
  · simpa [frame,add_assoc] using edge (a+i)
  · simpa [frame] using (show G.Adj (u (a-i)) (u (a-(i+1))) by
      convert (edge (a-(i+1))).symm using 2; abel)

open Erdos64HexagonFactor.Packing

/-- In the same-ring case the edge belongs to one triangle and one
pentagon. The double-link case gives two pentagons and no triangle. -/
theorem local_signature {Q : Type*} [Fintype V] [DecidableRel G.Adj]
    (c : G.Coloring Bool) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (f : Q × Fin 6 ↪ V) (ringEdges : ∀ q (i : Fin 6), G.Adj (f (q,i)) (f (q,i+1)))
    (bad : SameRingDefects G f ∨ DoubleLinkDefects G f) :
    ∃ x y : V, x≠y ∧ G.degree x≤2 ∧ G.degree y≤2 ∧ Signature G x y := by
  rcases bad with ⟨q,a,b,ab,co,la,lb⟩|⟨q,r,a,d,i,j,u,qr,ad,co,ij,iu,ju,cross,other,ld,lu⟩
  · obtain ⟨rev,h⟩ := orient ab co
    let U := ((frame a rev).trans (ring q)).trans f
    have u0 : U 0=f (q,a) := by cases rev <;> simp [U,frame,ring] <;> rfl
    have u2 : U 2=f (q,b) := congrArg (fun i => f (q,i)) h
    have E (k : Fin 6) : G.Adj (U k) (U (k+1)) := step (ringEdges q) a rev k
    have low₀ : G.degree (U 0)≤2 := u0 ▸ la
    have low₂ : G.degree (U 2)≤2 := u2 ▸ lb
    let p : FourPath G (U 2) (U 0) := ⟨U 3,U 4,U 5,E 2,E 3,E 4,E 5,by simp⟩
    exact ⟨_,_,by simp,low₂,low₀,single no4 low₂ low₀ p (E 1).symm (E 0)⟩
  · obtain ⟨rev,h⟩ := orient ad.symm co.symm
    let U := ((frame d rev).trans (ring q)).trans f
    have u0 : U 0=f (q,d) := by cases rev <;> simp [U,frame,ring] <;> rfl
    have u2 : U 2=f (q,a) := congrArg (fun i => f (q,i)) h
    have u5 : U 5=f (q,a+3) := by
      apply congrArg (fun i => f (q,i))
      rw [←h]
      cases rev <;> simp [frame] <;> abel
    have E (k : Fin 6) : G.Adj (U k) (U (k+1)) := step (ringEdges q) d rev k
    have apart (k l : Fin 6) : U k ≠ f (r,l) := fun eq => qr (congrArg Prod.fst (f.injective eq))
    have near {k l : Fin 6} (rel : l=k+1 ∨ k=l+1) : G.Adj (f (r,k)) (f (r,l)) := by
      rcases rel with eq|eq
      · exact eq ▸ ringEdges r k
      · exact eq ▸ (ringEdges r l).symm
    have ij' := near ij
    have iu' := near iu
    have distinct {k l : Fin 6} (edge : G.Adj (f (r,k)) (f (r,l))) : k≠l :=
      fun eq => edge.ne (congrArg (fun b => f (r,b)) eq)
    have low : G.degree (U 0)≤2 := u0 ▸ ld
    let p : FourPath G (U 0) (f (r,u)) :=
      ⟨U 1,U 2,f (r,i),E 0,E 1,u2 ▸ cross,iu',by simp [apart,distinct iu']⟩
    let p' : FourPath G (U 0) (f (r,u)) :=
      ⟨U 5,f (r,j),f (r,i),(E 5).symm,u5 ▸ other,ij'.symm,iu',
        by simp [apart,ju,(distinct ij').symm,distinct iu']⟩
    exact ⟨_,_,apart _ _,low,lu,double no4 no8 (independent_neighbors c _) (independent_neighbors c _)
      low p p' (by change U 1≠U 5; simp)⟩

theorem terminal_signature {Q : Type*} [Fintype V] [DecidableRel G.Adj]
    (c : G.Coloring Bool) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (f : Q × Fin 6 ↪ V) (edges : ∀ q (i : Fin 6), G.Adj (f (q,i)) (f (q,i+1)))
    (floor : ∀ v, v≠s → v≠t → 3≤G.degree v) (pat : SameRingDefects G f ∨ DoubleLinkDefects G f) :
    Signature G s t := by
  obtain ⟨x,y,xy,dx,dy,sig⟩ := local_signature c no4 no8 f edges pat
  have ends {z : V} (low : G.degree z≤2) : z=s ∨ z=t := by
    by_contra! h; have := floor z h.1 h.2; omega
  rcases ends dx with rfl|rfl <;> rcases ends dy with h|h
  · exact (xy h.symm).elim
  · exact h ▸ sig
  · exact h ▸ sig.symm
  · exact (xy h.symm).elim

end Erdos64FourPaths
