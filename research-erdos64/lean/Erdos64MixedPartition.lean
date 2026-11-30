import Erdos64DyadCover

/-! The canonical partition for arbitrary pentagon covers. Isolated pentagons
and dyads are kept at the same time, with no bound on either kind. -/
namespace Erdos64MixedPartition
open SimpleGraph Erdos64PentagonClusters Erdos64FourPaths Erdos64DyadCover
variable {V : Type*} {G : SimpleGraph V} {s t : V}

private theorem copy_of_pentagon (st : G.Adj s t) (p : FourPath G s t) :
    ∃ c : (cycleGraph 5).Copy G, Set.range c=vertices p := by
  let L := [s,p.first,p.middle,p.last,t]
  let f : Fin 5 ↪ V := ⟨L.get,p.distinct.injective_get⟩
  have next (i : Fin 5) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact p.left | exact p.leftMid | exact p.midRight | exact p.right | exact st.symm
  let c : (cycleGraph 5).Copy G := ⟨⟨f,by
    intro i j h
    rcases cycleGraph_adj.mp h with h|h
    · have eq : i=j+1 := by rw [←h]; abel
      exact eq ▸ (next j).symm
    · have eq : j=i+1 := by rw [←h]; abel
      exact eq ▸ next i⟩,f.injective⟩
  refine ⟨c,?_⟩; ext x
  change (∃ i : Fin L.length, L.get i=x) ↔ _
  rw [←List.mem_iff_get (l:=L)]; simp [L,vertices]


def Isolated (c : (cycleGraph 5).Copy G) : Prop :=
  ∀ q : (cycleGraph 5).Copy G,Set.range q≠Set.range c →
    Disjoint (Set.range c) (Set.range q)

theorem dyad_pentagons (D : Dyad G) : ∃ P Q : (cycleGraph 5).Copy G,
    Set.range P ≠ Set.range Q ∧ D.o∈Set.range P ∧ D.o∈Set.range Q ∧
    D.carrier=Set.range P ∪ Set.range Q := by
  have sep := D.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at sep
  let p : FourPath G D.o D.v := ⟨D.u,D.z,D.b,D.ou,D.uz,D.bz.symm,D.vb.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  let q : FourPath G D.o D.w := ⟨D.u,D.z,D.c,D.ou,D.uz,D.cz.symm,D.wc.symm,by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; grind⟩
  obtain ⟨P,hp⟩ := copy_of_pentagon D.ov p
  obtain ⟨Q,hq⟩ := copy_of_pentagon D.ow q
  have different : Set.range P≠Set.range Q := by
    intro h
    have left : D.v∈Set.range P := by simp [hp,vertices,p]
    have right : D.v∈Set.range Q := h ▸ left
    simp [hq,vertices,q] at right
    grind
  refine ⟨P,Q,different,by simp [hp,vertices,p],by simp [hq,vertices,q],?_⟩
  ext x
  simp [hp,hq,vertices,p,q,Dyad.carrier]
  tauto

private theorem isolated_eq {p q : (cycleGraph 5).Copy G} (iso : Isolated p) {x : V}
    (hp : x∈Set.range p) (hq : x∈Set.range q) : Set.range p=Set.range q := by
  by_contra h
  exact Set.disjoint_left.mp (iso q (Ne.symm h)) hp hq

theorem separate (D : Dyad G) (p : (cycleGraph 5).Copy G) (iso : Isolated p) :
    Disjoint D.carrier (Set.range p) := by
  apply Set.disjoint_left.mpr
  intro x hd hx
  obtain ⟨a,b,ne,oa,ob,cover⟩ := dyad_pentagons D
  rw [cover] at hd
  have root : D.o∈Set.range p := by
    rcases hd with ha|hb
    · rw [isolated_eq iso hx ha];exact oa
    · rw [isolated_eq iso hx hb];exact ob
  exact ne ((isolated_eq iso root oa).symm.trans (isolated_eq iso root ob))

def Piece (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ D : Dyad G,D.carrier=S) ∨
    ∃ p : (cycleGraph 5).Copy G,Isolated p ∧ Set.range p=S

theorem exists_piece [Fintype V] [DecidableRel G.Adj] (low : ∀ x,G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x,∃ p : (cycleGraph 5).Copy G,x∈Set.range p) (x : V) :
    ∃ S : Set V,Piece G S ∧ x∈S := by
  classical
  obtain ⟨p,hx⟩ := cover x
  by_cases iso : Isolated p
  · exact ⟨_,.inr ⟨p,iso,rfl⟩,hx⟩
  unfold Isolated at iso
  push Not at iso
  obtain ⟨q,ne,touch⟩ := iso
  rw [Set.disjoint_left] at touch
  push Not at touch
  obtain ⟨y,hp,hq⟩ := touch
  obtain ⟨D,hy⟩ := dyad_at y (low _) no4 no8
    ⟨_,_,Ne.symm ne,present_copy p hp,present_copy q hq⟩
  exact ⟨_,.inl ⟨D,rfl⟩,trapped_dyad D low no4 no8 p hy hp hx⟩

/-- Even when isolated pentagons and dyads coexist, each vertex has a
unique piece carrier. -/
theorem partition [Fintype V] [DecidableRel G.Adj] (low : ∀ x,G.degree x≤3)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (cover : ∀ x,∃ p : (cycleGraph 5).Copy G,x∈Set.range p) (x : V) :
    ∃! S : Set V,Piece G S ∧ x∈S := by
  obtain ⟨S,pS,hx⟩ := exists_piece low no4 no8 cover x
  refine ⟨S,⟨pS,hx⟩,?_⟩
  rintro T ⟨pt,ht⟩
  rcases pt with ⟨D,rfl⟩|⟨p,ip,rfl⟩ <;>
    rcases pS with ⟨E,rfl⟩|⟨q,iq,rfl⟩
  · exact dyads_equal D E low no4 no8 ht hx
  · exact (Set.disjoint_left.mp (separate D q iq) ht hx).elim
  · exact (Set.disjoint_left.mp (separate E p ip) hx ht).elim
  · exact isolated_eq ip ht hx

end Erdos64MixedPartition
