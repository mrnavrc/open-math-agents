import Erdos64PentagonClusters

/-! A partition of a cubic graph into seven-vertex pieces yields a cyclic
sequence of disjoint pieces, including loops and parallel edges. -/
namespace Erdos64PentagonQuotient
open SimpleGraph Function Finset Erdos64PentagonBlocks
variable {V Q : Type*} {G : SimpleGraph V}

private def port (i : Fin 3) : Fin 7 := ⟨i.val+1,by omega⟩
private def tip (i : Fin 3) : Fin 7 := ⟨i.val+4,by omega⟩
private theorem port_inj : Injective port := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simpa [port] using this
private theorem tip_inj : Injective tip := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simpa [tip] using this
private theorem port_zero (i : Fin 3) : port i≠0 := by intro h; have eq := congrArg Fin.val h; change i.val+1=0 at eq; omega
private theorem tip_zero (i : Fin 3) : tip i≠0 := by intro h; have eq := congrArg Fin.val h; change i.val+4=0 at eq; omega
private theorem port_tip (i j : Fin 3) : port i≠tip j := by simp [port,tip,Fin.ext_iff]; omega
private theorem labels (j : Fin 7) : j=0 ∨ (∃ i, j=port i) ∨ ∃ i, j=tip i := by
  by_cases zero : j.val=0
  · exact .inl (Fin.ext zero)
  by_cases small : j.val<4
  · exact .inr (.inl ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp [port]; omega)⟩)
  · exact .inr (.inr ⟨⟨j.val-4,by omega⟩,Fin.ext (by simp [tip]; omega)⟩)

private theorem spokes (f : Fin 7 ↪ V) (cell : Cell G f) (i : Fin 3) :
    G.Adj (f 0) (f (port i)) ∧ G.Adj (f (port i)) (f (tip i)) := by
  obtain ⟨a,b,c,d,e,h,_,_,_⟩ := cell
  fin_cases i <;> first | exact ⟨a,d⟩ | exact ⟨b,e⟩ | exact ⟨c,h⟩

private theorem rim (f : Fin 7 ↪ V) (cell : Cell G f) {i j : Fin 3} (ij : i≠j) :
    G.Adj (f (tip i)) (f (tip j)) := by
  obtain ⟨_,_,_,_,_,_,a,b,c⟩ := cell
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

private def block (e : Q × Fin 7 ≃ V) (q : Q) : Fin 7 ↪ V :=
  ⟨fun i => e (q,i),fun _ _ h => congrArg Prod.snd (e.injective h)⟩

private theorem three_neighbors [Fintype V] [DecidableRel G.Adj] {s a b c x : V}
    (degree : G.degree s≤3) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (sx : G.Adj s x) :
    x=a ∨ x=b ∨ x=c := by
  classical
  have eq : ({a,b,c} : Finset V) = G.neighborFinset s := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.insert_subset_iff,G.mem_neighborFinset] using And.intro sa (And.intro sb sc)
    · simpa [ab,ac,bc] using degree
  simpa [←eq] using ((G.mem_neighborFinset _ _).mpr sx)

private theorem remaining_neighbor [Fintype V] [DecidableRel G.Adj] {s a b : V}
    (deg : G.degree s=3) (ab : a≠b) (sa : G.Adj s a) (sb : G.Adj s b) :
    ∃! x, G.Adj s x ∧ x≠a ∧ x≠b := by
  classical
  have ex : ∃ x, G.Adj s x ∧ x≠a ∧ x≠b := by
    by_contra none
    have sub : G.neighborFinset s ⊆ {a,b} := by
      intro x hx
      have adj := (G.mem_neighborFinset _ _).mp hx
      by_contra h; simp only [mem_insert,mem_singleton,not_or] at h
      exact none ⟨x,adj,h⟩
    have h := (card_le_card sub).trans (card_le_two (a:=a) (b:=b))
    rw [G.card_neighborFinset_eq_degree,deg] at h; omega
  obtain ⟨x,sx,xa,xb⟩ := ex
  refine ⟨x,⟨sx,xa,xb⟩,?_⟩
  rintro y ⟨sy,ya,yb⟩
  exact ((three_neighbors deg.le ab xa.symm xb.symm sa sb sx sy).resolve_left ya).resolve_left yb

private def site (e : Q × Fin 7 ≃ V) (z : Q × Fin 3) := e (z.1,port z.2)

private theorem match_ports [Fintype V] [DecidableRel G.Adj] (e : Q × Fin 7 ≃ V)
    (cells : ∀ q, Cell G (block e q)) (degree : ∀ v, G.degree v=3) :
    ∃ mate : Q × Fin 3 → Q × Fin 3, Involutive mate ∧ ∀ z, G.Adj (site e z) (site e (mate z)) := by
  classical
  have sameSite : Injective (site e) := by
    rintro ⟨q,i⟩ ⟨r,j⟩ h
    have eq : (q,port i)=(r,port j) := e.injective h
    exact Prod.ext (congrArg (fun z : Q × Fin 7 => z.1) eq) (port_inj (congrArg Prod.snd eq))
  have choose (z : Q × Fin 3) : ∃! w : Q × Fin 3, G.Adj (site e z) (site e w) := by
    obtain ⟨q,i⟩ := z
    let s := site e (q,i)
    have E := spokes (block e q) (cells q) i
    obtain ⟨x,⟨sx,n0,nt⟩,uniq⟩ := remaining_neighbor (degree s)
      (by simp [Ne.symm (tip_zero i)] : block e q 0≠block e q (tip i)) E.1.symm E.2
    obtain ⟨⟨r,j⟩,rfl⟩ := e.surjective x
    have tag_eq {k l : Fin 7} {u v : Q} (h : e (u,k)=e (v,l)) : k=l := congrArg Prod.snd (e.injective h)
    have block_eq {k l : Fin 7} {u v : Q} (h : e (u,k)=e (v,l)) : u=v := congrArg Prod.fst (e.injective h)
    have port_id {z : Fin 3} (h : s=block e r (port z)) : q=r ∧ i=z :=
      ⟨block_eq h,port_inj (tag_eq h)⟩
    have isPort : ∃ h, j=port h := by
      rcases labels j with h|h|⟨k,h⟩
      · subst j
        have nb (a : Fin 3) := (spokes (block e r) (cells r) a).1
        have c := three_neighbors (degree _).le (by simp; decide) (by simp; decide) (by simp; decide)
          (nb 0) (nb 1) (nb 2) sx.symm
        rcases c with a|a|a <;> exact (n0 (by rw [(port_id a).1]; rfl)).elim
      · exact h
      · subst j
        let a := k+1
        let b := k+2
        have ka : k≠a := by simp [a]
        have kb : k≠b := by simp [b]
        have ab : a≠b := by simp [a,b]
        have nb := (spokes (block e r) (cells r) k).2.symm
        have u := rim (block e r) (cells r) ka
        have v := rim (block e r) (cells r) kb
        have c := three_neighbors (degree _).le (by simp [port_tip]) (by simp [port_tip]) (by
          intro eq; exact ab (tip_inj ((block e r).injective eq))) nb u v sx.symm
        rcases c with h|h|h
        · obtain ⟨rfl,rfl⟩ := port_id h
          exact (nt rfl).elim
        · exact (port_tip i a (tag_eq h)).elim
        · exact (port_tip i b (tag_eq h)).elim
    obtain ⟨k,rfl⟩ := isPort
    refine ⟨(r,k),sx,fun w h => sameSite (uniq _ ⟨h,?_,?_⟩)⟩
    · exact fun eq => port_zero w.2 (tag_eq eq)
    · exact fun eq => port_tip w.2 i (tag_eq eq)
  let mate := fun z => (choose z).choose
  have edge (z) : G.Adj (site e z) (site e (mate z)) := (choose z).choose_spec.1
  refine ⟨mate,fun z => ?_,edge⟩
  exact ((choose (mate z)).choose_spec.2 z (edge z).symm).symm

private theorem first_collision {Q : Type*} [Finite Q] (r : ℕ → Q) :
    ∃ s t : ℕ, s<t ∧ r s=r t ∧ Set.InjOn r (Set.Iio t) := by
  classical
  have rep : ∃ t, ∃ s<t, r s=r t := by
    have h : ¬ Function.Injective r := not_injective_infinite_finite r
    simp only [Function.Injective,not_forall] at h
    obtain ⟨i,j,h⟩ := h
    have eq : r i=r j := by tauto
    have ne : i≠j := by tauto
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨j,i,l,eq⟩
    · exact ⟨i,j,l,eq.symm⟩
  obtain ⟨s,hs,eq⟩ := Nat.find_spec rep
  let t := Nat.find rep
  refine ⟨s,t,hs,eq,?_⟩
  intro i hi j hj e
  change i<t at hi; change j<t at hj
  by_contra neq
  rcases lt_or_gt_of_ne neq with l|l
  · exact Nat.find_min rep hj ⟨i,l,e⟩
  · exact Nat.find_min rep hi ⟨j,l,e.symm⟩


private theorem relabel (f : Fin 7 ↪ V) (cell : Cell G f) {a b : Fin 3} (ab : a≠b) :
    ∃ g : Fin 7 ↪ V, Cell G g ∧ g 1=f (port a) ∧ g 2=f (port b) ∧ Set.range g⊆Set.range f := by
  obtain ⟨c,ca,cb⟩ : ∃ c : Fin 3, c≠a ∧ c≠b := by
    by_contra none
    have sub : (univ : Finset (Fin 3)) ⊆ {a,b} := by
      intro i _
      by_contra h; simp only [mem_insert,mem_singleton,not_or] at h
      exact none ⟨i,h⟩
    have bad := (card_le_card sub).trans card_le_two
    simp at bad
  let L := [0,port a,port b,port c,tip a,tip b,tip c]
  have unique : L.Nodup := by
    simp [L,fun i => Ne.symm (port_zero i),fun i => Ne.symm (tip_zero i),port_tip,
      port_inj.ne ab,port_inj.ne ca.symm,port_inj.ne cb.symm,tip_inj.ne ab,tip_inj.ne ca.symm,tip_inj.ne cb.symm]
  let g := (show Fin 7 ↪ Fin 7 from ⟨L.get,unique.injective_get⟩).trans f
  have A := spokes f cell a
  have B := spokes f cell b
  have C := spokes f cell c
  exact ⟨g,⟨A.1,B.1,C.1,A.2,B.2,C.2,rim f cell ab,rim f cell cb.symm,rim f cell ca⟩,
    rfl,rfl,fun _ ⟨k,eq⟩ => ⟨_,eq⟩⟩

/-- Turn to a different port on every arrival. At the first repeated
piece the closing ports are distinct, even for a loop or a double edge. -/
private theorem cyclic_ports [Finite Q] [Nonempty Q] (e : Q × Fin 7 ≃ V)
    (mate : Q × Fin 3 → Q × Fin 3) (inv : Involutive mate)
    (edge : ∀ z, G.Adj (site e z) (site e (mate z))) :
    ∃ (m : ℕ) (piece : Fin (m+1) ↪ Q) (en ex : Fin (m+1) → Fin 3),
      (∀ i, en i≠ex i) ∧ ∀ i, G.Adj (site e (piece i,ex i)) (site e (piece (i+1),en (i+1))) := by
  let z : ℕ → Q × Fin 3 := Nat.rec (Classical.arbitrary Q,0) fun _ v => mate (v.1,v.2+1)
  let r (i : ℕ) := (z i).1
  let en (i : ℕ) := (z i).2
  let ex (i : ℕ) := en i+1
  have step (i : ℕ) : z (i+1)=mate (r i,ex i) := rfl
  have diff (i : ℕ) : en i≠ex i := by simp [ex]
  have join (i : ℕ) : G.Adj (site e (r i,ex i)) (site e (r (i+1),en (i+1))) :=
    edge (r i,ex i)
  obtain ⟨s,t,lt,close,distinct⟩ := first_collision r
  have ends : en t≠ex s := by
    intro same
    have back : z t=(r s,ex s) := Prod.ext close.symm same
    by_cases short : t=s+1
    · have err := (edge (r s,ex s)).ne
      rw [←step,←short,back] at err
      exact err rfl
    let k := t-1
    have kt : k+1=t := by dsimp [k]; omega
    have eq : z (s+1)=(r k,ex k) := by
      rw [step,←back,←kt,step,inv]
    have projects := congrArg (fun v : Q × Fin 3 => v.1) eq
    have idx : s+1=k := distinct (show s+1<t by omega) (show k<t by dsimp [k]; omega) projects
    have ports := congrArg Prod.snd eq
    change en (s+1)=ex k at ports
    exact diff k (idx ▸ ports)
  let m := t-s-1
  have stop : s+m+1=t := by dsimp [m]; omega
  let idx (i : Fin (m+1)) := s+i.val
  have inside (i : Fin (m+1)) : idx i<t := by dsimp [idx]; have := i.isLt; omega
  let label : Fin (m+1) ↪ Q := ⟨fun i => r (idx i),fun i j eq =>
    Fin.ext (Nat.add_left_cancel (distinct (inside i) (inside j) eq))⟩
  let entry (i : Fin (m+1)) := if i=0 then en t else en (idx i)
  refine ⟨m,label,entry,fun i => ex (idx i),?_,?_⟩
  · intro i
    by_cases zero : i=0
    · subst i; simpa [entry,idx] using ends
    · simpa [entry,zero] using diff (idx i)
  · intro i
    change G.Adj (site e (r (idx i),ex (idx i))) (site e (r (idx (i+1)),entry (i+1)))
    by_cases last : i.val=m
    · have wrap : i+1=0 := by apply Fin.ext; simp [Fin.val_add,last,Nat.add_mod_mod]
      have idx0 : idx 0=s := by simp [idx]
      have h := join (idx i)
      have hpos : idx i+1=t := by simpa [idx,last] using stop
      rw [hpos,←close] at h
      simpa [entry,wrap,idx0] using h
    · have next : (i+1 : Fin (m+1)).val=i.val+1 := by
        have lt : i.val + 1 < m + 1 := by have := i.isLt; omega
        simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt lt]
      have nz : i+1≠0 := by intro h; rw [h] at next; simp at next
      have inc : idx (i+1)=idx i+1 := by simp [idx,next,Nat.add_assoc]
      simpa [entry,nz,inc] using join (idx i)

theorem necklace_of_partition [Fintype V] [DecidableRel G.Adj] [Finite Q] [Nonempty Q]
    (e : Q × Fin 7 ≃ V) (cells : ∀ q, Cell G (block e q)) (cubic : ∀ v, G.degree v=3) :
    ∃ m : ℕ, Necklace G (m+1) := by
  obtain ⟨mate,inv,edge⟩ := match_ports e cells cubic
  obtain ⟨m,r,en,ex,diff,join⟩ := cyclic_ports e mate inv edge
  choose g frame first last sub using fun i => relabel (block e (r i)) (cells (r i)) (diff i)
  refine ⟨m,g,frame,?_,?_⟩
  · intro i j ij a b eq
    obtain ⟨k,hk⟩ := sub i ⟨a,rfl⟩
    obtain ⟨l,hl⟩ := sub j ⟨b,rfl⟩
    have key : e (r i,k)=e (r j,l) := hk.trans (eq.trans hl.symm)
    exact ij (r.injective (congrArg Prod.fst (e.injective key)))
  · intro i
    rw [last,first]
    exact join i

theorem extract_dense {V : Type} {G : SimpleGraph V} [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (dense : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x∈Set.range p ∧ x∈Set.range q ∧ Set.range p≠Set.range q) : ∃ m : ℕ, Necklace G (m+1) := by
  obtain ⟨Q,iq,e,cells⟩ := Erdos64PentagonClusters.cell_partition (fun x => (cubic x).le) no4 no8 dense
  let := iq
  have : Nonempty Q := ⟨(e.symm (Classical.arbitrary V)).1⟩
  exact necklace_of_partition e cells cubic

/-- Every nonempty finite cubic graph with at least two distinct pentagons
through each vertex has a cycle of power-of-two length. -/
theorem two_pentagons_force_dyadic {V : Type} {G : SimpleGraph V} [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3)
    (dense : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x∈Set.range p ∧ x∈Set.range q ∧ Set.range p≠Set.range q) :
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,four⟩
  by_cases eight : cycleGraph 8 ⊑ G
  · exact ⟨3,by decide,eight⟩
  obtain ⟨_,neck⟩ := extract_dense cubic four eight dense
  exact necklace_dyadic neck

end Erdos64PentagonQuotient
