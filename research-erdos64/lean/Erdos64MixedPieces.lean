import Erdos64MixedRings
import Erdos64DyadFactor

/-! The routes counted by the mixed first-return theorem are paths in the original graph. -/
namespace Erdos64MixedPieces
open SimpleGraph Erdos64DyadFactor Erdos64DyadFactor.Node Erdos64MixedRings Erdos64MixedSpectrum
variable {V : Type*} {G : SimpleGraph V}

/-- Map any path of local coordinates into a piece of the ambient graph. -/
private theorem map_route {T : Type*} {E : T → T → Prop} {a b : T} {n : ℕ}
    (f : T ↪ V) (edges : ∀ i j,E i j → G.Adj (f i) (f j))
    (h : ∃ l : List T,l.length=n ∧ l.Nodup ∧ l.IsChain E ∧
      l.head?=some a ∧ l.getLast?=some b) :
    InPiece G (Set.range f) (f a) (f b) n := by
  obtain ⟨l,len,nd,chain,first,last⟩ := h
  refine ⟨l.map f,by simpa using len,nd.map f.injective,
    (List.isChain_map _).mpr (chain.imp (fun i j h => edges i j h)),?_,?_,?_⟩
  · simp [first]
  · simp [last]
  · intro x hx
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hx
    exact ⟨i,eq⟩

private theorem edge_symm {a b} (h : Edge a b) : Edge b a := by
  cases a <;> cases b <;> simp_all [Edge,eq_comm]

private theorem backwards {a b n} (r : Route a b n) : Route b a n := by
  obtain ⟨l,len,nd,ed,h,t⟩ := r
  refine ⟨l.reverse,by simpa using len,List.nodup_reverse.mpr nd,?_,by simpa using t,by simpa using h⟩
  exact (List.isChain_reverse.mpr (ed.imp (fun _ _ e => edge_symm e)))

private theorem middle_paths (w b : Bool) :
    Route none (some (w,b)) 3 ∧ Route none (some (w,b)) 4 ∧
    Route none (some (w,b)) 6 ∧ Route none (some (w,b)) 7 := by
  refine ⟨⟨[mid,pole b,side w b],?_⟩,
    ⟨[mid,pole (!b),side w (!b),side w b],?_⟩,
    ⟨[mid,pole (!b),side (!w) (!b),side (!w) b,pole b,side w b],?_⟩,
    ⟨[mid,pole b,side (!w) b,side (!w) (!b),pole (!b),side w (!b),side w b],?_⟩⟩
  all_goals simp [port,Edge]

private theorem regular_paths {a b} (reg : Regular a b) :
    Route a b 3 ∧ Route a b 4 ∧ Route a b 6 ∧ Route a b 7 := by
  rcases reg with ⟨rfl,nb⟩|⟨rfl,na⟩
  · obtain ⟨⟨w,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp nb
    exact middle_paths w b
  · obtain ⟨⟨w,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp na
    obtain ⟨h,j,k,l⟩ := middle_paths w b
    exact ⟨backwards h,backwards j,backwards k,backwards l⟩


/-- A central turn or a pair of peripheral ports of the three inequivalent kinds. -/
def shape : Port → Port → ClosingDyad
  | none,_ | _,none => .middle
  | some (w,i),some (z,j) =>
    if w=z then .sameArm else if i=j then .samePole else .diagonal

theorem dyad_routes {a b : Port} (ne : a≠b) : ∀ n,(shape a b).cost n → Route a b n := by
  by_cases regular : Regular a b
  · have id : shape a b=.middle := by
      rcases regular with ⟨rfl,_⟩|⟨rfl,_⟩
      · rfl
      · cases a <;> rfl
    rw [id]
    obtain ⟨h,j,k,l⟩ := regular_paths regular
    intro n hn
    rcases hn with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨⟨w,i⟩,rfl⟩ : ∃ v, a=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact regular (.inl ⟨rfl,Ne.symm ne⟩))
  obtain ⟨⟨z,j⟩,rfl⟩ : ∃ v, b=some v := Option.ne_none_iff_exists'.mp (by
    rintro rfl; exact regular (.inr ⟨rfl,ne⟩))
  by_cases wing : w=z
  · subst z
    have opposite : j=(!i) := by cases i <;> cases j <;> simp_all
    subst j
    simp only [shape]
    intro n h
    rcases h with rfl|rfl|rfl
    · refine ⟨[side w i,side w (!i)],?_⟩; simp [port,Edge]
    · refine ⟨[side w i,pole i,mid,pole (!i),side w (!i)],?_⟩; simp [port,Edge]
    · refine ⟨[side w i,pole i,side (!w) i,side (!w) (!i),pole (!i),side w (!i)],?_⟩; simp [port,Edge]
  · have other : z=(!w) := by cases z <;> cases w <;> simp_all
    subst z
    by_cases same : i=j
    · subst j
      have neq : w≠(!w) := by cases w <;> decide
      simp only [shape,if_neg neq]
      intro n h
      rcases h with rfl|rfl|rfl
      · refine ⟨[side w i,pole i,side (!w) i],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,side w (!i),pole (!i),side (!w) (!i),side (!w) i],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,pole i,mid,pole (!i),side (!w) (!i),side (!w) i],?_⟩; simp [port,Edge]
    · have opposite : j=(!i) := by cases i <;> cases j <;> simp_all
      subst j
      have neq : w≠(!w) := by cases w <;> decide
      have ni : i≠(!i) := by cases i <;> decide
      simp only [shape,if_neg neq,if_neg ni]
      intro n h
      rcases h with rfl|rfl|rfl
      · refine ⟨[side w i,pole i,side (!w) i,side (!w) (!i)],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,pole i,mid,pole (!i),side (!w) (!i)],?_⟩; simp [port,Edge]
      · refine ⟨[side w i,side w (!i),pole (!i),mid,pole i,side (!w) i,side (!w) (!i)],?_⟩
        simp [port,Edge]

theorem dyad_paths (f : Node ↪ V) (edge : ∀ i j, Edge i j → G.Adj (f i) (f j))
    (a b : Port) (ne : a≠b) (n : ℕ) (cost : (shape a b).cost n) :
    InPiece G (Set.range f) (f (port a)) (f (port b)) n :=
  map_route f edge (dyad_routes ne n cost)

theorem regular_dyad_paths (f : Node ↪ V) (edge : ∀ i j, Edge i j → G.Adj (f i) (f j))
    (a b : Port) (reg : Regular a b) (n : ℕ) (cost : Turn.central.cost n) :
    InPiece G (Set.range f) (f (port a)) (f (port b)) n := by
  obtain ⟨a1,a2,a3,a4⟩ := regular_paths reg
  apply map_route f edge
  rcases cost with rfl|rfl|rfl|rfl <;> assumption

def pentKind (i j : Fin 5) : Turn := if j-i=1 ∨ j-i=4 then .adjacent else .distant

/-- Rotate the pentagon so that the entry is coordinate zero. In each
direction the two arcs give the two costs for that pair of ports. -/
theorem pentagon_paths (f : Fin 5 ↪ V) (edge : ∀ i,G.Adj (f i) (f (i+1)))
    (i j : Fin 5) (ne : i≠j) (n : ℕ) (hn : (pentKind i j).cost n) :
    InPiece G (Set.range f) (f i) (f j) n := by
  let g : Fin 5 ↪ V := ⟨fun k => f (i+k),fun _ _ h => add_left_cancel (f.injective h)⟩
  have same : Set.range g=Set.range f := by
    ext x;constructor
    · rintro ⟨k,rfl⟩;exact ⟨_,rfl⟩
    · rintro ⟨k,rfl⟩;exact ⟨k-i,congrArg f (by abel)⟩
  have ge (k : Fin 5) : G.Adj (g k) (g (k+1)) := by
    change G.Adj (f (i+k)) (f (i+(k+1)))
    simpa only [add_assoc] using edge (i+k)
  have start : g 0=f i := congrArg f (add_zero _)
  have stop : g (j-i)=f j := congrArg f (by abel)
  rw [←same,←start,←stop]
  have graph (x y : Fin 5) (h : y=x+1 ∨ x=y+1) : G.Adj (g x) (g y) := by
    rcases h with rfl|rfl
    · exact ge _
    · exact (ge _).symm
  apply map_route g graph
  have nz : j-i≠0 := sub_ne_zero.mpr ne.symm
  unfold pentKind at hn
  generalize j-i=k at hn nz ⊢
  fin_cases k
  · exact (nz rfl).elim
  · change Turn.adjacent.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,1],by decide⟩
    · exact ⟨[0,4,3,2,1],by decide⟩
  · change Turn.distant.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,1,2],by decide⟩
    · exact ⟨[0,4,3,2],by decide⟩
  · change Turn.distant.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,4,3],by decide⟩
    · exact ⟨[0,1,2,3],by decide⟩
  · change Turn.adjacent.cost n at hn
    rcases hn with rfl|rfl
    · exact ⟨[0,4],by decide⟩
    · exact ⟨[0,1,2,3,4],by decide⟩

end Erdos64MixedPieces
