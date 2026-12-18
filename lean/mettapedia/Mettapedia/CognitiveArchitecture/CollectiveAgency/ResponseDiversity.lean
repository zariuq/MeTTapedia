module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.TimelyControl

/-!
# Response diversity under changing conditions and shared disturbances

At a given regime, some members can sense the required signal. Members
may fall silent or misread together in groups. The observer is not told
the regime, which groups failed, or how. A fixed circuit must answer
by its deadline. This is a finite service model; a group here is a
specified unit of correlated error, not a taxonomic classification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.ResponseDiversity

open TimelyControl Mettapedia.Cybernetics

variable {I G E A : Type} [DecidableEq G]

structure Environment (I G E : Type) where
  edge : I → I → Prop
  members : Finset I
  active : I → E → Prop
  group : I → G

structure Situation (G E A : Type) (silent wrong : ℕ) where
  regime : E
  signal : A
  absent : Finset G
  mistaken : Finset G
  error : G → A
  silence_bound : absent.card ≤ silent
  error_bound : mistaken.card ≤ wrong

variable (env : Environment I G E) (silent wrong deadline : ℕ) (site : I)

open scoped Classical

noncomputable def groups (e : E) : Finset G :=
  (env.members.filter fun i => env.active i e ∧ reaches env.edge deadline i site).image env.group

theorem member {e : E} {g : G} :
    g ∈ groups env deadline site e ↔
      ∃ i ∈ env.members, env.active i e ∧ reaches env.edge deadline i site ∧ env.group i = g := by
  simp only [groups,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨i,⟨m,a,t⟩,eq⟩
    exact ⟨i,m,a,t,eq⟩
  rintro ⟨i,m,a,t,eq⟩
  exact ⟨i,⟨m,a,t⟩,eq⟩

noncomputable def sense (i : I) : Observer (Situation G E A silent wrong) (Option A) where
  observe w :=
    if i ∈ env.members ∧ env.active i w.regime ∧ env.group i ∉ w.absent then
      some (if env.group i ∈ w.mistaken then w.error (env.group i) else w.signal)
    else none

def reliable (A : Type) :=
  achieves (sense env silent wrong) (fun w a => a = (w.signal : A)) env.edge deadline site

instance hasSituation [Nonempty E] [Nonempty A] :
    Nonempty (Situation G E A silent wrong) :=
  ⟨⟨Classical.arbitrary E, Classical.arbitrary A, ∅, ∅, fun _ => Classical.arbitrary A,
    by simp,by simp⟩⟩

theorem test [Nonempty E] [Nonempty A] :
    reliable env silent wrong deadline site A ↔
      ∀ x y : Situation G E A silent wrong, x.signal ≠ y.signal →
        ∃ i, reaches env.edge deadline i site ∧ (sense env silent wrong i).Distinguishes x y :=
  (achieves_iff ..).trans (TeamInformation.single_answer ..)

private theorem layers (xs : Finset G) (small : xs.card ≤ silent + 2 * wrong) :
    ∃ lost u v : Finset G, lost.card ≤ silent ∧ u.card ≤ wrong ∧ v.card ≤ wrong ∧
      ∀ g ∈ xs, g ∉ lost → (g ∈ u ↔ g ∉ v) := by
  obtain ⟨lost,within,n⟩ := Finset.exists_subset_card_eq
    (min_le_right silent xs.card)
  obtain ⟨u,good,m⟩ := Finset.exists_subset_card_eq
    (min_le_right wrong (xs \ lost).card)
  refine ⟨lost,u,(xs \ lost) \ u,by omega,by omega,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset good]
    have := Finset.card_sdiff_of_subset within
    omega
  intro g h l
  simp [h,l]

/-- Fewer groups admit two indistinguishable histories with
    different signal values in the very same regime. -/
theorem necessary [Nontrivial A] (ok : reliable env silent wrong deadline site A) (e : E) :
    silent + 2 * wrong < (groups env deadline site e).card := by
  have : Nonempty E := ⟨e⟩
  by_contra! small
  obtain ⟨lost,u,v,b,uMax,vMax,split⟩ := layers silent wrong _ small
  obtain ⟨a,c,ne⟩ := exists_pair_ne A
  let x : Situation G E A silent wrong := ⟨e,a,lost,u,fun _ => c,b,uMax⟩
  let y : Situation G E A silent wrong := ⟨e,c,lost,v,fun _ => a,b,vMax⟩
  obtain ⟨i,time,diff⟩ := (test ..).mp ok x y ne
  apply diff
  by_cases heard : i ∈ env.members ∧ env.active i e ∧ env.group i ∉ lost
  · have parallel := split _ ((member ..).mpr ⟨i,heard.1,heard.2.1,time,rfl⟩) heard.2.2
    by_cases h : env.group i ∈ v
    · have h' : env.group i ∉ u := fun z => parallel.mp z h
      simp [sense,x,y,heard,h,h']
    have h' := parallel.mpr h
    simp [sense,x,y,heard,h,h']
  simp [sense,x,y,heard]

/-- No regime tag, fault roster or common prior is provided to
    this circuit. For two distinct signals at least one group sends
    the first honestly and cannot send the same on the second. -/
theorem sufficient [Nonempty E] [Nonempty A]
    (enough : ∀ e, silent + 2 * wrong < (groups env deadline site e).card) :
    reliable env silent wrong deadline site A := by
  apply (test ..).mpr
  intro x y ne
  have cap : (x.absent ∪ x.mistaken ∪ y.mistaken).card ≤ silent + 2 * wrong := by
    have := Finset.card_union_le x.absent x.mistaken
    have := Finset.card_union_le (x.absent ∪ x.mistaken) y.mistaken
    have := x.silence_bound
    have := x.error_bound
    have := y.error_bound
    omega
  obtain ⟨g,found,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt cap (enough x.regime))
  obtain ⟨i,m,a,t,rfl⟩ := (member ..).mp found
  simp only [Finset.mem_union,not_or] at out
  refine ⟨i,t,?_⟩
  have speaks : i ∈ env.members ∧ env.active i x.regime ∧ env.group i ∉ x.absent :=
    ⟨m,a,out.1.1⟩
  by_cases heard : i ∈ env.members ∧ env.active i y.regime ∧ env.group i ∉ y.absent
  · simp [Observer.Distinguishes,sense,speaks,heard,out.1.2,out.2,ne]
  simp only [Observer.Distinguishes,sense,ite_eq_left speaks,ite_eq_right heard]
  exact nofun

theorem reliable_iff [Nonempty E] [Nontrivial A] :
    reliable env silent wrong deadline site A ↔
      ∀ e, silent + 2 * wrong < (groups env deadline site e).card :=
  ⟨necessary env silent wrong deadline site, sufficient env silent wrong deadline site⟩

/-- No number of extra copies improves this exact solvability
    criterion if the arriving group sets do not change. -/
theorem invariant [Nonempty E] [Nontrivial A] {J : Type} (other : Environment J G E)
    (there : J) (equal : ∀ e, groups env deadline site e = groups other deadline there e) :
    reliable env silent wrong deadline site A ↔ reliable other silent wrong deadline there A := by
  simp only [reliable_iff,equal]

theorem all_late [Nontrivial A] (e : E)
    (late : ∀ i ∈ env.members, env.active i e → ¬ reaches env.edge deadline i site) :
    ¬ reliable env silent wrong deadline site A := by
  intro ok
  have good := necessary env silent wrong deadline site ok e
  obtain ⟨_,m⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) good)
  obtain ⟨i,m,a,t,_⟩ := (member ..).mp m
  exact late i m a t

namespace Seasons

/-- Surveyors are either active every season or in a single one.
    Different surveyors can still belong to one response group. -/
inductive Role (E : Type) where
  | general
  | seasonal (season : E)
  deriving DecidableEq, Repr

open Role

def serves (e : E) (i : Role E) := i = general ∨ i = seasonal e

def localNet (members : Finset (Role E)) (risk : Role E → G) :
    Environment (Role E) G E where
  edge i j := i ≠ j
  members := members
  active i e := serves e i
  group := risk

theorem near (i : Role E) : reaches (fun x y : Role E => x ≠ y) 1 i general :=
  ⟨⟨i,eq_or_ne ..⟩,rfl⟩

variable [DecidableEq E] (team : Finset (Role E))

theorem active_roles (e : E) :
    groups (localNet team id) 1 general e = team ∩ {general,seasonal e} := by
  ext i
  rw [member]
  simp only [localNet, Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,near]
  cases i <;> simp [serves]

theorem without_loss [Nonempty E] :
    reliable (localNet team id) 0 0 1 general Bool ↔
      general ∈ team ∨ ∀ e, seasonal e ∈ team := by
  rw [reliable_iff]
  simp only [active_roles,show 0 + 2 * 0 = 0 by decide,Finset.card_pos]
  constructor
  · intro h
    by_cases g : general ∈ team
    · exact .inl g
    right
    intro e
    obtain ⟨i,h⟩ := h e
    simp only [Finset.mem_inter, Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with ⟨m,rfl|rfl⟩
    · contradiction
    exact m
  rintro (g|special) e
  · exact ⟨general,by simp [g]⟩
  exact ⟨seasonal e,by simp [special]⟩

theorem one_loss [Nonempty E] :
    reliable (localNet team id) 1 0 1 general Bool ↔
      general ∈ team ∧ ∀ e, seasonal e ∈ team := by
  rw [reliable_iff]
  have two (e : E) : ({general,seasonal e} : Finset (Role E)).card = 2 := by simp
  constructor
  · intro h
    have both (e : E) : ({general,seasonal e} : Finset (Role E)) ⊆ team := by
      have test := h e
      rw [active_roles] at test
      have eq := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right (s₁ := team) (s₂ := {general,seasonal e}))
        (by rw [two]; exact test)
      exact eq ▸ Finset.inter_subset_left
    exact ⟨both (Classical.arbitrary E) (by simp),fun e => both e (by simp)⟩
  rintro ⟨g,s⟩ e
  have sub : ({general,seasonal e} : Finset (Role E)) ⊆ team := by
    intro i mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact g
    exact s e
  rw [active_roles,Finset.inter_eq_right.mpr sub,two]
  decide

omit [DecidableEq E] in
theorem same_group [Nonempty E] :
    ¬ reliable (localNet team (fun _ => false)) 1 0 1 general Bool := by
  intro ok
  have h := necessary _ _ _ _ _ ok (Classical.arbitrary E)
  have sub : groups (localNet team (fun _ => false)) 1 general (Classical.arbitrary E) ⊆ {false} := by
    intro g m
    obtain ⟨_,_,_,_,rfl⟩ := (member ..).mp m
    exact Finset.mem_singleton_self _
  have := Finset.card_le_card sub
  rw [Finset.card_singleton] at this
  omega

def year : Finset (Role Bool) := {general,seasonal false,seasonal true}

theorem annual :
    reliable (localNet ({general} : Finset (Role Bool)) id) 0 0 1 general Bool ∧
    reliable (localNet {seasonal false,seasonal true} id) 0 0 1 general Bool ∧
    ¬ reliable (localNet {seasonal true} id) 0 0 1 general Bool ∧
    reliable (localNet year id) 1 0 1 general Bool ∧
    ¬ reliable (localNet year (fun _ => false)) 1 0 1 general Bool := by
  refine ⟨(without_loss _).mpr (by decide), (without_loss _).mpr (by decide),
    fun h => ?_, (one_loss year).mpr (by decide), same_group year⟩
  have wrong := (without_loss _).mp h
  simp at wrong

end Seasons

end Mettapedia.CognitiveArchitecture.CollectiveAgency.ResponseDiversity
