module

public import Mettapedia.Logic.WorldModel.SeparatingCatalogues

/-!
# Least answers under arbitrary unions of declared theories

One observer asks only whether q follows, both now and after merging
any other declared base. The profile of the countermodels of q,
closed downwards, is the exact information. If realizable theories
are closed under unions of nonempty chains, it has an intersection
implementation using only the maximal refuting theories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.CountermodelProfiles

open Mettapedia.Logic.TheoryModel CommitmentFrontier
open Satisfaction SeparatingCatalogues Set

variable {M S V : Type*} (sat : M → S → Prop) (q : S)

def residual (B : Set S) : Set (Set S) :=
  {E | ∃ m ∈ (answer sat B q).refuting, E ⊆ profile sat m}

theorem mem_residual (B E : Set S) :
    E ∈ residual sat q B ↔ ¬ Entails sat (B ∪ E) q := by
  constructor
  · rintro ⟨m,⟨model,no⟩,more⟩ valid
    exact no (valid (m := m) ((models_union ..).symm ▸ ⟨model,fun _ h => more h⟩))
  intro invalid
  by_contra h
  apply invalid
  intro m model
  rw [models_union] at model
  by_contra no
  exact h ⟨m,⟨model.1,no⟩,fun _ x => model.2 x⟩

/-- A profile represents all future tests, not just the present one. -/
theorem eq_iff (B C : Set S) :
    residual sat q B = residual sat q C ↔
      ∀ E, Entails sat (B ∪ E) q ↔ Entails sat (C ∪ E) q := by
  rw [Set.ext_iff]
  simp only [mem_residual,not_iff_not]

theorem verdict (B : Set S) : (∅ : Set S) ∉ residual sat q B ↔ Entails sat B q := by
  rw [mem_residual,union_empty,not_not]

theorem antitone : Antitone (residual sat q) := by
  rintro B C sub E ⟨m,⟨model,no⟩,yes⟩
  exact ⟨m,⟨fun _ h => model (sub h),no⟩,yes⟩

/-- Adding an already implicit base does not change any observation. -/
theorem absorbs {B C : Set S} (le : residual sat q B ⊆ residual sat q C) :
    residual sat q B ⊆ residual sat q (B ∪ C) := by
  rintro E ⟨m,⟨model,no⟩,more⟩
  have compatible : B ∪ E ∈ residual sat q B :=
    ⟨m,⟨model,no⟩,union_subset (fun _ h => model h) more⟩
  obtain ⟨n,⟨inside,out⟩,all⟩ := le compatible
  exact ⟨n,⟨fun _ h => h.elim (fun a => all (Or.inl a)) (fun b => inside b),out⟩,
    fun _ h => all (Or.inr h)⟩

theorem lower_iff {D B C : Set S} :
    residual sat q D ⊆ residual sat q (B ∪ C) ↔
      residual sat q D ⊆ residual sat q B ∩ residual sat q C := by
  constructor
  · intro h
    exact subset_inter (h.trans (antitone sat q subset_union_left))
      (h.trans (antitone sat q subset_union_right))
  intro h
  have one := absorbs sat q (h.trans inter_subset_left)
  have two := absorbs sat q (show residual sat q (D ∪ B) ⊆ residual sat q C from
    (antitone sat q subset_union_left).trans (h.trans inter_subset_right))
  rw [Set.union_assoc] at two
  exact one.trans (two.trans (antitone sat q subset_union_right))

/-- The largest union of realizable profiles below the intersection.
    Mere intersection can overstate the common possibilities. -/
def combine (left right : Set (Set S)) :=
  {E | ∃ D : Set S, residual sat q D ⊆ left ∩ right ∧ E ∈ residual sat q D}

theorem exact_merge (B C : Set S) :
    combine sat q (residual sat q B) (residual sat q C) = residual sat q (B ∪ C) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,h,m⟩
    exact (lower_iff ..).mpr h m
  exact fun _ mem => ⟨_,(lower_iff ..).mp (Subset.refl _),mem⟩

/-- A revision map which forgets the supporting half as well as
    countermodels dominated by others. -/
@[instance_reducible]
def summaryWorld : MonoidalWorldModel (Set S) S (Set (Set S)) where
  revise := (· ∪ ·)
  empty := ∅
  extract B q := residual sat q B
  revise_assoc := union_assoc
  revise_empty_left := empty_union
  revise_empty_right := union_empty

def forgetModels : @RevisionMap (Set S) S (Possibilities M) (Set S) S (Set (Set S))
    (world sat).toWorldModel (summaryWorld sat).toWorldModel :=
  letI := (world sat).toWorldModel
  letI := (summaryWorld sat).toWorldModel
  { state := id
    query := id
    value := fun P => {E | ∃ m ∈ P.refuting, E ⊆ profile sat m}
    observe := fun _ _ => rfl
    empty := rfl
    revise := fun _ _ => rfl }

/-- A candidate summary need only decide one specified consequence
    and admit a binary operation combining any two summaries. -/
def sufficient (summary : Set S → V) :=
  ∃ (read : V → Prop) (merge : V → V → V),
    (∀ B, read (summary B) ↔ Entails sat B q) ∧
    ∀ B C, merge (summary B) (summary C) = summary (B ∪ C)

theorem least :
    sufficient sat q (residual sat q) ∧
    ∀ (summary : Set S → V), sufficient sat q summary →
      ∃ recover : V → Set (Set S), ∀ B, recover (summary B) = residual sat q B := by
  refine ⟨⟨fun D => ∅ ∉ D,combine sat q,verdict sat q,exact_merge sat q⟩,?_⟩
  rintro summary ⟨read,merge,ok,law⟩
  refine ⟨fun v => {E | ¬ read (merge v (summary E))},fun B => ?_⟩
  ext E
  exact (not_congr (show read (merge (summary B) (summary E)) ↔ Entails sat (B ∪ E) q by
    rw [law,ok])).trans (mem_residual ..).symm

def probes (B : Set S) : Set (Set S) :=
  {T | Maximal (· ∈ counterTheories sat ∅ q) T ∧ B ⊆ T}

theorem merge_probes (B C : Set S) :
    probes sat q (B ∪ C) = probes sat q B ∩ probes sat q C := by
  ext T
  simp only [probes,mem_ofPred_eq,mem_inter_iff,union_subset_iff]
  tauto

theorem probes_of_residual (B : Set S) :
    probes sat q B = {T | Maximal (· ∈ counterTheories sat ∅ q) T ∧ T ∈ residual sat q B} := by
  ext T
  constructor
  · rintro ⟨max,sub⟩
    obtain ⟨m,bad,rfl⟩ := max.1
    exact ⟨max,m,⟨fun _ h => sub h,bad.2⟩,Subset.refl _⟩
  rintro ⟨max,m,⟨here,no⟩,sub⟩
  have above := max.2 (show profile sat m ∈ counterTheories sat ∅ q from
    ⟨m,⟨by simp,no⟩,rfl⟩) sub
  exact ⟨max,fun _ h => above (here h)⟩

theorem residual_of_probes (closed : chainClosed sat) (B : Set S) :
    residual sat q B = {E | ∃ T ∈ probes sat q B, E ⊆ T} := by
  ext E
  constructor
  · rintro ⟨m,⟨here,no⟩,inc⟩
    obtain ⟨T,le,h⟩ := extend sat ∅ closed q (T := profile sat m) ⟨m,⟨by simp,no⟩,rfl⟩
    exact ⟨T,⟨h,fun _ b => le (here b)⟩,inc.trans le⟩
  rintro ⟨T,⟨max,sub⟩,inc⟩
  obtain ⟨m,bad,rfl⟩ := max.1
  exact ⟨m,⟨fun _ h => sub h,bad.2⟩,inc⟩

theorem probes_least (closed : chainClosed sat) :
    sufficient sat q (probes sat q) ∧
    ∀ (summary : Set S → V), sufficient sat q summary →
      ∃ recover : V → Set (Set S), ∀ B, recover (summary B) = probes sat q B := by
  constructor
  · refine ⟨fun D => D = ∅,(· ∩ ·),?_,fun B C => (merge_probes sat q B C).symm⟩
    intro B
    rw [← verdict,residual_of_probes sat q closed]
    simp [Set.eq_empty_iff_forall_notMem]
  intro summary h
  obtain ⟨get,law⟩ := (least sat q).2 summary h
  exact ⟨fun v => {T | Maximal (· ∈ counterTheories sat ∅ q) T ∧ T ∈ get v},
    fun B => by simp only [law,probes_of_residual]⟩

namespace Controls

open Satisfaction.Control

theorem not_intersection :
    residual holds .both ({.left} ∪ {.right}) ≠
      residual holds .both {.left} ∩ residual holds .both {.right} := by
  intro same
  obtain ⟨one,two,both,_⟩ := verdicts_do_not_merge
  have wrong := (verdict holds _ _).mpr both
  rw [same] at wrong
  exact wrong ⟨by_contra fun h => one ((verdict ..).mp h),
    by_contra fun h => two ((verdict ..).mp h)⟩

/-- Even the refuting half of the full possibility pair is too
    fine for some questions. The weaker valuation (false,false) is
    dominated by (true,false) on all positive premises. -/
theorem smaller :
    (answer holds ∅ .right).refuting ≠ (answer holds {.left} .right).refuting ∧
    residual holds .right ∅ = residual holds .right {.left} := by
  constructor
  · intro eq
    have mem : (false,false) ∈ (answer holds ∅ .right).refuting :=
      ⟨by simp,by simp [holds]⟩
    rw [eq] at mem
    cases mem.1 (show Atom.left ∈ ({.left} : Set Atom) from rfl)
  apply Set.Subset.antisymm _ (antitone holds _ (Set.empty_subset _))
  rintro E ⟨⟨a,b⟩,⟨_,bad⟩,sub⟩
  refine ⟨(true,b),⟨?_,bad⟩,?_⟩
  · rintro _ m
    obtain rfl := mem_singleton_iff.mp m
    rfl
  intro q h
  have satisfied : holds (a,b) q := sub h
  change holds (true,b) q
  cases q <;> simp_all [holds]

/-- Asking an additional question can distinguish the very same bases. -/
theorem other_query :
    residual holds .left ∅ ≠ residual holds .left {.left} := by
  intro eq
  have there : Entails holds {.left} .left := fun _ h => h rfl
  have here := (verdict ..).mpr there
  rw [← eq,verdict] at here
  cases here (m := (false,false)) (by simp)

end Controls

/-- With every question permitted, even the *present* answers
    recover the set of possible structures. Nothing requires recovering
    a list of the axioms originally used to specify it. -/
theorem whole_language {B C : Set S} :
    (∀ p, residual sat p B = residual sat p C) ↔ models sat B = models sat C := by
  constructor
  · intro equality
    apply (all_answers sat ..).mp
    intro p
    rw [← verdict,← verdict, equality]
  intro equal p
  apply (eq_iff ..).mpr
  intro E
  have same : models sat (B ∪ E) = models sat (C ∪ E) := by
    rw [models_union,models_union,equal]
  exact (all_answers sat ..).mpr same p

/-- A maximal countertheory is a possible state; it keeps the
    original language and answers sentences by membership. -/
def CounterTheory := {T : Set S // Maximal (· ∈ counterTheories sat ∅ q) T}

def accepts (t : CounterTheory sat q) (a : S) := a ∈ t.val

theorem models_iff (closed : chainClosed sat) (B C : Set S) :
    models (accepts sat q) B = models (accepts sat q) C ↔
      residual sat q B = residual sat q C := by
  constructor
  · intro eq
    have same : probes sat q B = probes sat q C := by
      ext T
      constructor
      · rintro ⟨max,inside⟩
        have m : (⟨T,max⟩ : CounterTheory sat q) ∈ models (accepts sat q) C := by
          rw [← eq]
          exact fun _ h => inside h
        exact ⟨max,fun _ h => m h⟩
      rintro ⟨max,inside⟩
      have m : (⟨T,max⟩ : CounterTheory sat q) ∈ models (accepts sat q) B := by
        rw [eq]
        exact fun _ h => inside h
      exact ⟨max,fun _ h => m h⟩
    rw [residual_of_probes sat q closed B,residual_of_probes sat q closed C,same]
  intro eq
  have same : probes sat q B = probes sat q C := by
    simp only [probes_of_residual,eq]
  ext T
  have member (E : Set S) : T ∈ models (accepts sat q) E ↔ T.val ∈ probes sat q E :=
    ⟨fun h => ⟨T.property,fun _ m => h m⟩,fun h _ m => h.2 m⟩
  rw [member,member,same]

end Mettapedia.Logic.WorldModel.CountermodelProfiles
