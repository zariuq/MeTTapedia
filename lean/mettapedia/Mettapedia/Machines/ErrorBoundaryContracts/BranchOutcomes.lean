module

public import Mettapedia.Machines.OrderedProtocol.CheckedCompletion
public import Mettapedia.Machines.RunContracts.ScopedOutcome
public import Mettapedia.Machines.TypedBoundary
public import Mathlib.Data.Multiset.Bind

/-!
# Alternatives, strict dependencies, and completed publication

A failed path contributes no occurrence. A path that produces an error
contributes a tagged occurrence, not a value of the continuation's input
type. The same tagged result carrier supports a priority boundary and a
scope that treats the error as control. Publication at a priority boundary
is not distributed through an arbitrary continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel

variable {R : Type*}

theorem filter_successes (bad : R → Bool) (raw : List R) :
    (select bad raw).filter (fun x => !bad x) = raw.filter (fun x => !bad x) := by
  unfold select
  split <;> simp

theorem any_success (bad : R → Bool) (raw : List R) :
    (select bad raw).any (fun x => !bad x) = raw.any (fun x => !bad x) := by
  unfold select
  split <;> simp

theorem select_append_left (bad : R → Bool) (left right : List R) :
    select bad (select bad left ++ right) = select bad (left ++ right) := by
  by_cases earlier : left.any (fun x => !bad x) = true
  · have whole : (left ++ right).any (fun x => !bad x) = true := by simp [earlier]
    have inner : (select bad left ++ right).any (fun x => !bad x) = true := by
      simp [any_success, earlier]
    calc
      _ = (select bad left ++ right).filter (fun x => !bad x) := if_pos inner
      _ = (left ++ right).filter (fun x => !bad x) := by simp [filter_successes]
      _ = _ := (if_pos whole).symm
  · rw [show select bad left = left from if_neg earlier]

theorem select_append_right (bad : R → Bool) (left right : List R) :
    select bad (left ++ select bad right) = select bad (left ++ right) := by
  by_cases later : right.any (fun x => !bad x) = true
  · have whole : (left ++ right).any (fun x => !bad x) = true := by simp [later]
    have inner : (left ++ select bad right).any (fun x => !bad x) = true := by
      simp [any_success, later]
    calc
      _ = (left ++ select bad right).filter (fun x => !bad x) := if_pos inner
      _ = (left ++ right).filter (fun x => !bad x) := by simp [filter_successes]
      _ = _ := (if_pos whole).symm
  · rw [show select bad right = right from if_neg later]

theorem select_idempotent (bad : R → Bool) (raw : List R) :
    select bad (select bad raw) = select bad raw := by
  simpa only [List.append_nil] using select_append_left bad raw []

/-- An empty publication certifies an empty *completed* batch, not a batch
whose only occurrences were errors. -/
theorem select_eq_nil_iff (bad : R → Bool) (raw : List R) :
    select bad raw = [] ↔ raw = [] := by
  unfold select
  split
  · rename_i someSuccess
    obtain ⟨item, found, good⟩ := List.any_eq_true.mp someSuccess
    have retained : item ∈ raw.filter (fun x => !bad x) := List.mem_filter.mpr ⟨found, good⟩
    constructor
    · intro empty
      rw [empty] at retained
      exact (List.not_mem_nil retained).elim
    · intro empty
      simp [empty]
  · rfl

end Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel

namespace Mettapedia.Machines.ErrorBoundaryContracts.BranchOutcomes

open RunContracts.ScopedOutcome (Outcome)
open OrderedProtocol.Completion

variable {A B C E : Type*}

abbrev Alternatives (A E : Type*) := List (Outcome A E)

def follow (next : A → Alternatives B E) : Outcome A E → Alternatives B E
  | .value value => next value
  | .raised diagnostic => [.raised diagnostic]

def depend (before : Alternatives A E) (next : A → Alternatives B E) : Alternatives B E :=
  before.flatMap (follow next)

@[simp] theorem depend_value (value : A) (next : A → Alternatives B E) :
    depend [.value value] next = next value := by simp [depend, follow]

@[simp] theorem depend_error (diagnostic : E) (next : A → Alternatives B E) :
    depend [.raised diagnostic] next = [.raised diagnostic] := rfl

@[simp] theorem depend_empty (next : A → Alternatives B E) :
    depend [] next = [] := rfl

theorem depend_append (left right : Alternatives A E) (next : A → Alternatives B E) :
    depend (left ++ right) next = depend left next ++ depend right next :=
  List.flatMap_append

theorem depend_unit (batch : Alternatives A E) :
    depend batch (fun a => [.value a]) = batch := by
  induction batch with
  | nil => rfl
  | cons head tail ih =>
    unfold depend at ih
    cases head <;> simp [depend, follow, ih]

theorem depend_assoc (batch : Alternatives A E)
    (first : A → Alternatives B E) (second : B → Alternatives C E) :
    depend (depend batch first) second =
      depend batch (fun a => depend (first a) second) := by
  unfold depend
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro outcome _
  cases outcome <;> rfl

def dependBag (before : Multiset (Outcome A E)) (next : A → Multiset (Outcome B E)) :
    Multiset (Outcome B E) :=
  before.bind fun prior => match prior with
    | .value value => next value
    | .raised diagnostic => {.raised diagnostic}

theorem depend_bag (before : Alternatives A E) (next : A → Alternatives B E) :
    ((depend before next : Alternatives B E) : Multiset (Outcome B E)) =
      dependBag (before : Multiset (Outcome A E)) (fun a => (next a : Multiset (Outcome B E))) := by
  rw [depend, ← Multiset.coe_bind]
  apply Multiset.bind_congr
  intro outcome _
  cases outcome <;> rfl

def values (batch : Alternatives A E) : List A := batch.filterMap Outcome.value?

def publish (batch : Alternatives A E) : Alternatives A E :=
  SuccessPriorityRel.select (fun item => !item.isValue) batch

theorem publish_rel (batch : Alternatives A E) :
    SuccessPriorityRel (fun item => !item.isValue) batch (publish batch) :=
  SuccessPriorityRel.selects _ _

theorem publish_bag (batch : Alternatives A E) :
    ((publish batch : Alternatives A E) : Multiset (Outcome A E)) =
      TypedBoundary.preferSuccess Outcome.isValue (batch : Multiset (Outcome A E)) := by
  rw [TypedBoundary.preferSuccess_list]
  unfold publish SuccessPriorityRel.select
  simp only [Bool.not_not]
  by_cases seen : batch.any Outcome.isValue = true
  · obtain ⟨item, member, good⟩ := List.any_eq_true.mp seen
    have keep : item ∈ batch.filter Outcome.isValue := List.mem_filter.mpr ⟨member, good⟩
    have nonempty : batch.filter Outcome.isValue ≠ [] := by
      intro empty
      rw [empty] at keep
      exact List.not_mem_nil keep
    simp only [seen, if_true, List.isEmpty_eq_false_iff.mpr nonempty, if_false, Bool.false_eq_true]
  · have noValue : batch.any Outcome.isValue = false := Bool.eq_false_iff.mpr seen
    have allBad := List.any_eq_false.mp noValue
    have goodEmpty : batch.filter Outcome.isValue = [] :=
      List.filter_eq_nil_iff.mpr fun item member => by simp [allBad item member]
    have badFull : batch.filter (fun item => !item.isValue) = batch :=
      List.filter_eq_self.mpr fun item member => by simp [allBad item member]
    simp only [seen, goodEmpty, List.isEmpty_nil, if_true, Bool.false_eq_true, if_false, badFull]

theorem publish_values (batch : Alternatives A E) : values (publish batch) = values batch := by
  have same : ∀ xs : Alternatives A E, values (xs.filter Outcome.isValue) = values xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons item rest ih =>
      cases item with
      | value x => exact congrArg (x :: ·) ih
      | raised _ => exact ih
  unfold publish SuccessPriorityRel.select
  simp only [Bool.not_not]
  split
  · exact same batch
  · rfl

theorem depend_values (batch : Alternatives A E) (next : A → Alternatives B E) :
    values (depend batch next) = (values batch).flatMap (fun a => values (next a)) := by
  induction batch with
  | nil => rfl
  | cons head tail ih =>
    unfold values depend at ih
    cases head <;>
      simp [depend, follow, values, Outcome.value?, List.filterMap_append, List.filterMap_cons, ih]

/-- Strict contexts cannot turn an already suppressed error into a value.
The same claim for the later *error* occurrences is false. -/
theorem depend_published_values (batch : Alternatives A E) (next : A → Alternatives B E) :
    values (publish (depend (publish batch) next)) = values (publish (depend batch next)) := by
  simp only [publish_values, depend_values]

namespace Examples

def input : Alternatives Nat String := [.raised "argument", .value 5]
def cannotUse (_ : Nat) : Alternatives Nat String := [.raised "body"]

theorem success_survives_unrelated_error :
    publish ([.value 7, .raised "ignored", .value 7] : Alternatives Nat String) =
      [.value 7, .value 7] := by decide +kernel

theorem an_inner_boundary_can_change_later_diagnostics :
    publish (depend (publish input) cannotUse) = [.raised "body"] ∧
    publish (depend input cannotUse) = [.raised "argument", .raised "body"] := by decide +kernel

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.BranchOutcomes
