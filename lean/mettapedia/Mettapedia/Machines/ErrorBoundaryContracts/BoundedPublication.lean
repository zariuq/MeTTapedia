module

public import Mettapedia.Machines.ErrorBoundaryContracts.BranchOutcomes
public import Mettapedia.Machines.VisiblePrefixAdapter.Inspections
public import Mettapedia.Machines.RunContracts.Completion

/-!
# Finite-prefix publication with provisional diagnostics

The preferred prefix uses the existing visible-prefix adapter. An
error occurrence does not fill a preferred slot. Its fallback value
is considered only after the producer has reported exhaustion.
The finite offered list is not by itself evidence of exhaustion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ErrorBoundaryContracts.BoundedPublication

open RunContracts.ScopedOutcome (Outcome)
open RunContracts.Completion (ProducerStop ObservationComplete)
open BranchOutcomes (Alternatives publish)
open OrderedProtocol.Completion
open VisiblePrefixAdapter renaming State → Cursor
open VisiblePrefixAdapter (answers run start Terminal meaning_terminal run_meaning
  inspected_partition terminal_after_length run_append_after_bound)

variable {A E S : Type}

def preferred (item : Outcome A E) : Option (Outcome A E) :=
  if item.isValue then some item else none

theorem preferred_filter (source : Alternatives A E) :
    source.filterMap preferred = source.filter Outcome.isValue := by
  induction source with
  | nil => rfl
  | cons item rest ih => cases item <;> simp [preferred, Outcome.isValue, List.filter_cons, ih]

theorem publish_preferred (source : Alternatives A E) :
    publish source = if (source.filterMap preferred).isEmpty then source else source.filterMap preferred := by
  rw [preferred_filter]
  unfold publish SuccessPriorityRel.select
  simp only [Bool.not_not]
  by_cases found : source.any Outcome.isValue = true
  · obtain ⟨item, inSource, good⟩ := List.any_eq_true.mp found
    have inGood : item ∈ source.filter Outcome.isValue := List.mem_filter.mpr ⟨inSource, good⟩
    have nonempty : source.filter Outcome.isValue ≠ [] := by
      intro empty
      rw [empty] at inGood
      exact List.not_mem_nil inGood
    simp [found, List.isEmpty_eq_false_iff.mpr nonempty]
  · have declined : source.any Outcome.isValue = false := Bool.eq_false_iff.mpr found
    have empty : source.filter Outcome.isValue = [] :=
      List.filter_eq_nil_iff.mpr fun item member => by simp [List.any_eq_false.mp declined item member]
    simp [found, empty]

def selectCompleted (bound : Nat) (source : Alternatives A E) : Alternatives A E :=
  (publish source).take bound

structure Report (S A E : Type) where
  answers : Alternatives A E
  stop : ProducerStop S E
  inspected : Nat

def stopped (cursor : Cursor (Outcome A E) (Outcome A E)) (sourceEnd : RunStop S) :
    ProducerStop S E :=
  if cursor.remaining = 0 then .demandSatisfied
  else if cursor.source.isEmpty then .observed sourceEnd
  else .observed (.interrupted .fuelExhausted)

def finish (bound : Nat) (source : Alternatives A E)
    (cursor : Cursor (Outcome A E) (Outcome A E)) (sourceEnd : RunStop S) : Report S A E :=
  let reason := stopped cursor sourceEnd
  let found := answers cursor
  let visible := match reason with
    | .observed .complete =>
      if found.isEmpty then (source.take cursor.inspected).take bound else found
    | _ => found
  ⟨visible, reason, cursor.inspected⟩

def observe (bound fuel : Nat) (source : Alternatives A E) (sourceEnd : RunStop S) : Report S A E :=
  finish bound source (run preferred fuel (start bound source)) sourceEnd

private theorem preferred_at_terminal {bound fuel : Nat} {source : Alternatives A E}
    (terminal : Terminal (run preferred fuel (start bound source))) :
    answers (run preferred fuel (start bound source)) = (source.filterMap preferred).take bound := by
  rw [← meaning_terminal preferred _ terminal, run_meaning]
  rfl

theorem exact_on_closed_producer (bound fuel : Nat) (source : Alternatives A E)
    (terminal : Terminal (run preferred fuel (start bound source))) :
    (observe bound fuel source (RunStop.complete : RunStop S)).answers = selectCompleted bound source := by
  let cursor := run preferred fuel (start bound source)
  have projected : answers cursor = (source.filterMap preferred).take bound :=
    preferred_at_terminal terminal
  have ⟨partition, _, emitted, allowance⟩ := inspected_partition preferred bound fuel source
  change (finish bound source cursor (RunStop.complete : RunStop S)).answers = _
  rw [selectCompleted, publish_preferred]
  by_cases met : cursor.remaining = 0
  · change bound = cursor.remaining + (answers cursor).length at allowance
    rw [met, Nat.zero_add] at allowance
    by_cases zero : bound = 0
    · have noAnswers : answers cursor = [] := List.length_eq_zero_iff.mp (allowance.symm.trans zero)
      simp [finish, stopped, met, noAnswers, zero]
    · have full : (source.filterMap preferred).isEmpty = false := by
        apply List.isEmpty_eq_false_iff.mpr
        intro empty
        simp [projected, empty] at allowance
        exact zero allowance
      simp [finish, stopped, met, projected, full]
  · have empty : cursor.source = [] := terminal.resolve_left met
    have seen : source.take cursor.inspected = source := by
      change source = source.take cursor.inspected ++ cursor.source at partition
      rw [empty, List.append_nil] at partition
      exact partition.symm
    have all : answers cursor = source.filterMap preferred := by
      change answers cursor = (source.take cursor.inspected).filterMap preferred at emitted
      rwa [seen] at emitted
    have noSuffix : cursor.source.isEmpty = true := by simp [empty]
    by_cases none : (source.filterMap preferred).isEmpty = true
    · simp [finish, stopped, met, noSuffix, all, none, seen]
    · calc
        _ = answers cursor := by simp [finish, stopped, met, noSuffix, all, none]
        _ = _ := by simpa only [if_neg none] using projected

/-- The bounded publication is the demanded prefix of the independent
completed priority rule. This theorem does not require a bound on
how many failures precede the final demanded success. -/
theorem select_exact (bound : Nat) (source : Alternatives A E) :
    (observe bound source.length source (RunStop.complete : RunStop S)).answers =
      selectCompleted bound source :=
  exact_on_closed_producer _ _ _ (terminal_after_length preferred source bound [] 0)

theorem once_exact (source : Alternatives A E) :
    (observe 1 source.length source (RunStop.complete : RunStop S)).answers.head? =
      (publish source).head? := by
  rw [select_exact, selectCompleted]
  cases publish source <;> rfl

theorem collapse_exact (source : Alternatives A E) :
    (observe (source.length + 1) source.length source (RunStop.complete : RunStop S)).answers =
      publish source := by
  rw [select_exact, selectCompleted, List.take_of_length_le]
  rw [publish_preferred]
  split
  · omega
  · rw [preferred_filter]
    exact (List.length_filter_le _ _).trans (Nat.le_succ _)

theorem result_bound (bound fuel : Nat) (source : Alternatives A E) (sourceEnd : RunStop S) :
    (observe bound fuel source sourceEnd).answers.length ≤ bound := by
  let cursor := run preferred fuel (start bound source)
  have layout := (inspected_partition preferred bound fuel source).2.2.2
  change bound = cursor.remaining + (answers cursor).length at layout
  have fits : (answers cursor).length ≤ bound := by omega
  change (finish bound source cursor sourceEnd).answers.length ≤ bound
  dsimp only [finish]
  split <;> first | exact fits | (split <;> first | exact fits | exact List.length_take_le _ _)

theorem interruption_has_no_fallback (bound fuel : Nat) (source : Alternatives A E)
    (why : ResourceInterruption) :
    (observe bound fuel source (RunStop.interrupted why : RunStop S)).answers =
      answers (run preferred fuel (start bound source)) := by
  unfold observe finish stopped
  split
  · rfl
  · split <;> rfl

/-- The bound licenses a cut, not a claim that the producer ended.
No further occurrence, including an error, can change this readout. -/
theorem extension_after_bound (bound fuel : Nat) (source suffix : Alternatives A E)
    (end₁ end₂ : RunStop S) (met : (run preferred fuel (start bound source)).remaining = 0) :
    observe bound fuel (source ++ suffix) end₂ = observe bound fuel source end₁ := by
  unfold observe
  have extension := run_append_after_bound preferred fuel (start bound source) suffix met
  change run preferred fuel (start bound (source ++ suffix)) = _ at extension
  rw [extension]
  simp [finish, stopped, met, answers]

namespace Examples

def mixed : Alternatives Nat String :=
  [.raised "first", .value 7, .raised "third", .value 8, .value 9]

theorem counting_errors_loses_a_value :
    (observe 2 5 mixed (RunStop.complete : RunStop Unit)).answers = [.value 7, .value 8] ∧
    publish (mixed.take 2) = [.value 7] := by decide +kernel

theorem two_successes_inspect_four_occurrences :
    (observe 2 5 mixed (RunStop.complete : RunStop Unit)).inspected = 4 := rfl

def onlyErrors : Alternatives Nat String := [.raised "one", .raised "two", .raised "three"]

theorem errors_are_bounded_only_at_publication :
    (observe 2 3 onlyErrors (RunStop.complete : RunStop Unit)).answers = [.raised "one", .raised "two"] ∧
    (observe 2 3 onlyErrors (RunStop.complete : RunStop Unit)).inspected = 3 := by decide +kernel

theorem an_unfinished_error_prefix_is_not_published :
    (observe 2 2 onlyErrors (RunStop.complete : RunStop Unit)).answers = [] ∧
    (observe 2 2 onlyErrors (RunStop.complete : RunStop Unit)).stop =
      .observed (.interrupted .fuelExhausted) := ⟨rfl, rfl⟩

theorem fewer_successes_are_not_padded :
    (observe 3 2 ([.raised "bad", .value 7] : Alternatives Nat String)
      (RunStop.complete : RunStop Unit)).answers = [.value 7] := rfl

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.BoundedPublication
