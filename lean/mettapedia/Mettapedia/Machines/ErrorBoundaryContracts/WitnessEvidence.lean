module

public import Mettapedia.Machines.ErrorBoundaryContracts.BoundedPublication
import all Batteries.Data.Except

/-!
# Evidence of a witness and evidence of absence

Presence can use an actual value. Absence needs an exhausted search
without a value or a reported diagnostic. An unhandled fault or an
unfinished search cannot justify negation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ErrorBoundaryContracts.WitnessEvidence

open BranchOutcomes (Alternatives publish)
open BoundedPublication (Report observe selectCompleted select_exact)
open RunContracts.ScopedOutcome (Outcome)
open RunContracts.Completion (ProducerStop)

variable {A E S : Type}

inductive Evidence (E : Type) where
  | present
  | absent
  | diagnostic (first : E) (rest : List E)
  | undecided
  deriving DecidableEq, Repr

def Evidence.negation : Evidence E → Except (E × List E) (Option Bool)
  | .present => .ok (some false)
  | .absent => .ok (some true)
  | .diagnostic fault rest => .error (fault, rest)
  | .undecided => .ok none

def fault? : Outcome A E → Option E
  | .value _ => none
  | .raised fault => some fault

def completed (batch : Alternatives A E) : Evidence E :=
  if batch.any Outcome.isValue then .present
  else match batch.filterMap fault? with
    | [] => .absent
    | fault :: rest => .diagnostic fault rest

def read (report : Report S A E) : Evidence E :=
  match report.stop with
  | .fault error => .diagnostic error []
  | .observed .complete => completed report.answers
  | _ => if report.answers.any Outcome.isValue then .present else .undecided

theorem completed_absent_iff (batch : Alternatives A E) :
    completed batch = .absent ↔ batch = [] := by
  cases batch with
  | nil => simp [completed]
  | cons head tail =>
    cases head with
    | value value => simp [completed, Outcome.isValue]
    | raised error =>
      simp only [completed, List.any_cons, Outcome.isValue, Bool.false_or, List.filterMap_cons, fault?]
      split <;> simp

theorem absence_needs_exhaustion (report : Report S A E) (absent : read report = .absent) :
    report.stop = .observed .complete ∧ report.answers = [] := by
  rcases report with ⟨answers, stop, inspected⟩
  cases stop with
  | fault fault => simp [read] at absent
  | demandSatisfied =>
    change (if answers.any Outcome.isValue then Evidence.present else .undecided) = .absent at absent
    split at absent <;> cases absent
  | observed reason =>
    cases reason with
    | complete => exact ⟨rfl, (completed_absent_iff answers).mp absent⟩
    | depthCut frontier live =>
      change (if answers.any Outcome.isValue then Evidence.present else .undecided) = .absent at absent
      split at absent <;> cases absent
    | interrupted reason =>
      change (if answers.any Outcome.isValue then Evidence.present else .undecided) = .absent at absent
      split at absent <;> cases absent

theorem a_witness_is_enough (report : Report S A E)
    (noFault : ∀ error, report.stop ≠ .fault error)
    (seen : report.answers.any Outcome.isValue = true) : read report = .present := by
  rcases report with ⟨answers, stop, inspected⟩
  cases stop with
  | fault error => exact (noFault error rfl).elim
  | demandSatisfied => simp only [read, seen, if_true]
  | observed reason => cases reason <;> simp [read, completed, seen]

theorem successful_negation_needs_absence (report : Report S A E) :
    (read report).negation = .ok (some true) ↔ read report = .absent := by
  cases evaluated : read report <;> simp [Evidence.negation]

theorem select_absence_iff (bound : Nat) (source : Alternatives A E) :
    read (observe (bound + 1) source.length source (RunStop.complete : RunStop S)) = .absent ↔
      source = [] := by
  constructor
  · intro absent
    have answers := (absence_needs_exhaustion _ absent).2
    rw [select_exact, selectCompleted] at answers
    have none := (List.take_eq_nil_iff.mp answers).resolve_left (Nat.succ_ne_zero bound)
    exact (OrderedProtocol.Completion.SuccessPriorityRel.select_eq_nil_iff _ _).mp none
  · rintro rfl
    rfl

namespace Examples

def onlyFault : Alternatives Bool String := [.raised "bad argument"]

theorem the_fault_does_not_authorize_negation :
    (read (observe 1 1 onlyFault (RunStop.complete : RunStop Unit))).negation =
      .error ("bad argument", []) := rfl

theorem discarding_the_fault_would_prove_a_false_absence :
    (completed (onlyFault.filter Outcome.isValue)).negation = .ok (some true) ∧
    (read (observe 1 1 onlyFault (RunStop.complete : RunStop Unit))).negation ≠ .ok (some true) := by
  decide +kernel

theorem false_is_an_observed_value :
    read (observe 1 1 ([.value false] : Alternatives Bool String) (RunStop.complete : RunStop Unit)) =
      .present := rfl

theorem no_fuel_is_not_a_negative_answer :
    (read (observe 1 0 onlyFault (RunStop.complete : RunStop Unit))).negation = .ok none := rfl

theorem a_bound_of_zero_does_not_check_absence :
    read (observe 0 0 ([] : Alternatives Bool String) (RunStop.complete : RunStop Unit)) =
      .undecided := rfl

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.WitnessEvidence
