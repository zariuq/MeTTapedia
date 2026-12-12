module

public import Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics
public import Mettapedia.Machines.ErrorBoundaryContracts.ResultObservation
import all Batteries.Data.Except

/-!
# Collections at a scoped raise

An ordinary collection is interrupted by the first unhandled raise it
actually encounters. A dispatch may instead recover a raising path,
without removing other alternatives. This recovery has to be supplied
by the producer's scope; a collector cannot infer it from data.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ErrorBoundaryContracts.ScopedCollection

open BranchOutcomes (Alternatives values)
open BoundedPublication (Report)
open RunContracts.ScopedOutcome (Outcome)
open RunContracts.Completion (ProducerStop)
open ResultObservation (scopeResults atomicCollect fromResult branchResults value_only_policies_agree)

variable {A E S : Type}

inductive FaultPolicy where
  | propagate
  | recoverPath
  deriving DecidableEq, Repr

def nextInspection (report : Report S A E) : Report S A E :=
  { report with inspected := report.inspected + 1 }

def prepend (value : A) (report : Report S A E) : Report S A E :=
  { nextInspection report with answers := match report.stop with
    | .fault _ => []
    | _ => .value value :: report.answers }

/-- A bound stops the producer before any further occurrence is inspected.
A reached, unhandled raise aborts the collection, including values
buffered before that raise. A recovered path spends an inspection but
does not spend an answer slot. -/
def collect (policy : FaultPolicy) (sourceEnd : RunStop S) :
    Nat → Nat → Alternatives A E → Report S A E
  | _, 0, _ => ⟨[], .demandSatisfied, 0⟩
  | _, _ + 1, [] => ⟨[], .observed sourceEnd, 0⟩
  | 0, _ + 1, _ :: _ => ⟨[], .observed (.interrupted .fuelExhausted), 0⟩
  | fuel + 1, bound + 1, .value value :: rest =>
      prepend value (collect policy sourceEnd fuel bound rest)
  | fuel + 1, bound + 1, .raised error :: rest =>
      match policy with
      | .propagate => ⟨[], .fault error, 1⟩
      | .recoverPath => nextInspection (collect policy sourceEnd fuel (bound + 1) rest)

def result (report : Report S A E) : Option (Except E (List A)) :=
  match report.stop with
  | .fault error => some (.error error)
  | .demandSatisfied | .observed .complete => some (.ok (values report.answers))
  | _ => none

theorem nextInspection_result (report : Report S A E) :
    result (nextInspection report) = result report := rfl

theorem prepend_result (value : A) (report : Report S A E) :
    result (prepend value report) = (result report).map (Except.map (value :: ·)) := by
  cases report with
  | mk answers stop inspected =>
    cases stop with
    | fault error => rfl
    | demandSatisfied => rfl
    | observed reason => cases reason <;> rfl

/-- Denotational view of the producer's ordered returns in one scope.
An unhandled raise ends that scope; local recovery retains every other
path. Payloads of returned values are never examined here. -/
def visible (policy : FaultPolicy) (source : Alternatives A E) : List (Except E A) :=
  match policy with
  | .propagate => scopeResults source
  | .recoverPath => (values source).map Except.ok

theorem select_exact (policy : FaultPolicy) (bound : Nat) (source : Alternatives A E) :
    result (collect policy (RunStop.complete : RunStop S) source.length bound source) =
      some (atomicCollect (((visible policy source).take bound).map fromResult)) := by
  induction source generalizing bound with
  | nil => cases policy <;> cases bound <;> rfl
  | cons head rest ih =>
    cases bound with
    | zero => rfl
    | succ bound =>
      cases head with
      | value value =>
        change result (prepend value (collect policy (RunStop.complete : RunStop S) rest.length bound rest)) = _
        rw [prepend_result, ih]
        cases policy <;> rfl
      | raised error =>
        cases policy with
        | propagate => rfl
        | recoverPath =>
          change result (nextInspection (collect .recoverPath (RunStop.complete : RunStop S)
            rest.length (bound + 1) rest)) = _
          rw [nextInspection_result, ih]
          rfl

theorem atomic_scope (source : Alternatives A E) :
    atomicCollect ((scopeResults source).map fromResult) = atomicCollect source := by
  induction source with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | raised error => rfl
    | value value =>
      change (atomicCollect ((scopeResults rest).map fromResult)).map (value :: ·) =
        (atomicCollect rest).map (value :: ·)
      rw [ih]

theorem collapse_exact (source : Alternatives A E) :
    result (collect .propagate (RunStop.complete : RunStop S) source.length (source.length + 1) source) =
      some (atomicCollect source) := by
  rw [select_exact, visible, List.take_of_length_le, atomic_scope]
  have inside : (scopeResults source).length ≤ source.length := by
    simpa only [ResultObservation.branchResults_length] using
      (ResultObservation.scopeResults_prefix source).length_le
  omega

theorem recovered_select (bound : Nat) (source : Alternatives A E) :
    result (collect .recoverPath (RunStop.complete : RunStop S) source.length bound source) =
      some (.ok ((values source).take bound)) := by
  rw [select_exact, visible, ← List.map_take, List.map_map]
  exact congrArg some (value_only_policies_agree ((values source).take bound)).2

theorem same_visible_when_raise_free (source : Alternatives A E)
    (clean : ∀ item ∈ source, item.isValue = true) : visible .propagate source = visible .recoverPath source := by
  induction source with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | value value =>
      have tail := ih fun item member => clean item (List.mem_cons_of_mem _ member)
      exact congrArg (Except.ok value :: ·) tail
    | raised error => exact (Bool.false_ne_true (clean _ List.mem_cons_self)).elim

theorem ordinary_select_when_raise_free (bound : Nat) (source : Alternatives A E)
    (clean : ∀ item ∈ source, item.isValue = true) :
    result (collect .propagate (RunStop.complete : RunStop S) source.length bound source) =
      some (.ok ((values source).take bound)) := by
  calc
    _ = some (atomicCollect (((visible .propagate source).take bound).map fromResult)) :=
      select_exact .propagate bound source
    _ = some (atomicCollect (((visible .recoverPath source).take bound).map fromResult)) := by
      rw [same_visible_when_raise_free source clean]
    _ = _ := (select_exact (S := S) .recoverPath bound source).symm.trans (recovered_select bound source)

/-- If the safe bounded schedule has a different legal order, its
selected occurrences are a subbag of the same full answer bag.
It has the exact requested cardinality up to exhaustion. -/
theorem recovered_bag_prefix {scheduled canonical : Alternatives A E}
    (order : scheduled.Perm canonical) (bound : Nat) :
    ∃ chosen : List A, ∃ other : Multiset A,
      result (collect .recoverPath (RunStop.complete : RunStop S) scheduled.length bound scheduled) =
        some (.ok chosen) ∧
      chosen.length = min bound (values canonical).length ∧
      (chosen : Multiset A) + other = (values canonical : Multiset A) := by
  have same : (values scheduled).Perm (values canonical) := order.filterMap _
  refine ⟨(values scheduled).take bound, ((values scheduled).drop bound : Multiset A),
    recovered_select bound scheduled, ?_, ?_⟩
  · rw [List.length_take, same.length_eq]
  · change (((values scheduled).take bound ++ (values scheduled).drop bound : List A) : Multiset A) = _
    rw [List.take_append_drop]
    exact Multiset.coe_eq_coe.mpr same

theorem first_unhandled_raise (earlier : List A) (error : E) (later : Alternatives A E)
    (bound fuel : Nat) (sourceEnd : RunStop S) (notMet : earlier.length < bound)
    (reached : earlier.length + 1 ≤ fuel) :
    collect .propagate sourceEnd fuel bound (earlier.map Outcome.value ++ .raised error :: later) =
      ⟨[], .fault error, earlier.length + 1⟩ := by
  induction earlier generalizing bound fuel with
  | nil =>
    cases bound with
    | zero => omega
    | succ bound => cases fuel with
      | zero => omega
      | succ fuel => rfl
  | cons first rest ih =>
    cases bound with
    | zero => omega
    | succ bound =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        have restBefore : rest.length < bound := by simp only [List.length_cons] at notMet; omega
        have restReached : rest.length + 1 ≤ fuel := by simp only [List.length_cons] at reached; omega
        change prepend first (collect .propagate sourceEnd fuel bound
          (rest.map Outcome.value ++ .raised error :: later)) = _
        rw [ih bound fuel restBefore restReached]
        rfl

def inspect (policy : FaultPolicy) (bound fuel : Nat) (source : Alternatives A E) (ending : RunStop S) :
    SearchDiagnostics.Audited S A E E :=
  SearchDiagnostics.retain (collect policy ending fuel bound source) WitnessEvidence.fault? source

theorem diagnostics_do_not_change_collection (policy : FaultPolicy) (bound fuel : Nat)
    (source : Alternatives A E) (ending : RunStop S) :
    (inspect policy bound fuel source ending).plain = collect policy ending fuel bound source := rfl

namespace Examples

inductive Datum where
  | number (value : Nat)
  | errorData (message : String)
  deriving DecidableEq, Repr

def mixed : Alternatives Datum String :=
  [.value (.errorData "literal"), .raised "raised", .value (.number 7), .value (.number 8)]

theorem data_and_raised_control_do_not_share_the_limit :
    result (collect .recoverPath (RunStop.complete : RunStop Unit) 4 2 mixed) =
      some (.ok [.errorData "literal", .number 7]) ∧
    (collect .recoverPath (RunStop.complete : RunStop Unit) 4 2 mixed).inspected = 3 := by
  decide +kernel

theorem a_raise_aborts_but_an_unvisited_raise_does_not :
    result (collect .propagate (RunStop.complete : RunStop Unit) 4 1 mixed) =
      some (.ok [.errorData "literal"]) ∧
    result (collect .propagate (RunStop.complete : RunStop Unit) 4 4 mixed) =
      some (.error "raised") ∧
    (collect .propagate (RunStop.complete : RunStop Unit) 4 4 mixed).answers = [] := by
  decide +kernel

theorem recovered_raises_are_observed_but_not_answer_slots :
    (inspect .recoverPath 2 4 mixed (RunStop.complete : RunStop Unit)).diagnostics = [(1, "raised")] ∧
    (inspect .propagate 1 4 mixed (RunStop.complete : RunStop Unit)).diagnostics = [] := by decide +kernel

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.ScopedCollection
