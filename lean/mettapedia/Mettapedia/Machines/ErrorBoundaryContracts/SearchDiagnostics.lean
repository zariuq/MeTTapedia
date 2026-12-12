module

public import Mettapedia.Machines.ErrorBoundaryContracts.WitnessEvidence

/-!
# Diagnostics from inspected occurrences

The additional observation is a read of the inspection already made.
It can expose a diagnostic that the answer publication discarded;
it cannot acquire an occurrence from the untouched suffix. Repeated
diagnostics are distinguished by their occurrence positions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics

open BranchOutcomes (Alternatives)
open BoundedPublication (Report observe preferred extension_after_bound)
open RunContracts.Completion (ProducerStop)
open RunContracts.ScopedOutcome (Outcome)
open VisiblePrefixAdapter (run start inspected_partition)

variable {Raw A E S D : Type}

def findings (classify : Raw → Option D) (source : List Raw) (inspected : Nat) :
    List (Nat × D) :=
  (source.take inspected).zipIdx.filterMap
    fun (raw, index) => (classify raw).map fun diagnostic => (index, diagnostic)

theorem findings_iff (classify : Raw → Option D) (source : List Raw)
    (inspected index : Nat) (diagnostic : D) :
    (index, diagnostic) ∈ findings classify source inspected ↔
      index < inspected ∧ ∃ raw, source[index]? = some raw ∧ classify raw = some diagnostic := by
  unfold findings
  constructor
  · intro found
    obtain ⟨⟨raw, i⟩, member, classified⟩ := List.mem_filterMap.mp found
    cases projected : classify raw with
    | none => simp [projected] at classified
    | some error =>
      have same : (i, error) = (index, diagnostic) := Option.some.inj
        (by simpa only [projected, Option.map_some] using classified)
      cases same
      have read := List.mem_zipIdx_iff_getElem?.mp member
      rw [List.getElem?_take] at read
      split at read
      · rename_i inside
        exact ⟨inside, raw, read, projected⟩
      · cases read
  · rintro ⟨inside, raw, read, classified⟩
    apply List.mem_filterMap.mpr
    refine ⟨(raw, index), List.mem_zipIdx_iff_getElem?.mpr ?_, ?_⟩
    · simpa only [List.getElem?_take_of_lt inside] using read
    · simp [classified]

structure Audited (S A E D : Type) where
  plain : Report S A E
  diagnostics : List (Nat × D)

def retain (report : Report S A E) (classify : Raw → Option D) (source : List Raw) : Audited S A E D :=
  ⟨report, findings classify source report.inspected⟩

def finished (report : Report S A E) : Bool :=
  match report.stop with
  | .observed .complete => true
  | _ => false

theorem finished_iff (report : Report S A E) :
    finished report = true ↔ report.stop = .observed .complete := by
  rcases report with ⟨_, stop, _⟩
  cases stop with
  | observed reason => cases reason <;> simp [finished]
  | demandSatisfied => simp [finished]
  | fault _ => simp [finished]

/-- Keep the observed HE errors, including those elided by priority.
The trace's diagnostic payload may carry a source position or a branch
identity independently of this observation's chronological index. -/
def inspect (bound fuel : Nat) (source : Alternatives A E) (sourceEnd : RunStop S) : Audited S A E E :=
  retain (observe bound fuel source sourceEnd) WitnessEvidence.fault? source

theorem same_answers_and_stop (bound fuel : Nat) (source : Alternatives A E) (sourceEnd : RunStop S) :
    (inspect bound fuel source sourceEnd).plain = observe bound fuel source sourceEnd := rfl

theorem exactly_the_inspected_errors (bound fuel : Nat) (source : Alternatives A E) (sourceEnd : RunStop S)
    (index : Nat) (error : E) :
    (index, error) ∈ (inspect bound fuel source sourceEnd).diagnostics ↔
      index < (observe bound fuel source sourceEnd).inspected ∧
      source[index]? = some (.raised error) := by
  change (index, error) ∈ findings WitnessEvidence.fault? source (observe bound fuel source sourceEnd).inspected ↔ _
  rw [findings_iff]
  constructor
  · rintro ⟨inside, raw, read, tagged⟩
    cases raw with
    | value _ => cases tagged
    | raised diagnostic =>
      exact ⟨inside, (Option.some.inj tagged) ▸ read⟩
  · rintro ⟨inside, read⟩
    exact ⟨inside, .raised error, read, rfl⟩

/-- Prefix observers never inspect a further alternative merely in order
to add diagnostics to the report. -/
theorem inspection_keeps_an_unseen_suffix (bound fuel : Nat) (source suffix : Alternatives A E)
    (firstEnd laterEnd : RunStop S) (met : (run preferred fuel (start bound source)).remaining = 0) :
    inspect bound fuel (source ++ suffix) laterEnd = inspect bound fuel source firstEnd := by
  have quiet := extension_after_bound bound fuel source suffix firstEnd laterEnd met
  have small := (inspected_partition preferred bound fuel source).2.1
  change (observe bound fuel source firstEnd).inspected ≤ source.length at small
  unfold inspect retain findings
  rw [quiet, List.take_append_of_le_length small]

namespace Examples

def source : Alternatives Nat String := [.raised "seen", .value 7, .raised "unvisited"]

theorem a_success_does_not_erase_a_seen_diagnostic :
    (inspect 1 3 source (RunStop.complete : RunStop Unit)).plain.answers = [.value 7] ∧
    (inspect 1 3 source (RunStop.complete : RunStop Unit)).diagnostics = [(0, "seen")] ∧
    finished (inspect 1 3 source (RunStop.complete : RunStop Unit)).plain = false := by
  decide +kernel

theorem same_answers_do_not_determine_diagnostics :
    let noFault : Alternatives Nat String := [.value 7]
    let closed : RunStop Unit := .complete
    (inspect 1 3 source closed).plain.answers = (inspect 1 3 noFault closed).plain.answers ∧
      (inspect 1 3 source closed).diagnostics ≠ (inspect 1 3 noFault closed).diagnostics := by
  decide +kernel

theorem repeated_faults_are_distinct_occurrences :
    (inspect 1 2 ([.raised "same", .raised "same"] : Alternatives Nat String)
      (RunStop.complete : RunStop Unit)).diagnostics = [(0, "same"), (1, "same")] := rfl

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics
