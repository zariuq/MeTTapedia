module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Machines.ErrorBoundaryContracts.SearchDiagnostics

/-!
# HE's completed publication and its bounded observation

The observer is applied at a source publication boundary, after the
source has obtained the raw occurrences. It preserves each result's
binding frame and ordinary publication action. Failure contributes no
occurrence where the producer's rules say so; this adapter does not
replace those rules with a second test for failure.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.BoundedObservations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines
open RunContracts.ScopedOutcome (Outcome)
open OrderedProtocol.Completion (SuccessPriorityRel)
open Mettapedia.Machines.ErrorBoundaryContracts

def tag (entry : Result) : Outcome Result Result :=
  if isErrorAtom entry.1.erase then .raised entry else .value entry

def untag : Outcome Result Result → Result
  | .value entry | .raised entry => entry

@[simp] theorem untag_tag (entry : Result) : untag (tag entry) = entry := by
  unfold tag
  split <;> rfl

theorem tag_classifies (entry : Result) : (!(tag entry).isValue) = isErrorAtom entry.1.erase := by
  cases error : isErrorAtom entry.1.erase <;> simp [tag, error, Outcome.isValue]

theorem raw_publication {raw published : List Result}
    (source : SuccessPriorityRel (fun entry : Result => isErrorAtom entry.1.erase) raw published) :
    BranchOutcomes.publish (raw.map tag) = published.map tag :=
  (BranchOutcomes.publish_rel (raw.map tag)).functional (source.map tag tag_classifies)

def inspectBatch {State : Type} (bound fuel : Nat) (raw : List Result) (ending : RunStop State) :=
  SearchDiagnostics.inspect bound fuel (raw.map tag) ending

theorem completion_preserves_result_frames (policy : Policy) (original : Atom)
    (raw selected : List Result) (bound : Nat)
    (source : SuccessPriorityRel (fun entry : Result => isErrorAtom entry.1.erase)
      (raw.map (readResult policy)) selected) :
    let ready := raw.map (readResult policy)
    ((inspectBatch bound ready.length ready (RunStop.complete : RunStop Unit)).plain.answers.map
      (publishResult policy original ∘ untag)) =
      (selected.map (publishResult policy original)).take bound := by
  dsimp only [inspectBatch]
  rw [SearchDiagnostics.same_answers_and_stop]
  rw [show (raw.map (readResult policy)).length = ((raw.map (readResult policy)).map tag).length by simp,
    BoundedPublication.select_exact, BoundedPublication.selectCompleted,
    raw_publication source, List.map_take, List.map_map]
  simp only [Function.comp_def, untag_tag]

theorem the_diagnostic_names_an_actual_he_occurrence {State : Type}
    (bound fuel : Nat) (raw : List Result) (ending : RunStop State) (position : Nat) (failed : Result) :
    (position, failed) ∈ (inspectBatch bound fuel raw ending).diagnostics ↔
      position < (inspectBatch bound fuel raw ending).plain.inspected ∧
        raw[position]? = some failed ∧ isErrorAtom failed.1.erase = true := by
  change _ ∈ (SearchDiagnostics.inspect bound fuel (raw.map tag) ending).diagnostics ↔ _
  rw [SearchDiagnostics.exactly_the_inspected_errors, List.getElem?_map]
  refine and_congr_right fun _ => ?_
  cases rawAt : raw[position]? with
  | none => simp
  | some entry =>
    cases error : isErrorAtom entry.1.erase <;> simp [tag, error]
    all_goals
      rintro rfl
      exact error

namespace Examples

def error : Result :=
  (.expression .active [.symbol "Error", .symbol "div", .symbol "DivisionByZero"], Frame.empty)
def seven : Result := (.grounded (.int 7), Frame.empty)
def eight : Result := (.grounded (.int 8), Frame.empty)
def mixed := [error, seven, error, eight, error]

private theorem tagged_once : mixed.map tag =
    [.raised error, .value seven, .raised error, .value eight, .raised error] := by
  have bad : tag error = .raised error := by simp [tag, error, Entry.Value.erase, isErrorAtom]
  have first : tag seven = .value seven := by simp [tag, seven, Entry.Value.erase, isErrorAtom]
  have second : tag eight = .value eight := by simp [tag, eight, Entry.Value.erase, isErrorAtom]
  simp only [mixed, List.map_cons, List.map_nil, bad, first, second]

theorem ordered_values_with_a_short_diagnostic_history :
    ((inspectBatch 2 5 mixed (RunStop.complete : RunStop Unit)).plain.answers.map untag) = [seven, eight] ∧
    (inspectBatch 2 5 mixed (RunStop.complete : RunStop Unit)).diagnostics = [(0, error), (2, error)] := by
  simp only [inspectBatch, tagged_once]
  exact ⟨rfl, rfl⟩

end Examples

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.BoundedObservations
