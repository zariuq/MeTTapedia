import Mettapedia.Languages.MeTTa.HE.RawBindingReadout

/-!
# Raw HE readout and entry controls

Selective cycle rejection, same-spelling representatives, and marks on
inserted expressions distinguish the source readout from both an occurs
check on the whole frame and a substitution on erased syntax.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReadout.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (IsEmptyOrErrorRel)
open Spec.Eval.Entry (Rel Value)
open Mettapedia.Machines.ReadOnlyQuery (run depthCovered)

private def heldBox : Value := .expression .held [.symbol "Box", .expression .held [.symbol "kept"]]
private def busyGraph : Graph := graphOf [("x", .expression .held [.symbol "Loop", .var "x"]),
  ("ready", heldBox), ("stored", .expression .held [.symbol "Pair", .var "x", .var "ready"])] []

private def surfaceValue : Value := .expression .held [.symbol "Pair", .var "x", .var "ready",
    .expression .held [.symbol "Untouched"]]
private def replacedSurface : Value := .expression .active [.symbol "Pair", .var "x", heldBox,
    .expression .held [.symbol "Untouched"]]

theorem cyclic_occurrence_does_not_block_its_public_siblings :
    Materializes busyGraph surfaceValue replacedSurface := by
  apply (materializes_iff ..).mpr
  cbv

theorem cyclic_stored_term_does_not_publish_a_partial_value :
    Resolves busyGraph ⟨[], "stored"⟩ .cycle ∧ materialize busyGraph (.var "stored") = .var "stored" := by
  refine ⟨(resolves_iff ..).mpr ?_, ?_⟩ <;> cbv

theorem stored_loop_stops_before_unread_siblings :
    (run (resolve busyGraph) (body busyGraph ⟨[], "stored"⟩)).reads.map Prod.fst =
      [⟨["stored"], "x"⟩] := by cbv

theorem root_replacement_reopens_only_the_root_of_the_inserted_value :
    materialize busyGraph (.var "ready") = .expression .active [.symbol "Box", .expression .held [.symbol "kept"]] ∧
    materialize busyGraph (.expression .held [.var "ready"]) = .expression .active [heldBox] := by
  constructor <;> cbv

private def selfAlias : Graph := graphOf [] [("x", "y")]
private def keptCall : Value := .expression .held [.symbol "f", .var "x"]

/-- The same erased call can take a different entry step after a read. -/
theorem a_same_spelling_representative_still_reopens_entry :
    let reopened := materialize selfAlias keptCall
    reopened.erase = keptCall.erase ∧
      Rel .reuse keptCall.status keptCall.erase Atom.undefinedType .deliver ∧
      Rel .reuse reopened.status reopened.erase Atom.undefinedType .interpret := by
  dsimp only
  have same : (materialize selfAlias keptCall).erase = keptCall.erase := by cbv
  have ready : (materialize selfAlias keptCall).status = .active := by cbv
  have erased : keptCall.erase = .expression [.symbol "f", .var "x"] := by cbv
  have clean : ¬ IsEmptyOrErrorRel (.expression [.symbol "f", .var "x"]) := by
    simp [IsEmptyOrErrorRel, Spec.Eval.IsErrorRel, Atom.empty]
  have typed : ¬ (Atom.undefinedType = Atom.atomType ∨ Atom.undefinedType = Atom.expressionType ∨
      Atom.expressionType = Atom.variableType) := by decide +kernel
  refine ⟨same, ?_, ?_⟩
  · rw [erased]
    exact .held clean typed rfl rfl
  rw [same, ready, erased]
  exact .expression clean typed (.inr rfl)

theorem rewriting_only_when_erasure_changes_misses_a_real_reopening :
    let old := Value.substitute .reopenChanged (fun name => .var name) keptCall
    old.erase = (materialize selfAlias keptCall).erase ∧ old.status ≠ (materialize selfAlias keptCall).status := by
  constructor
  · cbv
  · intro same
    have oldMark : (Value.substitute .reopenChanged (fun name => .var name) keptCall).status = .held := by cbv
    have newMark : (materialize selfAlias keptCall).status = .active := by cbv
    rw [oldMark, newMark] at same
    cases same

private def repeatedGraph : Graph := graphOf
  [("x", .expression .held [.symbol "Pair", .var "y", .var "y"]), ("y", .symbol "Value")] []

theorem sibling_reads_use_independent_paths_and_retain_multiplicity :
    Resolves repeatedGraph ⟨[], "x"⟩ (.value (.expression .active [.symbol "Pair", .symbol "Value", .symbol "Value"])) ∧
    (run (resolve repeatedGraph) (walk .stored ["x"] (.expression .held [.var "y", .var "y"]))).reads.map Prod.fst =
      [⟨["x"], "y"⟩, ⟨["x"], "y"⟩] := by
  refine ⟨(resolves_iff ..).mpr ?_, ?_⟩ <;> cbv

theorem zero_depth_default_cannot_claim_a_cycle :
    depth busyGraph 0 ⟨[], "ready"⟩ = .cycle ∧
      depthCovered (body busyGraph) (depth busyGraph) 0 ⟨[], "ready"⟩ = false ∧
      ¬ Resolves busyGraph ⟨[], "ready"⟩ .cycle := by
  refine ⟨rfl, rfl, ?_⟩
  intro cyclic
  have checked : resolve busyGraph ⟨[], "ready"⟩ = .value heldBox := by cbv
  have wrong := (cyclic.exact.symm.trans checked)
  cases wrong

#print axioms cyclic_occurrence_does_not_block_its_public_siblings
#print axioms cyclic_stored_term_does_not_publish_a_partial_value
#print axioms stored_loop_stops_before_unread_siblings
#print axioms root_replacement_reopens_only_the_root_of_the_inserted_value
#print axioms a_same_spelling_representative_still_reopens_entry
#print axioms rewriting_only_when_erasure_changes_misses_a_real_reopening
#print axioms sibling_reads_use_independent_paths_and_retain_multiplicity
#print axioms zero_depth_default_cannot_claim_a_cycle

end Mettapedia.Languages.MeTTa.HE.RawBindingReadout.Controls
