module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldTransformRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples

/-! Two native publications, with the same sharing, on either encoding of the shared rules. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.Examples

open Mettapedia.GSLT.Contracts.OccurrenceExecution (readCompleted ofTerm)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (exists_reads)
open HEControlOnTransform (Shows encodeFocus)
open EvaluationObservations (heView heEmit)

abbrev codec := HESnapshotExamples.code

theorem native_reports_on_the_same_rules :
    ∃ original renamed : SState Nat,
      Shows codec entered original ∧ Shows codec (configuration exchange (renameWorld exchange) entered) renamed ∧
      readCompleted (sys := HEControlOnTransform.theory Nat codec environment .unmarked)
        (ofTerm (Shows codec) heView) (·.finished = true) heEmit original [[], [row "u"], [row "u"]] ∧
      readCompleted (sys := HEControlOnTransform.theory Nat codec environment .unmarked)
        (ofTerm (Shows codec) heView) (·.finished = true) heEmit renamed [[], [row "v"], [row "v"]] := by
  let renamedEntry := configuration exchange (renameWorld exchange) entered
  obtain ⟨original, input⟩ := exists_reads {encodeFocus codec (HEFocused.focus entered)}
  obtain ⟨renamed, inputRenamed⟩ := exists_reads {encodeFocus codec (HEFocused.focus renamedEntry)}
  have left : Shows codec entered original := input
  have right : Shows codec renamedEntry renamed := inputRenamed
  have back : Ports exchange.symm (renameWorld exchange).symm environment environment := by
    rw [renameWorld_symm]
    exact ports exchange.symm
  have lowered := (transform_trace_iff environment .unmarked codec left _).mp native_two_publications
  have moved := (transform_renamed_iff exchange (renameWorld exchange) (ports exchange) back .unmarked codec left right _).mp lowered
  refine ⟨original, renamed, left, right, lowered, ?_⟩
  simpa [renameTrace, row, Result.rename, Entry.Value.rename_ofAtom, exchange] using moved

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.Examples
