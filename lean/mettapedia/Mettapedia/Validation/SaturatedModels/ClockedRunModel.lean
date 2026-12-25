import Mettapedia.Validation.SaturatedModels.ClockedRun
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ReadSeparations

/-!
# The model of the recorded final set is not computable

The 38 clauses that the prover reported are saturated with the recorded order and selection
(`clocked_run`). A saturated set without the empty clause holds in the candidate model of its clauses
without selection; that is the model a finished run is meant to describe. Here equality of ground terms
in that model is shown undecidable: no program decides it (`run_candidate_not_computable`).

The proof reads the report once more in the kernel, to check that `sep` is its only predicate
(`report_onlySep`), and then applies `candidate_not_computable_read`: the reported clauses have the
models of the input, so every congruence satisfying their instances gives a model of the clocked theory,
whose answers no program computes.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
open Mettapedia.Validation.SaturatedModels.ClockedRun

namespace Mettapedia.Validation.SaturatedModels.ClockedRunModel

/-- The only predicate of the reported clauses is `sep`, with one argument. -/
theorem report_onlySep : ((readReport reportText).any fun R => decide (OnlySep (bodies R.clauses))) = true := by
  decide +kernel

/-- **The model of the recorded final set is not computable.** The reported clauses are saturated
with the recorded order and selection and contain no empty clause, and no program decides equality of
ground terms in the candidate model of their instances without selection. -/
theorem run_candidate_not_computable :
    ∃ R : Report, readReport reportText = some R ∧
      SelSaturated (Clauses.selection machine) (groundSet (bodies R.clauses)) ∧
      (0 : Clause Clauses.T) ∉ groundSet (bodies R.clauses) ∧
      ¬ ComputablePred fun p : Clauses.T × Clauses.T =>
        (candidateModel (free (Clauses.selection machine) (groundSet (bodies R.clauses)))).rel p.1 p.2 := by
  obtain ⟨P, R, A, -, h2, -, h4, -, -, -, h8, -, -, h11, h12, -, -⟩ := clocked_run
  have hes : ∀ M : Interp, M.satisfies R.clauses ↔ Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Models M.clocked :=
    fun M => (h8 M).trans (h4 M)
  have hsep : OnlySep (bodies R.clauses) := by
    have := report_onlySep
    rw [h2] at this
    simpa using this
  refine ⟨R, h2, h11, h12, ?_⟩
  have hs := h11
  have hn := h12
  rw [groundSet_eq] at hs hn ⊢
  exact candidate_not_computable_read hes hsep hs hn

#print axioms report_onlySep
#print axioms run_candidate_not_computable

end Mettapedia.Validation.SaturatedModels.ClockedRunModel
