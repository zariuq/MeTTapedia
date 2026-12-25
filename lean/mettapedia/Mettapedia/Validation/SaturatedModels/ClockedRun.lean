import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun

/-!
# One finished prover run, read by the kernel

The three texts are the problem given to the prover, its report, and the same run with active
clauses and precedences printed. The kernel evaluates the readers and checks on these characters;
nothing is taken from an external program.

`clocked_run` states what the run shows:

1. the problem text is the printed clocked theory of the universal machine, and its models are
   exactly the models of that theory;
2. the report says `Satisfiable`, lists no definitions or model updates, and its 38 clauses have
   exactly the same models as the problem;
3. every clause was activated with one marked literal; the active clauses are the reported ones, and
   the marks are the selection used for item 4 (the printed precedence is checked separately in
   `order_checked`);
4. the ground instances of the reported clauses are saturated for that order and selection, and do
   not contain the empty clause;
5. so the clauses have a model, and none of their models has computable operations and a computable
   separator.

Item 4 is a statement about the final clause set. The intermediate steps of a run with the same
options are checked in `ClockedHistory`; nothing here explains why the prover's search ended.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (SelSaturated)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

namespace Mettapedia.Validation.SaturatedModels.ClockedRun

def problemText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/universal.p"

def reportText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal.tptp"

def activeText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal_active.txt"

/-- The file is the printed form of the generated problem, character by character. -/
theorem problem_checked : problemCheck machine ⟨true, true, true⟩ problemText = true := by
  decide +kernel

theorem report_checked : ((readReport reportText).any (reportCheck machine true)) = true := by
  decide +kernel

theorem active_checked : ((readActives activeText).any (activeCheck machine true)) = true := by
  decide +kernel

theorem order_checked : orderCheck activeText = true := by decide +kernel

theorem clocked_run : ∃ (P : List Entry) (R : Report) (A : List (List Literal × ℕ)),
    parse problemText = some P ∧ readReport reportText = some R ∧ readActives activeText = some A ∧
    -- the problem says what the 29 clocked clauses say
    (∀ M : Interp, M.satisfies P ↔ Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Models M.clocked) ∧
    -- the report
    R.status = satisfiableName ∧ R.updates = [] ∧ R.clauses.length = 38 ∧
    (∀ M : Interp, M.satisfies R.clauses ↔ M.satisfies P) ∧
    -- the active clauses and their marks
    groundSet (A.map Prod.fst) = groundSet (bodies R.clauses) ∧
    (∀ a ∈ A, a.2 = 1 ∧ ∀ θ : Name → Clauses.T, (∀ x, Clauses.Data (θ x)) →
      Clauses.Out machine (groundBody θ a.1) (selectedFirst θ a.1)) ∧
    -- saturation
    SelSaturated (Clauses.selection machine) (groundSet (bodies R.clauses)) ∧
    0 ∉ groundSet (bodies R.clauses) ∧
    -- models
    (∃ M : Interp, M.satisfies R.clauses) ∧
    ∀ M : Interp, M.satisfies R.clauses → ∀ [Primcodable M.clocked.D],
      ¬ ComputableModel M.clocked := by
  obtain ⟨P, R, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ :=
    run_sound (S := machine) (bound := 7) (by decide) true problem_checked report_checked
      active_checked
  refine ⟨P, R, A, h1, h2, h3, fun M => (h4 M).trans (models_iff M.clocked).symm, h5, h6, h7, h8,
    h10, h11, h12, h13, h14, fun M hM _ hC => ?_⟩
  exact machine_not_separable (((h9 M).mp hM).separable hC.p hC.sep)

#print axioms problem_checked
#print axioms report_checked
#print axioms active_checked
#print axioms order_checked
#print axioms clocked_run

end Mettapedia.Validation.SaturatedModels.ClockedRun
