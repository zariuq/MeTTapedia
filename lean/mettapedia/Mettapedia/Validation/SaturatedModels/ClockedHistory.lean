import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PrintedSteps

/-!
# The printed steps of the universal run, checked by the kernel

The four texts are the problem given to the prover; a run with the same options that also prints
every new clause with its rule and parents (`--show_new on --show_active on --show_reductions on`); one witness per
printed step, written by `check_history.py --witnesses`; and the report of the recorded run, whose
final clauses `ClockedRun` studies. The kernel reads all four and checks every step with its witness;
nothing is searched, and the program that wrote the witnesses is not trusted.

`clocked_history` states what this shows: each of the 79 printed steps is an instance of its printed
rule with its printed parents, every printed clause holds in every model of the problem, and each of
the 38 reported clauses is a printed clause up to renaming, order and orientation. `ClockedRun` shows
that the models of the problem are the models of the clocked theory.

Not checked: the order restrictions of the calculus, the choices of the prover, and why its search
ended. A checked step is a sound inference by its rule, not necessarily one the calculus would make.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

namespace Mettapedia.Validation.SaturatedModels.ClockedHistory

def problemText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/universal.p"

def historyText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal_history.txt"

def witnessText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal_witnesses.txt"

def reportText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal.tptp"

theorem history_checked : historyCheck problemText historyText witnessText reportText = true := by
  decide +kernel

theorem history_length : (readHistory historyText).map List.length = some 79 := by decide +kernel

theorem report_length : (readReport reportText).map (·.clauses.length) = some 38 := by decide +kernel

theorem clocked_history : ∃ (P : List Entry) (H : List Printed) (R : Report),
    parse problemText = some P ∧ readHistory historyText = some H ∧ readReport reportText = some R ∧
    H.length = 79 ∧ R.clauses.length = 38 ∧
    -- every printed step is checked with a witness
    (∃ W : List Witness, W.length = H.length ∧ checkHistory (P.map (·.body)) [] (H.zip W) = true) ∧
    -- the reported clauses were printed
    (∀ e ∈ R.clauses, ∃ s ∈ H, covers s.clause e.body = true) ∧
    -- so they hold in every model of the problem
    ∀ M : Interp, M.satisfies P → (∀ s ∈ H, valid M s.clause) ∧ ∀ e ∈ R.clauses, valid M e.body := by
  obtain ⟨P, H, R, hP, hH, hR, rest⟩ := historyCheck_sound history_checked
  have h79 := history_length
  have h38 := report_length
  rw [hH] at h79
  rw [hR] at h38
  exact ⟨P, H, R, hP, hH, hR, by simpa using h79, by simpa using h38, rest⟩

end Mettapedia.Validation.SaturatedModels.ClockedHistory

#print axioms Mettapedia.Validation.SaturatedModels.ClockedHistory.clocked_history
