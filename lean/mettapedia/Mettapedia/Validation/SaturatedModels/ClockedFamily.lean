import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SecondMachine

/-!
# The same successful ending, three different kinds of model

Vampire was run with one configuration on the clocked problems of three rule systems: `parity`,
`compare` and the universal `machine`. Each time it stopped with `Satisfiable`, no definitions or
model updates, and a final set that is saturated for the order and selection printed in the trace.

* `same_status_three_outcomes`: the final clauses for `parity` have a finite model; those for `compare`
  have a computable model but no finite one; those for `machine` have models, none computable.
* `also_without_dist`: the same with the clause `h0 ≠ h1` missing from the problem. The final set is
  then one clause shorter and has the same models.

So neither the status, nor saturation, nor the shape of the final clauses says which kind of model
exists. As in `ClockedRun`, the kernel reads the files character by character.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (SelSaturated)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

namespace Mettapedia.Validation.SaturatedModels.ClockedFamily

/-- All checks for one problem, report and trace. -/
def runCheck (S : System) (d : Bool) (problem report active : List Char) : Bool :=
  problemCheck S ⟨d, true, true⟩ problem && ((readReport report).any (reportCheck S d) &&
    ((readActives active).any (activeCheck S d) && orderCheck active))

/-- The report is a successful ending without model updates, for a final set that is saturated and
has exactly the models of the problem. -/
def Finished (S : System) (problem report : List Char) (P C : List Entry) : Prop :=
  parse problem = some P ∧
  (∃ R, readReport report = some R ∧ R.status = satisfiableName ∧ R.updates = [] ∧ R.clauses = C) ∧
  SelSaturated (Clauses.selection S) (groundSet (bodies C)) ∧ 0 ∉ groundSet (bodies C) ∧
  ∀ M : Interp, M.satisfies C ↔ M.satisfies P

theorem finished {S : System} {bound : ℕ} (check : S.check bound = true) {d : Bool}
    {problem report active : List Char} (h : runCheck S d problem report active = true) :
    ∃ P C, Finished S problem report P C ∧
      ∀ M : Interp, M.satisfies C ↔ Theory S ⟨true, true, true⟩ M.clocked := by
  simp only [runCheck, Bool.and_eq_true] at h
  obtain ⟨P, R, A, h1, h2, _, _, h5, h6, _, h8, h9, _, _, h12, h13, _⟩ :=
    run_sound check d h.1 h.2.1 h.2.2.1
  exact ⟨P, R.clauses, ⟨h1, ⟨R, h2, h5, h6, rfl⟩, h12, h13, h8⟩, h9⟩

/-! ## The texts -/

def parityProblem : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/parity-111.p"
def parityReport : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/parity-111.tptp"
def parityActive : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/parity-111_active.txt"

def compareProblem : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/compare-111.p"
def compareReport : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/compare-111.tptp"
def compareActive : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/compare-111_active.txt"

def machineProblem : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/universal.p"
def machineReport : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal.tptp"
def machineActive : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/vampire_universal_active.txt"

def parityProblem' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/parity-011.p"
def parityReport' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/parity-011.tptp"
def parityActive' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/parity-011_active.txt"

def compareProblem' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/compare-011.p"
def compareReport' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/compare-011.tptp"
def compareActive' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/compare-011_active.txt"

def machineProblem' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/machine-011.p"
def machineReport' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/machine-011.tptp"
def machineActive' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/machine-011_active.txt"

def machine2Problem : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/machine2-111.p"
def machine2Report : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/machine2-111.tptp"
def machine2Active : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/machine2-111_active.txt"

def machine2Problem' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/machine2-011.p"
def machine2Report' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/machine2-011.tptp"
def machine2Active' : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/clocked_machine/family/runs/machine2-011_active.txt"

/-! ## Kernel checks -/

theorem parity_checked : runCheck parity true parityProblem parityReport parityActive = true := by
  decide +kernel
theorem compare_checked : runCheck compare true compareProblem compareReport compareActive = true := by
  decide +kernel
theorem machine_checked : runCheck machine true machineProblem machineReport machineActive = true := by
  decide +kernel
theorem parity_checked' : runCheck parity false parityProblem' parityReport' parityActive' = true := by
  decide +kernel
theorem compare_checked' :
    runCheck compare false compareProblem' compareReport' compareActive' = true := by
  decide +kernel
theorem machine_checked' :
    runCheck machine false machineProblem' machineReport' machineActive' = true := by
  decide +kernel

theorem machine2_checked :
    runCheck machine2 true machine2Problem machine2Report machine2Active = true := by
  decide +kernel
theorem machine2_checked' :
    runCheck machine2 false machine2Problem' machine2Report' machine2Active' = true := by
  decide +kernel

/-! ## Which models exist -/

/-- The three kinds of model of a list of clauses. -/
structure Outcomes (parity compare machine : List Entry) : Prop where
  finite : ∃ M : Interp, Finite M.D ∧ M.satisfies parity
  computable : ∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies compare ∧ ComputableModel I
  not_finite : ¬ ∃ M : Interp, Finite M.D ∧ M.satisfies compare
  model : ∃ M : Interp, M.satisfies machine
  not_computable : ∀ M : Interp, M.satisfies machine → ∀ [Primcodable M.clocked.D],
    ¬ ComputableModel M.clocked

theorem fates {P C M : List Entry}
    (hP : ∀ I : Interp, I.satisfies P ↔ Theory parity ⟨true, true, true⟩ I.clocked)
    (hC : ∀ I : Interp, I.satisfies C ↔ Theory compare ⟨true, true, true⟩ I.clocked)
    (hM : ∀ I : Interp, I.satisfies M ↔ Theory machine ⟨true, true, true⟩ I.clocked) :
    Outcomes P C M where
  finite := by
    obtain ⟨I, hI, h⟩ := parity_finite
    exact ⟨ofClocked I, hI, (hP _).mpr (by rwa [clocked_ofClocked])⟩
  computable := by
    obtain ⟨I, hI, h, c⟩ := compare_computable.1
    exact ⟨I, hI, (hC _).mpr (by rwa [clocked_ofClocked]), c⟩
  not_finite := fun ⟨I, hI, h⟩ => compare_computable.2 ⟨I.clocked, hI, (hC I).mp h⟩
  model := by
    obtain ⟨I, h⟩ := (machine_ladder.1 true).1
    exact ⟨ofClocked I, (hM _).mpr (by rwa [clocked_ofClocked])⟩
  not_computable := fun I h _ c => machine_not_separable (((hM I).mp h).separable c.p c.sep)

/-- **Three finished runs with one configuration**: a finite model, a computable model but no finite
one, and models of which none is computable. -/
theorem same_status_three_outcomes : ∃ P₁ P₂ P₃ C₁ C₂ C₃,
    Finished parity parityProblem parityReport P₁ C₁ ∧
    Finished compare compareProblem compareReport P₂ C₂ ∧
    Finished machine machineProblem machineReport P₃ C₃ ∧ Outcomes C₁ C₂ C₃ := by
  obtain ⟨P₁, C₁, h₁, t₁⟩ := finished (bound := 1) (by decide) parity_checked
  obtain ⟨P₂, C₂, h₂, t₂⟩ := finished (bound := 2) (by decide) compare_checked
  obtain ⟨P₃, C₃, h₃, t₃⟩ := finished (bound := 7) (by decide) machine_checked
  exact ⟨P₁, P₂, P₃, C₁, C₂, C₃, h₁, h₂, h₃, fates t₁ t₂ t₃⟩

/-- The same without the clause `h0 ≠ h1`. -/
theorem also_without_dist : ∃ P₁ P₂ P₃ C₁ C₂ C₃,
    Finished parity parityProblem' parityReport' P₁ C₁ ∧
    Finished compare compareProblem' compareReport' P₂ C₂ ∧
    Finished machine machineProblem' machineReport' P₃ C₃ ∧ Outcomes C₁ C₂ C₃ := by
  obtain ⟨P₁, C₁, h₁, t₁⟩ := finished (bound := 1) (by decide) parity_checked'
  obtain ⟨P₂, C₂, h₂, t₂⟩ := finished (bound := 2) (by decide) compare_checked'
  obtain ⟨P₃, C₃, h₃, t₃⟩ := finished (bound := 7) (by decide) machine_checked'
  exact ⟨P₁, P₂, P₃, C₁, C₂, C₃, h₁, h₂, h₃, fates t₁ t₂ t₃⟩

/-- **A second hard machine, run and read the same way.** The universal machine under the tag
`p(l, _)` (`SecondMachine`): with and without `h0 ≠ h1` the prover stops with a saturated final set
that has the models of the clocked theory; they exist, and none is computable. -/
theorem second_machine : ∃ P C P' C',
    Finished machine2 machine2Problem machine2Report P C ∧
    Finished machine2 machine2Problem' machine2Report' P' C' ∧
    (∃ M : Interp, M.satisfies C) ∧
    (∀ M : Interp, M.satisfies C → ∀ [Primcodable M.clocked.D], ¬ ComputableModel M.clocked) ∧
    ∀ M : Interp, M.satisfies C' → ∀ [Primcodable M.clocked.D], ¬ ComputableModel M.clocked := by
  obtain ⟨P, C, h, t⟩ := finished machine2_check machine2_checked
  obtain ⟨P', C', h', t'⟩ := finished machine2_check machine2_checked'
  refine ⟨P, C, P', C', h, h', ?_, fun M hM _ c => ?_, fun M hM _ c => ?_⟩
  · obtain ⟨I, hI⟩ := exists_model machine2_deterministic ⟨true, true, true⟩
    exact ⟨ofClocked I, (t _).mpr (by rwa [clocked_ofClocked])⟩
  · exact machine2_not_separable (((t M).mp hM).separable c.p c.sep)
  · exact machine2_not_separable (((t' M).mp hM).separable c.p c.sep)

#print axioms same_status_three_outcomes
#print axioms second_machine
#print axioms also_without_dist

end Mettapedia.Validation.SaturatedModels.ClockedFamily
