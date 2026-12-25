import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.Gate
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.SelectionEffective
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.NonGroundSaturation
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.PositiveWitness
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.RestartCompiler

/-!
# Vampire 5.0.1 runs checked by the kernel

The Lean kernel reads the stored TPTP CNF problem files, Vampire 5.0.1 saturation reports, and
active-clause / precedence traces character by character via `file_chars%`, checks every run via
`decide +kernel`, and connects each finished run to:

1. **Model equivalence:** the reported final clauses have the exact same models as the printed
   problem and as `Theory S ⟨true, true, true⟩`, with status `Satisfiable` and zero definitions or
   model updates;
2. **Ground saturation under computable selection (`effectiveSel S`):** zero `Classical.choose`,
   exact agreement with the printed LPO precedence and selected literals;
3. **Predicate-sorted non-ground saturation (`DataNSelSaturated`):** matching first-order TPTP
   where `sep` is a predicate symbol;
4. **Exact outcomes:**
   * `exampleGated_vampire_runs`: the three shared-fixture instances (`t = 2` open, `t = 1` blocked,
     `t = 3` cycling) each saturate at 27 clauses and admit explicit kernel-certified computable
     models (`exampleOpenWitness`, `exampleBlockedWitness`);
   * `openAndBlocked_vampire_runs`: `openGateMachine` and `blockedGateMachine` have identical
     `syntacticProfile`, both saturate on Vampire 5.0.1 with the same LPO options with
     43 final clauses and zero updates — yet `openGateMachine`'s reported clauses admit **no computable
     model**, whereas `blockedGateMachine`'s reported clauses admit an **explicit certified computable model**
     (`certifiedModel blockedGateMachine blockedGateWitness`);
   * `mod3_vampire_run`: `modFamily 1` saturates at 24 clauses and admits an explicit
     certified computable model (`certifiedModel (modFamily 1) (modWitness 1)`);
   * `restartConstZero_vampire_run`: the concrete 23-rule restart machine
     `restartSystem Code.zero 0` saturates at 43 clauses and admits a computable model.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (SelSaturated StableOrder)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree (bNum)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

namespace Mettapedia.Validation.SaturatedModels.Recognition.GateRuns

/-- All four executable checks for one problem, report, and active/precedence trace. -/
def runCheck (S : System) (problem report active : List Char) : Bool :=
  problemCheck S ⟨true, true, true⟩ problem &&
  ((readReport report).any (reportCheck S true) &&
   ((readActives active).any (activeCheck S true) && orderCheck active))

/-- A finished Vampire run with status `Satisfiable`, zero definitions/updates, ground saturation
under the explicit computable selection `effectiveSel S`, predicate-sorted non-ground saturation
`DataNSelSaturated`, and exact model equivalence with the printed input. -/
def FinishedRec (S : System) (problem report : List Char) (P C : List Entry) : Prop :=
  parse problem = some P ∧
  (∃ R, readReport report = some R ∧ R.status = satisfiableName ∧ R.updates = [] ∧ R.clauses = C) ∧
  SelSaturated (effectiveSel S) (groundSet (bodies C)) ∧
  0 ∉ groundSet (bodies C) ∧
  (∀ ord : StableOrder Clauses.sig,
    DataNSelSaturated ord clockedNSel (effectiveSel S) {K | K ∈ outNClauses S}) ∧
  (∀ M : Interp, M.satisfies C ↔ M.satisfies P)

theorem finishedRec {S : System} {bound : ℕ} (hcheck : S.check bound = true)
    {problem report active : List Char} (h : runCheck S problem report active = true) :
    ∃ P C, FinishedRec S problem report P C ∧
      (∀ M : Interp, M.satisfies C ↔ Theory S ⟨true, true, true⟩ M.clocked) ∧
      C.length = 20 + S.rules.length := by
  simp only [runCheck, Bool.and_eq_true] at h
  obtain ⟨P, R, A, h1, h2, _, _, h5, h6, h7, h8, h9, _, _, h12, h13, _, _⟩ :=
    run_sound hcheck true h.1 h.2.1 h.2.2.1
  have hrc : reportCheck S true R = true := by simpa [h2] using h.2.1
  have hsame : sameClauses (finalBodies S true) (bodies R.clauses) = true := by
    simp only [reportCheck, Bool.and_eq_true] at hrc
    exact hrc.2
  have heff : SelSaturated (effectiveSel S) (groundSet (bodies R.clauses)) := by
    rw [(groundSet_eq_of_sameClauses hsame).symm]
    exact effectiveSel_final_saturated (Clauses.orthogonal_of_check hcheck) true
  refine ⟨P, R.clauses, ⟨h1, ⟨R, h2, h5, h6, rfl⟩, heff, h13,
    fun ord => outNClauses_dataNSelSaturated hcheck ord, h8⟩, h9, by simpa using h7⟩

/-! ## The Vampire 5.0.1 texts (read character by character by the kernel) -/

def exampleOpenProblem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/gatev1-open-111.p"
def exampleOpenReport : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/gatev1-open-111.fixed.txt"
def exampleOpenActive : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/gatev1-open-111.fixed-trace.txt"

def exampleBlockedProblem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/gatev1-blocked-111.p"
def exampleBlockedReport : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/gatev1-blocked-111.fixed.txt"
def exampleBlockedActive : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/gatev1-blocked-111.fixed-trace.txt"

def exampleCyclingProblem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/gatev1-cycling-111.p"
def exampleCyclingReport : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/gatev1-cycling-111.fixed.txt"
def exampleCyclingActive : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/gatev1-cycling-111.fixed-trace.txt"

def openGateMachineProblem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/flip-hard-111.p"
def openGateMachineReport : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/flip-hard-111.fixed.txt"
def openGateMachineActive : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/flip-hard-111.fixed-trace.txt"

def blockedGateMachineProblem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/flip-easy-111.p"
def blockedGateMachineReport : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/flip-easy-111.fixed.txt"
def blockedGateMachineActive : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/flip-easy-111.fixed-trace.txt"

def mod3Problem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/mod-3-111.p"
def mod3Report : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/mod-3-111.fixed.txt"
def mod3Active : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/mod-3-111.fixed-trace.txt"

def restartZeroProblem : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/problems/fenced-zero-111.p"
def restartZeroReport : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/fenced-zero-111.fixed.txt"
def restartZeroActive : List Char :=
  file_chars% "../../../../../../metta/saturated_models/recognition/runs/raw/fenced-zero-111.fixed-trace.txt"

/-- Concrete choice-free restart system on `Code.zero`, `e = 0`. -/
def restartConstZero : System := restartSystem Turing.ToPartrec.Code.zero 0

/-! ## Kernel `decide +kernel` checks -/

theorem exampleOpen_checked :
    runCheck (exampleGated (bNum 2)) exampleOpenProblem exampleOpenReport exampleOpenActive = true := by
  decide +kernel

theorem exampleBlocked_checked :
    runCheck (exampleGated (bNum 1)) exampleBlockedProblem exampleBlockedReport exampleBlockedActive = true := by
  decide +kernel

theorem exampleCycling_checked :
    runCheck (exampleGated (bNum 3)) exampleCyclingProblem exampleCyclingReport exampleCyclingActive = true := by
  decide +kernel

theorem openGateMachine_checked :
    runCheck openGateMachine openGateMachineProblem openGateMachineReport openGateMachineActive = true := by
  decide +kernel

theorem blockedGateMachine_checked :
    runCheck blockedGateMachine blockedGateMachineProblem blockedGateMachineReport blockedGateMachineActive = true := by
  decide +kernel

theorem mod3_checked :
    runCheck (modFamily 1) mod3Problem mod3Report mod3Active = true := by
  decide +kernel

theorem restartZero_checked :
    runCheck restartConstZero restartZeroProblem restartZeroReport restartZeroActive = true := by
  decide +kernel

/-! ## Main theorems -/

/-- **The shared example (`clocked-gate-v1`) Vampire 5.0.1 runs**: all three instances (`t = 2`
open, `t = 1` blocked, `t = 3` cycling) finish cleanly at 27 clauses with the same LPO options,
are ground- and `Data`-sorted non-ground saturated, and are satisfied by their explicit certified
computable models. -/
theorem exampleGated_vampire_runs :
    ∃ Po Co Pb Cb Pc Cc,
      FinishedRec (exampleGated (bNum 2)) exampleOpenProblem exampleOpenReport Po Co ∧
      FinishedRec (exampleGated (bNum 1)) exampleBlockedProblem exampleBlockedReport Pb Cb ∧
      FinishedRec (exampleGated (bNum 3)) exampleCyclingProblem exampleCyclingReport Pc Cc ∧
      Co.length = 27 ∧ Cb.length = 27 ∧ Cc.length = 27 ∧
      (ofClocked (certifiedModel (exampleGated (bNum 2)) exampleOpenWitness)).satisfies Co ∧
      ComputableModel (certifiedModel (exampleGated (bNum 2)) exampleOpenWitness) ∧
      (ofClocked (certifiedModel (exampleGated (bNum 1)) exampleBlockedWitness)).satisfies Cb ∧
      ComputableModel (certifiedModel (exampleGated (bNum 1)) exampleBlockedWitness) ∧
      (ofClocked (certifiedModel (exampleGated (bNum 3)) exampleBlockedWitness)).satisfies Cc ∧
      ComputableModel (certifiedModel (exampleGated (bNum 3)) exampleBlockedWitness) := by
  obtain ⟨Po, Co, hfo, hto, hlo⟩ := finishedRec (exampleGated_check (bNum 2)) exampleOpen_checked
  obtain ⟨Pb, Cb, hfb, htb, hlb⟩ := finishedRec (exampleGated_check (bNum 1)) exampleBlocked_checked
  obtain ⟨Pc, Cc, hfc, htc, hlc⟩ := finishedRec (exampleGated_check (bNum 3)) exampleCycling_checked
  obtain ⟨_, _, hmo, hco⟩ := certifyPartition_sound
    (System.deterministic_of_check (exampleGated_check (bNum 2))) certify_exampleGated_open
  obtain ⟨_, _, hmb, hcb⟩ := certifyPartition_sound
    (System.deterministic_of_check (exampleGated_check (bNum 1))) certify_exampleGated_blocked
  obtain ⟨_, _, hmc, hcc⟩ := certifyPartition_sound
    (System.deterministic_of_check (exampleGated_check (bNum 3))) certify_exampleGated_cycling
  exact ⟨Po, Co, Pb, Cb, Pc, Cc, hfo, hfb, hfc, hlo, hlb, hlc,
    (hto _).mpr (by rwa [clocked_ofClocked]), hco,
    (htb _).mpr (by rwa [clocked_ofClocked]), hcb,
    (htc _).mpr (by rwa [clocked_ofClocked]), hcc⟩

/-- **Same prover, same LPO options, same syntactic profile, opposite outcomes**:
`openGateMachine` and `blockedGateMachine` share the exact same `syntacticProfile` (23 rules, 34 input clauses,
43 final clauses, identical per-rule leaf/pair/variable/depth stats, output stats, and selection
mask). Vampire 5.0.1 finishes on both with `Satisfiable`, 43 clauses, zero model updates,
ground saturation under `effectiveSel`, and `DataNSelSaturated` — yet `openGateMachine`'s final clauses
admit no computable model, while `blockedGateMachine`'s final clauses admit an explicit kernel-certified
computable model. -/
theorem openAndBlocked_vampire_runs :
    syntacticProfile openGateMachine = syntacticProfile blockedGateMachine ∧
    ∃ Ph Ch Pe Ce,
      FinishedRec openGateMachine openGateMachineProblem openGateMachineReport Ph Ch ∧
      FinishedRec blockedGateMachine blockedGateMachineProblem blockedGateMachineReport Pe Ce ∧
      Ch.length = 43 ∧ Ce.length = 43 ∧
      (∃ M : Interp, M.satisfies Ch) ∧
      (∀ M : Interp, M.satisfies Ch → ∀ [Primcodable M.clocked.D], ¬ ComputableModel M.clocked) ∧
      (ofClocked (certifiedModel blockedGateMachine blockedGateWitness)).satisfies Ce ∧
      ComputableModel (certifiedModel blockedGateMachine blockedGateWitness) := by
  obtain ⟨Ph, Ch, hfh, hth, hlh⟩ := finishedRec openGateMachine_check openGateMachine_checked
  obtain ⟨Pe, Ce, hfe, hte, hle⟩ := finishedRec blockedGateMachine_check blockedGateMachine_checked
  obtain ⟨I0, hI0⟩ := exists_model (System.deterministic_of_check openGateMachine_check) ⟨true, true, true⟩
  obtain ⟨hme, hce⟩ := blockedGateMachine_computable_model
  refine ⟨openAndBlocked_same_syntacticProfile, Ph, Ch, Pe, Ce, hfh, hfe, hlh, hle,
    ⟨ofClocked I0, (hth _).mpr (by rwa [clocked_ofClocked])⟩,
    fun M hM _ hC => openGateMachine_not_separable (((hth M).mp hM).separable hC.p hC.sep),
    (hte _).mpr (by rwa [clocked_ofClocked]), hce⟩

/-- **Infinite-family positive witness Vampire run (`mod-3`)**: saturates at 24 clauses and
is satisfied by the explicit 6-state certified computable model `certifiedModel (modFamily 1) (modWitness 1)`. -/
theorem mod3_vampire_run :
    ∃ P C,
      FinishedRec (modFamily 1) mod3Problem mod3Report P C ∧
      C.length = 24 ∧
      (ofClocked (certifiedModel (modFamily 1) (modWitness 1))).satisfies C ∧
      ComputableModel (certifiedModel (modFamily 1) (modWitness 1)) := by
  obtain ⟨P, C, hf, ht, hl⟩ := finishedRec (modFamily_check 1) mod3_checked
  obtain ⟨_, _, hm, hc⟩ := certifyPartition_sound
    (System.deterministic_of_check (modFamily_check 1)) (certify_modFamily 1)
  exact ⟨P, C, hf, hl, (ht _).mpr (by rwa [clocked_ofClocked]), hc⟩

/-- **Concrete 23-rule restart Vampire run (`fenced-zero`)**: saturates at 43 clauses
and admits a computable model. -/
theorem restartConstZero_vampire_run :
    ∃ P C,
      FinishedRec restartConstZero restartZeroProblem restartZeroReport P C ∧
      C.length = 43 ∧
      ∃ (I : Structure) (_ : Primcodable I.D),
        (ofClocked I).satisfies C ∧ ComputableModel I := by
  obtain ⟨P, C, hf, ht, hl⟩ := finishedRec (restartSystem_check Turing.ToPartrec.Code.zero 0) restartZero_checked
  have hsep : Separable restartConstZero := by
    rw [restartConstZero, restartSystem_separable_iff]
    refine ⟨fun _ => true = true,
      ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, rfl⟩,
      fun _ _ => rfl, fun x h1 _ => ?_⟩
    simp [Turing.ToPartrec.Code.zero_eval] at h1
  obtain ⟨I, hI, hth, hcomp⟩ :=
    (computable_model_iff (System.deterministic_of_check (restartSystem_check Turing.ToPartrec.Code.zero 0)) true).mpr hsep
  exact ⟨P, C, hf, hl, I, hI, (ht _).mpr (by rwa [clocked_ofClocked]), hcomp⟩

#print axioms exampleOpen_checked
#print axioms exampleBlocked_checked
#print axioms exampleCycling_checked
#print axioms openGateMachine_checked
#print axioms blockedGateMachine_checked
#print axioms mod3_checked
#print axioms restartZero_checked
#print axioms exampleGated_vampire_runs
#print axioms openAndBlocked_vampire_runs
#print axioms mod3_vampire_run
#print axioms restartConstZero_vampire_run

end Mettapedia.Validation.SaturatedModels.Recognition.GateRuns
