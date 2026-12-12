module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame

/-! SourceSyntax installs a frame only for the actual choice exit. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.TIsa

open SourceSyntax (Stmt)
open Derivation (Matcher Store)
open Derivation.Conditions (RegisterCode PointedMatch Answers Success Failure)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Condition)
open RegisterPlan (Plan)
open ConditionFrame (Closure Captured)
open PackedOccurrences (Codes)

abbrev WordState := WordExecution.State

def pointers (layout : WordFrameTransfer.Layout 4) (before : WordState) : WordState :=
  (before.write WordFrameTransfer.TIsa.sourceReg layout.source.pointer).write
    WordFrameTransfer.TIsa.targetReg layout.target.pointer

def arm (layout : WordFrameTransfer.Layout 4) : Stmt :=
  .seq (.instruction (.immediate .u64 WordFrameTransfer.TIsa.sourceReg layout.source.pointer))
    (.seq (.instruction (.immediate .u64 WordFrameTransfer.TIsa.targetReg layout.target.pointer))
      (WordFrameTransfer.TIsa.program 4))

def program (layout : WordFrameTransfer.Layout 4) : Stmt :=
  .seq (.instruction (.compare .equal .u64 5 11 (.immediate 2)))
    (.branch 5 (arm layout) .skip)

theorem only_choice (layout : WordFrameTransfer.Layout 4) (before : WordState) :
    WordExecution.execute before (program layout) =
      if before.registers 11 = 2
      then WordExecution.execute (pointers layout (before.write 5 1)) (WordFrameTransfer.TIsa.program 4)
      else .continuing (before.write 5 0) := by
  have compare : Comparison.evaluate .equal (before.registers 11) 2 = decide (before.registers 11 = 2) :=
    Bool.eq_iff_iff.mpr (by simp only [Comparison.evaluate, beq_iff_eq, decide_eq_true_eq])
  let checked := before.write 5 (booleanWord (decide (before.registers 11 = 2)))
  have run : WordExecution.instruction before (.compare .equal .u64 5 11 (.immediate 2)) = .ok checked := by
    change @Except.ok ExitStatus WordState (before.write 5
      (booleanWord (Comparison.evaluate .equal (before.registers 11) 2))) = .ok checked
    rw [compare]
  have guard : WordExecution.execute before (program layout) =
      WordExecution.execute checked (.branch 5 (arm layout) .skip) := by
    unfold program
    rw [WordExecution.execute]
    simp only [WordExecution.execute, run, WordExecution.Flow.thenContinue]
  rw [guard, WordExecution.branch_bool checked 5 _ _ _ (by rfl)]
  simp only [decide_eq_true_eq]
  by_cases choice : before.registers 11 = 2
  · simp only [if_pos choice]
    change WordExecution.execute (before.write 5 (booleanWord (decide (before.registers 11 = 2)))) (arm layout) = _
    rw [decide_eq_true choice]
    rfl
  · simp only [if_neg choice]
    change WordExecution.execute (before.write 5 (booleanWord (decide (before.registers 11 = 2)))) .skip = _
    rw [decide_eq_false choice]
    rfl

theorem non_choice_preserves_memory (layout : WordFrameTransfer.Layout 4)
    (before : WordState) (different : before.registers 11 ≠ 2) :
    WordExecution.execute before (program layout) = .continuing (before.write 5 0) := by
  rw [only_choice, if_neg different]

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V}
  {codec : Codes (PointedMatch V B)} {replies : Codes (B × V)}
  {closures : Codes (Closure F T V B)}
  {code rest : RegisterCode F T} {seed original : PointedMatch V B} {query : Condition F T} {values : List V}

theorem installs (plan : Plan M A s codec code seed (.choice query rest values original))
    {before : WordState} (report : RegisterPlan.TIsa.Reports plan before)
    (sk : Success F T) (fk : Failure F T V B)
    (saved : Captured replies closures M A (choiceClosure query rest original sk fk) values)
    (layout : WordFrameTransfer.Layout 4)
    (frame : WordFrameTransfer.TIsa.Ready layout
      (ConditionFrame.words saved 0 (ConditionFrame.TIsa.tapeBase before)) (pointers layout before))
    (tape : ConditionFrame.TIsa.TapeReady layout saved.tape.words before) (allowance : Nat) :
    ∃ after, WordExecution.execute before (program layout) = .continuing after ∧
      ConditionCursorProgram.Ready saved.tape.words 0 after ∧
      ConditionFrame.TIsa.installed closures layout after allowance s values =
        some ((RegisterCode.Exit.choice query rest values original).enter allowance s sk fk) := by
  let checked := pointers layout (before.write 5 1)
  have held : WordFrameTransfer.TIsa.Ready layout
      (ConditionFrame.words saved 0 (ConditionFrame.TIsa.tapeBase checked)) checked :=
    ⟨frame.sourceRoom, frame.targetRoom, frame.sourceBase, frame.targetBase, frame.source, frame.target, frame.resident⟩
  have still : ConditionFrame.TIsa.TapeReady layout saved.tape.words checked := ⟨tape.usable, tape.cells, tape.apart⟩
  obtain ⟨after, ran, _, armed, read⟩ := ConditionFrame.TIsa.install saved layout 0 (Nat.zero_le _) held still
  refine ⟨after, ?_, armed, ?_⟩
  · rw [only_choice, if_pos (tisa_choice_word plan report)]
    exact ran
  · rw [ConditionFrame.TIsa.installed, read]
    rfl

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.TIsa
