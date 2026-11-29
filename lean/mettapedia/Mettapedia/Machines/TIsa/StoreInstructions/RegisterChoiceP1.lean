import Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame

/-! P1Source installs a frame only for the actual choice exit. -/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.P1

open P1Source (Stmt)
open Derivation (Matcher Store)
open Derivation.Conditions (RegisterCode PointedMatch Answers Success Failure)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Condition)
open RegisterPlan (Plan)
open ConditionFrame (Closure Captured)
open PackedOccurrences (Codes)

abbrev WordState := P1WordExecution.State

def pointers (layout : WordFrameTransfer.Layout 4) (before : WordState) : WordState :=
  (before.write WordFrameTransfer.P1.sourceReg layout.source.pointer).write
    WordFrameTransfer.P1.targetReg layout.target.pointer

def arm (layout : WordFrameTransfer.Layout 4) : Stmt :=
  .seq (.instruction (.immediate .u64 WordFrameTransfer.P1.sourceReg layout.source.pointer))
    (.seq (.instruction (.immediate .u64 WordFrameTransfer.P1.targetReg layout.target.pointer))
      (WordFrameTransfer.P1.program 4))

def program (layout : WordFrameTransfer.Layout 4) : Stmt :=
  .seq (.instruction (.compare .equal .u64 5 11 (.immediate 2)))
    (.branch 5 (arm layout) .skip)

theorem only_choice (layout : WordFrameTransfer.Layout 4) (before : WordState) :
    P1WordExecution.execute before (program layout) =
      if before.registers 11 = 2
      then P1WordExecution.execute (pointers layout (before.write 5 1)) (WordFrameTransfer.P1.program 4)
      else .continuing (before.write 5 0) := by
  have compare : Comparison.evaluate .equal (before.registers 11) 2 = decide (before.registers 11 = 2) :=
    Bool.eq_iff_iff.mpr (by simp only [Comparison.evaluate, beq_iff_eq, decide_eq_true_eq])
  let checked := before.write 5 (booleanWord (decide (before.registers 11 = 2)))
  have run : P1WordExecution.instruction before (.compare .equal .u64 5 11 (.immediate 2)) = .ok checked := by
    change @Except.ok ExitStatus WordState (before.write 5
      (booleanWord (Comparison.evaluate .equal (before.registers 11) 2))) = .ok checked
    rw [compare]
  have guard : P1WordExecution.execute before (program layout) =
      P1WordExecution.execute checked (.branch 5 (arm layout) .skip) := by
    unfold program
    rw [P1WordExecution.execute]
    simp only [P1WordExecution.execute, run, P1WordExecution.Flow.thenContinue]
  rw [guard, P1WordExecution.branch_bool checked 5 _ _ _ (by rfl)]
  simp only [decide_eq_true_eq]
  by_cases choice : before.registers 11 = 2
  · simp only [if_pos choice]
    change P1WordExecution.execute (before.write 5 (booleanWord (decide (before.registers 11 = 2)))) (arm layout) = _
    rw [decide_eq_true choice]
    rfl
  · simp only [if_neg choice]
    change P1WordExecution.execute (before.write 5 (booleanWord (decide (before.registers 11 = 2)))) .skip = _
    rw [decide_eq_false choice]
    rfl

theorem non_choice_preserves_memory (layout : WordFrameTransfer.Layout 4)
    (before : WordState) (different : before.registers 11 ≠ 2) :
    P1WordExecution.execute before (program layout) = .continuing (before.write 5 0) := by
  rw [only_choice, if_neg different]

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V}
  {codec : Codes (PointedMatch V B)} {replies : Codes (B × V)}
  {closures : Codes (Closure F T V B)}
  {code rest : RegisterCode F T} {seed original : PointedMatch V B} {query : Condition F T} {values : List V}

theorem installs (plan : Plan M A s codec code seed (.choice query rest values original))
    {before : WordState} (report : RegisterPlan.P1.Reports plan before)
    (sk : Success F T) (fk : Failure F T V B)
    (saved : Captured replies closures M A (choiceClosure query rest original sk fk) values)
    (layout : WordFrameTransfer.Layout 4)
    (frame : WordFrameTransfer.P1.Ready layout
      (ConditionFrame.words saved 0 (ConditionFrame.P1.tapeBase before)) (pointers layout before))
    (tape : ConditionFrame.P1.TapeReady layout saved.tape.words before) (allowance : Nat) :
    ∃ after, P1WordExecution.execute before (program layout) = .continuing after ∧
      ConditionCursorProgram.Ready saved.tape.words 0 after ∧
      ConditionFrame.P1.installed closures layout after allowance s values =
        some ((RegisterCode.Exit.choice query rest values original).enter allowance s sk fk) := by
  let checked := pointers layout (before.write 5 1)
  have held : WordFrameTransfer.P1.Ready layout
      (ConditionFrame.words saved 0 (ConditionFrame.P1.tapeBase checked)) checked :=
    ⟨frame.sourceRoom, frame.targetRoom, frame.sourceBase, frame.targetBase, frame.source, frame.target, frame.resident⟩
  have still : ConditionFrame.P1.TapeReady layout saved.tape.words checked := ⟨tape.usable, tape.cells, tape.apart⟩
  obtain ⟨after, ran, _, armed, read⟩ := ConditionFrame.P1.install saved layout 0 (Nat.zero_le _) held still
  refine ⟨after, ?_, armed, ?_⟩
  · rw [only_choice, if_pos (p1_choice_word plan report)]
    exact ran
  · rw [ConditionFrame.P1.installed, read]
    rfl

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.P1
