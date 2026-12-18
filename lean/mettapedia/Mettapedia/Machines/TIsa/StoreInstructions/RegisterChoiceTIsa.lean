module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame

/-!
# Installing a choice frame in t-ISA, only on the choice exit

The program tests the dispatch tag in `v11`. On the choice exit it loads the source and
destination pointers from their regions' descriptor words and transfers the frame; on every
other exit it writes only the test's flag. Both pointers come from capabilities, so the
program bakes in no address.
-/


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
open WordFrameTransfer.TIsa (sourceReg targetReg sourceRegion targetRegion)

abbrev WordState := WordExecution.State

/-- The state with the source and destination pointers in place. -/
def pointers (layout : WordFrameTransfer.Layout 4) (before : WordState) : WordState :=
  (before.write sourceReg layout.source.pointer).write targetReg layout.target.pointer

/-- The state with the source and destination pointers read from their descriptor words. -/
def described (before : WordState) : WordState :=
  (before.write sourceReg (before.frameWord (FrameWords.pointerSlot sourceRegion))).write targetReg
    (before.frameWord (FrameWords.pointerSlot targetRegion))

def arm : Stmt :=
  .seq (.instruction (.loadFrame .pointer sourceReg (FrameWords.pointerSlot sourceRegion)))
    (.seq (.instruction (.loadFrame .pointer targetReg (FrameWords.pointerSlot targetRegion)))
      (WordFrameTransfer.TIsa.program 4))

def program : Stmt :=
  .seq (.instruction (.compare .equal .u64 5 11 (.immediate 2)))
    (.branch 5 arm .skip)

/-- With coherent descriptor words, the pointers read from the frame are the layout's. -/
theorem described_eq (layout : WordFrameTransfer.Layout 4) (before : WordState)
    (coherent : FrameWords.Coherent before)
    (source : (before.regions sourceRegion).base = layout.source.pointer)
    (target : (before.regions targetRegion).base = layout.target.pointer) :
    described before = pointers layout before := by
  rw [described, pointers, (FrameWords.descriptor_words before coherent sourceRegion).1, source,
    (FrameWords.descriptor_words before coherent targetRegion).1, target]

theorem only_choice (before : WordState) :
    WordExecution.execute before program =
      if before.registers 11 = 2
      then WordExecution.execute (described (before.write 5 1)) (WordFrameTransfer.TIsa.program 4)
      else .continuing (before.write 5 0) := by
  have compare : Comparison.evaluate .equal (before.registers 11) 2 = decide (before.registers 11 = 2) :=
    Bool.eq_iff_iff.mpr (by simp only [Comparison.evaluate, beq_iff_eq, decide_eq_true_eq])
  let checked := before.write 5 (booleanWord (decide (before.registers 11 = 2)))
  have run : WordExecution.instruction before (.compare .equal .u64 5 11 (.immediate 2)) = .ok checked := by
    change @Except.ok ExitStatus WordState (before.write 5
      (booleanWord (Comparison.evaluate .equal (before.registers 11) 2))) = .ok checked
    rw [compare]
  have guard : WordExecution.execute before program =
      WordExecution.execute checked (.branch 5 arm .skip) := by
    unfold program
    rw [WordExecution.execute]
    simp only [WordExecution.execute, run, Structured.Flow.thenContinue]
  rw [guard, WordExecution.branch_bool checked 5 _ _ _ (by rfl)]
  simp only [decide_eq_true_eq]
  by_cases choice : before.registers 11 = 2
  · simp only [ite_eq_left choice]
    change WordExecution.execute (before.write 5 (booleanWord (decide (before.registers 11 = 2)))) arm = _
    rw [decide_eq_true choice]
    rfl
  · simp only [ite_eq_right choice]
    change WordExecution.execute (before.write 5 (booleanWord (decide (before.registers 11 = 2)))) .skip = _
    rw [decide_eq_false choice]
    rfl

theorem non_choice_preserves_memory (before : WordState) (different : before.registers 11 ≠ 2) :
    WordExecution.execute before program = .continuing (before.write 5 0) := by
  rw [only_choice, ite_eq_right different]

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V}
  {codec : Codes (PointedMatch V B)} {replies : Codes (B × V)}
  {closures : Codes (Closure F T V B)}
  {code rest : RegisterCode F T} {seed original : PointedMatch V B} {query : Condition F T} {values : List V}

theorem installs (plan : Plan M A s codec code seed (.choice query rest values original))
    {before : WordState} (report : RegisterPlan.TIsa.Reports plan before)
    (sk : Success F T) (fk : Failure F T V B)
    (saved : Captured replies closures M A (choiceClosure query rest original sk fk) values)
    (layout : WordFrameTransfer.Layout 4) (coherent : FrameWords.Coherent before)
    (frame : WordFrameTransfer.TIsa.Ready layout
      (ConditionFrame.words saved 0 (ConditionFrame.TIsa.tapeBase before)) (pointers layout before))
    (tape : ConditionFrame.TIsa.TapeReady layout saved.tape.words before) (allowance : Nat) :
    ∃ after, WordExecution.execute before program = .continuing after ∧
      ConditionCursorProgram.Ready saved.tape.words 0 after ∧
      ConditionFrame.TIsa.installed closures layout after allowance s values =
        some ((RegisterCode.Exit.choice query rest values original).enter allowance s sk fk) := by
  let checked := pointers layout (before.write 5 1)
  have held : WordFrameTransfer.TIsa.Ready layout
      (ConditionFrame.words saved 0 (ConditionFrame.TIsa.tapeBase checked)) checked :=
    ⟨frame.sourceRoom, frame.targetRoom, frame.sourceBase, frame.targetBase, frame.source, frame.target, frame.resident⟩
  have still : ConditionFrame.TIsa.TapeReady layout saved.tape.words checked :=
    ⟨tape.usable, tape.cells, tape.apart, tape.descriptor⟩
  have pointed : described (before.write 5 1) = checked :=
    described_eq layout (before.write 5 1) (fun region => coherent region) frame.sourceBase frame.targetBase
  obtain ⟨after, ran, _, armed, read⟩ := ConditionFrame.TIsa.install saved layout 0 (Nat.zero_le _) held still
  refine ⟨after, ?_, armed, ?_⟩
  · rw [only_choice, ite_eq_left (tisa_choice_word plan report), pointed]
    exact ran
  · rw [ConditionFrame.TIsa.installed, read]
    rfl

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.TIsa
