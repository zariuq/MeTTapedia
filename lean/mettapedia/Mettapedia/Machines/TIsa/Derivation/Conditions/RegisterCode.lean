module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.StaticAsk
public import Mettapedia.Machines.AnswerCardinality

/-!
# Running a straight-line region without choice frames

A block of computed conditions and determinate goals can work on one match register until it
actually has a choice. An empty or singleton reply creates no choice frame. At a multiple reply
the machine resumes its original ask with the answers already obtained; it does not replay
the preceding conditions. The surrounding choice point remains owned by the caller.

The result preserves ordered pending firings, including their bindings, takes and makes. It
does not identify the location of every primitive transition within the block.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)

/-- Operations on the current match register after the premises have been handled. -/
inductive RegisterOp (F T : Type) where
  | ask (condition : Condition F T)
  | test (goal : Determinate T)

variable {F T V B : Type}

def RegisterOp.goal : RegisterOp F T → Goal F T
  | .ask c => .condition c
  | .test d => .determinate d

abbrev RegisterCode (F T : Type) := List (RegisterOp F T)

namespace RegisterCode

def compile : List (Goal F T) → Option (RegisterCode F T)
  | [] => some []
  | .premise _ _ :: _ => none
  | .condition c :: gs => (compile gs).map (.ask c :: ·)
  | .determinate d :: gs => (compile gs).map (.test d :: ·)

theorem compile_goals (goals : List (Goal F T)) (code : RegisterCode F T)
    (compiled : compile goals = some code) : code.map RegisterOp.goal = goals := by
  induction goals generalizing code with
  | nil => cases compiled; rfl
  | cons g rest ih =>
    cases g with
    | premise => cases compiled
    | condition c =>
      obtain ⟨tail, found, rfl⟩ := Option.map_eq_some_iff.mp compiled
      simp only [List.map_cons, RegisterOp.goal, ih tail found]
    | determinate d =>
      obtain ⟨tail, found, rfl⟩ := Option.map_eq_some_iff.mp compiled
      simp only [List.map_cons, RegisterOp.goal, ih tail found]

/-- The next continuation owns either one returned register, no return, or the exact unanswered
choice with its previously computed candidates. -/
inductive Exit (F T V B : Type) where
  | one (m : PointedMatch V B)
  | none
  | choice (c : Condition F T) (rest : RegisterCode F T) (values : List V) (m : PointedMatch V B)

def Exit.enter (result : Exit F T V B) (a : Nat) (s : Store V) (sk : Success F T)
    (fk : Failure F T V B) : Config F T V B :=
  match result with
  | .one m => .succeed a s sk m fk
  | .none => .fail a s fk
  | .choice c rest values m => .ask a s c (.goals (rest.map RegisterOp.goal) sk) values m fk

def Exit.grade : Exit F T V B → AnswerCardinality.Grade
  | .one _ => .one
  | .none => .zero
  | .choice .. => .any

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)

/-- The loop threads a match register forward. No take or make is published inside it. -/
def execute (s : Store V) : RegisterCode F T → PointedMatch V B → Exit F T V B
  | [], m => .one m
  | .test d :: rest, m =>
    match d.apply M s m.base with
    | none => .none
    | some base => execute s rest ⟨base, m.points⟩
  | .ask c :: rest, m =>
    match A.list c m.base.bindings with
    | [] => .none
    | [value] =>
      match answer M A c m value with
      | none => .none
      | some next => execute s rest next
    | value :: second :: others => .choice c rest (value :: second :: others) m

variable (P : List (RuleWithCondition F T))

/-- The same continuation receives the same ordered occurrences, including all pending
publications and their order. The proof also covers an empty region and failure. -/
theorem pending_execute (a : Nat) (s : Store V) (code : RegisterCode F T) (m : PointedMatch V B)
    (sk : Success F T) (fk : Failure F T V B) :
    ((execute M A s code m).enter a s sk fk).pending M A P =
      (Config.solve a s (code.map RegisterOp.goal) m sk fk).pending M A P := by
  induction code generalizing m with
  | nil => simp [execute, Exit.enter, solve, Config.pending]
  | cons op rest ih =>
    cases op with
    | test d =>
      cases tested : d.apply M s m.base with
      | none => simp [execute, tested, Exit.enter, Config.pending, RegisterOp.goal, solve]
      | some base => simpa [execute, tested, Config.pending, RegisterOp.goal, solve] using ih ⟨base, m.points⟩
    | ask c =>
      cases queried : A.list c m.base.bindings with
      | nil => simp [execute, queried, Exit.enter, Config.pending, RegisterOp.goal, solve]
      | cons value tail =>
        cases tail with
        | nil =>
          cases answered : answer M A c m value with
          | none => simp [execute, queried, answered, Exit.enter, Config.pending, RegisterOp.goal, solve]
          | some next =>
            simpa [execute, queried, answered, Config.pending, RegisterOp.goal, solve] using ih next
        | cons second others =>
          have same := (pending_condition M A P a s c (rest.map RegisterOp.goal) m sk fk).symm
          rw [queried] at same
          simpa only [execute, queried, Exit.enter, List.map_cons, RegisterOp.goal] using
            same

/-- Empty retry frames are administrative: dropping them does not change the CPS continuation
meaning, including the subsequent uses of the store and the allowance of firings. -/
theorem meaning_execute (a : Nat) (s : Store V) (code : RegisterCode F T) (m : PointedMatch V B)
    (sk : Success F T) (fk : Failure F T V B) :
    ((execute M A s code m).enter a s sk fk).meaning M A P =
      (Config.solve a s (code.map RegisterOp.goal) m sk fk).meaning M A P := by
  induction code generalizing m with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | test d =>
      cases tested : d.apply M s m.base with
      | none => simp [execute, tested, Exit.enter, Config.meaning, RegisterOp.goal, solveK]
      | some base =>
        simpa [execute, tested, Config.meaning, RegisterOp.goal, solveK] using ih ⟨base, m.points⟩
    | ask c =>
      cases queried : A.list c m.base.bindings with
      | nil => simp [execute, queried, Exit.enter, Config.meaning, RegisterOp.goal, solveK, askK]
      | cons value tail =>
        cases tail with
        | nil =>
          cases answered : answer M A c m value with
          | none => simp [execute, queried, answered, Exit.enter, Config.meaning, RegisterOp.goal, solveK, askK]
          | some next =>
            simpa [execute, queried, answered, Config.meaning, RegisterOp.goal, solveK, askK] using ih next
        | cons second others =>
          simp [execute, queried, Exit.enter, Config.meaning, RegisterOp.goal, solveK, Success.meaning]

/-- The register entry and its source both have complete runs and halt with the same outcome. -/
theorem completed_runs (a : Nat) (s : Store V) (code : RegisterCode F T) (m : PointedMatch V B)
    (sk : Success F T) (fk : Failure F T V B) :
    ∃ result,
      Steps M A P ((execute M A s code m).enter a s sk fk) (.halt result) ∧
      Steps M A P (.solve a s (code.map RegisterOp.goal) m sk fk) (.halt result) := by
  let source : Config F T V B := .solve a s (code.map RegisterOp.goal) m sk fk
  refine ⟨source.meaning M A P, (machine_iff ..).mpr ?_, complete_run M A P source⟩
  exact (meaning_execute M A P a s code m sk fk).symm

/-- A returned register is exactly one pending occurrence before publication; a branch is not
classified as one merely because some of its values are equal. -/
theorem grade_sound (a : Nat) (s : Store V) (code : RegisterCode F T) (m : PointedMatch V B) :
    AnswerCardinality.Allows (execute M A s code m).grade
      ((Config.solve a s (code.map RegisterOp.goal) m .fire .quiescent).pending M A P).length := by
  rw [← pending_execute M A P a s code m .fire .quiescent]
  cases execute M A s code m <;>
    simp [Exit.grade, Exit.enter, AnswerCardinality.Allows, Config.pending, Success.all, Failure.all]

theorem reaches_one (a : Nat) (s : Store V) (code : RegisterCode F T) (m result : PointedMatch V B)
    (returned : execute M A s code m = .one result) :
    ∃ fk, Relation.ReflTransGen (Move M A P)
      (.solve a s (code.map RegisterOp.goal) m .fire .quiescent) (.succeed a s .fire result fk) := by
  apply solve_reaches M A P a s _ _ _ _ (fire_reaches M A P a s)
    (failure_reaches M A P a s .quiescent)
  rw [← pending_execute M A P a s code m .fire .quiescent, returned]
  simp [Exit.enter, Config.pending, Success.all, Failure.all]

end RegisterCode

end Mettapedia.Machines.TIsa.Derivation.Conditions
