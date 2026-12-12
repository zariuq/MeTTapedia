module

public import Mettapedia.Machines.TIsa.Derivation.Instructions
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Machine

/-!
# Instructions of the machine with computed conditions

Use the same instruction type as the premise machine. A computed question opens a list at the
current bindings; trying a point uses the same success and retry structure as a premise. The
instruction leaves the store unchanged, including at the final candidate.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)

universe uF u v w
variable {F : Type uF} {T : Type u} {V : Type v} {B : Type w}

/-- The current operation of the conditions machine, in the common instruction type. -/
def Config.current : Config F T V B → Option (Instruction T)
  | .run .. => some .search
  | .rules _ _ [] _ => some .fail
  | .rules _ _ (_ :: _) _ => some .tryRule
  | .solve _ _ [] .. => some .proceed
  | .solve _ _ (.premise role pattern :: _) .. => some (.premise role pattern)
  | .solve _ _ (.condition _ :: _) .. => some .askCondition
  | .solve _ _ (.determinate d :: _) .. => some (.determinate d)
  | .scan _ _ _ _ _ [] .. => some .fail
  | .scan _ _ _ _ _ (_ :: _) .. => some .candidate
  | .ask _ _ _ _ [] .. => some .fail
  | .ask _ _ _ _ (_ :: _) .. => some .answerCandidate
  | .succeed _ _ (.goals ..) .. => some .resume
  | .succeed _ _ .fire .. => some .fund
  | .fail _ _ .quiescent => some .quiesce
  | .fail _ _ _ => some .retry
  | .taking _ _ [] _ => some .proceed
  | .taking _ _ (_ :: _) _ => some .take
  | .making _ _ [] => some .restart
  | .making _ _ (_ :: _) => some .make
  | .halt _ => none

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
  (P : List (RuleWithCondition F T))

/-- Execute an instruction, using the entered condition as the operand of `askCondition`.
Incompatible control states are refused. In particular a successful answer is not an instruction
to commit its firing. -/
def execute : Instruction T → Config F T V B → Option (Config F T V B)
  | .search, .run a s => some (.rules a s P .quiescent)
  | .tryRule, .rules a s (r :: rs) fk => some (.solve a s (goals r) (PointedMatch.start M) .fire (.rules rs fk))
  | .premise role pattern, .solve a s (.premise _ _ :: gs) m sk fk =>
    some (.scan a s role pattern (.goals gs sk) s.occurrences m fk)
  | .askCondition, .solve a s (.condition c :: gs) m sk fk =>
    some (.ask a s c (.goals gs sk) (A.list c m.base.bindings) m fk)
  | .candidate, .scan a s role pattern next (x :: rest) m fk =>
    match attempt M role pattern m.base x with
    | some nextMatch => some (.succeed a s next ⟨nextMatch, m.points⟩ (.scan role pattern next rest m fk))
    | none => some (.scan a s role pattern next rest m fk)
  | .answerCandidate, .ask a s c next (point :: rest) m fk =>
    match answer M A c m point with
    | some nextMatch => some (.succeed a s next nextMatch (.ask c next rest m fk))
    | none => some (.ask a s c next rest m fk)
  | .determinate d, .solve a s (.determinate _ :: gs) m sk fk =>
    match d.apply M s m.base with
    | some nextMatch => some (.solve a s gs ⟨nextMatch, m.points⟩ sk fk)
    | none => some (.fail a s fk)
  | .proceed, .solve a s [] m sk fk => some (.succeed a s sk m fk)
  | .proceed, .taking a s [] ws => some (.making a s ws)
  | .resume, .succeed a s (.goals gs next) m fk => some (.solve a s gs m next fk)
  | .fail, .rules a s [] fk => some (.fail a s fk)
  | .fail, .scan a s _ _ _ [] _ fk => some (.fail a s fk)
  | .fail, .ask a s _ _ [] _ fk => some (.fail a s fk)
  | .retry, .fail a s (.scan role pattern next rest m fk) => some (.scan a s role pattern next rest m fk)
  | .retry, .fail a s (.ask c next rest m fk) => some (.ask a s c next rest m fk)
  | .retry, .fail a s (.rules rs fk) => some (.rules a s rs fk)
  | .quiesce, .fail _ s .quiescent => some (.halt (.quiescent s))
  | .fund, .succeed 0 s .fire _ _ => some (.halt (.exhausted s))
  | .fund, .succeed (a + 1) s .fire m _ => some (.taking a s m.base.taken m.base.made)
  | .take, .taking a s (o :: os) ws => some (.taking a (s.remove o) os ws)
  | .make, .making a s (w :: ws) => some (.making a (s.add w) ws)
  | .restart, .making a s [] => some (.run a s)
  | _, _ => none

theorem step_eq_instructions (state : Config F T V B) :
    step M A P state = state.current.bind fun i => execute M A P i state := by
  cases state with
  | run => rfl
  | rules _ _ rs _ => cases rs <;> rfl
  | solve _ _ gs _ _ _ =>
    cases gs with
    | nil => rfl
    | cons g _ => cases g <;> rfl
  | scan _ _ _ _ _ entries _ _ => cases entries <;> rfl
  | ask _ _ _ _ entries _ _ => cases entries <;> rfl
  | succeed a _ sk _ _ => cases sk with
    | goals => rfl
    | fire => cases a <;> rfl
  | fail _ _ fk => cases fk <;> rfl
  | taking _ _ os _ => cases os <;> rfl
  | making _ _ ws => cases ws <;> rfl
  | halt => rfl

omit [DecidableEq V] in
/-- The introduction of conditions does not change the instructions fetched by a plain rule. -/
theorem current_of_plain (state : Derivation.Config T V B) :
    (Config.ofConfig (F := F) state).current = state.current := by
  cases state with
  | run => rfl
  | rules _ _ rs _ => cases rs <;> rfl
  | solve _ _ gs _ _ _ =>
    cases gs with
    | nil => rfl
    | cons g _ => cases g <;> rfl
  | scan _ _ _ _ _ entries _ _ => cases entries <;> rfl
  | succeed _ _ sk _ _ => cases sk <;> rfl
  | fail _ _ fk => cases fk <;> rfl
  | taking _ _ os _ => cases os <;> rfl
  | making _ _ ws => cases ws <;> rfl
  | halt => rfl

theorem executes_plain (program : List (Rule T)) (state : Derivation.Config T V B) :
    let lifted := Config.ofConfig (F := F) state
    lifted.current.bind (fun i => execute M A (program.map plain) i lifted) =
      (state.current.bind (fun i => i.execute M program state)).map Config.ofConfig := by
  dsimp only
  rw [← step_eq_instructions, ← Derivation.step_eq_execute, step_ofConfig]

theorem answer_instruction_keeps_retry (a : Nat) (s : Store V)
    (c : RuleSyntax.ComputedConditions.Condition F T) (sk : Success F T)
    (point : V) (rest : List V) (m next : PointedMatch V B) (fk : Failure F T V B)
    (matched : answer M A c m point = some next) :
    execute M A P .answerCandidate (.ask a s c sk (point :: rest) m fk) =
      some (.succeed a s sk next (.ask c sk rest m fk)) := by
  simp only [execute, matched]

/-- An ask instruction presented at a run entry cannot start or publish the run. -/
theorem wrong_control_refuses_ask (a : Nat) (s : Store V) :
    execute M A P .askCondition (.run a s) = none := rfl

end Mettapedia.Machines.TIsa.Derivation.Conditions
