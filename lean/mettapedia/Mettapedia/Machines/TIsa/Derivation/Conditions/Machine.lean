module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Defunctionalized
public import Mettapedia.Machines.TIsa.Derivation.Machine

/-!
# The abstract machine of rules with conditions

The fourth stage of the derivation, for rules with conditions. Each clause of the defunctionalized
evaluator of `Conditions.Defunctionalized` is one transition (`step`). Beside the transitions of the
derived machine there are four for conditions: a condition opens a choice point over the values
listed at the current bindings (`solve` at a condition), a listed value is tried (`ask` at a value),
an exhausted list fails (`ask` at the end), and the newest choice point resumes a condition's scan
(`fail` at an `ask`).

* `machine_iff`: from every configuration, the machine halts with an outcome exactly when that
  outcome is the configuration's meaning; from a store, exactly when it is the evaluator's `run`
  (`machine_run_iff`). A complete run exists from every configuration (`complete_run`), its outcome
  is unique (`outcome_unique`), and the bounded driver computes it (`driver_run`, `driver_sound`).
* **The condition-free case.** Configurations of the derived machine embed (`Config.ofConfig`), and
  on a program of rules without conditions the machine takes exactly the derived machine's
  transitions (`step_ofConfig`), so its runs are the derived machine's runs (`steps_ofConfig`) and
  its outcome from a store is the derived evaluator's run (`machine_run_plain_iff`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)

universe uF u v w

variable {F : Type uF} {T : Type u} {V : Type v} {B : Type w} [DecidableEq V] (M : Matcher T V B)
  (A : Answers F T V B) (P : List (RuleWithCondition F T))

/-- **The abstract machine of rules with conditions**: one transition for each clause of the
defunctionalized evaluator. -/
def step : Config F T V B → Option (Config F T V B)
  | .run a s => some (.rules a s P .quiescent)
  | .rules a s [] fk => some (.fail a s fk)
  | .rules a s (ρ :: ρs) fk => some (.solve a s (goals ρ) (PointedMatch.start M) .fire (.rules ρs fk))
  | .solve a s [] m sk fk => some (.succeed a s sk m fk)
  | .solve a s (.premise role pattern :: gs) m sk fk =>
      some (.scan a s role pattern (.goals gs sk) s.occurrences m fk)
  | .solve a s (.condition c :: gs) m sk fk =>
      some (.ask a s c (.goals gs sk) (A.list c m.base.bindings) m fk)
  | .solve a s (.determinate d :: gs) m sk fk =>
      match d.apply M s m.base with
      | some m' => some (.solve a s gs ⟨m', m.points⟩ sk fk)
      | none => some (.fail a s fk)
  | .scan a s _ _ _ [] _ fk => some (.fail a s fk)
  | .scan a s role pattern next (x :: rest) m fk =>
      match attempt M role pattern m.base x with
      | some m' => some (.succeed a s next ⟨m', m.points⟩ (.scan role pattern next rest m fk))
      | none => some (.scan a s role pattern next rest m fk)
  | .ask a s _ _ [] _ fk => some (.fail a s fk)
  | .ask a s c next (point :: rest) m fk =>
      match answer M A c m point with
      | some m' => some (.succeed a s next m' (.ask c next rest m fk))
      | none => some (.ask a s c next rest m fk)
  | .succeed a s (.goals gs next) m fk => some (.solve a s gs m next fk)
  | .succeed 0 s .fire _ _ => some (.halt (.exhausted s))
  | .succeed (a + 1) s .fire m _ => some (.taking a s m.base.taken m.base.made)
  | .fail a s (.scan role pattern next rest m fk) => some (.scan a s role pattern next rest m fk)
  | .fail a s (.ask c next rest m fk) => some (.ask a s c next rest m fk)
  | .fail a s (.rules ρs fk) => some (.rules a s ρs fk)
  | .fail _ s .quiescent => some (.halt (.quiescent s))
  | .taking a s (o :: os) ws => some (.taking a (s.remove o) os ws)
  | .taking a s [] ws => some (.making a s ws)
  | .making a s (w :: ws) => some (.making a (s.add w) ws)
  | .making a s [] => some (.run a s)
  | .halt _ => none

/-- The outcome of a halted configuration. -/
def Config.outcome? : Config F T V B → Option (Outcome V)
  | .halt o => some o
  | _ => none

/-- Runs of the machine. -/
abbrev Steps : Config F T V B → Config F T V B → Prop :=
  Relation.ReflTransGen fun c c' => step M A P c = some c'

theorem step_halt (o : Outcome V) : step M A P (.halt o) = none := rfl

/-- **Every evaluation is a run of the machine.** -/
theorem eval_steps {c : Config F T V B} {o : Outcome V} (evaluated : Eval M A P c o) :
    Steps M A P c (.halt o) := by
  induction evaluated with
  | run _ ih => exact .head rfl ih
  | rulesNil _ ih => exact .head rfl ih
  | rulesCons _ ih => exact .head rfl ih
  | solveNil _ ih => exact .head rfl ih
  | solvePremise _ ih => exact .head rfl ih
  | solveCondition _ ih => exact .head rfl ih
  | solvePass applied _ ih => exact .head (by simp [step, applied]) ih
  | solveFail applied _ ih => exact .head (by simp [step, applied]) ih
  | scanNil _ ih => exact .head rfl ih
  | scanHit attempted _ ih => exact .head (by simp [step, attempted]) ih
  | scanMiss attempted _ ih => exact .head (by simp [step, attempted]) ih
  | askNil _ ih => exact .head rfl ih
  | askHit answered _ ih => exact .head (by simp [step, answered]) ih
  | askMiss answered _ ih => exact .head (by simp [step, answered]) ih
  | succeedGoals _ ih => exact .head rfl ih
  | succeedExhausted => exact .single rfl
  | succeedFire _ ih => exact .head rfl ih
  | failScan _ ih => exact .head rfl ih
  | failAsk _ ih => exact .head rfl ih
  | failRules _ ih => exact .head rfl ih
  | failQuiescent => exact .single rfl
  | takingCons _ ih => exact .head rfl ih
  | takingNil _ ih => exact .head rfl ih
  | makingCons _ ih => exact .head rfl ih
  | makingNil _ ih => exact .head rfl ih
  | halt => exact .refl

/-- A transition followed by an evaluation is an evaluation. -/
theorem eval_of_step {c c' : Config F T V B} {o : Outcome V} (stepped : step M A P c = some c')
    (evaluated : Eval M A P c' o) : Eval M A P c o := by
  cases c with
  | run a s =>
      cases stepped
      exact .run evaluated
  | rules a s ρs fk =>
      cases ρs with
      | nil => cases stepped; exact .rulesNil evaluated
      | cons ρ ρs => cases stepped; exact .rulesCons evaluated
  | solve a s gs m sk fk =>
      cases gs with
      | nil => cases stepped; exact .solveNil evaluated
      | cons g gs =>
          cases g with
          | premise role pattern => cases stepped; exact .solvePremise evaluated
          | condition c => cases stepped; exact .solveCondition evaluated
          | determinate d =>
              simp only [step] at stepped
              cases applied : d.apply M s m.base with
              | some m' =>
                  rw [applied] at stepped
                  cases stepped
                  exact .solvePass applied evaluated
              | none =>
                  rw [applied] at stepped
                  cases stepped
                  exact .solveFail applied evaluated
  | scan a s role pattern next cands m fk =>
      cases cands with
      | nil => cases stepped; exact .scanNil evaluated
      | cons x rest =>
          simp only [step] at stepped
          cases attempted : attempt M role pattern m.base x with
          | some m' =>
              rw [attempted] at stepped
              cases stepped
              exact .scanHit attempted evaluated
          | none =>
              rw [attempted] at stepped
              cases stepped
              exact .scanMiss attempted evaluated
  | ask a s c next cands m fk =>
      cases cands with
      | nil => cases stepped; exact .askNil evaluated
      | cons point rest =>
          simp only [step] at stepped
          cases answered : answer M A c m point with
          | some m' =>
              rw [answered] at stepped
              cases stepped
              exact .askHit answered evaluated
          | none =>
              rw [answered] at stepped
              cases stepped
              exact .askMiss answered evaluated
  | succeed a s sk m fk =>
      cases sk with
      | goals gs next => cases stepped; exact .succeedGoals evaluated
      | fire =>
          cases a with
          | zero =>
              cases stepped
              cases evaluated
              exact .succeedExhausted
          | succ a => cases stepped; exact .succeedFire evaluated
  | fail a s fk =>
      cases fk with
      | scan role pattern next rest m fk => cases stepped; exact .failScan evaluated
      | ask c next rest m fk => cases stepped; exact .failAsk evaluated
      | rules ρs fk => cases stepped; exact .failRules evaluated
      | quiescent =>
          cases stepped
          cases evaluated
          exact .failQuiescent
  | taking a s os ws =>
      cases os with
      | nil => cases stepped; exact .takingNil evaluated
      | cons o os => cases stepped; exact .takingCons evaluated
  | making a s ws =>
      cases ws with
      | nil => cases stepped; exact .makingNil evaluated
      | cons w ws => cases stepped; exact .makingCons evaluated
  | halt o => cases stepped

/-- **Every run of the machine to a halted configuration is an evaluation.** -/
theorem steps_eval {c : Config F T V B} {o : Outcome V} (ran : Steps M A P c (.halt o)) :
    Eval M A P c o := by
  induction ran using Relation.ReflTransGen.head_induction_on with
  | refl => exact .halt
  | head stepped _ ih => exact eval_of_step M A P stepped ih

/-- **The machine halts with exactly the meaning of the configuration it starts from.** -/
theorem machine_iff (c : Config F T V B) (o : Outcome V) :
    Steps M A P c (.halt o) ↔ o = c.meaning M A P :=
  ⟨fun ran => eval_sound M A P (steps_eval M A P ran),
    fun same => same ▸ eval_steps M A P (eval_meaning M A P c)⟩

/-- **Started from a store, the machine halts with exactly the evaluator's run.** -/
theorem machine_run_iff (a : ℕ) (s : Store V) (o : Outcome V) :
    Steps M A P (.run a s) (.halt o) ↔ o = run M A P a s := by
  rw [machine_iff]
  exact Iff.of_eq (congrArg (o = ·) (runK_eq M A P a s))

/-- **A complete run exists from every configuration.** -/
theorem complete_run (c : Config F T V B) : Steps M A P c (.halt (c.meaning M A P)) :=
  eval_steps M A P (eval_meaning M A P c)

/-- The outcome of a complete run is unique. -/
theorem outcome_unique {c : Config F T V B} {o o' : Outcome V} (first : Steps M A P c (.halt o))
    (second : Steps M A P c (.halt o')) : o = o' :=
  ((machine_iff M A P c o).mp first).trans ((machine_iff M A P c o').mp second).symm

/-- **The bounded driver completes**: some fuel brings every configuration to its halted outcome, and
every larger fuel stays there. -/
theorem complete_run_bounded (c : Config F T V B) :
    ∃ fuel, ∀ more,
      BoundedDeterministicRun.run (step M A P) (fuel + more) c = .halt (c.meaning M A P) := by
  obtain ⟨fuel, continues⟩ :=
    BoundedDeterministicRun.run_suffix_of_path (step M A P) (complete_run M A P c)
  refine ⟨fuel, fun more => ?_⟩
  rw [continues more]
  exact BoundedDeterministicRun.run_of_none (step M A P) _ (step_halt M A P _) more

/-- **The bounded driver computes the run.** -/
theorem driver_run (a : ℕ) (s : Store V) :
    ∃ fuel, ∀ more,
      (BoundedDeterministicRun.run (step M A P) (fuel + more) (.run a s)).outcome? = some (run M A P a s) := by
  obtain ⟨fuel, completes⟩ := complete_run_bounded M A P (.run a s)
  refine ⟨fuel, fun more => ?_⟩
  rw [completes more]
  exact congrArg some (runK_eq M A P a s)

/-- **What the bounded driver reports is the run**: whenever the machine halts within the fuel, its
outcome is the evaluator's. -/
theorem driver_sound (a fuel : ℕ) (s : Store V) (o : Outcome V)
    (halted : (BoundedDeterministicRun.run (step M A P) fuel (.run a s)).outcome? = some o) :
    o = run M A P a s := by
  have reached := BoundedDeterministicRun.run_reachable (step M A P) fuel (.run a s)
  cases ended : BoundedDeterministicRun.run (step M A P) fuel (.run a s) with
  | halt o' =>
      rw [ended] at halted reached
      simp only [Config.outcome?, Option.some.injEq] at halted
      subst halted
      exact (machine_run_iff M A P a s _).mp reached
  | _ => rw [ended] at halted; cases halted

/-! ## The condition-free case -/

/-- A success continuation of the derived machine. -/
def Success.ofSuccess : Derivation.Success T → Success F T
  | .goals gs next => .goals (gs.map Goal.ofGoal) (Success.ofSuccess next)
  | .fire => .fire

/-- A choice point of the derived machine. -/
def Failure.ofFailure : Derivation.Failure T V B → Failure F T V B
  | .scan role pattern next rest m older =>
      .scan role pattern (Success.ofSuccess next) rest ⟨m, []⟩ (Failure.ofFailure older)
  | .rules rest older => .rules (rest.map plain) (Failure.ofFailure older)
  | .quiescent => .quiescent

/-- **A configuration of the derived machine**, as a configuration of the machine with conditions:
its goals as goals, its matches with no points, its rules without conditions. -/
def Config.ofConfig : Derivation.Config T V B → Config F T V B
  | .run a s => .run a s
  | .rules a s rs fk => .rules a s (rs.map plain) (Failure.ofFailure fk)
  | .solve a s gs m sk fk =>
      .solve a s (gs.map Goal.ofGoal) ⟨m, []⟩ (Success.ofSuccess sk) (Failure.ofFailure fk)
  | .scan a s role pattern next cands m fk =>
      .scan a s role pattern (Success.ofSuccess next) cands ⟨m, []⟩ (Failure.ofFailure fk)
  | .succeed a s sk m fk => .succeed a s (Success.ofSuccess sk) ⟨m, []⟩ (Failure.ofFailure fk)
  | .fail a s fk => .fail a s (Failure.ofFailure fk)
  | .taking a s os ws => .taking a s os ws
  | .making a s ws => .making a s ws
  | .halt o => .halt o

/-- **On a program of rules without conditions, the machine takes exactly the derived machine's
transitions.** -/
theorem step_ofConfig (P : List (Rule T)) (c : Derivation.Config T V B) :
    step M A (P.map plain) (Config.ofConfig c) = (Derivation.step M P c).map Config.ofConfig := by
  cases c with
  | run a s => rfl
  | rules a s rs fk =>
      cases rs with
      | nil => rfl
      | cons r rs =>
          simp only [Config.ofConfig, List.map_cons, step, Derivation.step, Option.map_some,
            goals_plain]
          rfl
  | solve a s gs m sk fk =>
      cases gs with
      | nil => rfl
      | cons g gs =>
          cases g with
          | premise role pattern => rfl
          | determinate d =>
              simp only [Config.ofConfig, List.map_cons, Goal.ofGoal, step, Derivation.step]
              cases d.apply M s m <;> rfl
  | scan a s role pattern next cands m fk =>
      cases cands with
      | nil => rfl
      | cons x rest =>
          simp only [Config.ofConfig, step, Derivation.step]
          cases attempt M role pattern m x <;> rfl
  | succeed a s sk m fk =>
      cases sk with
      | goals gs next => rfl
      | fire => cases a <;> rfl
  | fail a s fk => cases fk <;> rfl
  | taking a s os ws => cases os <;> rfl
  | making a s ws => cases ws <;> rfl
  | halt o => rfl

/-- **The derived machine's runs are runs of the machine with conditions.** -/
theorem steps_ofConfig (P : List (Rule T)) {c c' : Derivation.Config T V B}
    (ran : Derivation.Steps M P c c') :
    Steps M A (P.map plain) (Config.ofConfig c) (Config.ofConfig c') := by
  induction ran with
  | refl => exact .refl
  | tail _ stepped ih =>
      refine ih.tail ?_
      rw [step_ofConfig, stepped]
      rfl

/-- **On rules without conditions, the machine started from a store halts exactly with the derived
evaluator's run**, so `Derivation.machine_run_iff` is the condition-free case of `machine_run_iff`. -/
theorem machine_run_plain_iff (P : List (Rule T)) (a : ℕ) (s : Store V) (o : Outcome V) :
    Steps M A (P.map plain) (.run a s) (.halt o) ↔ o = Derivation.run M P a s := by
  rw [machine_run_iff, run_plain]

/-- **The derived machine's outcome is recovered through the machine with conditions**, under any
answers: a program without conditions never asks for them. -/
theorem derived_run_of_plain (A : Answers F T V B) (P : List (Rule T)) (a : ℕ) (s : Store V) (o : Outcome V)
    (ran : Derivation.Steps M P (.run a s) (.halt o)) : o = Derivation.run M P a s :=
  (machine_run_plain_iff M A P a s o).mp (steps_ofConfig M A P ran)

end Mettapedia.Machines.TIsa.Derivation.Conditions
