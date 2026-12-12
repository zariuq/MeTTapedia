module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ContinuationPassing
public import Mettapedia.Machines.TIsa.Derivation.Defunctionalized

/-!
# The defunctionalized evaluator of rules with conditions

The third stage of the derivation, for rules with conditions. Every continuation of the CPS evaluator
of `Conditions.ContinuationPassing` is replaced by first-order data naming the closure it stood for:

* **success continuations** (`Success`): the remaining goals of a rule with the continuation after
  them (`goals`), or the run's success continuation (`fire`);
* **failure continuations** (`Failure`), the choice points: the rest of a premise's scan of the store
  (`scan`), the rest of a condition's scan of its listed values (`ask`), the rules not yet tried
  (`rules`), or the end of the search (`quiescent`).

`Eval` gives the defunctionalized evaluator by its clauses, one constructor per clause, each clause a
tail call. `eval_sound`: whatever it computes is the CPS meaning (`Config.meaning`); `eval_meaning`:
from every configuration it computes the CPS meaning, by a logical relation on continuation data that
needs no termination measure; `eval_run_iff`: started from a store, it computes `run`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)

universe uF u v w

/-- **Success continuations, defunctionalized**: the remaining goals of a rule with the continuation
after them, or the run's success continuation. -/
inductive Success (F : Type uF) (T : Type u) where
  | goals (gs : List (Goal F T)) (next : Success F T)
  | fire

/-- **Failure continuations, defunctionalized: the choice points.** A premise's scan of the store
resumed at the remaining occurrences, a condition's scan resumed at the remaining listed values, the
rules not yet tried, or the end of the search. -/
inductive Failure (F : Type uF) (T : Type u) (V : Type v) (B : Type w) where
  | scan (role : Role) (pattern : T) (next : Success F T) (rest : List (ℕ × V)) (m : PointedMatch V B)
      (older : Failure F T V B)
  | ask (c : Condition F T) (next : Success F T) (rest : List V) (m : PointedMatch V B)
      (older : Failure F T V B)
  | rules (rest : List (RuleWithCondition F T)) (older : Failure F T V B)
  | quiescent

/-- **Configurations**: one for each function of the defunctionalized evaluator, and the halted
outcome. Each carries the allowance and the store of the current search. -/
inductive Config (F : Type uF) (T : Type u) (V : Type v) (B : Type w) where
  | run (a : ℕ) (s : Store V)
  | rules (a : ℕ) (s : Store V) (rs : List (RuleWithCondition F T)) (fk : Failure F T V B)
  | solve (a : ℕ) (s : Store V) (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T)
      (fk : Failure F T V B)
  | scan (a : ℕ) (s : Store V) (role : Role) (pattern : T) (next : Success F T)
      (cands : List (ℕ × V)) (m : PointedMatch V B) (fk : Failure F T V B)
  | ask (a : ℕ) (s : Store V) (c : Condition F T) (next : Success F T) (cands : List V)
      (m : PointedMatch V B) (fk : Failure F T V B)
  | succeed (a : ℕ) (s : Store V) (sk : Success F T) (m : PointedMatch V B) (fk : Failure F T V B)
  | fail (a : ℕ) (s : Store V) (fk : Failure F T V B)
  | taking (a : ℕ) (s : Store V) (os : List ℕ) (ws : List V)
  | making (a : ℕ) (s : Store V) (ws : List V)
  | halt (o : Outcome V)

variable {F : Type uF} {T : Type u} {V : Type v} {B : Type w} [DecidableEq V] (M : Matcher T V B)
  (A : Answers F T V B) (P : List (RuleWithCondition F T))

/-- The run's success continuation at an allowance: pay, publish and run on, or end exhausted. -/
def fireK (a : ℕ) (s : Store V) (m : PointedMatch V B) : Outcome V :=
  match a with
  | 0 => .exhausted s
  | a' + 1 => runK M A P a' (publish s m.base)

/-- **The meaning of a success continuation**: the CPS closure it stands for. -/
def Success.meaning (a : ℕ) (s : Store V) :
    Success F T → PointedMatch V B → (Unit → Outcome V) → Outcome V
  | .goals gs next, m, fk => solveK M A s gs m (next.meaning a s) fk
  | .fire, m, _ => fireK M A P a s m

/-- **The meaning of a choice point**: the CPS closure it stands for. -/
def Failure.meaning (a : ℕ) (s : Store V) : Failure F T V B → Unit → Outcome V
  | .scan role pattern next rest m older, _ =>
      scanK M role pattern (next.meaning M A P a s) rest m (older.meaning a s)
  | .ask c next rest m older, _ =>
      askK M A c (next.meaning M A P a s) rest m (older.meaning a s)
  | .rules rest older, _ => rulesK M A s (Success.fire.meaning M A P a s) rest (older.meaning a s)
  | .quiescent, _ => .quiescent s

/-- **The meaning of a configuration**: the CPS computation it stands for. -/
def Config.meaning : Config F T V B → Outcome V
  | .run a s => runK M A P a s
  | .rules a s rs fk => rulesK M A s (Success.fire.meaning M A P a s) rs (fk.meaning M A P a s)
  | .solve a s gs m sk fk => solveK M A s gs m (sk.meaning M A P a s) (fk.meaning M A P a s)
  | .scan a s role pattern next cands m fk =>
      scanK M role pattern (next.meaning M A P a s) cands m (fk.meaning M A P a s)
  | .ask a s c next cands m fk => askK M A c (next.meaning M A P a s) cands m (fk.meaning M A P a s)
  | .succeed a s sk m fk => sk.meaning M A P a s m (fk.meaning M A P a s)
  | .fail a s fk => fk.meaning M A P a s ()
  | .taking a s os ws => runK M A P a ((s.takeAll os).makeAll ws)
  | .making a s ws => runK M A P a (s.makeAll ws)
  | .halt o => o

/-- **The defunctionalized evaluator**, one constructor for each clause, each clause a tail call. -/
inductive Eval : Config F T V B → Outcome V → Prop
  | run {a : ℕ} {s : Store V} {o : Outcome V} :
      Eval (.rules a s P .quiescent) o → Eval (.run a s) o
  | rulesNil {a : ℕ} {s : Store V} {fk : Failure F T V B} {o : Outcome V} :
      Eval (.fail a s fk) o → Eval (.rules a s [] fk) o
  | rulesCons {a : ℕ} {s : Store V} {ρ : RuleWithCondition F T} {ρs : List (RuleWithCondition F T)}
      {fk : Failure F T V B} {o : Outcome V} :
      Eval (.solve a s (goals ρ) (PointedMatch.start M) .fire (.rules ρs fk)) o →
      Eval (.rules a s (ρ :: ρs) fk) o
  | solveNil {a : ℕ} {s : Store V} {m : PointedMatch V B} {sk : Success F T} {fk : Failure F T V B}
      {o : Outcome V} :
      Eval (.succeed a s sk m fk) o → Eval (.solve a s [] m sk fk) o
  | solvePremise {a : ℕ} {s : Store V} {role : Role} {pattern : T} {gs : List (Goal F T)}
      {m : PointedMatch V B} {sk : Success F T} {fk : Failure F T V B} {o : Outcome V} :
      Eval (.scan a s role pattern (.goals gs sk) s.occurrences m fk) o →
      Eval (.solve a s (.premise role pattern :: gs) m sk fk) o
  | solveCondition {a : ℕ} {s : Store V} {c : Condition F T} {gs : List (Goal F T)}
      {m : PointedMatch V B} {sk : Success F T} {fk : Failure F T V B} {o : Outcome V} :
      Eval (.ask a s c (.goals gs sk) (A.list c m.base.bindings) m fk) o →
      Eval (.solve a s (.condition c :: gs) m sk fk) o
  | solvePass {a : ℕ} {s : Store V} {d : Determinate T} {gs : List (Goal F T)} {m : PointedMatch V B}
      {m' : Match V B} {sk : Success F T} {fk : Failure F T V B} {o : Outcome V} :
      d.apply M s m.base = some m' → Eval (.solve a s gs ⟨m', m.points⟩ sk fk) o →
      Eval (.solve a s (.determinate d :: gs) m sk fk) o
  | solveFail {a : ℕ} {s : Store V} {d : Determinate T} {gs : List (Goal F T)} {m : PointedMatch V B}
      {sk : Success F T} {fk : Failure F T V B} {o : Outcome V} :
      d.apply M s m.base = none → Eval (.fail a s fk) o → Eval (.solve a s (.determinate d :: gs) m sk fk) o
  | scanNil {a : ℕ} {s : Store V} {role : Role} {pattern : T} {next : Success F T} {m : PointedMatch V B}
      {fk : Failure F T V B} {o : Outcome V} :
      Eval (.fail a s fk) o → Eval (.scan a s role pattern next [] m fk) o
  | scanHit {a : ℕ} {s : Store V} {role : Role} {pattern : T} {next : Success F T} {x : ℕ × V}
      {rest : List (ℕ × V)} {m : PointedMatch V B} {m' : Match V B} {fk : Failure F T V B}
      {o : Outcome V} :
      attempt M role pattern m.base x = some m' →
      Eval (.succeed a s next ⟨m', m.points⟩ (.scan role pattern next rest m fk)) o →
      Eval (.scan a s role pattern next (x :: rest) m fk) o
  | scanMiss {a : ℕ} {s : Store V} {role : Role} {pattern : T} {next : Success F T} {x : ℕ × V}
      {rest : List (ℕ × V)} {m : PointedMatch V B} {fk : Failure F T V B} {o : Outcome V} :
      attempt M role pattern m.base x = none → Eval (.scan a s role pattern next rest m fk) o →
      Eval (.scan a s role pattern next (x :: rest) m fk) o
  | askNil {a : ℕ} {s : Store V} {c : Condition F T} {next : Success F T} {m : PointedMatch V B}
      {fk : Failure F T V B} {o : Outcome V} :
      Eval (.fail a s fk) o → Eval (.ask a s c next [] m fk) o
  | askHit {a : ℕ} {s : Store V} {c : Condition F T} {next : Success F T} {point : V} {rest : List V}
      {m m' : PointedMatch V B} {fk : Failure F T V B} {o : Outcome V} :
      answer M A c m point = some m' →
      Eval (.succeed a s next m' (.ask c next rest m fk)) o →
      Eval (.ask a s c next (point :: rest) m fk) o
  | askMiss {a : ℕ} {s : Store V} {c : Condition F T} {next : Success F T} {point : V} {rest : List V}
      {m : PointedMatch V B} {fk : Failure F T V B} {o : Outcome V} :
      answer M A c m point = none → Eval (.ask a s c next rest m fk) o →
      Eval (.ask a s c next (point :: rest) m fk) o
  | succeedGoals {a : ℕ} {s : Store V} {gs : List (Goal F T)} {next : Success F T} {m : PointedMatch V B}
      {fk : Failure F T V B} {o : Outcome V} :
      Eval (.solve a s gs m next fk) o → Eval (.succeed a s (.goals gs next) m fk) o
  | succeedExhausted {s : Store V} {m : PointedMatch V B} {fk : Failure F T V B} :
      Eval (.succeed 0 s .fire m fk) (.exhausted s)
  | succeedFire {a : ℕ} {s : Store V} {m : PointedMatch V B} {fk : Failure F T V B} {o : Outcome V} :
      Eval (.taking a s m.base.taken m.base.made) o → Eval (.succeed (a + 1) s .fire m fk) o
  | failScan {a : ℕ} {s : Store V} {role : Role} {pattern : T} {next : Success F T}
      {rest : List (ℕ × V)} {m : PointedMatch V B} {fk : Failure F T V B} {o : Outcome V} :
      Eval (.scan a s role pattern next rest m fk) o →
      Eval (.fail a s (.scan role pattern next rest m fk)) o
  | failAsk {a : ℕ} {s : Store V} {c : Condition F T} {next : Success F T} {rest : List V}
      {m : PointedMatch V B} {fk : Failure F T V B} {o : Outcome V} :
      Eval (.ask a s c next rest m fk) o → Eval (.fail a s (.ask c next rest m fk)) o
  | failRules {a : ℕ} {s : Store V} {ρs : List (RuleWithCondition F T)} {fk : Failure F T V B}
      {o : Outcome V} :
      Eval (.rules a s ρs fk) o → Eval (.fail a s (.rules ρs fk)) o
  | failQuiescent {a : ℕ} {s : Store V} : Eval (.fail a s .quiescent) (.quiescent s)
  | takingCons {a : ℕ} {s : Store V} {o' : ℕ} {os : List ℕ} {ws : List V} {o : Outcome V} :
      Eval (.taking a (s.remove o') os ws) o → Eval (.taking a s (o' :: os) ws) o
  | takingNil {a : ℕ} {s : Store V} {ws : List V} {o : Outcome V} :
      Eval (.making a s ws) o → Eval (.taking a s [] ws) o
  | makingCons {a : ℕ} {s : Store V} {w : V} {ws : List V} {o : Outcome V} :
      Eval (.making a (s.add w) ws) o → Eval (.making a s (w :: ws)) o
  | makingNil {a : ℕ} {s : Store V} {o : Outcome V} :
      Eval (.run a s) o → Eval (.making a s []) o
  | halt {o : Outcome V} : Eval (.halt o) o

/-- The run's CPS success continuation, read through the publication loops, is `fireK`. -/
theorem runK_rules (a : ℕ) (s : Store V) :
    runK M A P a s =
      rulesK M A s (Success.fire.meaning M A P a s) P (Failure.quiescent.meaning M A P a s) := by
  cases a with
  | zero => rfl
  | succ a =>
      rw [runK]
      congr 1
      funext m _
      rw [Derivation.takeAllK_eq, Derivation.makeAllK_eq]
      rfl

/-- **Soundness of the defunctionalized evaluator**: it computes the CPS meaning. -/
theorem eval_sound {c : Config F T V B} {o : Outcome V} (evaluated : Eval M A P c o) :
    o = c.meaning M A P := by
  induction evaluated with
  | run _ ih => rw [ih]; exact (runK_rules M A P _ _).symm
  | rulesNil _ ih => exact ih
  | rulesCons _ ih => exact ih
  | solveNil _ ih => exact ih
  | solvePremise _ ih => exact ih
  | solveCondition _ ih => exact ih
  | solvePass applied _ ih => rw [ih]; simp [Config.meaning, solveK, applied]
  | solveFail applied _ ih => rw [ih]; simp [Config.meaning, solveK, applied]
  | scanNil _ ih => exact ih
  | scanHit attempted _ ih => rw [ih]; simp [Config.meaning, scanK, attempted, Failure.meaning]
  | scanMiss attempted _ ih => rw [ih]; simp [Config.meaning, scanK, attempted]
  | askNil _ ih => exact ih
  | askHit answered _ ih => rw [ih]; simp [Config.meaning, askK, answered, Failure.meaning]
  | askMiss answered _ ih => rw [ih]; simp [Config.meaning, askK, answered]
  | succeedGoals _ ih => exact ih
  | succeedExhausted => rfl
  | succeedFire _ ih => exact ih
  | failScan _ ih => exact ih
  | failAsk _ ih => exact ih
  | failRules _ ih => exact ih
  | failQuiescent => rfl
  | takingCons _ ih => exact ih
  | takingNil _ ih => exact ih
  | makingCons _ ih => exact ih
  | makingNil _ ih => exact ih
  | halt => rfl

/-! ## Totality: the logical relation on continuation data -/

/-- A success continuation is good when applying it to any match and any good choice point computes
its meaning. -/
def GoodSuccess (a : ℕ) (s : Store V) (sk : Success F T) : Prop :=
  ∀ (m : PointedMatch V B) (fk : Failure F T V B),
    Eval M A P (.fail a s fk) (fk.meaning M A P a s ()) →
    Eval M A P (.succeed a s sk m fk) (sk.meaning M A P a s m (fk.meaning M A P a s))

theorem scan_good (a : ℕ) (s : Store V) (role : Role) (pattern : T) (next : Success F T)
    (good : GoodSuccess M A P a s next) :
    ∀ (cands : List (ℕ × V)) (m : PointedMatch V B) (fk : Failure F T V B),
      Eval M A P (.fail a s fk) (fk.meaning M A P a s ()) →
      Eval M A P (.scan a s role pattern next cands m fk)
        (scanK M role pattern (next.meaning M A P a s) cands m (fk.meaning M A P a s))
  | [], _, _, failing => .scanNil failing
  | x :: rest, m, fk, failing => by
      have resumed : Eval M A P (.fail a s (.scan role pattern next rest m fk))
          ((Failure.scan role pattern next rest m fk).meaning M A P a s ()) :=
        .failScan (scan_good a s role pattern next good rest m fk failing)
      cases attempted : attempt M role pattern m.base x with
      | some m' =>
          have hit := good ⟨m', m.points⟩ (.scan role pattern next rest m fk) resumed
          simp only [scanK, attempted]
          exact .scanHit attempted hit
      | none =>
          simp only [scanK, attempted]
          exact .scanMiss attempted (scan_good a s role pattern next good rest m fk failing)

theorem ask_good (a : ℕ) (s : Store V) (c : Condition F T) (next : Success F T)
    (good : GoodSuccess M A P a s next) :
    ∀ (cands : List V) (m : PointedMatch V B) (fk : Failure F T V B),
      Eval M A P (.fail a s fk) (fk.meaning M A P a s ()) →
      Eval M A P (.ask a s c next cands m fk)
        (askK M A c (next.meaning M A P a s) cands m (fk.meaning M A P a s))
  | [], _, _, failing => .askNil failing
  | point :: rest, m, fk, failing => by
      have resumed : Eval M A P (.fail a s (.ask c next rest m fk))
          ((Failure.ask c next rest m fk).meaning M A P a s ()) :=
        .failAsk (ask_good a s c next good rest m fk failing)
      cases answered : answer M A c m point with
      | some m' =>
          have hit := good m' (.ask c next rest m fk) resumed
          simp only [askK, answered]
          exact .askHit answered hit
      | none =>
          simp only [askK, answered]
          exact .askMiss answered (ask_good a s c next good rest m fk failing)

theorem solve_good (a : ℕ) (s : Store V) :
    ∀ (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B),
      GoodSuccess M A P a s sk → Eval M A P (.fail a s fk) (fk.meaning M A P a s ()) →
      Eval M A P (.solve a s gs m sk fk)
        (solveK M A s gs m (sk.meaning M A P a s) (fk.meaning M A P a s))
  | [], m, sk, fk, good, failing => .solveNil (good m fk failing)
  | .premise role pattern :: gs, m, sk, fk, good, failing => by
      have next : GoodSuccess M A P a s (.goals gs sk) := fun m' fk' failing' =>
        .succeedGoals (solve_good a s gs m' sk fk' good failing')
      exact .solvePremise (scan_good M A P a s role pattern _ next s.occurrences m fk failing)
  | .condition c :: gs, m, sk, fk, good, failing => by
      have next : GoodSuccess M A P a s (.goals gs sk) := fun m' fk' failing' =>
        .succeedGoals (solve_good a s gs m' sk fk' good failing')
      exact .solveCondition (ask_good M A P a s c _ next (A.list c m.base.bindings) m fk failing)
  | .determinate d :: gs, m, sk, fk, good, failing => by
      cases applied : d.apply M s m.base with
      | some m' =>
          simp only [solveK, applied]
          exact .solvePass applied (solve_good a s gs ⟨m', m.points⟩ sk fk good failing)
      | none =>
          simp only [solveK, applied]
          exact .solveFail applied failing

theorem publication_good (a : ℕ) (runs : ∀ s, Eval M A P (.run a s) (runK M A P a s)) :
    ∀ (s : Store V) (os : List ℕ) (ws : List V),
      Eval M A P (.taking a s os ws) (runK M A P a ((s.takeAll os).makeAll ws))
  | s, [], ws => by
      have making : ∀ (s : Store V) (ws : List V),
          Eval M A P (.making a s ws) (runK M A P a (s.makeAll ws)) := by
        intro s ws
        induction ws generalizing s with
        | nil => exact .makingNil (runs s)
        | cons w ws ih => exact .makingCons (ih (s.add w))
      exact .takingNil (making s ws)
  | s, o :: os, ws => .takingCons (publication_good a runs (s.remove o) os ws)

theorem fire_good (a : ℕ) (lower : ∀ a', a = a' + 1 → ∀ s, Eval M A P (.run a' s) (runK M A P a' s))
    (s : Store V) : GoodSuccess M A P a s .fire := by
  intro m fk _
  cases a with
  | zero => exact .succeedExhausted
  | succ a' =>
      exact .succeedFire (publication_good M A P a' (lower a' rfl) s m.base.taken m.base.made)

theorem success_good (a : ℕ) (lower : ∀ a', a = a' + 1 → ∀ s, Eval M A P (.run a' s) (runK M A P a' s))
    (s : Store V) : ∀ sk : Success F T, GoodSuccess M A P a s sk
  | .fire => fire_good M A P a lower s
  | .goals gs next => fun m fk failing =>
      .succeedGoals (solve_good M A P a s gs m next fk (success_good a lower s next) failing)

theorem rules_good (a : ℕ) (lower : ∀ a', a = a' + 1 → ∀ s, Eval M A P (.run a' s) (runK M A P a' s))
    (s : Store V) :
    ∀ (ρs : List (RuleWithCondition F T)) (fk : Failure F T V B),
      Eval M A P (.fail a s fk) (fk.meaning M A P a s ()) →
      Eval M A P (.rules a s ρs fk)
        (rulesK M A s (Success.fire.meaning M A P a s) ρs (fk.meaning M A P a s))
  | [], _, failing => .rulesNil failing
  | ρ :: ρs, fk, failing =>
      .rulesCons (solve_good M A P a s (goals ρ) (PointedMatch.start M) .fire (.rules ρs fk)
        (fire_good M A P a lower s) (.failRules (rules_good a lower s ρs fk failing)))

theorem failure_good (a : ℕ) (lower : ∀ a', a = a' + 1 → ∀ s, Eval M A P (.run a' s) (runK M A P a' s))
    (s : Store V) : ∀ fk : Failure F T V B, Eval M A P (.fail a s fk) (fk.meaning M A P a s ())
  | .quiescent => .failQuiescent
  | .scan role pattern next rest m older =>
      .failScan (scan_good M A P a s role pattern next (success_good M A P a lower s next) rest m older
        (failure_good a lower s older))
  | .ask c next rest m older =>
      .failAsk (ask_good M A P a s c next (success_good M A P a lower s next) rest m older
        (failure_good a lower s older))
  | .rules rest older =>
      .failRules (rules_good M A P a lower s rest older (failure_good a lower s older))

/-- From every store and allowance, the defunctionalized evaluator computes the CPS run. -/
theorem run_good : ∀ (a : ℕ) (s : Store V), Eval M A P (.run a s) (runK M A P a s)
  | a, s => by
      have lower : ∀ a', a = a' + 1 → ∀ s, Eval M A P (.run a' s) (runK M A P a' s) := by
        intro a' same s'
        subst same
        exact run_good a' s'
      rw [runK_rules]
      exact .run (rules_good M A P a lower s P .quiescent .failQuiescent)

/-- **Totality**: from every configuration, the defunctionalized evaluator computes its meaning. -/
theorem eval_meaning (c : Config F T V B) : Eval M A P c (c.meaning M A P) := by
  have lower (a : ℕ) : ∀ a', a = a' + 1 → ∀ s, Eval M A P (.run a' s) (runK M A P a' s) :=
    fun a' _ s => run_good M A P a' s
  cases c with
  | run a s => exact run_good M A P a s
  | rules a s ρs fk => exact rules_good M A P a (lower a) s ρs fk (failure_good M A P a (lower a) s fk)
  | solve a s gs m sk fk =>
      exact solve_good M A P a s gs m sk fk (success_good M A P a (lower a) s sk)
        (failure_good M A P a (lower a) s fk)
  | scan a s role pattern next cands m fk =>
      exact scan_good M A P a s role pattern next (success_good M A P a (lower a) s next) cands m fk
        (failure_good M A P a (lower a) s fk)
  | ask a s c next cands m fk =>
      exact ask_good M A P a s c next (success_good M A P a (lower a) s next) cands m fk
        (failure_good M A P a (lower a) s fk)
  | succeed a s sk m fk =>
      exact success_good M A P a (lower a) s sk m fk (failure_good M A P a (lower a) s fk)
  | fail a s fk => exact failure_good M A P a (lower a) s fk
  | taking a s os ws => exact publication_good M A P a (run_good M A P a) s os ws
  | making a s ws =>
      have taking := publication_good M A P a (run_good M A P a) s [] ws
      cases taking with
      | takingNil making => exact making
  | halt o => exact .halt

/-- **The defunctionalized evaluator is the CPS evaluator**, in both directions. -/
theorem eval_iff (c : Config F T V B) (o : Outcome V) : Eval M A P c o ↔ o = c.meaning M A P :=
  ⟨eval_sound M A P, fun same => same ▸ eval_meaning M A P c⟩

/-- **Started from a store, the defunctionalized evaluator computes the run.** -/
theorem eval_run_iff (a : ℕ) (s : Store V) (o : Outcome V) :
    Eval M A P (.run a s) o ↔ o = run M A P a s := by
  rw [eval_iff]
  exact Iff.of_eq (congrArg (o = ·) (runK_eq M A P a s))

end Mettapedia.Machines.TIsa.Derivation.Conditions
