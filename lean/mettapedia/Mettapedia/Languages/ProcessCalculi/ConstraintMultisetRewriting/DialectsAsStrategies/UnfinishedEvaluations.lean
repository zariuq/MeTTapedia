module

public import Mettapedia.Machines.AttemptsOnCredit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctions

/-!
# An evaluation is never late

`CallsAsFunctions` says what an evaluation of a call finds out when it ends. But an evaluation may
decline after a long time, it may be interrupted, and it may never end. Does it then keep a search
waiting that would have had an answer long ago?

## The idea

An evaluation works through the clauses in the order of the search and leaves out nothing that the
search does before the first answer. So whatever it has done so far, the search has to do as well.
The one exception are clauses and alternatives that are tried only in order to see that they fail:
the search may never come to them. That is why no clause is entered there for a call, and why calls
are inspected only so deep as was said before. So this can cost no more than a number that the text of
the clauses gives.

## What is proved

* `Begun`: an evaluation that has begun, with the units of work that it has done and the steps of
  the search that it has got through. It may have ended or not. It may see that the later clauses
  fail before it runs a clause, after it, or in between.
* `Evaluates.begun`: every evaluation that has ended has begun.
* `Begun.work_within`: `m ≤ (bound + 1) * (n + 1)` for `m` units of work and `n + 1` steps of the
  search, the step that makes the call among them. `bound` limits what the clauses that are tried for
  one call can cost by their text, with the calls in them that are inspected (`ClausesTried.Within`).
  Only the procedures that are evaluated count.
* `Begun.still`: at any moment of a search, whatever comes after the call and whatever else waits,
  the search still has to make these `n + 1` steps before it shows anything or stops.
* `Begun.in_time`: **if the search shows something or stops after `N` steps, no evaluation of its
  next call can have done more than `(bound + 1) * N` units**, whether it finds something, declines, is
  interrupted, or is still going on.
* `Begun.endless`: an evaluation that never ends exists only where the search never ends either, and
  shows nothing. So an evaluation never hangs where the search would have had an answer.

A declined or interrupted evaluation leaves no trace: the search goes on from the call as if nothing
had happened. What it has cost has to be paid from somewhere, since the search makes its steps after
all: see `Machines.AttemptsOnCredit`.

## What is not covered

The size of the values that are compared, as in `CallsAsFunctions`. How an evaluation is told to
stop.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation (Machine)
open Search.Commitment

/-! ## Evaluations that have begun -/

section Begun

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S}

/-- The question that a claim answers. -/
def Claim.question {V : TermValues L X} : Claim Rel Ω V → Question Rel Ω V
  | .body _ text env _ _ => .body text env
  | .clauses _ rules as _ => .clauses rules as

variable (V : TermValues L X) (D : Set Ω) (R : Errors Term Store Rel Op ε)
  (tries : ClausesTried Rel Ω V)

/-- **An evaluation comes from one question to the next**, in the order of the search:
`Opens … c m n q q'`, with `m` units of work, where the search makes at least `n` steps. What lies
between has been evaluated. -/
inductive Opens : Bool → ℕ → ℕ → Question Rel Ω V → Question Rel Ω V → Prop
  | cut {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k} {rest : Text L Rel Op k} :
      Opens c 1 1 (.body (.cut rest) env) (.body rest env)
  | goal {c : Bool} {k : ℕ} {env env' : Knowledge Ω V.Value k} {goal : Local (L.Tmpl k) Op}
      {rest : Text L Rel Op k} : Performs V D R env goal (some env') →
        Opens c 1 1 (.body (.atom (.op goal) rest) env) (.body rest env')
  /-- Into a call. -/
  | callee {k : ℕ} {env : Knowledge Ω V.Value k} {rel : Rel} {args : List (L.Tmpl k)}
      {rest : Text L Rel Op k} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))} :
      R.unknown rel = none → Asks V D env args as → tries.now rel as rules →
        Opens true 1 1 (.body (.atom (.call rel args) rest) env) (.clauses rules as)
  /-- Behind a call that has returned. -/
  | returned {m n k : ℕ} {b : Bool} {d : Demand} {env env' : Knowledge Ω V.Value k} {rel : Rel}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {as : Pattern Ω V.Value}
      {rules : List (Rule L (Text L Rel Op))} {out : List (Ω → V.Value)} :
      R.unknown rel = none → Asks V D env args as → tries.now rel as rules →
        Evaluates V D R tries true m n b (.clauses d rules as (some out)) →
          Adds V D env (fun ω f => valuesAt V args f = out.map fun x => x ω) env' →
            Opens true (m + 1) (n + 1) (.body (.atom (.call rel args) rest) env) (.body rest env')
  /-- To the right part of a disjunction, when the left part has failed. -/
  | right {c : Bool} {b : Bool} {m n k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k}
      {l r rest : Text L Rel Op k} :
      Evaluates V D R tries c m n b (.body d (l.append rest) env false none) →
        Opens c (m + 1) (n + 1) (.body (.disj l r rest) env) (.body (r.append rest) env)
  /-- Into a condition, and behind one that has succeeded or failed. -/
  | ifThenTest {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k} {test yes rest : Text L Rel Op k} :
      Opens c 1 1 (.body (.ifThen test yes rest) env) (.body test env)
  | ifThen {c : Bool} {b : Bool} {m n k : ℕ} {env env' : Knowledge Ω V.Value k}
      {test yes rest : Text L Rel Op k} {inner : Bool} :
      Evaluates V D R tries c m n b (.body .first test env inner (some env')) →
        Opens c (m + 1) (n + 2) (.body (.ifThen test yes rest) env) (.body (yes.append rest) env')
  | test {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k} {test yes no rest : Text L Rel Op k} :
      Opens c 1 1 (.body (.ifThenElse test yes no rest) env) (.body test env)
  | thenBranch {c : Bool} {b : Bool} {m n k : ℕ} {env env' : Knowledge Ω V.Value k}
      {test yes no rest : Text L Rel Op k} {inner : Bool} :
      Evaluates V D R tries c m n b (.body .first test env inner (some env')) →
        Opens c (m + 1) (n + 2) (.body (.ifThenElse test yes no rest) env)
          (.body (yes.append rest) env')
  | elseBranch {c : Bool} {b : Bool} {m n k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k}
      {test yes no rest : Text L Rel Op k} {inner : Bool} :
      Evaluates V D R tries c m n b (.body d test env inner none) →
        Opens c (m + 1) (n + 1) (.body (.ifThenElse test yes no rest) env)
          (.body (no.append rest) env)
  | softTest {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k}
      {test yes no rest : Text L Rel Op k} :
      Opens c 1 1 (.body (.softIfThenElse test yes no rest) env) (.body test env)
  | softThenBranch {c : Bool} {b : Bool} {m n k : ℕ} {d : Demand} {env env' : Knowledge Ω V.Value k}
      {test yes no rest : Text L Rel Op k} {inner : Bool} :
      Evaluates V D R tries c m n b (.body d test env inner (some env')) →
        Opens c (m + 1) (n + 2) (.body (.softIfThenElse test yes no rest) env)
          (.body (yes.append rest) env')
  | softElseBranch {c : Bool} {b : Bool} {m n k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k}
      {test yes no rest : Text L Rel Op k} {inner : Bool} :
      Evaluates V D R tries c m n b (.body d test env inner none) →
        Opens c (m + 1) (n + 1) (.body (.softIfThenElse test yes no rest) env)
          (.body (no.append rest) env)
  /-- To the next clause, if the call does not match this one, or when its body has failed. -/
  | misses {c : Bool} {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
      {as : Pattern Ω V.Value} : Misses V D as rule.params →
        Opens c 1 0 (.clauses (rule :: rules) as) (.clauses rules as)
  | nextClause {c : Bool} {b : Bool} {m n : ℕ} {d : Demand} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {env : Knowledge Ω V.Value rule.slots} : Enters V D as rule.params env →
        Evaluates V D R tries c m n b (.body d rule.body env false none) →
          Opens c (m + 1) n (.clauses (rule :: rules) as) (.clauses rules as)

/-- **An evaluation that has begun**, has done `m` units of work, and has got through at least `n`
steps of the search. It may have ended or not; it may be given up at any time.

In a disjunction and at a clause that the call enters, the evaluation may look at what comes later
at the same time (`alternatives`, `clause`), without entering a clause for a call. This counts as
work, and as no step of the search. An inspection of a call may have come to its end or not
(`inspects`). -/
inductive Begun : Bool → ℕ → ℕ → Question Rel Ω V → Prop
  | begins {c : Bool} {q : Question Rel Ω V} : Begun c 0 0 q
  | done {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k} : Begun c 1 0 (.body .nil env)
  | fail {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k} {rest : Text L Rel Op k} :
      Begun c 1 1 (.body (.fail rest) env)
  | goalFails {c : Bool} {k : ℕ} {env : Knowledge Ω V.Value k} {goal : Local (L.Tmpl k) Op}
      {rest : Text L Rel Op k} : Performs V D R env goal none →
        Begun c 1 1 (.body (.atom (.op goal) rest) env)
  | noClause {c : Bool} {as : Pattern Ω V.Value} : Begun c 1 0 (.clauses [] as)
  | goes {c : Bool} {m m' n n' : ℕ} {q q' : Question Rel Ω V} :
      Opens V D R tries c m n q q' → Begun c m' n' q' → Begun c (m + m') (n + n') q
  | alternatives {c : Bool} {m m' n n' k : ℕ} {env : Knowledge Ω V.Value k}
      {l r rest : Text L Rel Op k} : Begun c m n (.body (l.append rest) env) →
        Begun false m' n' (.body (r.append rest) env) →
          Begun c (m + m' + 1) (n + 1) (.body (.disj l r rest) env)
  | clause {c : Bool} {m m' n n' : ℕ} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {env : Knowledge Ω V.Value rule.slots} : Enters V D as rule.params env →
        Begun c m n (.body rule.body env) → Begun false m' n' (.clauses rules as) →
          Begun c (m + m' + 1) n (.clauses (rule :: rules) as)
  | inspects {c done : Bool} {depth m k : ℕ} {env : Knowledge Ω V.Value k} {rel : Rel}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {rules : List (Rule L (Text L Rel Op))}
      {P : Leeway Ω (List V.Value)} : Inspectable V D R tries env.leeway rel args rules P →
        tries.depth = depth + 1 → Refuted V D R tries done depth m (.clauses rules P) →
          Begun c (m + 1) 1 (.body (.atom (.call rel args) rest) env)

variable {V D R tries} {c : Bool} {m n : ℕ}

theorem Begun.recount {q : Question Rel Ω V} {m' n' : ℕ} (begun : Begun V D R tries c m n q)
    (work : m' = m) (steps : n' = n) : Begun V D R tries c m' n' q := by
  subst work steps
  exact begun

/-- **Every evaluation that has ended has begun**, with the same work and the same steps. -/
theorem Evaluates.begun {b : Bool} {claim : Claim Rel Ω V}
    (eval : Evaluates V D R tries c m n b claim) :
    Begun V D R tries c m n claim.question := by
  induction eval with
  | done => exact .done
  | fail => exact .fail
  | cut _ ih => exact (Begun.goes .cut ih).recount (by omega) (by omega)
  | goal did _ ih => exact (Begun.goes (.goal did) ih).recount (by omega) (by omega)
  | goalFails did => exact .goalFails did
  | call known asks tried callee adds _ _ ih' =>
      exact (Begun.goes (.returned known asks tried callee adds) ih').recount (by omega) (by omega)
  | callFails known asks tried _ ih =>
      exact (Begun.goes (.callee known asks tried) ih).recount (by omega) (by omega)
  | callRefuted inspectable deep refuted => exact .inspects inspectable deep refuted
  | left _ _ ih => exact (Begun.alternatives (n' := 0) ih .begins).recount (by omega) rfl
  | onlyLeft _ _ ih ih' => exact .alternatives ih ih'
  | leftCuts _ ih => exact (Begun.alternatives (n' := 0) ih .begins).recount (by omega) rfl
  | right failed _ _ ih' => exact (Begun.goes (.right failed) ih').recount (by omega) (by omega)
  | ifThen test _ _ ih' => exact (Begun.goes (.ifThen test) ih').recount (by omega) (by omega)
  | ifThenFails _ ih => exact (Begun.goes .ifThenTest ih).recount (by omega) (by omega)
  | thenBranch test _ _ ih' =>
      exact (Begun.goes (.thenBranch test) ih').recount (by omega) (by omega)
  | elseBranch test _ _ ih' =>
      exact (Begun.goes (.elseBranch test) ih').recount (by omega) (by omega)
  | softThenBranch test _ _ ih' =>
      exact (Begun.goes (.softThenBranch test) ih').recount (by omega) (by omega)
  | softElseBranch test _ _ ih' =>
      exact (Begun.goes (.softElseBranch test) ih').recount (by omega) (by omega)
  | noClause => exact .noClause
  | misses none _ ih => exact (Begun.goes (.misses none) ih).recount (by omega) (by omega)
  | nextClause enters failed _ _ ih' =>
      exact (Begun.goes (.nextClause enters failed) ih').recount (by omega) (by omega)
  | clauseCuts enters _ ih =>
      exact (Begun.clause (n' := 0) enters ih .begins).recount (by omega) rfl
  | returns enters _ _ _ ih =>
      exact (Begun.clause (n' := 0) enters ih .begins).recount (by omega) rfl
  | returnsOnly enters _ _ _ ih ih' => exact .clause enters ih ih'

/-! ### The work -/

theorem Opens.work_le {T : ℕ} (costs : tries.Costs T) {q q' : Question Rel Ω V}
    (opens : Opens V D R tries c m n q q') :
    m + inspectCost T tries.depth * q'.cost ≤
      cond c (T * inspectCost T tries.depth + 1) 0 * n + inspectCost T tries.depth * q.cost := by
  have own := inspectCost_pos T tries.depth
  cases opens with
  | callee _ _ tried =>
      have fits := Nat.mul_le_mul_left (inspectCost T tries.depth) (costs.now _ _ _ tried)
      rw [Nat.mul_comm _ T] at fits
      simp only [Question.cost, Body.cost, Bool.cond_true, Nat.mul_add, Nat.mul_one] at *
      omega
  | returned _ _ tried eval _ =>
      have fits := Nat.mul_le_mul_left (inspectCost T tries.depth) (costs.now _ _ _ tried)
      have work := eval.work_le costs
      rw [Nat.mul_comm _ T] at fits
      simp only [Claim.cost, Question.cost, Body.cost, Bool.cond_true, Nat.mul_add,
        Nat.mul_one] at *
      omega
  | right eval | ifThen eval | thenBranch eval | elseBranch eval | softThenBranch eval
  | softElseBranch eval =>
      have work := eval.work_le costs
      simp only [Claim.cost, Question.cost, Body.cost, Body.cost_append, Nat.mul_add,
        Nat.mul_one] at *
      omega
  | nextClause _ eval =>
      have work := eval.work_le costs
      simp only [Claim.cost, Question.cost, rulesCost, Nat.mul_add, Nat.mul_one] at *
      omega
  | _ =>
      simp only [Question.cost, Body.cost, rulesCost, Nat.mul_add, Nat.mul_one]
      omega

/-- **The work of an evaluation that has begun**, whether it ends or not. If no clause is entered for
a call, it is bounded by the text; if clauses are entered, each step of the search pays for a constant
number of units. -/
theorem Begun.work_le {T : ℕ} (costs : tries.Costs T) {q : Question Rel Ω V}
    (begun : Begun V D R tries c m n q) :
    m ≤ cond c (T * inspectCost T tries.depth + 1) 0 * n + inspectCost T tries.depth * q.cost := by
  have own := inspectCost_pos T tries.depth
  induction begun with
  | goes opens _ ih =>
      have work := opens.work_le costs
      rw [Nat.mul_add]
      omega
  | @inspects _ _ depth _ _ _ _ _ _ _ _ inspectable deep refuted =>
      obtain ⟨as, -, tried⟩ := inspectable.tried
      have look := refuted.work_le costs
      have fits := Nat.mul_le_mul_left (inspectCost T depth) (costs.lasting _ _ _ tried)
      rw [Nat.mul_comm _ T] at fits
      simp only [Question.cost, Inspected.cost, Body.cost, deep, inspectCost, Nat.mul_add,
        Nat.mul_one] at *
      omega
  | _ =>
      simp only [Question.cost, Body.cost, Body.cost_append, rulesCost, Bool.cond_false,
        Nat.zero_mul, Nat.mul_add, Nat.mul_one] at *
      omega

/-- For a call, `n + 1` steps of the search pay for all the work: `n`, and the one that makes the
call. -/
theorem Begun.work_within {bound : ℕ} (within : tries.Within bound) {rel : Rel}
    {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))} (tried : tries.now rel as rules)
    (begun : Begun V D R tries c m n (.clauses rules as)) :
    m ≤ (bound + 1) * (n + 1) := by
  obtain ⟨T, costs, fits⟩ := within
  have work := begun.work_le costs
  have pays : cond c (T * inspectCost T tries.depth + 1) 0 * n ≤ (bound + 1) * n :=
    Nat.mul_le_mul_right n (by cases c <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
  have once := Nat.mul_le_mul_left (inspectCost T tries.depth) (costs.now _ _ _ tried)
  rw [Nat.mul_comm _ T] at once
  simp only [Question.cost] at work
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Begun

/-! ## The search has to do the same -/

section Lasts

variable {Term Store Rel Op ε Ω : Type} {ι : Type*} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) (D : Set Ω)
  (world : X.Valuation → Ω) (moments : ι → Atomic (Atom Rel Op Term) Store ε) (precise : Prop)

/-- **The search makes at least `n` steps at a question**, wherever it comes to it at the moment
`i`, and meanwhile it shows nothing and raises no error. Where it is then, is left open. -/
def Question.Lasts (i : ι) (n : ℕ) : Question Rel Ω V → Prop
  | .body (k := k) text env =>
      ∀ (σ₀ σ : Store) (C : X.Valuation → (Fin k → V.Value) → Prop) (frame : Fin k → Term)
        (s w : List ℕ) (others : Waiting (Branch (Atom Rel Op Term) Store) Store),
        Tells V D world σ₀ C frame env σ → Beside s w others →
          ∃ m d, n ≤ m ∧
            Goes (moments i) s m ((w, .inr ⟨textGoals frame s text, σ⟩) :: others) d
  | .clauses rules as =>
      ∀ (σ : Store) (args : List Term) (u : List ℕ) (j : ℕ)
        (bodies : List (Body (Atom Rel Op Term) × Store)), Called V D world σ args as →
          Tried S args σ rules bodies → (precise → bodies.length = rules.length) →
            ∃ m d, n ≤ m ∧ Goes (moments i) u m (addresses.place u j (branches bodies)) d

variable {V D world moments precise} {R : Errors Term Store Rel Op ε} {i : ι} {m n n' : ℕ}
  {c : Bool} {tries : ClausesTried Rel Ω V}

theorem Question.Lasts.fewer {q : Question Rel Ω V}
    (lasts : q.Lasts V D world moments precise i n) (le : n' ≤ n) :
    q.Lasts V D world moments precise i n' := by
  cases q with
  | body text env =>
      intro σ₀ σ C frame s w others tells beside
      obtain ⟨m, d, enough, goes⟩ := lasts σ₀ σ C frame s w others tells beside
      exact ⟨m, d, le.trans enough, goes⟩
  | clauses rules as =>
      intro σ args u j bodies called led all
      obtain ⟨m, d, enough, goes⟩ := lasts σ args u j bodies called led all
      exact ⟨m, d, le.trans enough, goes⟩

theorem Question.Lasts.zero (q : Question Rel Ω V) : q.Lasts V D world moments precise i 0 := by
  cases q with
  | body text env => exact fun _ _ _ _ _ _ _ _ _ => ⟨0, _, le_rfl, .same _⟩
  | clauses rules as => exact fun _ _ _ _ _ _ _ _ => ⟨0, _, le_rfl, .same _⟩

theorem Arrives.lasts {b : Bool} {asked : Demand} {k : ℕ} {text text' : Text L Rel Op k}
    {env env' : Knowledge Ω V.Value k}
    (arrives : Arrives V D world moments precise i n b asked text env text' env')
    (after : (Question.body text' env').Lasts V D world moments precise i n') :
    (Question.body text env).Lasts V D world moments precise i (n + n') := by
  intro σ₀ σ C frame s w others tells beside
  obtain ⟨k, w', σ', left, enough, tells', below, goes, -⟩ :=
    arrives σ₀ σ C frame s w others tells beside
  obtain ⟨m, d, enough', more⟩ := after _ _ _ _ _ _ _ tells' (below.join beside)
  exact ⟨k + m, d, by omega, goes.trans more⟩

/-- **From one question to the next, the search makes the steps that are counted.** -/
theorem Opens.lasts (does : Does V D world R tries moments i precise) {q q' : Question Rel Ω V}
    (opens : Opens V D R tries c m n q q') (after : q'.Lasts V D world moments precise i n') :
    q.Lasts V D world moments precise i (n + n') := by
  have holds : ∀ {c : Bool} {b : Bool} {m n : ℕ} {claim : Claim Rel Ω V},
      Evaluates V D R tries c m n b claim → claim.Holds V D world moments precise i n b :=
    fun eval => eval.holds does i fun _ => rfl
  cases opens with
  | @cut _ _ env rest =>
      intro σ₀ σ C frame s w others tells beside
      have first := goes_commit (does := moments i) (u := s) (w := w) (s := s)
        (K := textGoals frame s rest) (τ := σ) (others := others) List.prefix_rfl
      rw [filter_inside beside.inside] at first
      obtain ⟨m, d, enough, more⟩ := after σ₀ σ C frame s w [] tells (Beside.nil beside.above)
      exact ⟨1 + m, d, by omega, first.trans more⟩
  | goal performs => exact (Arrives.goal (does.op i) performs).lasts after
  | @callee _ env rel args rest as rules known asks tried =>
      intro σ₀ σ C frame s w others tells beside
      have called := tells.called asks
      obtain ⟨bodies, step, led, all⟩ := does.call known tried called
      obtain ⟨m, d, enough, more⟩ := after σ _ w 0 bodies called led all
      exact ⟨1 + m, _, by omega, (goes_atom step).trans (more.within beside.above
        (textGoals frame s rest) fun e member => (beside.apart e member).1)⟩
  | returned known asks tried eval adds =>
      exact (Arrives.returned (does.call known tried) asks (holds eval) adds).lasts after
  | right eval => exact (Arrives.right (holds eval)).lasts after
  | @ifThenTest _ _ env test yes rest =>
      intro σ₀ σ C frame s w others tells beside
      obtain ⟨m, d, enough, more⟩ := after σ₀ σ C frame w (w ++ [0]) [] tells
        (Beside.nil (List.prefix_append ..))
      exact ⟨1 + m, _, by omega, opens_ifThen.trans (more.within beside.above
        (.commit w :: textGoals frame s (yes.append rest))
          fun e member => (beside.apart e member).1)⟩
  | ifThen eval => exact (Arrives.ifThen (holds eval)).lasts after
  | @test _ _ env test yes no rest =>
      intro σ₀ σ C frame s w others tells beside
      have below : w <+: w ++ [0] := List.prefix_append ..
      have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
        (.inr ⟨textGoals frame s (no.append rest), σ⟩)
      obtain ⟨m, d, enough, more⟩ := after σ₀ σ C frame (w ++ [0]) (w ++ [0]) [] tells
        (Beside.nil List.prefix_rfl)
      exact ⟨1 + m, _, by omega, opens_ifThenElse.trans (more.within (others := _ ++ others)
        (beside.above.trans below) (.commit w :: textGoals frame s (yes.append rest))
          fun e member => ((second.join beside).apart e member).1)⟩
  | thenBranch eval => exact (Arrives.thenBranch (holds eval)).lasts after
  | elseBranch eval => exact (Arrives.elseBranch (holds eval)).lasts after
  | @softTest _ _ env test yes no rest =>
      intro σ₀ σ C frame s w others tells beside
      have below : w <+: w ++ [0] := List.prefix_append ..
      have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
        (.inr ⟨textGoals frame s (no.append rest), σ⟩)
      obtain ⟨m, d, enough, more⟩ := after σ₀ σ C frame (w ++ [0]) (w ++ [0]) [] tells
        (Beside.nil List.prefix_rfl)
      exact ⟨1 + m, _, by omega, opens_softIfThenElse.trans (more.within (others := _ ++ others)
        (beside.above.trans below) (.commit (w ++ [1]) :: textGoals frame s (yes.append rest))
          fun e member => ((second.join beside).apart e member).1)⟩
  | softThenBranch eval => exact (Arrives.softThenBranch (holds eval)).lasts after
  | softElseBranch eval => exact (Arrives.softElseBranch (holds eval)).lasts after
  | misses none_ =>
      intro σ args u j bodies called led all
      cases led with
      | enters enters _ => exact absurd ((called.misses none_).symm.trans enters) nofun
      | fails _ rest =>
          rw [place_branch]
          obtain ⟨m, d, enough, more⟩ := after σ args u (j + 1) _ called rest fun sharp =>
            Nat.succ_injective (all sharp)
          exact ⟨1 + m, d, by omega, goes_fail.trans more⟩
      | nothing _ rest =>
          obtain ⟨m, d, enough, more⟩ := after σ args u j _ called rest fun sharp => by
            have := all sharp
            have := rest.length_le
            simp only [List.length_cons] at *
            omega
          exact ⟨m, d, by omega, more⟩
  | @nextClause _ _ _ _ _ rule rules as env enters eval =>
      intro σ args u j bodies called led all
      obtain ⟨frame, σ', entersOne, tells⟩ := called.enters enters
      obtain ⟨bodies, rfl, rest⟩ := led.entered entersOne
      rw [entering, place_branch]
      obtain ⟨k, enough, fails⟩ :=
        holds eval _ _ _ _ _ _ _ tells (Beside.place u j (branches bodies))
      obtain ⟨m, d, enough', more⟩ := after σ args u (j + 1) bodies called rest fun sharp =>
        Nat.succ_injective (all sharp)
      exact ⟨k + m, d, by omega, fails.trans more⟩

/-- **The search has to make the steps that an evaluation has got through.** -/
theorem Begun.lasts (does : Does V D world R tries moments i precise) {q : Question Rel Ω V}
    (begun : Begun V D R tries c m n q) : q.Lasts V D world moments precise i n := by
  induction begun with
  | begins => exact .zero _
  | done => exact .zero _
  | fail => exact fun _ _ _ _ _ _ _ _ _ => ⟨1, _, le_rfl, goes_fail⟩
  | goalFails performs =>
      exact fun _ _ _ _ _ _ _ tells _ =>
        ⟨1, _, le_rfl, goes_op_fails (does.op i _ _) (performs.no tells)⟩
  | noClause => exact .zero _
  | goes opens _ ih => exact opens.lasts does ih
  | alternatives _ _ ih _ => exact (Arrives.left.lasts ih).fewer (by omega)
  | @clause _ _ _ _ _ rule rules as env enters _ _ ih _ =>
      intro σ args u j bodies called led all
      obtain ⟨frame, σ', entersOne, tells⟩ := called.enters enters
      obtain ⟨bodies, rfl, rest⟩ := led.entered entersOne
      rw [entering, place_branch]
      exact ih _ _ _ _ _ _ _ tells (Beside.place u j (branches bodies))
  | inspects inspectable _ _ =>
      intro σ₀ σ C frame s w others tells beside
      obtain ⟨-, -, bodies, step, -⟩ := inspectable.leads does tells.told.knows tells.leaves i
      exact ⟨1, _, le_rfl, goes_atom step⟩

/-- **For a call: at least `n + 1` steps**, `n` and the one that makes the call. All of them are
steps of the call by itself, so the search makes them whatever comes after the call. -/
theorem Begun.steps {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
    {σ : Store} {args : List Term} (does : Does V D world R tries moments i precise)
    (tried : tries rel as rules) (begun : Begun V D R tries c m n (.clauses rules as))
    (known : R.unknown rel = none) (called : Called V D world σ args as) (u : List ℕ) :
    ∃ k d, n + 1 ≤ k ∧ Goes (moments i) u k [(u, .inr ⟨[.atom (.call rel args)], σ⟩)] d := by
  obtain ⟨bodies, step, led, all⟩ := does.call known tried called
  obtain ⟨k, d, enough, more⟩ := begun.lasts does σ args u 0 bodies called led all
  have first := goes_atom (u := u) (w := u) (K := []) (others := []) step
  rw [continued_nil, List.append_nil] at first
  exact ⟨1 + k, d, by omega, first.trans more⟩

section InPlace

variable [DecidableEq Rel] {W : World L Store Rel Op ε (Text L Rel Op)} {found : List Store}
  {bound : ℕ} {rel : Rel} {as : Pattern Ω V.Value} {σ : Store} {args : List Term} {u : List ℕ}
  {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {rules : List (Rule L (Text L Rel Op))}

/-- **At any moment of a search**, whatever comes after the call and whatever else waits: if an
evaluation of the next call has got through `n` steps, the search has to make `n + 1` steps before
it shows anything or stops. -/
theorem Begun.still (steady : Steady W found) (sifts : Sifts V D tries W found)
    (tried : tries rel as rules)
    (begun : Begun V D (W.errors found) tries c m n (.clauses rules as))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest)) (raised : Option ε) :
    (treeMachine (prologRules L S W)).Still (n + 1)
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ := by
  obtain ⟨k, d, enough, steps⟩ := begun.steps (does_prolog steady sifts) tried known called u
  have goes := Worth.in_place apart ((Goes.search steps).worth enough) raised
  rw [searchGoals_rules] at goes
  obtain ⟨m', x', more, ran, same⟩ := goes.still (.zero _)
  exact ⟨m', x', by omega, ran, same⟩

/-- **An evaluation is never late.** If the search shows something new or stops after `N` steps, an
evaluation of its next call cannot have done more than `(bound + 1) * N` units of work, whatever has
become of it. -/
theorem Begun.in_time (within : tries.Within bound)
    (steady : Steady W found) (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (begun : Begun V D (W.errors found) tries c m n (.clauses rules as))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest)) {raised : Option ε}
    {N : ℕ} {z : Progress (List ℕ) Store (Branch (Atom Rel Op Term) Store (List ℕ)) ε}
    (ran : (treeMachine (prologRules L S W)).run N
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ = some z)
    (seen : (z.found, z.raised) ≠ (found, raised) ∨
      (treeMachine (prologRules L S W)).next z = none) : m ≤ (bound + 1) * N := by
  have still := begun.still steady sifts tried known called apart raised
  have steps : n + 1 ≤ N := seen.elim (still.le_of_new (progressMachine_onward ..) ran)
    (still.le_of_stopped ran)
  exact (begun.work_within within tried).trans (Nat.mul_le_mul_left _ steps)

/-- **An evaluation that goes on for ever exists only where the search never ends**, and never shows
anything more. -/
theorem Begun.endless (within : tries.Within bound)
    (steady : Steady W found) (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (forever : ∀ m₀, ∃ c m n, m₀ ≤ m ∧
      Begun V D (W.errors found) tries c m n (.clauses rules as))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest)) (raised : Option ε)
    (N : ℕ) :
    ∃ z, (treeMachine (prologRules L S W)).run N
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ = some z ∧
      z.found = found ∧ z.raised = raised := by
  refine (Machine.endless (progressMachine_onward ..) (fun N => ?_) N).imp fun z shown =>
    ⟨shown.1, Prod.mk.inj shown.2⟩
  obtain ⟨c, m, n, more, begun⟩ := forever ((bound + 1) * N)
  have steps := Nat.le_of_mul_le_mul_left (more.trans (begun.work_within within tried))
    bound.succ_pos
  obtain ⟨m', x', enough, ran, same⟩ := begun.still steady sifts tried known called apart raised
  exact ⟨m', x', steps.trans enough, ran, same⟩

end InPlace

end Lasts

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.Evaluates.begun
#print axioms ISOProlog.ClausesWithControl.Begun.work_within
#print axioms ISOProlog.ClausesWithControl.Begun.still
#print axioms ISOProlog.ClausesWithControl.Begun.in_time
#print axioms ISOProlog.ClausesWithControl.Begun.endless

end Axioms
