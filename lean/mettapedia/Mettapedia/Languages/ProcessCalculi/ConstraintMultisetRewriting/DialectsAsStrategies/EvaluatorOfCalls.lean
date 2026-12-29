module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsOnCredit

/-!
# An evaluator for calls

`CallsAsFunctions` says what it is to evaluate a call as a function, by a rule for each case. This
module has a program that does it, and proves that what it reports is so.

## The program

`evaluator` runs the clauses from the first to the last and each body from left to right. It knows
of each variable of a clause a value or nothing. Its values are templates over the parts of the
inputs that nobody has looked at, so it computes once for all values of these parts. What it can do
with such values is given from outside (`Insight`): match them with a template, build new ones, do
tests and primitives. Each of these may decline.

It is given a depth to which it may go, and reports one of three things (`Report`): it has found out
something; it declines; or its depth is used up, and it was interrupted. Each time it says how much
work it has done, and how many steps the search makes at least for the same.

## What it is careful about

There are three things that it does not do although they look right (`Habits`):

* to evaluate calls in later clauses in order to refute them: the search may never come to these
  clauses, or come to them when they have changed, and a call may never end. It only inspects such
  calls (`inspect`), as far as it is told, and that always ends;
* to ask a goal for its first answer because the first answer of the whole is wanted: if a goal
  after it fails, the second answer is wanted;
* to return without a look at the later clauses, if nobody has said that one answer is enough.

`evaluator_right` is about the evaluator that is careful about all three. What happens without one
of them is shown with examples in `CallsAsFunctionsControls`.

## What is proved

* **`evaluator_right`**: every report is right. What was found out is an evaluation in the sense of
  `Evaluates`, and an evaluation that declined or was interrupted has got as far as it says, in the
  sense of `Begun`. So all that is proved there holds of the program.
* `interrupted_work`: if it is interrupted at the depth `fuel`, it has done at least `fuel` units of
  work. So if no depth is enough, it goes on for ever, and then the search does so, too
  (`Begun.endless`).

## What is assumed

`Insight.Right`: the functions on values that are given from outside are right where they answer.
They may decline as often as they like. For terms of first order see `EvaluationsOfTerms`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Search.Commitment

/-! ## Reports -/

section Reports

variable {α β γ : Type}

/-- **What an evaluation reports**: it has found out something, or it declines, or it was
interrupted. It has done `m` units of work, and the search makes at least `n` steps for the same. -/
inductive Report (α : Type) : Type where
  | found (m n : ℕ) (value : α)
  | declined (m n : ℕ)
  | interrupted (m n : ℕ)

namespace Report

/-- `m'` units and `n'` steps came before. -/
def add (m' n' : ℕ) : Report α → Report α
  | found m n a => found (m + m') (n + n') a
  | declined m n => declined (m + m') (n + n')
  | interrupted m n => interrupted (m + m') (n + n')

/-- Go on with what was found. If nothing was found, that is the report, with `m'` units and `n'`
steps more. -/
def next (m' n' : ℕ) (go : ℕ → ℕ → α → Report β) : Report α → Report β
  | found m n a => go m n a
  | declined m n => declined (m + m') (n + n')
  | interrupted m n => interrupted (m + m') (n + n')

/-- After `m` units and `n` steps something was looked at only to see that it fails, and `ok` says
what is found out if it did. Its work counts, its steps do not. -/
def refute (m n : ℕ) (ok : α → Option β) : Report α → Report β
  | found m' _ a =>
      match ok a with
      | some b => found (m + m') n b
      | none => declined (m + m') n
  | declined m' _ => declined (m + m') n
  | interrupted m' _ => interrupted (m + m') n

/-- **A report is right**: what was found is so, by `Says`, and what was not has got as far as it
says, by `Begins`. -/
def Right (Says : ℕ → ℕ → α → Prop) (Begins : ℕ → ℕ → Prop) : Report α → Prop
  | found m n a => Says m n a
  | declined m n => Begins m n
  | interrupted m n => Begins m n

/-- If it was interrupted, it has done at least `fuel` units of work. -/
def Worked (fuel : ℕ) : Report α → Prop
  | interrupted m _ => fuel ≤ m
  | _ => True

variable {Says Says' : ℕ → ℕ → α → Prop} {Says₂ : ℕ → ℕ → β → Prop} {Begins Begins' : ℕ → ℕ → Prop}
  {r : Report α} {m n m' n' : ℕ}

theorem Right.add (right : r.Right Says Begins)
    (told :∀ m n a, Says m n a → Says' (m + m') (n + n') a)
    (begins : ∀ m n, Begins m n → Begins' (m + m') (n + n')) :
    (r.add m' n').Right Says' Begins' := by
  cases r with
  | found m n a => exact told m n a right
  | declined m n => exact begins m n right
  | interrupted m n => exact begins m n right

theorem Right.next {go : ℕ → ℕ → α → Report β} (right : r.Right Says Begins)
    (told :∀ m n a, Says m n a → (go m n a).Right Says₂ Begins')
    (begins : ∀ m n, Begins m n → Begins' (m + m') (n + n')) :
    (r.next m' n' go).Right Says₂ Begins' := by
  cases r with
  | found m n a => exact told m n a right
  | declined m n => exact begins m n right
  | interrupted m n => exact begins m n right

theorem Right.refute {ok : α → Option β} (right : r.Right Says Begins)
    (told :∀ m' n' a b, Says m' n' a → ok a = some b → Says₂ (m + m') n b)
    (other : ∀ m' n' a, Says m' n' a → Begins' (m + m') n)
    (begins : ∀ m' n', Begins m' n' → Begins' (m + m') n) :
    (r.refute m n ok).Right Says₂ Begins' := by
  cases r with
  | found m' n' a =>
      simp only [Report.refute]
      cases same : ok a with
      | none => exact other m' n' a right
      | some b => exact told m' n' a b right same
  | declined m' n' => exact begins m' n' right
  | interrupted m' n' => exact begins m' n' right

variable {fuel : ℕ}

theorem Worked.add (worked : r.Worked fuel) (more : 0 < m') : (r.add m' n').Worked (fuel + 1) := by
  cases r with
  | interrupted m n =>
      change fuel + 1 ≤ m + m'
      have : fuel ≤ m := worked
      omega
  | _ => trivial

theorem Worked.next {go : ℕ → ℕ → α → Report β} (worked : r.Worked fuel) (more : 0 < m')
    (goes : ∀ m n a, (go m n a).Worked (fuel + 1)) : (r.next m' n' go).Worked (fuel + 1) := by
  cases r with
  | found m n a => exact goes m n a
  | interrupted m n =>
      change fuel + 1 ≤ m + m'
      have : fuel ≤ m := worked
      omega
  | declined m n => trivial

theorem Worked.refute {ok : α → Option β} (worked : r.Worked fuel) (more : 0 < m) :
    (r.refute m n ok).Worked (fuel + 1) := by
  cases r with
  | found m' n' a =>
      simp only [Report.refute]
      cases ok a <;> trivial
  | interrupted m' n' =>
      change fuel + 1 ≤ m + m'
      have : fuel ≤ m' := worked
      omega
  | declined m' n' => trivial

end Report

end Reports

/-! ## What an evaluator can do with values -/

section Values

variable {Term : Type}

/-- **What is known of the variables of a clause**, as an evaluator holds it: a template over the
parts of the inputs that nobody has looked at, or nothing. -/
abbrev Values (L : TemplateLanguage Term) (k n : ℕ) : Type := Fin n → Option (L.Tmpl k)

/-- **What an evaluator can do with values.** They are templates over `k` parts, and nothing is known
of the parts. Each of these functions may decline, with `none`.

* `matchWith p a env`: match the template `p` over the variables of a clause with the value `a`. If
  it matches, more is known (`some (some env')`); or it does not, whatever the parts are
  (`some none`).
* `build p env`: the value of a template whose variables are known.
* `slot p`: the variable that a template is, if it is one.
* `test`, `prim`: what a test or a primitive comes to. A primitive may have no value (`some none`).
* `known`: whether a procedure exists. -/
structure Insight (L : TemplateLanguage Term) (Rel Op : Type) (k : ℕ) : Type where
  matchWith : (n : ℕ) → L.Tmpl n → L.Tmpl k → Values L k n → Option (Option (Values L k n))
  build : (n : ℕ) → L.Tmpl n → Values L k n → Option (L.Tmpl k)
  slot : (n : ℕ) → L.Tmpl n → Option (Fin n)
  test : Op → List (L.Tmpl k) → Option Bool
  prim : Op → List (L.Tmpl k) → Option (Option (L.Tmpl k))
  known : Rel → Bool

namespace Insight

variable {L : TemplateLanguage Term} {Rel Op : Type} {k n : ℕ} (I : Insight L Rel Op k)

/-- The values of several templates. -/
def buildAll : List (L.Tmpl n) → Values L k n → Option (List (L.Tmpl k))
  | [], _ => some []
  | p :: ps, env =>
      match I.build n p env, buildAll ps env with
      | some a, some as => some (a :: as)
      | _, _ => none

/-- Match several templates, each with its value. -/
def matchAll : List (L.Tmpl n) → List (L.Tmpl k) → Values L k n → Option (Option (Values L k n))
  | [], [], env => some (some env)
  | p :: ps, a :: as, env =>
      match I.matchWith n p a env with
      | some (some env') => matchAll ps as env'
      | other => other
  | _, _, _ => none

/-- **Match a head with a call**: an argument that is an output matches everything, and nothing is
known of it. -/
def enter : List (Option (L.Tmpl k)) → List (L.Tmpl n) → Values L k n →
    Option (Option (Values L k n))
  | [], [], env => some (some env)
  | some a :: as, p :: ps, env =>
      match I.matchWith n p a env with
      | some (some env') => enter as ps env'
      | other => other
  | none :: as, _ :: ps, env => enter as ps env
  | _, _, _ => some none

/-- Whether a call may match the head of a clause. It says no only if the call does not match,
whatever the unknown parts are. -/
def mayMatch (as : List (Option (L.Tmpl k))) (rule : Rule L (Text L Rel Op)) : Bool :=
  match I.enter as rule.params fun _ => none with
  | some none => false
  | _ => true

/-- **How a call is made**: an argument is known, or it is a variable of which nothing is known and
which is no other argument of the call. `used` are the variables that were met before. -/
def ask (env : Values L k n) : List (L.Tmpl n) → List (Fin n) → Option (List (Option (L.Tmpl k)))
  | [], _ => some []
  | p :: ps, used =>
      match I.build n p env with
      | some a => (ask env ps used).map (some a :: ·)
      | none =>
          match I.slot n p with
          | some i =>
              if i ∈ used ∨ (env i).isSome then none else (ask env ps (i :: used)).map (none :: ·)
          | none => none

/-- **An equation**, one side of which has to be known. -/
def solve (l r : L.Tmpl n) (env : Values L k n) : Option (Option (Values L k n)) :=
  match I.build n r env with
  | some b => I.matchWith n l b env
  | none =>
      match I.build n l env with
      | some a => I.matchWith n r a env
      | none => none

/-- **A goal that enters no clause.** The arguments of a test or a primitive have to be known. -/
def perform (env : Values L k n) : Local (L.Tmpl n) Op → Option (Option (Values L k n))
  | .unify l r => I.solve l r env
  | .test op args =>
      match I.buildAll args env with
      | none => none
      | some as =>
          match I.test op as with
          | none => none
          | some true => some (some env)
          | some false => some none
  | .prim op args result =>
      match I.buildAll args env with
      | none => none
      | some as =>
          match I.prim op as with
          | none => none
          | some none => some none
          | some (some a) => I.matchWith n result a env

end Insight

end Values

/-! ## The evaluator -/

section Evaluator

variable {Term : Type} (L : TemplateLanguage Term) (Rel Op : Type) (k : ℕ)

/-- **What an evaluator is careful about.** With all three it is right (`evaluator_right`), and each
is needed. -/
structure Habits : Type where
  /-- It enters no clause for a call when it looks at a clause or an alternative only to see that it
  fails. It may inspect the call. -/
  refutesWithoutCalls : Bool
  /-- It asks a goal for its first answer only if nobody can come back to this goal. -/
  asksInTurn : Bool
  /-- It looks at the later clauses and alternatives, if more than one answer is wanted. -/
  looksFurther : Bool

/-- Careful about all three. -/
abbrev Habits.careful : Habits := ⟨true, true, true⟩

/-- An evaluator for bodies, and for the clauses that are tried for a call. The first argument says
whether it may call. With what it finds out it reports the mark: whether the search leaves something
waiting. For a body it reports first whether a cut was passed. -/
structure Evaluator : Type where
  body : Bool → Demand → (n : ℕ) → Text L Rel Op n → Values L k n →
    Report (Bool × Bool × Option (Values L k n))
  clauses : Bool → Demand → List (Rule L (Text L Rel Op)) → List (Option (L.Tmpl k)) →
    Report (Bool × Option (List (L.Tmpl k)))

/-- **Which clauses an evaluator tries for a call.**

* `now`: for a call that it evaluates, or none if it does not evaluate such calls.
* `lasting`: for a call that it only inspects in a refutation, if it may. These have to be the clauses
  at every later moment, too.
* `depth`: how many such calls it inspects one within another. By default none. -/
structure ClauseIndex : Type where
  now : Rel → List (Option (L.Tmpl k)) → Option (List (Rule L (Text L Rel Op)))
  lasting : Rel → List (Option (L.Tmpl k)) → Option (List (Rule L (Text L Rel Op))) :=
    fun _ _ => none
  depth : ℕ := 0

variable {L Rel Op k} (I : Insight L Rel Op k) (h : Habits) (index : ClauseIndex L Rel Op k)

/-! ### Calls that are only inspected -/

section Inspect

variable (callee : Rel → List (Option (L.Tmpl k)) → Option (Bool × ℕ))

/-- **Inspect the first goals of a body**: whether one of them cannot hold, and how many units of work
it takes to see this. Equations and tests are followed; a call is refuted if `callee` says so. Of all
other goals nothing is said. What is not known of the arguments of a call is not told apart. -/
def inspectBody {n : ℕ} : Text L Rel Op n → Values L k n → Bool × ℕ
  | .fail _, _ => (true, 1)
  | .atom (.op goal) rest, env =>
      match I.perform env goal with
      | none => (false, 0)
      | some none => (true, 1)
      | some (some env') => ((inspectBody rest env').1, (inspectBody rest env').2 + 1)
  | .atom (.call rel args) _, env =>
      match callee rel (args.map fun p => I.build n p env) with
      | none => (false, 0)
      | some r => (r.1, r.2 + 1)
  | _, _ => (false, 0)

/-- **Inspect some clauses for a call**: whether each of them does not match it, or has a body that
cannot hold. -/
def inspectClauses :
    List (Rule L (Text L Rel Op)) → List (Option (L.Tmpl k)) → Bool × ℕ
  | [], _ => (true, 1)
  | rule :: rules, as =>
      match I.enter as rule.params fun _ => none with
      | none => (false, 0)
      | some none => ((inspectClauses rules as).1, (inspectClauses rules as).2 + 1)
      | some (some env) =>
          if (inspectBody I callee rule.body env).1 = true then
            ((inspectClauses rules as).1,
              (inspectBody I callee rule.body env).2 + (inspectClauses rules as).2 + 1)
          else (false, (inspectBody I callee rule.body env).2 + 1)

end Inspect

/-- **Inspect a call**, with at most `depth` calls one within another. It is refuted if all its clauses
are. This always ends. -/
def inspect : ℕ → Rel → List (Option (L.Tmpl k)) → Option (Bool × ℕ)
  | 0, _, _ => none
  | depth + 1, rel, as =>
      if I.known rel = true then
        (index.lasting rel as).map fun rules => inspectClauses I (inspect depth) rules as
      else none

/-! ### The evaluator itself -/

/-- After `m` units and `s` steps a goal has left something waiting if `b` says so, and `res` was
found of the goals after it. If a cut was passed there, what the goal has left is gone. -/
def leaving {α : Type} (m s : ℕ) (b : Bool) (m' s' : ℕ) (res : Bool × Bool × Option α) :
    Report (Bool × Bool × Option α) :=
  .found (m' + m) (s' + s) (res.1, res.2.1 || (!res.1 && b), res.2.2)

/-- **One goal of a body**, if `E` evaluates what comes after it and what it calls. `index` gives the
clauses that are tried for a call. If it gives none, such calls are not evaluated, and the evaluator
declines. If it may enter no clause (`c = false`), it inspects a call, and goes on only if the call is
refuted. -/
def evaluateBody (E : Evaluator L Rel Op k) (c : Bool) (d : Demand) (n : ℕ) :
    Text L Rel Op n → Values L k n → Report (Bool × Bool × Option (Values L k n))
  | .nil, env => .found 1 0 (false, false, some env)
  | .fail _, _ => .found 1 1 (false, false, none)
  | .cut rest, env =>
      (E.body c d n rest env).next 1 1 fun m s r => .found (m + 1) (s + 1) (true, r.2)
  | .atom (.op goal) rest, env =>
      match I.perform env goal with
      | none => .declined 0 0
      | some none => .found 1 1 (false, false, none)
      | some (some env') => (E.body c d n rest env').add 1 1
  | .atom (.call rel args) rest, env =>
      if c = false then
        match inspect I index index.depth rel (args.map fun p => I.build n p env) with
        | none => .declined 0 0
        | some r =>
            if r.1 = true then .found (r.2 + 1) 1 (false, false, none) else .declined (r.2 + 1) 1
      else if I.known rel = true then
        match (I.ask env args []).bind fun as => (index.now rel as).map (as, ·) with
        | none => .declined 0 0
        | some (as, rules) =>
            (E.clauses true (if h.asksInTurn then rest.demand d else d) rules as).next 1 1
              fun m s r =>
                match r.2 with
                | none => .found (m + 1) (s + 1) (false, false, none)
                | some out =>
                    match I.matchAll args out env with
                    | some (some env') =>
                        (E.body true d n rest env').next (m + 1) (s + 1)
                          (leaving (m + 1) (s + 1) r.1)
                    | _ => .declined (m + 1) (s + 1)
      else .declined 0 0
  | .disj l r rest, env =>
      (E.body c d n (l.append rest) env).next 1 1 fun m s res =>
        match res.2.2 with
        | some env' =>
            if res.1 = true ∨ d = .first ∨ h.looksFurther = false then
              .found (m + 1) (s + 1) (res.1, res.2.1, some env')
            else
              (E.body (c && !h.refutesWithoutCalls) d n (r.append rest) env).refute (m + 1) (s + 1)
                fun other => if other.2.2.isSome then none else some (other.1, true, some env')
        | none =>
            if res.1 = true then .found (m + 1) (s + 1) (true, false, none)
            else (E.body c d n (r.append rest) env).add (m + 1) (s + 1)
  | .ifThen t y rest, env =>
      (E.body c .first n t env).next 1 1 fun m s res =>
        match res.2.2 with
        | some env' => (E.body c d n (y.append rest) env').add (m + 1) (s + 2)
        | none => .found (m + 1) (s + 1) (false, false, none)
  | .ifThenElse t y e rest, env =>
      (E.body c .first n t env).next 1 1 fun m s res =>
        match res.2.2 with
        | some env' => (E.body c d n (y.append rest) env').add (m + 1) (s + 2)
        | none => (E.body c d n (e.append rest) env).add (m + 1) (s + 1)
  | .softIfThenElse t y e rest, env =>
      (E.body c (if h.asksInTurn then (y.append rest).demand d else d) n t env).next 1 1
        fun m s res =>
          match res.2.2 with
          | some env' =>
              (E.body c d n (y.append rest) env').next (m + 1) (s + 2)
                (leaving (m + 1) (s + 2) res.2.1)
          | none => (E.body c d n (e.append rest) env).add (m + 1) (s + 1)

/-- **One clause for a call**, if `E` evaluates its body and the clauses after it. If the clause
returns without a cut, something waits if there are clauses after it, even though they all fail. -/
def evaluateClauses (E : Evaluator L Rel Op k) (c : Bool) (d : Demand) :
    List (Rule L (Text L Rel Op)) → List (Option (L.Tmpl k)) →
      Report (Bool × Option (List (L.Tmpl k)))
  | [], _ => .found 1 0 (false, none)
  | rule :: rules, as =>
      match I.enter as rule.params fun _ => none with
      | none => .declined 0 0
      | some none => (E.clauses c d rules as).add 1 0
      | some (some env) =>
          (E.body c d rule.slots rule.body env).next 1 0 fun m s res =>
            match res.2.2 with
            | none =>
                if res.1 = true then .found (m + 1) s (false, none)
                else (E.clauses c d rules as).add (m + 1) s
            | some env' =>
                match I.buildAll rule.params env' with
                | none => .declined (m + 1) s
                | some out =>
                    if res.1 = true ∨ d = .first ∨ h.looksFurther = false then
                      .found (m + 1) s (res.2.1, some out)
                    else
                      (E.clauses (c && !h.refutesWithoutCalls) d rules as).refute (m + 1) s
                        fun other =>
                          if other.2.isSome then none else some (res.2.1 || !rules.isEmpty, some out)

/-- **The evaluator**, down to the depth `fuel`. -/
def evaluator : ℕ → Evaluator L Rel Op k
  | 0 => ⟨fun _ _ _ _ _ => .interrupted 0 0, fun _ _ _ _ => .interrupted 0 0⟩
  | fuel + 1 =>
      ⟨evaluateBody I h index (evaluator fuel), evaluateClauses I h (evaluator fuel)⟩

/-! ### How long it takes -/

/-- An evaluator that has done at least `fuel` units of work when it is interrupted. -/
structure Evaluator.Worked (E : Evaluator L Rel Op k) (fuel : ℕ) : Prop where
  body : ∀ c d n text env, (E.body c d n text env).Worked fuel
  clauses : ∀ c d rules as, (E.clauses c d rules as).Worked fuel

theorem evaluateBody_worked {E : Evaluator L Rel Op k} {fuel : ℕ} (worked : E.Worked fuel) (c : Bool)
    (d : Demand) (n : ℕ) (text : Text L Rel Op n) (env : Values L k n) :
    (evaluateBody I h index E c d n text env).Worked (fuel + 1) := by
  cases text with
  | nil => trivial
  | fail rest => trivial
  | cut rest => exact (worked.body ..).next Nat.one_pos fun _ _ _ => trivial
  | atom a rest =>
      cases a with
      | op goal =>
          simp only [evaluateBody]
          split
          · trivial
          · trivial
          · exact (worked.body ..).add Nat.one_pos
      | call rel args =>
          simp only [evaluateBody]
          split
          · split
            · trivial
            · split <;> trivial
          · split
            · split
              · trivial
              · refine (worked.clauses ..).next Nat.one_pos fun m s r => ?_
                split
                · trivial
                · split
                  · exact (worked.body ..).next m.succ_pos fun _ _ _ => trivial
                  · trivial
            · trivial
  | disj l r rest =>
      refine (worked.body ..).next Nat.one_pos fun m s res => ?_
      split
      · split
        · trivial
        · exact (worked.body ..).refute m.succ_pos
      · split
        · trivial
        · exact (worked.body ..).add m.succ_pos
  | ifThen t y rest =>
      refine (worked.body ..).next Nat.one_pos fun m s res => ?_
      split
      · exact (worked.body ..).add m.succ_pos
      · trivial
  | ifThenElse t y e rest =>
      refine (worked.body ..).next Nat.one_pos fun m s res => ?_
      split <;> exact (worked.body ..).add m.succ_pos
  | softIfThenElse t y e rest =>
      refine (worked.body ..).next Nat.one_pos fun m s res => ?_
      split
      · exact (worked.body ..).next m.succ_pos fun _ _ _ => trivial
      · exact (worked.body ..).add m.succ_pos

theorem evaluateClauses_worked {E : Evaluator L Rel Op k} {fuel : ℕ} (worked : E.Worked fuel)
    (c : Bool) (d : Demand) (rules : List (Rule L (Text L Rel Op)))
    (as : List (Option (L.Tmpl k))) :
    (evaluateClauses I h E c d rules as).Worked (fuel + 1) := by
  cases rules with
  | nil => trivial
  | cons rule rules =>
      simp only [evaluateClauses]
      split
      · trivial
      · exact (worked.clauses ..).add Nat.one_pos
      · refine (worked.body ..).next Nat.one_pos fun m s res => ?_
        split
        · split
          · trivial
          · exact (worked.clauses ..).add m.succ_pos
        · split
          · trivial
          · split
            · trivial
            · exact (worked.clauses ..).refute m.succ_pos

/-- **To go deeper takes longer**: if the evaluator is interrupted at the depth `fuel`, it has done at
least `fuel` units of work. -/
theorem interrupted_work (fuel : ℕ) : (evaluator I h index fuel).Worked fuel := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _⟩
  | succ fuel ih => exact ⟨evaluateBody_worked I h index ih, evaluateClauses_worked I h ih⟩

end Evaluator

/-! ## What has to be right of the functions on values -/

section Right

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {k n : ℕ}

/-- What is known, for all values of the parts. -/
def valuesOf (V : TermValues L X) (env : Values L k n) : Knowledge (Fin k → V.Value) V.Value n :=
  .of fun i => (env i).map fun p ω => V.inst p ω

theorem fits_valuesOf {V : TermValues L X} {env : Values L k n} {ω : Fin k → V.Value}
    {f : Fin n → V.Value} : Fits (valuesOf V env) ω f ↔ ∀ i x,
      ((env i).map fun p (ω : Fin k → V.Value) => V.inst p ω) = some x → f i = x ω := Iff.rfl

theorem fits_nothing {V : TermValues L X} {ω : Fin k → V.Value} {f : Fin n → V.Value} :
    Fits (valuesOf V fun _ : Fin n => (none : Option (L.Tmpl k))) ω f :=
  fits_valuesOf.mpr fun _ _ same => by cases same

/-- The values that several templates have together: one list of values for each state of the parts. -/
def allValues (V : TermValues L X) (as : List (L.Tmpl k)) : Set (Set (List V.Value)) :=
  Set.range fun ω : Fin k → V.Value => {as.map fun a => V.inst a ω}

/-- **Where the functions answer, they are right.** -/
structure Insight.Right (I : Insight L Rel Op k) (V : TermValues L X)
    (R : Errors Term Store Rel Op ε) : Prop where
  matches_ : ∀ {n : ℕ} {p : L.Tmpl n} {a : L.Tmpl k} {env env' : Values L k n},
    I.matchWith n p a env = some (some env') → ∀ ω f,
      Fits (valuesOf V env') ω f ↔ Fits (valuesOf V env) ω f ∧ V.inst p f = V.inst a ω
  differs : ∀ {n : ℕ} {p : L.Tmpl n} {a : L.Tmpl k} {env : Values L k n},
    I.matchWith n p a env = some none → ∀ ω f, Fits (valuesOf V env) ω f →
      V.inst p f ≠ V.inst a ω
  builds : ∀ {n : ℕ} {p : L.Tmpl n} {a : L.Tmpl k} {env : Values L k n},
    I.build n p env = some a → ∀ ω f, Fits (valuesOf V env) ω f → V.inst p f = V.inst a ω
  slot : ∀ {n : ℕ} {p : L.Tmpl n} {i : Fin n}, I.slot n p = some i →
    ∀ f : Fin n → V.Value, V.inst p f = f i
  test : ∀ {op : Op} {as : List (L.Tmpl k)} {b : Bool}, I.test op as = some b →
    Decides V R op (allValues V as) b
  value : ∀ {op : Op} {as : List (L.Tmpl k)} {a : L.Tmpl k}, I.prim op as = some (some a) →
    ∃ g, Computes V R op (allValues V as) g ∧ ∀ ω, g (as.map fun a => V.inst a ω) = V.inst a ω
  noValue : ∀ {op : Op} {as : List (L.Tmpl k)}, I.prim op as = some none →
    HasNoValue V R op (allValues V as)
  known : ∀ {rel : Rel}, I.known rel = true → R.unknown rel = none

variable {V : TermValues L X} {R : Errors Term Store Rel Op ε} {I : Insight L Rel Op k}

namespace Insight.Right

variable (right : I.Right V R) {env env' : Values L k n} {ω : Fin k → V.Value} {f : Fin n → V.Value}
include right

theorem buildAll {ps : List (L.Tmpl n)} {as : List (L.Tmpl k)}
    (built : I.buildAll ps env = some as) (fits : Fits (valuesOf V env) ω f) :
    valuesAt V ps f = as.map fun a => V.inst a ω := by
  induction ps generalizing as with
  | nil =>
      obtain rfl := Option.some.inj built
      rfl
  | cons p ps ih =>
      simp only [Insight.buildAll] at built
      split at built
      · next a as' one all =>
          obtain rfl := Option.some.inj built
          exact List.cons_eq_cons.mpr ⟨right.builds one ω f fits, ih all⟩
      · cases built

theorem matchAll {ps : List (L.Tmpl n)} {as : List (L.Tmpl k)}
    (matched : I.matchAll ps as env = some (some env')) :
    Fits (valuesOf V env') ω f ↔
      Fits (valuesOf V env) ω f ∧ valuesAt V ps f = as.map fun a => V.inst a ω := by
  induction ps generalizing as env with
  | nil =>
      cases as with
      | nil =>
          obtain rfl := Option.some.inj (Option.some.inj matched)
          exact ⟨fun fits => ⟨fits, rfl⟩, And.left⟩
      | cons a as => cases matched
  | cons p ps ih =>
      cases as with
      | nil => cases matched
      | cons a as =>
          simp only [Insight.matchAll] at matched
          split at matched
          · next env₁ one =>
              rw [ih matched, right.matches_ one ω f, and_assoc]
              exact and_congr_right' List.cons_eq_cons.symm
          · next other => exact absurd matched (other env')

theorem enter {as : List (Option (L.Tmpl k))} {ps : List (L.Tmpl n)}
    (entered : I.enter as ps env = some (some env')) :
    Fits (valuesOf V env') ω f ↔
      Fits (valuesOf V env) ω f ∧ Meets (patternOf V as) ω (valuesAt V ps f) := by
  induction as generalizing ps env with
  | nil =>
      cases ps with
      | nil =>
          obtain rfl := Option.some.inj (Option.some.inj entered)
          exact ⟨fun fits => ⟨fits, .nil⟩, And.left⟩
      | cons p ps => cases Option.some.inj entered
  | cons a as ih =>
      cases ps with
      | nil => cases a <;> cases Option.some.inj entered
      | cons p ps =>
          have step : ∀ {a' : Option ((Fin k → V.Value) → V.Value)},
              Meets (a' :: patternOf V as) ω (V.inst p f :: valuesAt V ps f) ↔
                (∀ x, a' = some x → V.inst p f = x ω) ∧
                  Meets (patternOf V as) ω (valuesAt V ps f) := List.forall₂_cons
          cases a with
          | none =>
              refine (ih (ps := ps) entered).trans (and_congr_right' ?_)
              exact ⟨fun later => step.mpr ⟨nofun, later⟩, fun all => (step.mp all).2⟩
          | some a =>
              simp only [Insight.enter] at entered
              split at entered
              · next env₁ one =>
                  rw [ih entered, right.matches_ one ω f, and_assoc]
                  refine and_congr_right' ⟨fun both => step.mpr ⟨?_, both.2⟩, fun all => ?_⟩
                  · rintro x ⟨rfl⟩
                    exact both.1
                  · exact ⟨(step.mp all).1 _ rfl, (step.mp all).2⟩
              · next other => exact absurd entered (other env')

theorem enter_no {as : List (Option (L.Tmpl k))} {ps : List (L.Tmpl n)}
    (entered : I.enter as ps env = some none) (fits : Fits (valuesOf V env) ω f) :
    ¬ Meets (patternOf V as) ω (valuesAt V ps f) := by
  induction as generalizing ps env with
  | nil =>
      cases ps with
      | nil => cases Option.some.inj entered
      | cons p ps => exact fun meets => by cases meets
  | cons a as ih =>
      cases ps with
      | nil => exact fun meets => by cases meets
      | cons p ps =>
          intro meets
          obtain ⟨first, later⟩ := List.forall₂_cons.mp meets
          cases a with
          | none => exact ih (ps := ps) entered fits later
          | some a =>
              have here : V.inst p f = V.inst a ω := first _ rfl
              simp only [Insight.enter] at entered
              split at entered
              · next env₁ one =>
                  exact ih entered ((right.matches_ one ω f).mpr ⟨fits, here⟩) later
              · exact right.differs entered ω f fits here

theorem ask_meets {ps : List (L.Tmpl n)} {used : List (Fin n)} {as : List (Option (L.Tmpl k))}
    (asked : I.ask env ps used = some as) (fits : Fits (valuesOf V env) ω f) :
    Meets (patternOf V as) ω (valuesAt V ps f) := by
  induction ps generalizing used as with
  | nil =>
      obtain rfl := Option.some.inj asked
      exact .nil
  | cons p ps ih =>
      simp only [Insight.ask] at asked
      split at asked
      · next a one =>
          obtain ⟨as', all, rfl⟩ := Option.map_eq_some_iff.mp asked
          refine .cons ?_ (ih all)
          rintro x ⟨rfl⟩
          exact right.builds one ω f fits
      · split at asked
        · split at asked
          · cases asked
          · obtain ⟨as', all, rfl⟩ := Option.map_eq_some_iff.mp asked
            exact .cons nofun (ih all)
        · cases asked

/-- **The outputs may have any values together**: they are variables, no two the same, and nothing is
known of them. -/
theorem ask_free {ps : List (L.Tmpl n)} {used : List (Fin n)} {as : List (Option (L.Tmpl k))}
    (asked : I.ask env ps used = some as) (fits : Fits (valuesOf V env) ω f) {l : List V.Value}
    (meets : Meets (patternOf V as) ω l) :
    ∃ f', Fits (valuesOf V env) ω f' ∧ (∀ i ∈ used, f' i = f i) ∧ valuesAt V ps f' = l := by
  induction ps generalizing used as f l with
  | nil =>
      obtain rfl := Option.some.inj asked
      cases meets
      exact ⟨f, fits, fun _ _ => rfl, rfl⟩
  | cons p ps ih =>
      simp only [Insight.ask] at asked
      split at asked
      · next a one =>
          obtain ⟨as', all, rfl⟩ := Option.map_eq_some_iff.mp asked
          cases meets with
          | cons first later =>
              obtain ⟨f', fits', same, values⟩ := ih all fits later
              refine ⟨f', fits', same, List.cons_eq_cons.mpr ⟨?_, values⟩⟩
              exact (right.builds one ω f' fits').trans (first _ rfl).symm
      · split at asked
        · next i slot =>
            split at asked
            · cases asked
            · next new =>
                obtain ⟨as', all, rfl⟩ := Option.map_eq_some_iff.mp asked
                obtain ⟨notUsed, unknown⟩ := not_or.mp new
                cases meets with
                | @cons _ y _ l _ later =>
                    have still : Fits (valuesOf V env) ω (Function.update f i y) := by
                      refine fits_valuesOf.mpr fun j x known => ?_
                      have other : j ≠ i := by
                        rintro rfl
                        rw [Option.not_isSome_iff_eq_none.mp unknown] at known
                        cases known
                      rw [Function.update_of_ne other]
                      exact fits_valuesOf.mp fits j x known
                    obtain ⟨f', fits', same, values⟩ := ih all still later
                    refine ⟨f', fits', fun j member => ?_, List.cons_eq_cons.mpr ⟨?_, values⟩⟩
                    · rw [same j (List.mem_cons_of_mem _ member), Function.update_of_ne]
                      rintro rfl
                      exact notUsed member
                    · exact (right.slot slot f').trans
                        ((same i (List.mem_cons_self ..)).trans (Function.update_self ..))
        · cases asked

theorem solve {l r : L.Tmpl n} (solved : I.solve l r env = some (some env')) :
    Fits (valuesOf V env') ω f ↔ Fits (valuesOf V env) ω f ∧ V.inst l f = V.inst r f := by
  simp only [Insight.solve] at solved
  split at solved
  · next b built =>
      rw [right.matches_ solved ω f]
      exact and_congr_right fun fits => by rw [right.builds built ω f fits]
  · split at solved
    · next a built =>
        rw [right.matches_ solved ω f]
        exact and_congr_right fun fits => by rw [right.builds built ω f fits, eq_comm]
    · cases solved

theorem solve_no {l r : L.Tmpl n} (solved : I.solve l r env = some none)
    (fits : Fits (valuesOf V env) ω f) : V.inst l f ≠ V.inst r f := by
  simp only [Insight.solve] at solved
  split at solved
  · next b built =>
      rw [right.builds built ω f fits]
      exact right.differs solved ω f fits
  · split at solved
    · next a built =>
        rw [right.builds built ω f fits]
        exact (right.differs solved ω f fits).symm
    · cases solved

/-- Arguments that are known may have only the values that they have, whatever leeway is left to other
variables. -/
theorem possible {args : List (L.Tmpl n)} {as : List (L.Tmpl k)}
    (built : I.buildAll args env = some as) {K : Leeway (Fin k → V.Value) (Fin n → V.Value)}
    (less : ∀ ω f f', K ω f f' → (valuesOf V env).leeway ω f f') :
    Possible V Set.univ K args ⊆ allValues V as := by
  rintro _ ⟨ω, -, f, possible, rfl⟩
  refine ⟨ω, Set.ext fun l => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨f, possible, right.buildAll built (less _ _ _ possible).1⟩
  · rintro ⟨f', next, rfl⟩
    exact right.buildAll built (less _ _ _ next).2

/-- **What a goal that enters no clause was found to come to, it comes to.** -/
theorem perform {goal : Local (L.Tmpl n) Op} {result : Option (Values L k n)}
    (did : I.perform env goal = some result) :
    Performs V Set.univ R (valuesOf V env) goal (result.map (valuesOf V)) := by
  cases goal with
  | unify l r =>
      cases result with
      | some env' => exact .unify fun ω _ f => right.solve did
      | none => exact .clash fun ω _ f fits => right.solve_no did fits
  | test op args =>
      simp only [Insight.perform] at did
      split at did
      · cases did
      · next as built =>
          have less := right.possible (K := (valuesOf V env).leeway) built fun _ _ _ both => both
          split at did
          · cases did
          · next yes =>
              obtain rfl := Option.some.inj did
              exact .holds fun args σ among => right.test yes args σ (among.larger less)
          · next no =>
              obtain rfl := Option.some.inj did
              exact .fails fun args σ among => right.test no args σ (among.larger less)
  | prim op args value =>
      simp only [Insight.perform] at did
      split at did
      · cases did
      · next as built =>
          have less := right.possible (K := (valuesOf V env).leeway) built fun _ _ _ both => both
          split at did
          · cases did
          · next none_ =>
              obtain rfl := Option.some.inj did
              exact .noValue fun args σ among => right.noValue none_ args σ (among.larger less)
          · next a computed =>
              obtain ⟨g, computes, is⟩ := right.value computed
              have here : ∀ ω f, Fits (valuesOf V env) ω f → g (valuesAt V args f) = V.inst a ω :=
                fun _ _ fits => by rw [right.buildAll built fits, is]
              have computes' : Computes V R op (Possible V Set.univ (valuesOf V env).leeway args) g :=
                fun args σ among => computes args σ (among.larger less)
              cases result with
              | some env' =>
                  refine .value computes' fun ω _ f => (right.matches_ did ω f).trans ?_
                  refine and_congr_right fun fits => ?_
                  beta_reduce
                  rw [here ω f fits]
              | none =>
                  exact .differs computes' fun ω _ f fits same =>
                    right.differs did ω f fits (same.trans (here ω f fits))

theorem enters {as : List (Option (L.Tmpl k))} {ps : List (L.Tmpl n)}
    (entered : I.enter as ps (fun _ => none) = some (some env)) :
    Enters V Set.univ (patternOf V as) ps (valuesOf V env) := fun _ _ _ =>
  (right.enter entered).trans ⟨And.right, fun meets => ⟨fits_nothing, meets⟩⟩

theorem misses {as : List (Option (L.Tmpl k))} {ps : List (L.Tmpl n)}
    (entered : I.enter as ps (fun _ => none) = some none) :
    Misses V Set.univ (patternOf V as) ps := fun _ _ _ => right.enter_no entered fits_nothing

/-- **The clauses that the call does not match may be left out.** -/
theorem sifted (as : List (Option (L.Tmpl k))) (rules : List (Rule L (Text L Rel Op))) :
    Sifted V Set.univ (patternOf V as) rules (rules.filter (I.mayMatch as)) := by
  induction rules with
  | nil => exact .nil
  | cons rule rules ih =>
      by_cases may : I.mayMatch as rule = true
      · rw [List.filter_cons_of_pos may]
        exact .keep ih
      · rw [List.filter_cons_of_neg may]
        refine .skip (right.misses ?_) ih
        unfold Insight.mayMatch at may
        split at may
        · assumption
        · exact absurd rfl may

/-- `any` are some values, for the variables of which nothing is known. -/
theorem asks (any : ∀ n, Fin n → V.Value) {ps : List (L.Tmpl n)} {as : List (Option (L.Tmpl k))}
    (asked : I.ask env ps [] = some as) :
    Asks V Set.univ (valuesOf V env) ps (patternOf V as) := by
  intro ω _ l
  constructor
  · rintro ⟨f, fits, rfl⟩
    exact right.ask_meets asked fits
  · intro meets
    obtain ⟨f₀, fits₀⟩ := (valuesOf V env).possible ω (any n)
    obtain ⟨f, fits, -, values⟩ := right.ask_free asked fits₀ meets
    exact ⟨f, fits, values⟩

theorem adds {ps : List (L.Tmpl n)} {out : List (L.Tmpl k)}
    (matched : I.matchAll ps out env = some (some env')) :
    Adds V Set.univ (valuesOf V env)
      (fun ω f => valuesAt V ps f = (overParts V out).map fun x => x ω) (valuesOf V env') := by
  intro ω _ f
  beta_reduce
  rw [overParts, List.map_map]
  exact right.matchAll matched

theorem yields {ps : List (L.Tmpl n)} {out : List (L.Tmpl k)}
    (built : I.buildAll ps env = some out) :
    Yields V Set.univ (valuesOf V env) ps (overParts V out) := by
  intro ω _ f fits
  rw [overParts, List.map_map]
  exact right.buildAll built fits

end Insight.Right

/-! ### What an inspection says is right -/

variable (V) in
/-- What an index gives, said of the values that the templates have. -/
def ClauseIndex.tries (index : ClauseIndex L Rel Op k) : ClausesTried Rel (Fin k → V.Value) V where
  now rel pattern rules := ∃ as, patternOf V as = pattern ∧ index.now rel as = some rules
  lasting rel pattern rules := ∃ as, patternOf V as = pattern ∧ index.lasting rel as = some rules
  depth := index.depth

variable {tries : ClausesTried Rel (Fin k → V.Value) V} {done : Bool} {depth : ℕ}

/-- **A goal that enters no clause, in an inspection.** The variables have at most the leeway of what is
known of them. If the goal cannot hold for the known values, the body is refuted. If it holds, the
inspection goes on with what is known then. -/
theorem Insight.Right.inspected (right : I.Right V R) {env : Values L k n}
    {goal : Local (L.Tmpl n) Op} {result : Option (Values L k n)}
    (did : I.perform env goal = some result) {K : Leeway (Fin k → V.Value) (Fin n → V.Value)}
    (less : ∀ ω f f', K ω f f' → (valuesOf V env).leeway ω f f') {rest : Text L Rel Op n} :
    match result with
    | none => Refuted V Set.univ R tries done depth 1 (.body (.atom (.op goal) rest) K)
    | some env' => ∃ K' : Leeway (Fin k → V.Value) (Fin n → V.Value),
        (∀ ω f f', K' ω f f' → (valuesOf V env').leeway ω f f') ∧
          ∀ m, Refuted V Set.univ R tries done depth m (.body rest K') →
            Refuted V Set.univ R tries done depth (m + 1) (.body (.atom (.op goal) rest) K) := by
  cases goal with
  | unify l r =>
      cases result with
      | none => exact .clash fun ω _ f possible => right.solve_no did (less _ _ _ possible).1
      | some env' =>
          exact ⟨_, fun ω f f' next =>
            ⟨(right.solve did).mpr ⟨(less _ _ _ next.1).1, next.2.1⟩,
              (right.solve did).mpr ⟨(less _ _ _ next.1).2, next.2.2⟩⟩,
            fun m later => .unify (Narrows.self K _) later⟩
  | test op args =>
      simp only [Insight.perform] at did
      split at did
      · cases did
      · next as built =>
          have among := right.possible built less
          split at did
          · cases did
          · next yes =>
              obtain rfl := Option.some.inj did
              exact ⟨K, less, fun m later =>
                .holds (fun args σ here => right.test yes args σ (here.larger among)) later⟩
          · next no =>
              obtain rfl := Option.some.inj did
              exact .fails fun args σ here => right.test no args σ (here.larger among)
  | prim op args value =>
      simp only [Insight.perform] at did
      split at did
      · cases did
      · next as built =>
          have among := right.possible built less
          split at did
          · cases did
          · next none_ =>
              obtain rfl := Option.some.inj did
              exact .noValue fun args σ here => right.noValue none_ args σ (here.larger among)
          · next a computed =>
              obtain ⟨g, computes, is⟩ := right.value computed
              have here : ∀ ω f, Fits (valuesOf V env) ω f → g (valuesAt V args f) = V.inst a ω :=
                fun _ _ fits => by rw [right.buildAll built fits, is]
              have computes' : Computes V R op (Possible V Set.univ K args) g :=
                fun args σ inside => computes args σ (inside.larger among)
              cases result with
              | some env' =>
                  refine ⟨_, fun ω f f' next => ?_, fun m later =>
                    .value computes' (Narrows.self K _) later⟩
                  obtain ⟨fits, fits'⟩ := less _ _ _ next.1
                  exact ⟨(right.matches_ did ω f).mpr ⟨fits, next.2.1.trans (here ω f fits)⟩,
                    (right.matches_ did ω f').mpr ⟨fits', next.2.2.trans (here ω f' fits')⟩⟩
              | none =>
                  exact .differs computes' fun ω _ f possible same =>
                    right.differs did ω f (less _ _ _ possible).1
                      (same.trans (here ω f (less _ _ _ possible).1))

variable (V R tries) in
/-- What `callee` says of calls is right, if inspections go `depth` calls deep. -/
def CalleeRight (callee : Rel → List (Option (L.Tmpl k)) → Option (Bool × ℕ)) (depth : ℕ) : Prop :=
  ∀ rel as r, callee rel as = some r → R.unknown rel = none ∧ ∃ rules depth',
    depth = depth' + 1 ∧ tries.lasting rel (patternOf V as) rules ∧
      ∀ P : Leeway (Fin k → V.Value) (List V.Value),
        (∀ ω l l', P ω l l' → Meets (patternOf V as) ω l ∧ Meets (patternOf V as) ω l') →
          Refuted V Set.univ R tries r.1 depth' r.2 (.clauses rules P)

variable {callee : Rel → List (Option (L.Tmpl k)) → Option (Bool × ℕ)}

/-- A call that is inspected in a body. What is not known of its arguments counts as unknown. -/
theorem CalleeRight.of_call (called : CalleeRight V R tries callee depth) (right : I.Right V R)
    {env : Values L k n} {K : Leeway (Fin k → V.Value) (Fin n → V.Value)}
    (less : ∀ ω f f', K ω f f' → (valuesOf V env).leeway ω f f') {rel : Rel}
    {args : List (L.Tmpl n)} {r : Bool × ℕ}
    (said : callee rel (args.map fun p => I.build n p env) = some r) :
    ∃ rules P depth', depth = depth' + 1 ∧
      Inspectable V Set.univ R tries K rel args rules P ∧
        Refuted V Set.univ R tries r.1 depth' r.2 (.clauses rules P) := by
  obtain ⟨known, rules, depth', deep, tried, refuted⟩ := called _ _ _ said
  have meets : ∀ ω f, Fits (valuesOf V env) ω f →
      Meets (patternOf V (args.map fun p => I.build n p env)) ω (valuesAt V args f) := by
    intro ω f fits
    clear said tried refuted
    induction args with
    | nil => exact .nil
    | cons p args ih =>
        refine .cons (fun x same => ?_) ih
        obtain ⟨a, built, rfl⟩ := Option.map_eq_some_iff.mp same
        exact right.builds built ω f fits
  have within : ∀ ω l l', ((∃ f, K ω f f ∧ valuesAt V args f = l) ∧
      ∀ f, K ω f f → valuesAt V args f = l → ∃ f', K ω f f' ∧ valuesAt V args f' = l') →
        Meets (patternOf V (args.map fun p => I.build n p env)) ω l ∧
          Meets (patternOf V (args.map fun p => I.build n p env)) ω l' := by
    rintro ω l l' ⟨⟨f, possible, rfl⟩, next⟩
    obtain ⟨f', next', rfl⟩ := next f possible rfl
    exact ⟨meets ω f (less _ _ _ next').1, meets ω f' (less _ _ _ next').2⟩
  exact ⟨rules, _, depth', deep, ⟨known, Passes.self K args, _, fun ω _ l possible =>
    (within ω l l possible).1, tried⟩, refuted _ within⟩

theorem inspectBody_right (called : CalleeRight V R tries callee depth) (right : I.Right V R)
    (text : Text L Rel Op n) (env : Values L k n) (K : Leeway (Fin k → V.Value) (Fin n → V.Value))
    (less : ∀ ω f f', K ω f f' → (valuesOf V env).leeway ω f f') :
    Refuted V Set.univ R tries (inspectBody I callee text env).1 depth
      (inspectBody I callee text env).2 (.body text K) := by
  induction text generalizing env K with
  | fail rest => exact .fail
  | atom a rest ih =>
      cases a with
      | op goal =>
          simp only [inspectBody]
          cases did : I.perform env goal with
          | none => exact .stops
          | some result =>
              cases result with
              | none => exact right.inspected did less
              | some env' =>
                  obtain ⟨K', less', step⟩ := right.inspected (tries := tries)
                    (done := (inspectBody I callee rest env').1) (depth := depth) (rest := rest) did
                      less
                  exact step _ (ih env' K' less')
      | call rel args =>
          simp only [inspectBody]
          cases said : callee rel (args.map fun p => I.build n p env) with
          | none => exact .stops
          | some r =>
              obtain ⟨rules, P, depth', rfl, inspectable, refuted⟩ := called.of_call right less said
              exact .call inspectable refuted
  | _ => exact .stops

theorem inspectClauses_right (called : CalleeRight V R tries callee depth) (right : I.Right V R)
    (rules : List (Rule L (Text L Rel Op))) (as : List (Option (L.Tmpl k)))
    (P : Leeway (Fin k → V.Value) (List V.Value))
    (less : ∀ ω l l', P ω l l' → Meets (patternOf V as) ω l ∧ Meets (patternOf V as) ω l') :
    Refuted V Set.univ R tries (inspectClauses I callee rules as).1 depth
      (inspectClauses I callee rules as).2 (.clauses rules P) := by
  induction rules with
  | nil => exact .noClause
  | cons rule rules ih =>
      simp only [inspectClauses]
      cases entered : I.enter as rule.params fun _ => none with
      | none => exact .stops
      | some result =>
          cases result with
          | none =>
              exact .misses (fun ω _ f possible =>
                right.misses entered ω trivial f (less _ _ _ possible).1) ih
          | some env =>
              have body := inspectBody_right called right rule.body env
                (fun ω f f' => P ω (valuesAt V rule.params f) (valuesAt V rule.params f'))
                fun ω f f' both =>
                  ⟨(right.enters entered ω trivial f).mpr (less _ _ _ both).1,
                    (right.enters entered ω trivial f').mpr (less _ _ _ both).2⟩
              have receives := Receives.self (V := V) (D := Set.univ) P rule.params
              dsimp only
              split
              · next refuted =>
                  rw [refuted] at body
                  cases all : (inspectClauses I callee rules as).1 with
                  | true => exact .clause receives body (all ▸ ih)
                  | false => exact .clause receives body.begun (all ▸ ih)
              · next open_ =>
                  rw [Bool.eq_false_iff.mpr open_] at body
                  exact .clause receives body .stops

variable (V) in
/-- What an index gives may be tried. -/
structure ClauseIndex.Gives (index : ClauseIndex L Rel Op k)
    (tries : ClausesTried Rel (Fin k → V.Value) V) : Prop where
  now : ∀ rel as rules, index.now rel as = some rules → tries.now rel (patternOf V as) rules
  lasting : ∀ rel as rules, index.lasting rel as = some rules →
    tries.lasting rel (patternOf V as) rules
  depth : tries.depth = index.depth

theorem ClauseIndex.gives (index : ClauseIndex L Rel Op k) : index.Gives V (index.tries V) :=
  ⟨fun _ as _ given => ⟨as, rfl, given⟩, fun _ as _ given => ⟨as, rfl, given⟩, rfl⟩

variable {index : ClauseIndex L Rel Op k}

/-- **What an inspection says is right.** -/
theorem inspect_right (indexed : index.Gives V tries) (right : I.Right V R) (depth : ℕ) :
    CalleeRight V R tries (inspect I index depth) depth := by
  induction depth with
  | zero => exact fun rel as r said => by cases said
  | succ depth ih =>
      intro rel as r said
      simp only [inspect] at said
      split at said
      · next known =>
          obtain ⟨rules, given, rfl⟩ := Option.map_eq_some_iff.mp said
          exact ⟨right.known known, rules, depth, rfl, indexed.lasting _ _ _ given,
            fun P less => inspectClauses_right ih right rules as P less⟩
      · cases said

/-! ## Every report is right -/

/-- The counts of an evaluation, written in another way. -/
theorem Evaluates.recount {Ω : Type} {D : Set Ω} {tries : ClausesTried Rel Ω V} {c b : Bool}
    {m s m' s' : ℕ} {claim : Claim Rel Ω V} (eval : Evaluates V D R tries c m s b claim)
    (work : m' = m) (steps : s' = s) : Evaluates V D R tries c m' s' b claim := by
  subst work steps
  exact eval

variable (V R tries) in
/-- **An evaluator is right** if all its reports are: what it finds out is an evaluation, and where it
finds out nothing, an evaluation has got as far as it says. -/
structure Evaluator.Right (E : Evaluator L Rel Op k) : Prop where
  body : ∀ c d n text env, (E.body c d n text env).Right
    (fun m s r => Evaluates V Set.univ R tries c m s r.2.1
      (.body d text (valuesOf V env) r.1 (r.2.2.map (valuesOf V))))
    (fun m s => Begun V Set.univ R tries c m s (.body text (valuesOf V env)))
  clauses : ∀ c d rules as, (E.clauses c d rules as).Right
    (fun m s r => Evaluates V Set.univ R tries c m s r.1
      (.clauses d rules (patternOf V as) (r.2.map (overParts V))))
    (fun m s => Begun V Set.univ R tries c m s (.clauses rules (patternOf V as)))

variable {E : Evaluator L Rel Op k}

theorem evaluateBody_right (right : I.Right V R) (any : ∀ n, Fin n → V.Value)
    (indexed : index.Gives V tries)
    (rightE : E.Right V R tries) (c : Bool) (d : Demand) (n : ℕ) (text : Text L Rel Op n)
    (env : Values L k n) :
    (evaluateBody I .careful index E c d n text env).Right
      (fun m s r => Evaluates V Set.univ R tries c m s r.2.1
        (.body d text (valuesOf V env) r.1 (r.2.2.map (valuesOf V))))
      (fun m s => Begun V Set.univ R tries c m s (.body text (valuesOf V env))) := by
  cases text with
  | nil => exact .done
  | fail rest => exact .fail
  | cut rest =>
      exact (rightE.body c d n rest env).next (fun m s r told => .cut told) fun m s begins =>
        (Begun.goes .cut begins).recount (by omega) (by omega)
  | atom a rest =>
      cases a with
      | op goal =>
          simp only [evaluateBody]
          cases did : I.perform env goal with
          | none => exact .begins
          | some result =>
              have performs := right.perform did
              cases result with
              | none => exact .goalFails performs
              | some env' =>
                  exact (rightE.body c d n rest env').add (fun m s r told => .goal performs told)
                    fun m s begins =>
                      (Begun.goes (.goal performs) begins).recount (by omega) (by omega)
      | call rel args =>
          simp only [evaluateBody]
          split
          · split
            · exact .begins
            · next r said =>
                obtain ⟨rules, P, depth, deep, inspectable, refuted⟩ :=
                  (inspect_right indexed right index.depth).of_call right
                    (K := (valuesOf V env).leeway) (fun _ _ _ both => both) said
                have deep' := indexed.depth.trans deep
                split
                · next yes =>
                    rw [yes] at refuted
                    exact .callRefuted inspectable deep' refuted
                · exact .inspects inspectable deep' refuted
          · next may =>
              obtain rfl : c = true := by simpa using may
              split
              · next known =>
                  split
                  · exact .begins
                  · next as rules chosen =>
                      obtain ⟨as', asked, both⟩ := Option.bind_eq_some_iff.mp chosen
                      obtain ⟨rules', given, same⟩ := Option.map_eq_some_iff.mp both
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
                      have unknown := right.known known
                      have asks := right.asks any asked
                      have tried := indexed.now rel _ _ given
                      refine (rightE.clauses true (rest.demand d) _ _).next (fun m s r told => ?_)
                        fun m s begins => (Begun.goes (.callee unknown asks tried) begins).recount
                          (by omega) (by omega)
                      obtain ⟨waits, r⟩ := r
                      cases r with
                      | none => exact .callFails unknown asks tried told
                      | some out =>
                          dsimp only
                          split
                          · next env' matched =>
                              have adds := right.adds matched
                              exact (rightE.body true d n rest env').next
                                (fun m' s' r later => (Evaluates.call unknown asks tried told adds
                                  later).recount (by omega) (by omega)) fun m' s' begins =>
                                    (Begun.goes (.returned unknown asks tried told adds)
                                      begins).recount (by omega) (by omega)
                          · exact (Begun.goes (.callee unknown asks tried) told.begun).recount
                              (by omega) (by omega)
              · exact .begins
  | disj l r rest =>
      refine (rightE.body c d n (l.append rest) env).next (fun m s res told => ?_) fun m s begins =>
        (Begun.alternatives (n' := 0) begins .begins).recount (by omega) rfl
      obtain ⟨passed, waits, result⟩ := res
      cases result with
      | some env' =>
          dsimp only
          split
          · next enough => exact .left told (enough.imp_right fun more => more.resolve_right nofun)
          · next more =>
              obtain ⟨notPassed, notFirst⟩ := not_or.mp more
              obtain rfl : passed = false := by simpa using notPassed
              obtain rfl : d = .only := by
                cases d with
                | only => rfl
                | first => exact absurd (.inl rfl) notFirst
              rw [Bool.not_true, Bool.and_false]
              refine (rightE.body false .only n (r.append rest) env).refute
                (fun m' s' other b refuted ok => ?_)
                (fun m' s' other found => (Begun.alternatives told.begun found.begun).recount
                  (by omega) rfl)
                fun m' s' begins => (Begun.alternatives told.begun begins).recount (by omega) rfl
              obtain ⟨passed', waits', result'⟩ := other
              cases result' with
              | some env'' => cases ok
              | none =>
                  obtain rfl := Option.some.inj ok
                  exact (Evaluates.onlyLeft told refuted).recount (by omega) rfl
      | none =>
          cases passed with
          | true => exact .leftCuts told
          | false =>
              exact (rightE.body c d n (r.append rest) env).add (fun m' s' res later =>
                (Evaluates.right told later).recount (by omega) (by omega)) fun m' s' begins =>
                  (Begun.goes (.right told) begins).recount (by omega) (by omega)
  | ifThen t y rest =>
      refine (rightE.body c .first n t env).next (fun m s res told => ?_) fun m s begins =>
        (Begun.goes .ifThenTest begins).recount (by omega) (by omega)
      obtain ⟨inner, waits, result⟩ := res
      cases result with
      | none => exact .ifThenFails told
      | some env' =>
          exact (rightE.body c d n (y.append rest) env').add (fun m' s' res later =>
            (Evaluates.ifThen told later).recount (by omega) (by omega)) fun m' s' begins =>
              (Begun.goes (.ifThen told) begins).recount (by omega) (by omega)
  | ifThenElse t y e rest =>
      refine (rightE.body c .first n t env).next (fun m s res told => ?_) fun m s begins =>
        (Begun.goes .test begins).recount (by omega) (by omega)
      obtain ⟨inner, waits, result⟩ := res
      cases result with
      | none =>
          exact (rightE.body c d n (e.append rest) env).add (fun m' s' res later =>
            (Evaluates.elseBranch told later).recount (by omega) (by omega)) fun m' s' begins =>
              (Begun.goes (.elseBranch told) begins).recount (by omega) (by omega)
      | some env' =>
          exact (rightE.body c d n (y.append rest) env').add (fun m' s' res later =>
            (Evaluates.thenBranch told later).recount (by omega) (by omega)) fun m' s' begins =>
              (Begun.goes (.thenBranch told) begins).recount (by omega) (by omega)
  | softIfThenElse t y e rest =>
      refine (rightE.body c ((y.append rest).demand d) n t env).next (fun m s res told => ?_)
        fun m s begins => (Begun.goes .softTest begins).recount (by omega) (by omega)
      obtain ⟨inner, waits, result⟩ := res
      cases result with
      | none =>
          exact (rightE.body c d n (e.append rest) env).add (fun m' s' res later =>
            (Evaluates.softElseBranch told later).recount (by omega) (by omega)) fun m' s' begins =>
              (Begun.goes (.softElseBranch told) begins).recount (by omega) (by omega)
      | some env' =>
          exact (rightE.body c d n (y.append rest) env').next (fun m' s' res later =>
            (Evaluates.softThenBranch told later).recount (by omega) (by omega)) fun m' s' begins =>
              (Begun.goes (.softThenBranch told) begins).recount (by omega) (by omega)

theorem evaluateClauses_right (right : I.Right V R) (rightE : E.Right V R tries) (c : Bool)
    (d : Demand) (rules : List (Rule L (Text L Rel Op))) (as : List (Option (L.Tmpl k))) :
    (evaluateClauses I .careful E c d rules as).Right
      (fun m s r => Evaluates V Set.univ R tries c m s r.1
        (.clauses d rules (patternOf V as) (r.2.map (overParts V))))
      (fun m s => Begun V Set.univ R tries c m s (.clauses rules (patternOf V as))) := by
  cases rules with
  | nil => exact .noClause
  | cons rule rules =>
      simp only [evaluateClauses]
      cases entered : I.enter as rule.params fun _ => none with
      | none => exact .begins
      | some result =>
          cases result with
          | none =>
              have misses := right.misses entered
              exact (rightE.clauses c d rules as).add (fun m s r told => .misses misses told)
                fun m s begins => (Begun.goes (.misses misses) begins).recount (by omega) (by omega)
          | some env =>
              have enters := right.enters entered
              refine (rightE.body c d rule.slots rule.body env).next (fun m s res told => ?_)
                fun m s begins =>
                  (Begun.clause (n' := 0) enters begins .begins).recount (by omega) rfl
              obtain ⟨passed, waits, result⟩ := res
              cases result with
              | none =>
                  cases passed with
                  | true => exact .clauseCuts enters told
                  | false =>
                      exact (rightE.clauses c d rules as).add (fun m' s' r later =>
                        (Evaluates.nextClause enters told later).recount (by omega) (by omega))
                          fun m' s' begins =>
                            (Begun.goes (.nextClause enters told) begins).recount (by omega)
                              (by omega)
              | some env' =>
                  dsimp only
                  split
                  · exact (Begun.clause (n' := 0) enters told.begun .begins).recount (by omega) rfl
                  · next out built =>
                      have yields := right.yields built
                      split
                      · next enough =>
                          exact .returns enters told
                            (enough.imp_right fun more => more.resolve_right nofun) yields
                      · next more =>
                          obtain ⟨notPassed, notFirst⟩ := not_or.mp more
                          obtain rfl : passed = false := by simpa using notPassed
                          obtain rfl : d = .only := by
                            cases d with
                            | only => rfl
                            | first => exact absurd (.inl rfl) notFirst
                          rw [Bool.not_true, Bool.and_false]
                          refine (rightE.clauses false .only rules as).refute
                            (fun m' s' other b refuted ok => ?_)
                            (fun m' s' other found =>
                              (Begun.clause enters told.begun found.begun).recount (by omega) rfl)
                            fun m' s' begins =>
                              (Begun.clause enters told.begun begins).recount (by omega) rfl
                          obtain ⟨waits', other⟩ := other
                          cases other with
                          | some out' => cases ok
                          | none =>
                              obtain rfl := Option.some.inj ok
                              exact (Evaluates.returnsOnly enters told yields refuted).recount
                                (by omega) rfl

/-- **Every report of the evaluator is right**, for every program and every call, at every depth.
What it finds out is an evaluation of the call, with the work that it says and at least the steps of
the search that it says. If it declines or is interrupted, an evaluation has got as far as it says.
The clauses that `index` gives are such as may be tried. -/
theorem evaluator_right (right : I.Right V R) (any : ∀ n, Fin n → V.Value)
    (indexed : index.Gives V tries) (fuel : ℕ) :
    (evaluator I .careful index fuel).Right V R tries := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ _ => .begins, fun _ _ _ _ => .begins⟩
  | succ fuel ih =>
      exact ⟨evaluateBody_right right any indexed ih, evaluateClauses_right right ih⟩

end Right

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.interrupted_work
#print axioms ISOProlog.ClausesWithControl.Insight.Right.perform
#print axioms ISOProlog.ClausesWithControl.inspect_right
#print axioms ISOProlog.ClausesWithControl.evaluator_right

end Axioms
