module

public import Mettapedia.Machines.StructuresWithPlaces
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EntriesOfCalls

/-!
# Last calls that fill places

`CallsAsFunctions` says when a call can be evaluated as a function. A clause like

    e([X|Xs], S) :- ( X > 0 -> S = [X|Ys] ; S = Ys ), e(Xs, Ys).

ends with a call, and what this call returns goes only into structures of the results of the clause.
Then nothing is left to be done after the call but to make these structures, and they may as well be
made before, with a place for each result of the call. So the call is a jump: the evaluation needs no
return address and no frame, and runs in a loop, with its results in place
(`Machines.StructuresWithPlaces`).

## The idea

**An equation `S = [X|Ys]` in which nothing is known of `Ys` decides nothing, and need not decide
anything.** What is known afterwards is which values the variables may have together (`Knowledge`), and
that is what was known, and the equation. So such an equation is evaluated by the rule that there was
(`Performs.unify`); there is exactly one condition, that it may hold whatever the unknown parts are
(`performs_unify_iff`). When the call has returned, `Ys` has a value, and with it `S`.

An evaluation that has come to its last call is a derivation with one premise open (`Leads`). What the
call returns or that it fails goes into this premise. So the value of the clause is a function `K` of the
values of the arguments of the call (`MadeOf`), and the value of a loop is the composition of such
functions.

## What is proved

* `performs_unify_iff`, `Performs.unify_made`: when an equation holds although not all of it is known. An
  equation `S = t` holds if nothing is known of `S`, and `S` does not occur in `t`.
* `Asks.given`, `Adds.swap`, **`Evaluates.equation_last`**: the equation may be made before the call or
  after it. The evaluation finds out the same with the same work.
* `Leads.evaluates`, `Leads.fails`: whatever the remaining goals come to, the whole body comes to.
* **`Turns.evaluates`, `Turns.fails`**: one turn. If the next call returns, the clauses return the values
  that `K` makes of its values; if it fails, they fail. `Loops.evaluates`, `Loops.fails`: any number of
  turns. The evaluation that is spoken of is the one with calls that return, so what is proved of its
  results holds for the loop: that the search finds the same, and that nobody can tell.
* **`LoopsInPlace.returns`**: when the last call has returned, what the loop has written is read as the
  values that this evaluation finds for the outputs, and each place was written once.
* **What a compiler has to look at** (`Knowledge.seen`): it knows of each variable a value, a place, or a
  structure around places. `Layout.equation`, `Layout.computed`: an equation or a primitive writes at the
  place of its variable. `Layout.asks`: the last call can be made if its inputs are known and its outputs
  have places, no two the same one. `Layout.madeOf`, `builds_heads`: the structures of the head around
  these places are what the jump has to write. `patternStructure_fill`: for terms of first order they can
  be read off the text of the clause.

## What is assumed

A clause has to be the last one that can answer when its last call is made: a cut was passed, or the
later clauses are refuted (`Turns.jump`, `Turns.jumpOnly`). Otherwise the call is not a jump, since
somebody has to come back if it fails. This holds also if only the first answer is asked for.

Each result of the call stands at most at one place in the results of the clause (`Once`).

## What is not covered

Clauses that do anything else with what the call returns: to look at it, to compare two results, or to
compute with it (`fib/2`). They have other goals than equations after the call, and make no turn; such a
clause needs a return. That one may stop between two turns is treated on its own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.StructuresWithPlaces (Making Structure Once Run Reads)
open Search.Commitment

/-! ## Equations with unknown parts -/

section Equations

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {R : Errors Term Store Rel Op ε}
  {tries : ClausesTried Rel Ω V} {k : ℕ}

/-- **What is known after something was found that may be so whatever the unknown parts are**: what was
known before, and `E`. -/
def Knowledge.given {Value : Type} (env : Knowledge Ω Value k) (D : Set Ω)
    (E : Ω → (Fin k → Value) → Prop)
    (possible : ∀ ω ∈ D, ∀ f, Fits env ω f → ∃ f', Fits env ω f' ∧ E ω f') :
    Knowledge Ω Value k where
  holds ω f := Fits env ω f ∧ (ω ∈ D → E ω f)
  possible ω f := by
    obtain ⟨f₁, fits⟩ := env.possible ω f
    by_cases inside : ω ∈ D
    · obtain ⟨f', fits', holds⟩ := possible ω inside f₁ fits
      exact ⟨f', fits', fun _ => holds⟩
    · exact ⟨f₁, fits, fun member => absurd member inside⟩

variable {env env' : Knowledge Ω V.Value k}

theorem Adds.given {E : Ω → (Fin k → V.Value) → Prop}
    {possible : ∀ ω ∈ D, ∀ f, Fits env ω f → ∃ f', Fits env ω f' ∧ E ω f'} :
    Adds V D env E (env.given D E possible) := fun _ inside _ =>
  ⟨fun both => ⟨both.1, both.2 inside⟩, fun both => ⟨both.1, fun _ => both.2⟩⟩

/-- **When an equation holds.** It need not be decided by what is known. It is enough that it may hold,
whatever the unknown parts are; and this is needed. -/
theorem performs_unify_iff {l r : L.Tmpl k} :
    (∃ env', Performs V D R env (.unify l r) (some env')) ↔
      ∀ ω ∈ D, ∀ f, Fits env ω f → ∃ f', Fits env ω f' ∧ V.inst l f' = V.inst r f' := by
  constructor
  · rintro ⟨env', performs⟩ ω inside f -
    cases performs with
    | unify adds =>
        obtain ⟨f', fits⟩ := env'.possible ω f
        exact ⟨f', (adds ω inside f').mp fits⟩
  · exact fun possible => ⟨_, .unify (.given (possible := possible))⟩

/-- **A variable of which nothing is known**: it may have any value, whatever the others have. -/
def Knowledge.Unbound {Value : Type} (env : Knowledge Ω Value k) (i : Fin k) : Prop :=
  ∀ ω f x, Fits env ω f → Fits env ω (Function.update f i x)

theorem unbound_of {Value : Type} {values : Fin k → Option (Ω → Value)} {i : Fin k}
    (unknown : values i = none) : (Knowledge.of values).Unbound i := by
  intro ω f x fits
  refine fits_of.mpr fun j y same => ?_
  have other : j ≠ i := fun is => by
    rw [is, unknown] at same
    cases same
  rw [Function.update_of_ne other]
  exact fits_of.mp fits j y same

variable (V) in
/-- **The variable `i` does not occur in the template `t`**: the value of `t` does not depend on it. -/
def Avoids (t : L.Tmpl k) (i : Fin k) : Prop :=
  ∀ f x, V.inst t (Function.update f i x) = V.inst t f

section Made

variable {l r : L.Tmpl k} {i : Fin k}

theorem Knowledge.Unbound.possible (unbound : env.Unbound i) (left : ∀ f, V.inst l f = f i)
    (avoids : Avoids V r i) : ∀ ω ∈ D, ∀ f, Fits env ω f →
      ∃ f', Fits env ω f' ∧ V.inst l f' = V.inst r f' := fun ω _ f fits =>
  ⟨Function.update f i (V.inst r f), unbound ω f _ fits, by
    rw [left, avoids, Function.update_self]⟩

/-- **`S = t`, where nothing is known of `S`**, and `S` does not occur in `t`. Of the variables of `t`
nothing need be known either. The equation holds, and is remembered: as soon as the variables of `t`
have values, `S` has one. -/
theorem Performs.unify_made (unbound : env.Unbound i) (left : ∀ f, V.inst l f = f i)
    (avoids : Avoids V r i) : Performs V D R env (.unify l r)
      (some (env.given D (fun _ f => V.inst l f = V.inst r f) (unbound.possible left avoids))) :=
  .unify .given

/-- **A call in which `S` does not occur is made in the same way** before the equation `S = t` and after
it. So `t` may have the outputs of the call in it. -/
theorem Asks.given {ts : List (L.Tmpl k)} {as : Pattern Ω V.Value} (asks : Asks V D env ts as)
    (unbound : env.Unbound i) (left : ∀ f, V.inst l f = f i) (avoids : Avoids V r i)
    (apart : ∀ t ∈ ts, Avoids V t i)
    (adds : Adds V D env (fun _ f => V.inst l f = V.inst r f) env') : Asks V D env' ts as := by
  intro ω inside values
  rw [← asks ω inside values]
  constructor
  · rintro ⟨f, fits, same⟩
    exact ⟨f, ((adds ω inside f).mp fits).1, same⟩
  · rintro ⟨f, fits, rfl⟩
    refine ⟨Function.update f i (V.inst r f), (adds ω inside _).mpr ⟨unbound ω f _ fits, ?_⟩,
      List.map_congr_left fun t member => apart t member f _⟩
    beta_reduce
    rw [left, avoids, Function.update_self]

end Made

/-- The counts, written in another way. -/
theorem Evaluates.counted {c b : Bool} {m n m' n' : ℕ} {claim : Claim Rel Ω V}
    (eval : Evaluates V D R tries c m n b claim) (work : m' = m) (steps : n' = n) :
    Evaluates V D R tries c m' n' b claim := by
  subst work steps
  exact eval

/-- **In the end the same is known**, whichever of two things is found out first. -/
theorem Adds.swap {E E' : Ω → (Fin k → V.Value) → Prop} {env₁ env₂ env₃ : Knowledge Ω V.Value k}
    (first : Adds V D env E env₁) (then_ : Adds V D env₁ E' env₃) (other : Adds V D env E' env₂) :
    Adds V D env₂ E env₃ := fun ω inside f => by
  rw [then_ ω inside f, first ω inside f, other ω inside f]
  exact and_right_comm

/-- **An equation after a call may as well be made before it**, if nothing is known of its variable `S`,
and `S` occurs neither in the call nor in the other side. So a clause that calls and then makes a
structure around the result has the same value as the one that makes the structure first. -/
theorem Evaluates.equation_last {l r : L.Tmpl k} {i : Fin k} {rel : Rel} {args : List (L.Tmpl k)}
    {rest : Text L Rel Op k} (unbound : env.Unbound i) (left : ∀ f, V.inst l f = f i)
    (avoids : Avoids V r i) (apart : ∀ t ∈ args, Avoids V t i) (asked : rest.demand .only = .only)
    {c b passed : Bool} {m n : ℕ}
    (eval : Evaluates V D R tries c m n b
      (.body .only (.atom (.op (.unify l r)) (.atom (.call rel args) rest)) env passed (some env'))) :
    Evaluates V D R tries c m n b
      (.body .only (.atom (.call rel args) (.atom (.op (.unify l r)) rest)) env passed
        (some env')) := by
  cases eval with
  | goal performs eval =>
      cases performs with
      | unify adds =>
          cases eval with
          | @call m₁ m₂ n₁ n₂ _ b₁ b₂ _ _ env₂ _ _ _ as rules out _ _ known asks tried callee returned
              after =>
              rw [asked] at callee
              have asks' : Asks V D env args as := by
                intro ω inside values
                constructor
                · rintro ⟨f, fits, rfl⟩
                  refine (asks ω inside _).mp ⟨Function.update f i (V.inst r f),
                    (adds ω inside _).mpr ⟨unbound ω f _ fits, ?_⟩,
                      List.map_congr_left fun t member => apart t member f _⟩
                  beta_reduce
                  rw [left, avoids, Function.update_self]
                · intro meets
                  obtain ⟨f, fits, same⟩ := (asks ω inside values).mpr meets
                  exact ⟨f, ((adds ω inside f).mp fits).1, same⟩
              have possible : ∀ ω ∈ D, ∀ f, Fits env ω f → ∃ f', Fits env ω f' ∧
                  valuesAt V args f' = out.map fun x => x ω := fun ω inside f _ => by
                obtain ⟨f', fits⟩ := env₂.possible ω f
                obtain ⟨before, same⟩ := (returned ω inside f').mp fits
                exact ⟨f', ((adds ω inside f').mp before).1, same⟩
              exact (Evaluates.call known asks' tried callee (.given (possible := possible))
                (.goal (.unify (adds.swap returned .given)) after)).counted (by omega) (by omega)

end Equations

/-! ## The goals before a last call -/

section Leads

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (D : Set Ω) (R : Errors Term Store Rel Op ε)
  (tries : ClausesTried Rel Ω V)

/-- **The goals `text` of a clause come to its goals `text'`**, where `env'` is known: what lies between
has been evaluated, and the rest is still to come. This is an evaluation of `text` with one premise open,
that for `text'`.

There are `m` units of work behind it, and at least `n` steps of the search. `passed`: a cut of the clause
was passed. `b`: the search leaves something waiting. All alternatives that are left have been refuted,
also if only the first answer is asked for: nobody has to come back when the rest fails. -/
inductive Leads (d : Demand) {k : ℕ} (text' : Text L Rel Op k) (env' : Knowledge Ω V.Value k) :
    ℕ → ℕ → Bool → Text L Rel Op k → Knowledge Ω V.Value k → Bool → Prop
  | here : Leads d text' env' 0 0 false text' env' false
  | cut {m n : ℕ} {b : Bool} {rest : Text L Rel Op k} {env : Knowledge Ω V.Value k}
      {passed : Bool} : Leads d text' env' m n b rest env passed →
        Leads d text' env' (m + 1) (n + 1) b (.cut rest) env true
  | goal {m n : ℕ} {b : Bool} {goal : Local (L.Tmpl k) Op} {rest : Text L Rel Op k}
      {env env₁ : Knowledge Ω V.Value k} {passed : Bool} :
      Performs V D R env goal (some env₁) → Leads d text' env' m n b rest env₁ passed →
        Leads d text' env' (m + 1) (n + 1) b (.atom (.op goal) rest) env passed
  | call {m m' n n' : ℕ} {b b' : Bool} {rel : Rel} {args : List (L.Tmpl k)}
      {rest : Text L Rel Op k} {env env₁ : Knowledge Ω V.Value k} {as : Pattern Ω V.Value}
      {rules : List (Rule L (Text L Rel Op))} {out : List (Ω → V.Value)} {passed : Bool} :
      R.unknown rel = none → Asks V D env args as → tries.now rel as rules →
        Evaluates V D R tries true m n b (.clauses (rest.demand d) rules as (some out)) →
          Adds V D env (fun ω f => valuesAt V args f = out.map fun x => x ω) env₁ →
            Leads d text' env' m' n' b' rest env₁ passed →
              Leads d text' env' (m + m' + 1) (n + n' + 1) (b' || (!passed && b))
                (.atom (.call rel args) rest) env passed
  | leftCuts {m n : ℕ} {b : Bool} {l r rest : Text L Rel Op k} {env : Knowledge Ω V.Value k} :
      Leads d text' env' m n b (l.append rest) env true →
        Leads d text' env' (m + 1) (n + 1) b (.disj l r rest) env true
  | onlyLeft {m m' n n' : ℕ} {b b' : Bool} {l r rest : Text L Rel Op k}
      {env : Knowledge Ω V.Value k} {passed : Bool} :
      Leads d text' env' m n b (l.append rest) env false →
        Evaluates V D R tries false m' n' b' (.body d (r.append rest) env passed none) →
          Leads d text' env' (m + m' + 1) (n + 1) true (.disj l r rest) env passed
  | right {m m' n n' : ℕ} {b b' : Bool} {l r rest : Text L Rel Op k}
      {env : Knowledge Ω V.Value k} {passed : Bool} :
      Evaluates V D R tries true m n b (.body d (l.append rest) env false none) →
        Leads d text' env' m' n' b' (r.append rest) env passed →
          Leads d text' env' (m + m' + 1) (n + n' + 1) b' (.disj l r rest) env passed
  | ifThen {m m' n n' : ℕ} {b b' : Bool} {test yes rest : Text L Rel Op k}
      {env env₁ : Knowledge Ω V.Value k} {inner passed : Bool} :
      Evaluates V D R tries true m n b (.body .first test env inner (some env₁)) →
        Leads d text' env' m' n' b' (yes.append rest) env₁ passed →
          Leads d text' env' (m + m' + 1) (n + n' + 2) b' (.ifThen test yes rest) env passed
  | thenBranch {m m' n n' : ℕ} {b b' : Bool} {test yes no rest : Text L Rel Op k}
      {env env₁ : Knowledge Ω V.Value k} {inner passed : Bool} :
      Evaluates V D R tries true m n b (.body .first test env inner (some env₁)) →
        Leads d text' env' m' n' b' (yes.append rest) env₁ passed →
          Leads d text' env' (m + m' + 1) (n + n' + 2) b' (.ifThenElse test yes no rest) env passed
  | elseBranch {m m' n n' : ℕ} {b b' : Bool} {d' : Demand} {test yes no rest : Text L Rel Op k}
      {env : Knowledge Ω V.Value k} {inner passed : Bool} :
      Evaluates V D R tries true m n b (.body d' test env inner none) →
        Leads d text' env' m' n' b' (no.append rest) env passed →
          Leads d text' env' (m + m' + 1) (n + n' + 1) b' (.ifThenElse test yes no rest) env passed
  | softThenBranch {m m' n n' : ℕ} {b b' : Bool} {test yes no rest : Text L Rel Op k}
      {env env₁ : Knowledge Ω V.Value k} {inner passed : Bool} :
      Evaluates V D R tries true m n b
          (.body ((yes.append rest).demand d) test env inner (some env₁)) →
        Leads d text' env' m' n' b' (yes.append rest) env₁ passed →
          Leads d text' env' (m + m' + 1) (n + n' + 2) (b' || (!passed && b))
            (.softIfThenElse test yes no rest) env passed
  | softElseBranch {m m' n n' : ℕ} {b b' : Bool} {d' : Demand} {test yes no rest : Text L Rel Op k}
      {env : Knowledge Ω V.Value k} {inner passed : Bool} :
      Evaluates V D R tries true m n b (.body d' test env inner none) →
        Leads d text' env' m' n' b' (no.append rest) env passed →
          Leads d text' env' (m + m' + 1) (n + n' + 1) b' (.softIfThenElse test yes no rest) env passed

variable {V D R tries} {c b b₁ : Bool} {m n m₁ n₁ k : ℕ} {claim : Claim Rel Ω V}

/-- What was found out without entering a clause for a call is found out as well where this is
allowed. -/
theorem Evaluates.more (eval : Evaluates V D R tries c m n b claim) :
    Evaluates V D R tries true m n b claim := by
  induction eval with
  | done => exact .done
  | fail => exact .fail
  | cut _ ih => exact .cut ih
  | goal did _ ih => exact .goal did ih
  | goalFails did => exact .goalFails did
  | call known asks tried callee adds after _ _ => exact .call known asks tried callee adds after
  | callFails known asks tried callee _ => exact .callFails known asks tried callee
  | callRefuted looks deep refuted => exact .callRefuted looks deep refuted
  | left _ why ih => exact .left ih why
  | onlyLeft _ refuted ih _ => exact .onlyLeft ih refuted
  | leftCuts _ ih => exact .leftCuts ih
  | right _ _ ih ih' => exact .right ih ih'
  | ifThen _ _ ih ih' => exact .ifThen ih ih'
  | ifThenFails _ ih => exact .ifThenFails ih
  | thenBranch _ _ ih ih' => exact .thenBranch ih ih'
  | elseBranch _ _ ih ih' => exact .elseBranch ih ih'
  | softThenBranch _ _ ih ih' => exact .softThenBranch ih ih'
  | softElseBranch _ _ ih ih' => exact .softElseBranch ih ih'
  | noClause => exact .noClause
  | misses none_ _ ih => exact .misses none_ ih
  | nextClause enters _ _ ih ih' => exact .nextClause enters ih ih'
  | clauseCuts enters _ ih => exact .clauseCuts enters ih
  | returns enters _ why yields ih => exact .returns enters ih why yields
  | returnsOnly enters _ yields refuted ih _ => exact .returnsOnly enters ih yields refuted

variable {d : Demand} {text' text : Text L Rel Op k} {env' env env₂ : Knowledge Ω V.Value k}
  {passed : Bool}

/-- **If the remaining goals succeed, all of them do**, and what is known then is known at the end. If the
only answer is asked for, the marks of the two parts add up. -/
theorem Leads.evaluates (leads : Leads V D R tries d text' env' m n b text env passed)
    (tail : Evaluates V D R tries true m₁ n₁ b₁ (.body d text' env' false (some env₂))) :
    ∃ m₂ b₂ p₂, m₂ ≤ m + m₁ ∧ (d = .only → b₂ = (b₁ || b) ∧ p₂ = passed) ∧
      Evaluates V D R tries true m₂ (n + n₁) b₂ (.body d text env p₂ (some env₂)) := by
  induction leads with
  | here =>
      exact ⟨m₁, b₁, false, by omega, fun _ => ⟨(Bool.or_false _).symm, rfl⟩,
        tail.counted rfl (by omega)⟩
  | cut _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨m₂ + 1, b₂, true, by omega, fun only_ => ⟨(marks only_).1, rfl⟩,
        eval.cut.counted rfl (by omega)⟩
  | goal did _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨m₂ + 1, b₂, p₂, by omega, marks, (eval.goal did).counted rfl (by omega)⟩
  | call known asks tried callee adds _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      refine ⟨_, _, p₂, ?_, fun only_ => ?_,
        (Evaluates.call known asks tried callee adds eval).counted rfl (by omega)⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := marks only_
        exact ⟨Bool.or_assoc .., rfl⟩
  | leftCuts _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      refine ⟨m₂ + 1, b₂, p₂, by omega, marks, (eval.left ?_).counted rfl (by omega)⟩
      cases d with
      | only => exact .inl (marks rfl).2
      | first => exact .inr rfl
  | onlyLeft _ refuted ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      cases d with
      | only =>
          obtain ⟨-, rfl⟩ := marks rfl
          exact ⟨_, true, _, by omega, fun _ => ⟨(Bool.or_true _).symm, rfl⟩,
            (eval.onlyLeft refuted).counted rfl (by omega)⟩
      | first =>
          exact ⟨m₂ + 1, b₂, p₂, by omega, nofun, (eval.left (.inr rfl)).counted rfl (by omega)⟩
  | right failed _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨_, b₂, p₂, by omega, marks, (failed.right eval).counted rfl (by omega)⟩
  | ifThen test _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨_, b₂, p₂, by omega, marks, (test.ifThen eval).counted rfl (by omega)⟩
  | thenBranch test _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨_, b₂, p₂, by omega, marks, (test.thenBranch eval).counted rfl (by omega)⟩
  | elseBranch test _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨_, b₂, p₂, by omega, marks, (test.elseBranch eval).counted rfl (by omega)⟩
  | softThenBranch test _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      refine ⟨_, _, p₂, ?_, fun only_ => ?_, (test.softThenBranch eval).counted rfl (by omega)⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := marks only_
        exact ⟨Bool.or_assoc .., rfl⟩
  | softElseBranch test _ ih =>
      obtain ⟨m₂, b₂, p₂, le, marks, eval⟩ := ih
      exact ⟨_, b₂, p₂, by omega, marks, (test.softElseBranch eval).counted rfl (by omega)⟩

/-- **If the remaining goals fail, all of them do.** -/
theorem Leads.fails (leads : Leads V D R tries d text' env' m n b text env passed)
    (tail : Evaluates V D R tries true m₁ n₁ b₁ (.body d text' env' false none)) :
    ∃ n₂ b₂, n + n₁ ≤ n₂ ∧
      Evaluates V D R tries true (m + m₁) n₂ b₂ (.body d text env passed none) := by
  induction leads with
  | here => exact ⟨n₁, b₁, by omega, tail.counted (by omega) rfl⟩
  | cut _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨n₂ + 1, b₂, by omega, eval.cut.counted (by omega) rfl⟩
  | goal did _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨n₂ + 1, b₂, by omega, (eval.goal did).counted (by omega) rfl⟩
  | call known asks tried callee adds _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (Evaluates.call known asks tried callee adds eval).counted (by omega) rfl⟩
  | leftCuts _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨n₂ + 1, false, by omega, eval.leftCuts.counted (by omega) rfl⟩
  | onlyLeft _ refuted ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (eval.right refuted.more).counted (by omega) rfl⟩
  | right failed _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (failed.right eval).counted (by omega) rfl⟩
  | ifThen test _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (test.ifThen eval).counted (by omega) rfl⟩
  | thenBranch test _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (test.thenBranch eval).counted (by omega) rfl⟩
  | elseBranch test _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (test.elseBranch eval).counted (by omega) rfl⟩
  | softThenBranch test _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (test.softThenBranch eval).counted (by omega) rfl⟩
  | softElseBranch test _ ih =>
      obtain ⟨n₂, b₂, le, eval⟩ := ih
      exact ⟨_, _, by omega, (test.softElseBranch eval).counted (by omega) rfl⟩

/-- No value is taken back on the way. -/
theorem Leads.agrees (any : ∀ k, Fin k → V.Value)
    (leads : Leads V D R tries d text' env' m n b text env passed) :
    ∀ ω ∈ D, ∀ f, Fits env' ω f → Fits env ω f := by
  induction leads with
  | here => exact fun _ _ _ fits => fits
  | cut _ ih => exact ih
  | goal did _ ih => exact fun ω inside f fits => did.agrees ω inside f (ih ω inside f fits)
  | call _ _ _ _ adds _ ih =>
      exact fun ω inside f fits => ((adds ω inside f).mp (ih ω inside f fits)).1
  | leftCuts _ ih => exact ih
  | onlyLeft _ _ ih => exact ih
  | right _ _ ih => exact ih
  | ifThen test _ ih | thenBranch test _ ih | softThenBranch test _ ih =>
      exact fun ω inside f fits => test.agrees any _ rfl ω inside f (ih ω inside f fits)
  | elseBranch _ _ ih => exact ih
  | softElseBranch _ _ ih => exact ih

end Leads

/-! ## One turn of the loop, and several -/

section Turns

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (D : Set Ω) (R : Errors Term Store Rel Op ε)
  (tries : ClausesTried Rel Ω V)

variable {V} in
/-- **The arguments of the call are made of those of the next one**: if these have the values `l`, the
templates `params` of the head have the values `K ω l`. -/
def MadeOf {k : ℕ} (D : Set Ω) (env : Knowledge Ω V.Value k) (params args : List (L.Tmpl k))
    (K : Ω → List V.Value → List V.Value) : Prop :=
  ∀ ω ∈ D, ∀ f, Fits env ω f → valuesAt V params f = K ω (valuesAt V args f)

/-- **A turn of the loop.** The clauses `rules`, tried in this order for a call that is made as `as` says,
come to the last call of one of them, of `rel` as `as'` says. The values of the arguments are what `K`
makes of the values of the arguments of this last call.

The clause is the last that can answer: a cut was passed (`jump`), or the later clauses are refuted
(`jumpOnly`). -/
inductive Turns (d : Demand) (rel : Rel) (as' : Pattern Ω V.Value) :
    ℕ → ℕ → Bool → List (Rule L (Text L Rel Op)) → Pattern Ω V.Value →
      (Ω → List V.Value → List V.Value) → Prop
  | misses {m n : ℕ} {b : Bool} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {K : Ω → List V.Value → List V.Value} :
      Misses V D as rule.params → Turns d rel as' m n b rules as K →
        Turns d rel as' (m + 1) n b (rule :: rules) as K
  | nextClause {m m' n n' : ℕ} {b b' : Bool} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {K : Ω → List V.Value → List V.Value} {env : Knowledge Ω V.Value rule.slots} :
      Enters V D as rule.params env →
        Evaluates V D R tries true m n b (.body d rule.body env false none) →
          Turns d rel as' m' n' b' rules as K →
            Turns d rel as' (m + m' + 1) (n + n') b' (rule :: rules) as K
  | jump {m n : ℕ} {b : Bool} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {K : Ω → List V.Value → List V.Value} {env env' : Knowledge Ω V.Value rule.slots}
      {args : List (L.Tmpl rule.slots)} :
      Enters V D as rule.params env →
        Leads V D R tries d (.atom (.call rel args) .nil) env' m n b rule.body env true →
          Asks V D env' args as' → MadeOf D env' rule.params args K →
            Turns d rel as' (m + 1) n b (rule :: rules) as K
  | jumpOnly {m m' n n' : ℕ} {b b' : Bool} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {K : Ω → List V.Value → List V.Value} {env env' : Knowledge Ω V.Value rule.slots}
      {args : List (L.Tmpl rule.slots)} :
      Enters V D as rule.params env →
        Leads V D R tries d (.atom (.call rel args) .nil) env' m n b rule.body env false →
          Evaluates V D R tries false m' n' b' (.clauses d rules as none) →
            Asks V D env' args as' → MadeOf D env' rule.params args K →
              Turns d rel as' (m + m' + 1) n (b || !rules.isEmpty) (rule :: rules) as K

/-- **The loop.** From a call that was made as `as₀` says, with the clauses `rules₀`, several turns have
come to a call that is made as `as` says, with the clauses `rules`. The values of the arguments of the
first are what `K` makes of those of the last. -/
inductive Loops (d : Demand) (rules₀ : List (Rule L (Text L Rel Op))) (as₀ : Pattern Ω V.Value) :
    ℕ → ℕ → Bool → List (Rule L (Text L Rel Op)) → Pattern Ω V.Value →
      (Ω → List V.Value → List V.Value) → Prop
  | start : Loops d rules₀ as₀ 0 0 false rules₀ as₀ fun _ l => l
  | turn {m m' n n' : ℕ} {b b' : Bool} {rules rules' : List (Rule L (Text L Rel Op))}
      {as as' : Pattern Ω V.Value} {K K' : Ω → List V.Value → List V.Value} {rel : Rel} :
      Loops d rules₀ as₀ m n b rules as K → Turns V D R tries d rel as' m' n' b' rules as K' →
        R.unknown rel = none → tries.now rel as' rules' →
          Loops d rules₀ as₀ (m + m' + 2) (n + n' + 1) (b || b') rules' as' fun ω l => K ω (K' ω l)

variable {V D R tries} {d : Demand} {rel : Rel} {as as' as₀ : Pattern Ω V.Value} {m n m₁ n₁ : ℕ}
  {b b₁ : Bool} {rules rules' rules₀ : List (Rule L (Text L Rel Op))}
  {K : Ω → List V.Value → List V.Value} {out' : List (Ω → V.Value)}

/-- Values that depend on the unknown parts, all of the same number, are a list of functions of these
parts. -/
theorem exists_values (any : V.Value) {values : Ω → List V.Value} {N : ℕ}
    (length : ∀ ω ∈ D, (values ω).length = N) :
    ∃ out : List (Ω → V.Value), ∀ ω ∈ D, (out.map fun x => x ω) = values ω := by
  refine ⟨(List.range N).map fun i ω => (values ω).getD i any, fun ω inside => ?_⟩
  refine List.ext_getElem (by simp [length ω inside]) fun i here there => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem there]

section LastCall

variable {k : ℕ} {env : Knowledge Ω V.Value k} {args : List (L.Tmpl k)}

/-- The last call returns. -/
theorem Evaluates.last_call (any : ∀ k, Fin k → V.Value) (known : R.unknown rel = none)
    (asks : Asks V D env args as') (tried : tries.now rel as' rules')
    (callee : Evaluates V D R tries true m₁ n₁ b₁ (.clauses d rules' as' (some out'))) :
    ∃ env', Adds V D env (fun ω f => valuesAt V args f = out'.map fun x => x ω) env' ∧
      Evaluates V D R tries true (m₁ + 2) (n₁ + 1) b₁
        (.body d (.atom (.call rel args) .nil) env false (some env')) := by
  have possible : ∀ ω ∈ D, ∀ f, Fits env ω f → ∃ f', Fits env ω f' ∧
      valuesAt V args f' = out'.map fun x => x ω := fun ω inside _ _ =>
    (asks ω inside _).mpr (callee.agrees any out' rfl ω inside)
  exact ⟨_, .given (possible := possible), .call known asks tried callee .given .done⟩

/-- What the head has then. -/
theorem MadeOf.yields {env' : Knowledge Ω V.Value k} {params : List (L.Tmpl k)}
    (made : MadeOf D env params args K)
    (adds : Adds V D env (fun ω f => valuesAt V args f = out'.map fun x => x ω) env')
    {out : List (Ω → V.Value)}
    (same : ∀ ω ∈ D, (out.map fun x => x ω) = K ω (out'.map fun x => x ω)) :
    Yields V D env' params out := fun ω inside f fits => by
  obtain ⟨fits, values⟩ := (adds ω inside f).mp fits
  rw [made ω inside f fits, values, same ω inside]

end LastCall

/-- The inputs of the call come back as they were, whatever the next call does. -/
theorem Turns.meets (any : ∀ k, Fin k → V.Value) (turn : Turns V D R tries d rel as' m n b rules as K) :
    ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l) := by
  have clause : ∀ {k : ℕ} {as : Pattern Ω V.Value} {params args : List (L.Tmpl k)}
      {env env' : Knowledge Ω V.Value k} {K : Ω → List V.Value → List V.Value},
      Enters V D as params env → (∀ ω ∈ D, ∀ f, Fits env' ω f → Fits env ω f) →
        Asks V D env' args as' → MadeOf D env' params args K →
          ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l) := by
    intro k as params args env env' K enters agrees asks made ω inside l meets
    obtain ⟨f, fits, rfl⟩ := (asks ω inside l).mpr meets
    rw [← made ω inside f fits]
    exact (enters ω inside f).mp (agrees ω inside f fits)
  induction turn with
  | misses _ _ ih => exact ih
  | nextClause _ _ _ ih => exact ih
  | jump enters leads asks made => exact clause enters (leads.agrees any) asks made
  | jumpOnly enters leads _ asks made => exact clause enters (leads.agrees any) asks made

/-- **If the next call returns, the clauses return** the values that `K` makes of its values. The
evaluation that finds this out is the one in which the last call is a call like any other. -/
theorem Turns.evaluates (any : ∀ k, Fin k → V.Value)
    (turn : Turns V D R tries d rel as' m n b rules as K) (known : R.unknown rel = none)
    (tried : tries.now rel as' rules')
    (callee : Evaluates V D R tries true m₁ n₁ b₁ (.clauses d rules' as' (some out'))) :
    ∃ out, (∀ ω ∈ D, (out.map fun x => x ω) = K ω (out'.map fun x => x ω)) ∧
      ∃ m₂ b₂, m₂ ≤ m + m₁ + 2 ∧ (d = .only → b₂ = (b₁ || b)) ∧
        Evaluates V D R tries true m₂ (n + n₁ + 1) b₂ (.clauses d rules as (some out)) := by
  have values : ∀ {k : ℕ} {params args : List (L.Tmpl k)} {env' : Knowledge Ω V.Value k}
      {K : Ω → List V.Value → List V.Value}, Asks V D env' args as' → MadeOf D env' params args K →
        ∃ out : List (Ω → V.Value),
          ∀ ω ∈ D, (out.map fun x => x ω) = K ω (out'.map fun x => x ω) := by
    intro k params args env' K asks made
    refine exists_values (any 1 0) (N := params.length) fun ω inside => ?_
    obtain ⟨f, fits, same⟩ := (asks ω inside _).mpr (callee.agrees any out' rfl ω inside)
    rw [← same, ← made ω inside f fits]
    exact List.length_map _
  induction turn with
  | misses none_ _ ih =>
      obtain ⟨out, same, m₂, b₂, le, marks, eval⟩ := ih
      exact ⟨out, same, m₂ + 1, b₂, by omega, marks, eval.misses none_⟩
  | nextClause enters failed _ ih =>
      obtain ⟨out, same, m₂, b₂, le, marks, eval⟩ := ih
      exact ⟨out, same, _, b₂, by omega, marks,
        (Evaluates.nextClause enters failed eval).counted rfl (by omega)⟩
  | jump enters leads asks made =>
      obtain ⟨out, same⟩ := values asks made
      obtain ⟨env₂, adds, tail⟩ := Evaluates.last_call any known asks tried callee
      obtain ⟨m₂, b₂, p₂, le, marks, body⟩ := leads.evaluates tail
      refine ⟨out, same, m₂ + 1, b₂, by omega, fun only_ => (marks only_).1,
        (Evaluates.returns enters body ?_ (made.yields adds same)).counted rfl (by omega)⟩
      cases d with
      | only => exact .inl (marks rfl).2
      | first => exact .inr rfl
  | jumpOnly enters leads refuted asks made =>
      obtain ⟨out, same⟩ := values asks made
      obtain ⟨env₂, adds, tail⟩ := Evaluates.last_call any known asks tried callee
      obtain ⟨m₂, b₂, p₂, le, marks, body⟩ := leads.evaluates tail
      cases d with
      | only =>
          obtain ⟨rfl, rfl⟩ := marks rfl
          exact ⟨out, same, _, _, by omega, fun _ => Bool.or_assoc ..,
            (Evaluates.returnsOnly enters body (made.yields adds same) refuted).counted rfl
              (by omega)⟩
      | first =>
          exact ⟨out, same, m₂ + 1, b₂, by omega, nofun, (Evaluates.returns enters body (.inr rfl)
            (made.yields adds same)).counted rfl (by omega)⟩

/-- **If the next call fails, the clauses fail.** Nobody has to come back. -/
theorem Turns.fails (turn : Turns V D R tries d rel as' m n b rules as K)
    (known : R.unknown rel = none) (tried : tries.now rel as' rules')
    (callee : Evaluates V D R tries true m₁ n₁ b₁ (.clauses d rules' as' none)) :
    ∃ m₂ n₂ b₂, m₂ ≤ m + m₁ + 1 ∧ n + n₁ + 1 ≤ n₂ ∧
      Evaluates V D R tries true m₂ n₂ b₂ (.clauses d rules as none) := by
  induction turn with
  | misses none_ _ ih =>
      obtain ⟨m₂, n₂, b₂, le, enough, eval⟩ := ih
      exact ⟨m₂ + 1, n₂, b₂, by omega, enough, eval.misses none_⟩
  | nextClause enters failed _ ih =>
      obtain ⟨m₂, n₂, b₂, le, enough, eval⟩ := ih
      exact ⟨_, _, b₂, by omega, by omega, .nextClause enters failed eval⟩
  | jump enters leads asks made =>
      obtain ⟨n₂, b₂, le, body⟩ := leads.fails (.callFails known asks tried callee)
      exact ⟨_, n₂, false, by omega, by omega, .clauseCuts enters body⟩
  | jumpOnly enters leads refuted asks made =>
      obtain ⟨n₂, b₂, le, body⟩ := leads.fails (.callFails known asks tried callee)
      exact ⟨_, _, _, by omega, by omega, .nextClause enters body refuted.more⟩

/-- **If the call to which a loop has come returns, the first call returns** the values that `K` makes of
its values. -/
theorem Loops.evaluates (any : ∀ k, Fin k → V.Value)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K)
    (callee : Evaluates V D R tries true m₁ n₁ b₁ (.clauses d rules as (some out'))) :
    ∃ out, (∀ ω ∈ D, (out.map fun x => x ω) = K ω (out'.map fun x => x ω)) ∧
      ∃ m₂ b₂, m₂ ≤ m + m₁ ∧ (d = .only → b₂ = (b₁ || b)) ∧
        Evaluates V D R tries true m₂ (n + n₁) b₂ (.clauses d rules₀ as₀ (some out)) := by
  induction loops generalizing m₁ n₁ b₁ out' with
  | start =>
      exact ⟨out', fun _ _ => rfl, m₁, b₁, by omega, fun _ => (Bool.or_false _).symm,
        callee.counted rfl (by omega)⟩
  | turn _ turn known tried ih =>
      obtain ⟨out₁, same₁, m₂, b₂, le, marks, eval⟩ := turn.evaluates any known tried callee
      obtain ⟨out, same, m₃, b₃, le', marks', eval'⟩ := ih eval
      refine ⟨out, fun ω inside => ?_, m₃, b₃, by omega, fun only_ => ?_,
        eval'.counted rfl (by omega)⟩
      · rw [same ω inside, same₁ ω inside]
      · rw [marks' only_, marks only_, Bool.or_assoc]
        exact congrArg _ (Bool.or_comm _ _)

/-- **If the call to which a loop has come fails, the first call fails.** -/
theorem Loops.fails (loops : Loops V D R tries d rules₀ as₀ m n b rules as K)
    (callee : Evaluates V D R tries true m₁ n₁ b₁ (.clauses d rules as none)) :
    ∃ m₂ n₂ b₂, m₂ ≤ m + m₁ ∧ n + n₁ ≤ n₂ ∧
      Evaluates V D R tries true m₂ n₂ b₂ (.clauses d rules₀ as₀ none) := by
  induction loops generalizing m₁ n₁ b₁ with
  | start => exact ⟨m₁, n₁, b₁, by omega, by omega, callee⟩
  | turn _ turn known tried ih =>
      obtain ⟨m₂, n₂, b₂, le, enough, eval⟩ := turn.fails known tried callee
      obtain ⟨m₃, n₃, b₃, le', enough', eval'⟩ := ih eval
      exact ⟨m₃, n₃, b₃, by omega, by omega, eval'⟩

theorem Loops.meets (any : ∀ k, Fin k → V.Value)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K) :
    ∀ ω ∈ D, ∀ l, Meets as ω l → Meets as₀ ω (K ω l) := by
  induction loops with
  | start => exact fun _ _ _ meets => meets
  | turn _ turn _ _ ih => exact fun ω inside l meets => ih ω inside _ (turn.meets any ω inside l meets)

end Turns

/-! ## The results in place -/

section InPlace

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (D : Set Ω) (R : Errors Term Store Rel Op ε)
  (tries : ClausesTried Rel Ω V) (M : Making.{0, 0} V.Value)

variable {V M} in
/-- **The outputs of a call are structures around those of the next one**, if the unknown parts are `ω`:
`made` has one structure for each output of a call that is made as `as` says, with places for the outputs
of the next call, which is made as `as'` says. -/
def Builds (as as' : Pattern Ω V.Value) (K : Ω → List V.Value → List V.Value) (ω : Ω) {p p' : ℕ}
    (made : Fin p → Structure M (Fin p')) : Prop :=
  ∀ l, Meets as' ω l → ∀ y : Fin p' → V.Value, outputsOf as' l = List.ofFn y →
    outputsOf as (K ω l) = List.ofFn fun j => (made j).fill y

/-- **The loop with its results in place**, for the unknown parts `ω`. It makes the structures in each
turn before it goes on; `run` is what the machine does with them (`Machines.StructuresWithPlaces`). -/
inductive LoopsInPlace (d : Demand) (rules₀ : List (Rule L (Text L Rel Op))) (as₀ : Pattern Ω V.Value)
    (ω : Ω) {p₀ : ℕ} : ℕ → ℕ → Bool → List (Rule L (Text L Rel Op)) → Pattern Ω V.Value →
      (Ω → List V.Value → List V.Value) → {p : ℕ} → Run M p₀ p → Prop
  | start : LoopsInPlace d rules₀ as₀ ω 0 0 false rules₀ as₀ (fun _ l => l) .start
  | turn {m m' n n' : ℕ} {b b' : Bool} {rules rules' : List (Rule L (Text L Rel Op))}
      {as as' : Pattern Ω V.Value} {K K' : Ω → List V.Value → List V.Value} {rel : Rel} {p p' : ℕ}
      {run : Run M p₀ p} {made : Fin p → Structure M (Fin p')} :
      LoopsInPlace d rules₀ as₀ ω m n b rules as K run →
        Turns V D R tries d rel as' m' n' b' rules as K' → R.unknown rel = none →
          tries.now rel as' rules' → Builds as as' K' ω made → Once made →
            LoopsInPlace d rules₀ as₀ ω (m + m' + 2) (n + n' + 1) (b || b') rules' as'
              (fun ω l => K ω (K' ω l)) (run.jump made)

variable {V D R tries M} {d : Demand} {rules₀ rules : List (Rule L (Text L Rel Op))}
  {as₀ as : Pattern Ω V.Value} {ω : Ω} {p₀ p m n m₁ n₁ : ℕ} {b b₁ : Bool}
  {K : Ω → List V.Value → List V.Value} {run : Run M p₀ p} {out : List (Ω → V.Value)}

theorem LoopsInPlace.loops
    (loops : LoopsInPlace V D R tries M d rules₀ as₀ ω m n b rules as K run) :
    Loops V D R tries d rules₀ as₀ m n b rules as K := by
  induction loops with
  | start => exact .start
  | turn _ turn known tried _ _ ih => exact .turn ih turn known tried

theorem LoopsInPlace.once
    (loops : LoopsInPlace V D R tries M d rules₀ as₀ ω m n b rules as K run) : run.Once := by
  induction loops with
  | start => exact .start
  | turn _ _ _ _ _ once ih => exact .jump ih once

/-- **What the run has made so far are the outputs of the first call**, around those of the call to which
it has come. -/
theorem LoopsInPlace.builds (any : ∀ k, Fin k → V.Value) (inside : ω ∈ D)
    (loops : LoopsInPlace V D R tries M d rules₀ as₀ ω m n b rules as K run) :
    ∀ l, Meets as ω l → ∀ y : Fin p → V.Value, outputsOf as l = List.ofFn y →
      outputsOf as₀ (K ω l) = List.ofFn (run.value y) := by
  induction loops with
  | start => exact fun _ _ _ same => same
  | turn _ turn _ _ builds _ ih =>
      exact fun l meets y same =>
        ih _ (turn.meets any ω inside l meets) _ (builds l meets y same)

/-- **When the call to which the loop has come returns, the results stand in their places.** `y` are the
outputs that this call returns. They are written at the places that the loop has for them. Then what is
read at the place of each output of the first call is the value that the evaluation with calls that return
finds for it; nothing else can be read there; and no place was written twice.

If the call fails, the first call fails (`Loops.fails`), and what was written is of no use to anybody: it
lies in the results of the first call, of which nobody knows yet (`Run.elsewhere`). -/
theorem LoopsInPlace.returns (any : ∀ k, Fin k → V.Value) (inside : ω ∈ D)
    (loops : LoopsInPlace V D R tries M d rules₀ as₀ ω m n b rules as K run)
    (callee : Evaluates V D R tries true m₁ n₁ b₁ (.clauses d rules as (some out)))
    {y : Fin p → V.Value} (results : outputsOf as (out.map fun x => x ω) = List.ofFn y) :
    ∃ out₀, (∃ m₂ b₂, m₂ ≤ m + m₁ ∧ (d = .only → b₂ = (b₁ || b)) ∧
        Evaluates V D R tries true m₂ (n + n₁) b₂ (.clauses d rules₀ as₀ (some out₀))) ∧
      outputsOf as₀ (out₀.map fun x => x ω) = List.ofFn (run.value y) ∧
        (∀ (j : Fin p₀) x, Reads (run.site.finish y).written [j.val] x ↔ x = run.value y j) ∧
          ((run.site.finish y).written.map Prod.fst).Nodup := by
  obtain ⟨out₀, same, found⟩ := loops.loops.evaluates any callee
  have meets : Meets as ω (out.map fun x => x ω) := callee.agrees any out rfl ω inside
  refine ⟨out₀, found, ?_, fun j x => Run.returns loops.once y, Run.finished_once loops.once y⟩
  rw [same ω inside]
  exact loops.builds any inside _ meets y results

end InPlace

/-! ## What a compiler knows of the variables -/

section Layouts

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (M : Making.{0, 0} V.Value)

/-- **Templates are structures.** `of t sees` is the structure that the template `t` is, if `sees` gives a
structure for each of its variables. For terms of first order this is `patternStructure`. -/
structure Layout : Type 1 where
  of : {k : ℕ} → {P : Type} → L.Tmpl k → (Fin k → Structure M P) → Structure M P
  fill_of : ∀ {k : ℕ} {P : Type} (t : L.Tmpl k) (sees : Fin k → Structure M P) (y : P → V.Value),
    (of t sees).fill y = V.inst t fun i => (sees i).fill y

/-- **What a compiler knows of the variables of a clause**: each of them is a structure with open places.
So it has a value, or a place, or is made of others that have places; and it has a value as soon as the
places are filled. This may depend on the unknown parts `ω`. A variable of which nothing is known may have
itself as the name of its place. -/
def Knowledge.seen {Value : Type} {M : Making.{0, 0} Value} {k : ℕ} {P : Type} (any : Value)
    (sees : Ω → Fin k → Structure M P) : Knowledge Ω Value k where
  holds ω f := ∃ y : P → Value, f = fun i => (sees ω i).fill y
  possible _ _ := ⟨_, fun _ => any, rfl⟩

variable {V M} {D : Set Ω} {R : Errors Term Store Rel Op ε} (lay : Layout V M) {any : V.Value}
  {k p p' : ℕ} {P : Type} {sees : Ω → Fin k → Structure M P} {as as' : Pattern Ω V.Value}
  {params args : List (L.Tmpl k)}

/-- **A call enters a clause.** Each variable of which nothing is known has a place of its own, and the
others have the value that the head gives them. -/
theorem enters_seen {sees : Ω → Fin k → Structure M (Fin k)}
    (fits : ∀ ω ∈ D, ∀ y, Meets as ω (valuesAt V params fun i => (sees ω i).fill y))
    (only : ∀ ω ∈ D, ∀ f, Meets as ω (valuesAt V params f) → ∀ i, f i = (sees ω i).fill f) :
    Enters V D as params (.seen any sees) := fun ω inside f => by
  constructor
  · rintro ⟨y, rfl⟩
    exact fits ω inside y
  · exact fun meets => ⟨f, funext (only ω inside f meets)⟩

/-- **Nothing is known of a variable that has a place which no other variable has in it.** So an equation
for it may stand after the call as well as before it (`Evaluates.equation_last`). -/
theorem unbound_seen {i : Fin k} {q : P} (place : ∀ ω, sees ω i = .place q)
    (only : ∀ ω j, j ≠ i → ∀ e ∈ (sees ω j).opens, e.2 ≠ q) :
    (Knowledge.seen any sees).Unbound i := by
  classical
  rintro ω _ x ⟨y, rfl⟩
  refine ⟨Function.update y q x, funext fun j => ?_⟩
  by_cases same : j = i
  · subst same
    rw [Function.update_self, place]
    exact (Function.update_self q x y).symm
  · rw [Function.update_of_ne same]
    exact Structure.fill_congr fun e member =>
      (Function.update_of_ne (only ω j same e member) x y).symm

/-- The structure `t` in place of `q`. -/
def putAt {Value : Type} {M : Making.{0, 0} Value} {P : Type} [DecidableEq P] (q : P)
    (t : Structure M P) (q' : P) : Structure M P :=
  if q' = q then t else .place q'

/-- **What was found out of a place is written there**: that it has the value of the structure `t`, in
which this place is not open. From then on every variable that has the place in it has `t` there. -/
theorem Adds.put [DecidableEq P] {q : P} {t : Ω → Structure M P} {E : Ω → (Fin k → V.Value) → Prop}
    (new : ∀ ω ∈ D, ∀ e ∈ (t ω).opens, e.2 ≠ q)
    (means : ∀ ω ∈ D, ∀ y : P → V.Value, E ω (fun i => (sees ω i).fill y) ↔ y q = (t ω).fill y) :
    Adds V D (.seen any sees) E (.seen any fun ω i => (sees ω i).into (putAt q (t ω))) := by
  intro ω inside f
  have filled : ∀ y : P → V.Value, (fun q' => (putAt q (t ω) q').fill y) =
      Function.update y q ((t ω).fill y) := fun y => funext fun q' => by
    by_cases same : q' = q
    · subst same
      simp only [putAt, ite_true, Function.update_self]
    · simp only [putAt, same, ite_false, Structure.fill, ne_eq, not_false_eq_true,
        Function.update_of_ne]
  constructor
  · rintro ⟨y, rfl⟩
    simp only [Structure.fill_into, filled]
    refine ⟨⟨_, rfl⟩, (means ω inside _).mpr ?_⟩
    rw [Function.update_self]
    exact Structure.fill_congr fun e member => (Function.update_of_ne (new ω inside e member) _ _).symm
  · rintro ⟨⟨y, rfl⟩, same⟩
    refine ⟨y, funext fun i => ?_⟩
    rw [Structure.fill_into, filled, ← (means ω inside y).mp same, Function.update_eq_self]

/-- **`S = t` writes `t` at the place of `S`.** `S` is a variable that has a place `q`, and `q` is not open
in `t`; other places may be. -/
theorem Layout.equation [DecidableEq P] {l r : L.Tmpl k} {q : P}
    (place : ∀ ω ∈ D, lay.of l (sees ω) = .place q)
    (new : ∀ ω ∈ D, ∀ e ∈ (lay.of r (sees ω)).opens, e.2 ≠ q) :
    Performs V D R (.seen any sees) (.unify l r)
      (some (.seen any fun ω i => (sees ω i).into (putAt q (lay.of r (sees ω))))) := by
  refine .unify (.put new fun ω inside y => ?_)
  rw [← lay.fill_of, ← lay.fill_of, place ω inside]
  rfl

/-- **A primitive writes its value** at the place of its result. -/
theorem Layout.computed [DecidableEq P] {op : Op} {ts : List (L.Tmpl k)} {result : L.Tmpl k} {q : P}
    {g : List V.Value → V.Value} {x : Ω → V.Value}
    (computes : Computes V R op (Possible V D (Knowledge.seen any sees).leeway ts) g)
    (place : ∀ ω ∈ D, lay.of result (sees ω) = .place q)
    (value : ∀ ω ∈ D, ∀ y, g (valuesAt V ts fun i => (sees ω i).fill y) = x ω) :
    Performs V D R (.seen any sees) (.prim op ts result)
      (some (.seen any fun ω i => (sees ω i).into (putAt q (.value (x ω))))) := by
  refine .value computes (.put (fun _ _ _ member => (List.not_mem_nil member).elim)
    fun ω inside y => ?_)
  rw [value ω inside y, ← lay.fill_of, place ω inside]
  rfl

/-- What the outputs `l` of the next call give. -/
def outputAt (any : V.Value) (as' : Pattern Ω V.Value) (l : List V.Value) (j : Fin p') : V.Value :=
  (outputsOf as' l).getD j.val any

theorem outputAt_ofFn {l : List V.Value} {y : Fin p' → V.Value} (same : outputsOf as' l = List.ofFn y) :
    outputAt any as' l = y := funext fun j => by
  rw [outputAt, same, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-- The values of the arguments of a call, if `heads` are the structures of the head around the outputs of
the next call. -/
def valuesFrom (any : V.Value) (as' : Pattern Ω V.Value) (heads : Ω → List (Structure M (Fin p')))
    (ω : Ω) (l : List V.Value) : List V.Value :=
  (heads ω).map (·.fill (outputAt any as' l))

section LastCall

variable {places : Fin p' → P}

theorem Layout.values (ω : Ω) (y : P → V.Value) (ts : List (L.Tmpl k)) :
    valuesAt V ts (fun i => (sees ω i).fill y) = (ts.map fun t => lay.of t (sees ω)).map (·.fill y) := by
  rw [List.map_map]
  exact List.map_congr_left fun t _ => (lay.fill_of t (sees ω) y).symm

theorem Layout.outputs {ω : Ω}
    (outputs : outputsOf as' (args.map fun t => lay.of t (sees ω)) =
      List.ofFn fun j => .place (places j)) (y : P → V.Value) :
    outputsOf as' (valuesAt V args fun i => (sees ω i).fill y) = List.ofFn fun j => y (places j) := by
  rw [lay.values, outputsOf_map, outputs, List.map_ofFn]
  rfl

/-- **The next call can be made**, if its inputs are known, and its outputs have open places, no two the
same one. -/
theorem Layout.asks (injective : Function.Injective places)
    (inputs : ∀ ω ∈ D, ∀ y, Meets as' ω (valuesAt V args fun i => (sees ω i).fill y))
    (outputs : ∀ ω ∈ D, outputsOf as' (args.map fun t => lay.of t (sees ω)) =
      List.ofFn fun j => .place (places j)) : Asks V D (.seen any sees) args as' := by
  intro ω inside l
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact inputs ω inside y
  · intro meets
    have before := inputs ω inside fun _ => any
    have lengths : (outputsOf as' l).length = p' := by
      have same := outputsOf_length as' (l := l) (l' := valuesAt V args fun i =>
        (sees ω i).fill fun _ => any) (meets.length_eq.symm.trans before.length_eq)
      rw [same, lay.outputs (outputs ω inside), List.length_ofFn]
    refine ⟨_, ⟨Function.extend places (outputAt any as' l) fun _ => any, rfl⟩,
      ((inputs ω inside _).eq_iff meets).mpr ?_⟩
    rw [lay.outputs (outputs ω inside)]
    simp only [injective.extend_apply]
    refine List.ext_getElem (by rw [List.length_ofFn, lengths]) fun j here there => ?_
    rw [List.getElem_ofFn, outputAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem there]
    rfl

/-- **What the head has**, if its templates are the structures `heads` around the outputs of the next
call. -/
theorem Layout.madeOf {heads : Ω → List (Structure M (Fin p'))}
    (outputs : ∀ ω ∈ D, outputsOf as' (args.map fun t => lay.of t (sees ω)) =
      List.ofFn fun j => .place (places j))
    (head : ∀ ω ∈ D, (params.map fun t => lay.of t (sees ω)) =
      (heads ω).map (·.into fun j => .place (places j))) :
    MadeOf D (.seen any sees) params args (valuesFrom any as' heads) := by
  rintro ω inside _ ⟨y, rfl⟩
  rw [valuesFrom, outputAt_ofFn (lay.outputs (outputs ω inside) y), lay.values, head ω inside,
    List.map_map]
  exact List.map_congr_left fun t _ => t.fill_into _ y

/-- **What has to be written** for this jump: the structures for the outputs of the call. -/
theorem builds_heads {heads : Ω → List (Structure M (Fin p'))} {ω : Ω} {made : Fin p → Structure M (Fin p')}
    (results : outputsOf as (heads ω) = List.ofFn made) :
    Builds as as' (valuesFrom any as' heads) ω made := by
  intro l _ y same
  rw [valuesFrom, outputAt_ofFn same, outputsOf_map, results, List.map_ofFn]
  rfl

end LastCall

end Layouts

/-! ## Terms of first order -/

section Patterns

open Mettapedia.Logic.LP hiding Atom
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram

universe r

variable {σ : LPSignature.{0, 0, r, 0}} {P Slot : Type}

/-- **Terms of first order are made of function symbols.** -/
def termMaking (σ : LPSignature.{0, 0, r, 0}) : Making (Term σ) where
  Shape := σ.functionSymbols
  parts := σ.functionArity
  make f ts := .app f ts

/-- **The structure that a template is.** `sees` says of each variable of the clause what is known of it:
that it has a value, that it is an output of the last call, or that it is made of others. So the
structures of a jump can be read off the text of the clause. -/
def patternStructure (sees : Slot → Structure (termMaking σ) P) :
    HeadPattern σ Slot → Structure (termMaking σ) P
  | .var i => sees i
  | .const c => .value (.const c)
  | .app f ts => .made f fun i => patternStructure sees (ts i)

theorem patternStructure_fill (sees : Slot → Structure (termMaking σ) P) (y : P → Term σ)
    (t : HeadPattern σ Slot) :
    (patternStructure sees t).fill y = instantiate (fun i => (sees i).fill y) t := by
  induction t with
  | var i => rfl
  | const c => rfl
  | app f ts ih => exact congrArg (Term.app (σ := σ) f) (funext fun i => ih i)

end Patterns

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.performs_unify_iff
#print axioms ISOProlog.ClausesWithControl.Performs.unify_made
#print axioms ISOProlog.ClausesWithControl.Asks.given
#print axioms ISOProlog.ClausesWithControl.Evaluates.equation_last
#print axioms ISOProlog.ClausesWithControl.Turns.evaluates
#print axioms ISOProlog.ClausesWithControl.Turns.fails
#print axioms ISOProlog.ClausesWithControl.Loops.evaluates
#print axioms ISOProlog.ClausesWithControl.Loops.fails
#print axioms ISOProlog.ClausesWithControl.LoopsInPlace.returns
#print axioms ISOProlog.ClausesWithControl.patternStructure_fill

end Axioms
