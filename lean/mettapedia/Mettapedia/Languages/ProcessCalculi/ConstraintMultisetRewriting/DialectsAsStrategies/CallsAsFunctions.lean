module

public import Mettapedia.GSLT.LanguageDef.TermValues
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesByReference
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.DecidedConditions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.WorthOfGoals

/-!
# Calls that are functions of what is known

A call whose inputs are known and whose outputs are unbound variables often has one answer or none,
and finds it without ever coming back to a goal that it has left. Then it is a function, and can be
run as one: values go in, values come out, and no store, no list of alternatives and no unbound
variable is needed in between. This module says when that is so, and proves that the search does the
same.

## The evaluation

`Evaluates` is that function, as a relation. It runs the clauses from the first to the last, each
body from left to right, and knows which values the variables may have together (`Knowledge`): of
some it knows the value, of others nothing, and of two unbound variables perhaps that they are one.

* It **declines** where what is known does not decide what happens: a test on a part that is not
  known, an equation between a variable and a term that is known only in part, a goal that raises an
  error, a call whose arguments are neither known nor plain unknown variables. To decline means that
  no rule applies. Then the general machine runs the call from its beginning. As the evaluation has
  changed nothing, this is always right.
* It is asked for the only answer, or for the first one (`Demand`). A goal before a cut, and the
  goal of a condition, of `\+` or of `once`, are asked for the first answer: what else they could
  answer is thrown away.
* If the only answer is asked for, and a clause returns without a cut, all later clauses have to
  fail, and this has to be seen **without entering a clause**. It is not enough to evaluate them now
  with their calls: what comes after the first answer runs before them, and may change the program.
  And the search may never come to them, while a call may take any time.
* **But a later clause may be refuted by a call in it that is only inspected** (`Refuted`): if each
  clause of the procedure that is called fails by its head, by its first goals, or by such a call
  again. This procedure must be one that nobody can change, and inspections go only so deep as was
  said before (`ClausesTried.lasting`, `ClausesTried.depth`). The arguments of the call may lie
  anywhere within what is known of them. That one of them is an unbound variable decides a test only
  if it may still become anything (`Leeway`): so not for an argument of which a part is known, and
  not for a variable that occurs twice in the call.
* **A value is a function of what is not known** (`Knowledge`): `Ω` are the possible values of all
  parts of the inputs that nobody has looked at. An evaluation is made once for all of them.
* An index may leave out clauses that the call does not match (`Sifts`).
* **The mark**: an evaluation leaves no alternatives; the search may leave some, that all fail when
  their turn comes. The mark says whether it does.

## What is proved

* `Evaluates.holds`, `Evaluates.comes`: what an evaluation finds out, the search finds out, from
  every state in which the call is made in this way, and it needs at least as many steps as the
  evaluation counts. If the only answer was asked for, nothing comes of what the search leaves
  waiting, whenever its turn comes, and the mark is true if anything waits. **If the evaluation tries
  exactly the clauses for which the search makes a branch, the mark is true only then.**
  This is about any search that does with the goals of the evaluation what Prolog does (`Does`).
  What other goals there are, and what they do, is left open.
* `Evaluates.only_answer`, `Evaluates.no_answer`, `Evaluates.first_answer`: at any moment of a
  search, whatever comes after the call and whatever else waits, the search goes on as if the call
  had been replaced by its value: the same answers in the same order and number, and the same end,
  also if it never ends.
* `Evaluates.along`: an evaluation that never looks at a part is the same for every value of this
  part.
* `Evaluates.work_le`: **an evaluation costs at most a constant number of units of work for each step
  that it saves**, and a constant once. The constant comes from what the clauses that are tried for one
  call can cost by their text (`rulesCost`): their heads, tests, unifications and control. The
  refutation of the clauses after the one that returns is part of this, with the calls in it
  (`callsCost`).

## What is assumed

* Unification is exact, and new variables are free (`TermValues`).
* The world of the search is given by the answers that were found (`World`). While the call runs,
  nothing is found, so the clauses are the same all the time.
* `Steady`: primitives and tests do not raise other errors later on. Later clauses are refuted once,
  for all moments at which the search might come back to them.

## What is not covered

Goals that wait for a variable: an output has to be a variable on which nothing waits. How the
values of the outputs get into the store at the end, instead of the store that the search has made,
is a matter of what the rest of the search can see of a store, and is treated on its own. So is an
evaluation that has not ended, or that declines: `UnfinishedEvaluations`.

A unit of work is one goal or one clause. To compare two known values, to match them with a head and
to build terms are parts of it. Their size is not counted: what is compared, the search compares as
well, but for the clauses that are refuted after the answer, which the search may never come to.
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

/-! ## What is known -/

section Knowledge

variable {Ω Value : Type}

/-- **What is known of the values of a clause's variables**: which values they may have together.
`ω : Ω` stands for all that is not known: a part of an input that was not looked at, the value that an
unbound variable will get. Something is always possible.

In the simplest form some variables have a value, as a function of `ω`, and nothing is known of the
others (`Knowledge.of`). Two variables may also be known to be the same, while neither has a value
(`Knowledge.same`). -/
structure Knowledge (Ω Value : Type) (k : ℕ) : Type where
  holds : Ω → (Fin k → Value) → Prop
  possible : ∀ ω, (Fin k → Value) → ∃ f, holds ω f

/-- **How a call is made**: the values of its inputs, and `none` for each output. -/
abbrev Pattern (Ω Value : Type) : Type := List (Option (Ω → Value))

/-- Values of the variables that agree with what is known. -/
def Fits {k : ℕ} (env : Knowledge Ω Value k) (ω : Ω) (f : Fin k → Value) : Prop := env.holds ω f

/-- **Some variables have a value**, and nothing is known of the others. -/
def Knowledge.of {k : ℕ} (values : Fin k → Option (Ω → Value)) : Knowledge Ω Value k where
  holds ω f := ∀ i x, values i = some x → f i = x ω
  possible ω f := ⟨fun i => (values i).elim (f i) fun x => x ω, fun i x same => by simp [same]⟩

theorem fits_of {k : ℕ} {values : Fin k → Option (Ω → Value)} {ω : Ω} {f : Fin k → Value} :
    Fits (.of values) ω f ↔ ∀ i x, values i = some x → f i = x ω := Iff.rfl

/-- **Two variables are the same.** What is found out of one of them later is found out of both. `free`:
nothing that was known before excludes this. -/
def Knowledge.same {k : ℕ} (env : Knowledge Ω Value k) (i j : Fin k)
    (free : ∀ ω f, Fits env ω f → ∃ f', Fits env ω f' ∧ f' i = f' j) : Knowledge Ω Value k where
  holds ω f := Fits env ω f ∧ f i = f j
  possible ω f :=
    let ⟨f₁, fits⟩ := env.possible ω f
    free ω f₁ fits

/-- A variable of which nothing is known may be the same as any other. -/
theorem Knowledge.free_of {k : ℕ} {values : Fin k → Option (Ω → Value)} {i : Fin k}
    (unknown : values i = none) (j : Fin k) (ω : Ω) (f : Fin k → Value)
    (fits : Fits (.of values) ω f) : ∃ f', Fits (.of values) ω f' ∧ f' i = f' j := by
  refine ⟨Function.update f i (f j), fits_of.mpr fun i' x same => ?_, ?_⟩
  · have other : i' ≠ i := fun is => by
      rw [is, unknown] at same
      cases same
    rw [Function.update_of_ne other]
    exact fits_of.mp fits i' x same
  · rw [Function.update_self]
    by_cases is : j = i
    · rw [is, Function.update_self]
    · rw [Function.update_of_ne is]

/-- **If one of two variables that are the same gets a value, both have it.** -/
theorem fits_same {k : ℕ} {values : Fin k → Option (Ω → Value)} {i j : Fin k}
    (unknownI : values i = none) (unknownJ : values j = none)
    {free : ∀ ω f, Fits (.of values) ω f → ∃ f', Fits (.of values) ω f' ∧ f' i = f' j}
    {x : Ω → Value} {ω : Ω} {f : Fin k → Value} :
    Fits (.of (Function.update (Function.update values i (some x)) j (some x))) ω f ↔
      Fits ((Knowledge.of values).same i j free) ω f ∧ f i = x ω := by
  constructor
  · intro fits
    have atJ : f j = x ω := fits_of.mp fits j x (Function.update_self ..)
    have atI : f i = x ω := by
      by_cases is : i = j
      · rw [is]
        exact atJ
      · exact fits_of.mp fits i x (by rw [Function.update_of_ne is, Function.update_self])
    refine And.intro (And.intro (fits_of.mpr fun i' y same => ?_) (atI.trans atJ.symm)) atI
    have notI : i' ≠ i := fun is => by
      rw [is, unknownI] at same
      cases same
    have notJ : i' ≠ j := fun is => by
      rw [is, unknownJ] at same
      cases same
    refine fits_of.mp fits i' y ?_
    rw [Function.update_of_ne notJ, Function.update_of_ne notI]
    exact same
  · rintro ⟨⟨fits, one⟩, atI⟩
    refine fits_of.mpr fun i' y same => ?_
    by_cases isJ : i' = j
    · subst isJ
      rw [Function.update_self] at same
      obtain rfl := Option.some.inj same
      exact one.symm.trans atI
    · rw [Function.update_of_ne isJ] at same
      by_cases isI : i' = i
      · subst isI
        rw [Function.update_self] at same
        obtain rfl := Option.some.inj same
        exact atI
      · rw [Function.update_of_ne isI] at same
        exact fits_of.mp fits i' y same

/-- Values of the arguments that agree with the inputs. An output may have any value, whatever the
other outputs have. -/
def Meets (as : Pattern Ω Value) (ω : Ω) (l : List Value) : Prop :=
  List.Forall₂ (fun a y => ∀ x, a = some x → y = x ω) as l

end Knowledge

section Conditions

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (D : Set Ω)

/-- The values of some templates, if the variables have the values `f`. -/
def valuesAt {k : ℕ} (ts : List (L.Tmpl k)) (f : Fin k → V.Value) : List V.Value :=
  ts.map fun t => V.inst t f

variable {V D}

variable (V D) in
/-- After the equation `E`, exactly `env'` is known: the same values are left. `D` are the `ω` that
are possible. -/
def Adds {k : ℕ} (env : Knowledge Ω V.Value k) (E : Ω → (Fin k → V.Value) → Prop)
    (env' : Knowledge Ω V.Value k) : Prop :=
  ∀ ω ∈ D, ∀ f, Fits env' ω f ↔ Fits env ω f ∧ E ω f

variable (V D) in
/-- What is known excludes the equation `E`, whatever the rest is. -/
def Excludes {k : ℕ} (env : Knowledge Ω V.Value k) (E : Ω → (Fin k → V.Value) → Prop) : Prop :=
  ∀ ω ∈ D, ∀ f, Fits env ω f → ¬ E ω f

variable (V D) in
/-- **A call with the arguments `ts` is made as `as` says**: each argument is known, or it may have
any value, whatever the others have. -/
def Asks {k : ℕ} (env : Knowledge Ω V.Value k) (ts : List (L.Tmpl k)) (as : Pattern Ω V.Value) :
    Prop :=
  ∀ ω ∈ D, ∀ l, (∃ f, Fits env ω f ∧ valuesAt V ts f = l) ↔ Meets as ω l

variable (V D) in
/-- **A call that is made as `as` says enters a clause with the head `ps`**, and then `env` is
known. -/
def Enters {k : ℕ} (as : Pattern Ω V.Value) (ps : List (L.Tmpl k)) (env : Knowledge Ω V.Value k) :
    Prop :=
  ∀ ω ∈ D, ∀ f, Fits env ω f ↔ Meets as ω (valuesAt V ps f)

variable (V D) in
/-- The call does not match the head, whatever the unknown parts are. -/
def Misses {k : ℕ} (as : Pattern Ω V.Value) (ps : List (L.Tmpl k)) : Prop :=
  ∀ ω ∈ D, ∀ f, ¬ Meets as ω (valuesAt V ps f)

variable (V D) in
/-- **The templates `ts` have the values `out`**: all of them are known. -/
def Yields {k : ℕ} (env : Knowledge Ω V.Value k) (ts : List (L.Tmpl k)) (out : List (Ω → V.Value)) :
    Prop :=
  ∀ ω ∈ D, ∀ f, Fits env ω f → valuesAt V ts f = out.map fun x => x ω

/-! ### What values may be, and what they may become -/

/-- **The leeway that some values have.** `K ω f f'`: with `ω` given, the values may be `f`; and if they
are, they may be `f'` as well, while all stays as it is that is fixed without being known. So
`K ω f f` says that `f` is possible.

An unbound variable that occurs nowhere else may become anything. An argument of which only a part
is fixed may not, and neither may a variable that occurs a second time. `I` are the values of the
variables of a clause, or those of the arguments of a call. -/
abbrev Leeway (Ω I : Type) : Type := Ω → I → I → Prop

/-- If exactly `env` is known, the rest may be anything. -/
def Knowledge.leeway {Value : Type} {k : ℕ} (env : Knowledge Ω Value k) :
    Leeway Ω (Fin k → Value) := fun ω f f' => Fits env ω f ∧ Fits env ω f'

variable (V D) in
/-- The values that some templates may have together: a set of values for each state of all that is
fixed without being known. -/
def Possible {k : ℕ} (K : Leeway Ω (Fin k → V.Value)) (ts : List (L.Tmpl k)) :
    Set (Set (List V.Value)) :=
  {A | ∃ ω ∈ D, ∃ f, K ω f f ∧ A = {l | ∃ f', K ω f f' ∧ valuesAt V ts f' = l}}

variable (D) in
/-- **After an equation that holds the values have the leeway `K'`**: what was possible and fulfils
the equation is still possible; and what the values may become then, they could become before, and it
fulfils the equation, too. -/
def Narrows {I : Type} (K : Leeway Ω I) (E : I → Prop) (K' : Leeway Ω I) : Prop :=
  ∀ ω ∈ D, ∀ f, K ω f f → E f → K' ω f f ∧ ∀ f', K' ω f f' → K ω f f' ∧ E f'

variable (V D) in
/-- **The arguments `ts` of a call have the leeway `P`**, if the variables have the leeway `K`. -/
def Passes {k : ℕ} (K : Leeway Ω (Fin k → V.Value)) (ts : List (L.Tmpl k))
    (P : Leeway Ω (List V.Value)) : Prop :=
  ∀ ω ∈ D, ∀ f, K ω f f → P ω (valuesAt V ts f) (valuesAt V ts f) ∧
    ∀ l, P ω (valuesAt V ts f) l → ∃ f', K ω f f' ∧ valuesAt V ts f' = l

variable (V D) in
/-- **The variables of a clause with the head `ps` have the leeway `K`**, if a call enters it whose
arguments have the leeway `P`. -/
def Receives {k : ℕ} (P : Leeway Ω (List V.Value)) (ps : List (L.Tmpl k))
    (K : Leeway Ω (Fin k → V.Value)) : Prop :=
  ∀ ω ∈ D, ∀ f, P ω (valuesAt V ps f) (valuesAt V ps f) → K ω f f ∧
    ∀ f', K ω f f' → P ω (valuesAt V ps f) (valuesAt V ps f')

/-- There is always such a leeway: the equation is remembered. -/
theorem Narrows.self {I : Type} (K : Leeway Ω I) (E : I → Prop) :
    Narrows D K E fun ω f f' => K ω f f' ∧ E f ∧ E f' :=
  fun _ _ _ possible holds => ⟨⟨possible, holds, holds⟩, fun _ next => ⟨next.1, next.2.2⟩⟩

/-- There is always such a leeway for a call. -/
theorem Passes.self {k : ℕ} (K : Leeway Ω (Fin k → V.Value)) (ts : List (L.Tmpl k)) :
    Passes V D K ts fun ω l l' => (∃ f, K ω f f ∧ valuesAt V ts f = l) ∧
      ∀ f, K ω f f → valuesAt V ts f = l → ∃ f', K ω f f' ∧ valuesAt V ts f' = l' :=
  fun _ _ f possible => ⟨⟨⟨f, possible, rfl⟩, fun f₁ possible₁ same => ⟨f₁, possible₁, same⟩⟩,
    fun _ next => next.2 f possible rfl⟩

/-- There is always such a leeway for the variables of a clause: the head is remembered. -/
theorem Receives.self {k : ℕ} (P : Leeway Ω (List V.Value)) (ps : List (L.Tmpl k)) :
    Receives V D P ps fun ω f f' => P ω (valuesAt V ps f) (valuesAt V ps f') :=
  fun _ _ _ possible => ⟨possible, fun _ next => next⟩

/-! ### Goals that enter no clause -/

variable (V) in
/-- **Terms of a store whose values together make up one of the sets `A`**, for each state of all that
is fixed without being known: their values lie in this set, and may be every one of it. -/
structure Among (A : Set (Set (List V.Value))) (args : List Term) (σ : Store) : Prop where
  good : V.Good σ
  known : ∀ a ∈ args, V.Knows σ a
  inside : ∀ v ∈ X.solutions σ, ∃ B ∈ A, args.map (V.value v) ∈ B ∧
    ∀ l ∈ B, ∃ v' ∈ X.solutions σ, args.map (V.value v') = l

variable (R : Errors Term Store Rel Op ε)

variable (V) in
/-- **A test that is decided by what is known**: on all terms whose values make up one of the sets
`A` it comes to `b`, and raises no error.

So a test whether an argument is an unbound variable is decided, if it may have every value: then it
is one. It is not decided for an argument that is only partly known: this may be such a variable or
not. -/
def Decides (op : Op) (A : Set (Set (List V.Value))) (b : Bool) : Prop :=
  ∀ args σ, Among V A args σ →
    R.test op args σ = none ∧ (S.test op args σ = some true ↔ b = true)

variable (V) in
/-- **A primitive whose value is a function of what is known**: on all terms whose values make up one
of the sets `A` it raises no error, and has this value. -/
def Computes (op : Op) (A : Set (Set (List V.Value))) (g : List V.Value → V.Value) : Prop :=
  ∀ args σ, Among V A args σ → R.prim op args σ = none ∧ ∃ r, S.prim op args σ = some r ∧
    V.Knows σ r ∧ ∀ v ∈ X.solutions σ, V.value v r = g (args.map (V.value v))

variable (V) in
/-- A primitive that has no value, and raises no error, on all terms whose values make up one of the
sets `A`. -/
def HasNoValue (op : Op) (A : Set (Set (List V.Value))) : Prop :=
  ∀ args σ, Among V A args σ → R.prim op args σ = none ∧ S.prim op args σ = none

variable (V D) in
/-- **What a goal that enters no clause comes to, when that depends on nothing unknown.** It
succeeds, and then exactly `some env'` is known; or it fails, `none`. If what is known does not
decide it, or if it may raise an error, there is no such result. -/
inductive Performs {k : ℕ} (env : Knowledge Ω V.Value k) :
    Local (L.Tmpl k) Op → Option (Knowledge Ω V.Value k) → Prop
  | unify {l r : L.Tmpl k} {env' : Knowledge Ω V.Value k} :
      Adds V D env (fun _ f => V.inst l f = V.inst r f) env' →
        Performs env (.unify l r) (some env')
  | clash {l r : L.Tmpl k} :
      Excludes V D env (fun _ f => V.inst l f = V.inst r f) → Performs env (.unify l r) none
  | holds {op : Op} {args : List (L.Tmpl k)} :
      Decides V R op (Possible V D env.leeway args) true →
        Performs env (.test op args) (some env)
  | fails {op : Op} {args : List (L.Tmpl k)} :
      Decides V R op (Possible V D env.leeway args) false → Performs env (.test op args) none
  | value {op : Op} {args : List (L.Tmpl k)} {result : L.Tmpl k} {g : List V.Value → V.Value}
      {env' : Knowledge Ω V.Value k} : Computes V R op (Possible V D env.leeway args) g →
        Adds V D env (fun _ f => V.inst result f = g (valuesAt V args f)) env' →
          Performs env (.prim op args result) (some env')
  | differs {op : Op} {args : List (L.Tmpl k)} {result : L.Tmpl k} {g : List V.Value → V.Value} :
      Computes V R op (Possible V D env.leeway args) g →
        Excludes V D env (fun _ f => V.inst result f = g (valuesAt V args f)) →
          Performs env (.prim op args result) none
  | noValue {op : Op} {args : List (L.Tmpl k)} {result : L.Tmpl k} :
      HasNoValue V R op (Possible V D env.leeway args) → Performs env (.prim op args result) none

/-- **An equation between two unbound variables holds**, and then the two are one. What is found out of
one of them later is found out of both. -/
theorem Performs.unify_unbound {k : ℕ} {env : Knowledge Ω V.Value k} {l r : L.Tmpl k} {i j : Fin k}
    (left : ∀ f, V.inst l f = f i) (right : ∀ f, V.inst r f = f j)
    (free : ∀ ω f, Fits env ω f → ∃ f', Fits env ω f' ∧ f' i = f' j) :
    Performs V D R env (.unify l r) (some (env.same i j free)) :=
  .unify fun ω _ f => by
    beta_reduce
    rw [left, right]
    exact Iff.rfl

end Conditions

/-! ## The evaluation of a call -/

/-- What is asked of a goal that comes before the goals `rest`. If a cut comes next, nobody asks for
a second answer. If nothing comes next, what is asked of the whole is asked of the goal. If another
goal comes next, that may fail, and the goal is asked again. -/
def Body.demand {A : Type} (d : Demand) : Body A → Demand
  | .nil => d
  | .cut _ => .first
  | _ => .only

section Evaluation

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X)

/-- **What an evaluation finds out.**

* `body d text env cut result`: with `env` known, the goals `text` of a clause come to `result`: all
  of them succeed, and then this is known; or they fail. `cut`: a cut of the clause was passed.
* `clauses d rules as result`: the clauses `rules`, tried in this order for a call that is made as
  `as` says, come to `result`: they return, and then the arguments have these values; or they all
  fail. -/
inductive Claim (Rel Ω : Type) {Term Store Op : Type} {L : TemplateLanguage Term}
    {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) : Type where
  | body {k : ℕ} (d : Demand) (text : Text L Rel Op k) (env : Knowledge Ω V.Value k) (cut : Bool)
      (result : Option (Knowledge Ω V.Value k))
  | clauses (d : Demand) (rules : List (Rule L (Text L Rel Op))) (as : Pattern Ω V.Value)
      (result : Option (List (Ω → V.Value)))

/-- **What an evaluation is asked**: what a body comes to if `env` is known, or what some clauses
come to for a call that is made as `as` says. -/
inductive Question (Rel Ω : Type) {Term Store Op : Type} {L : TemplateLanguage Term}
    {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) : Type where
  | body {k : ℕ} (text : Text L Rel Op k) (env : Knowledge Ω V.Value k)
  | clauses (rules : List (Rule L (Text L Rel Op))) (as : Pattern Ω V.Value)

/-- **Which clauses may be tried for a call.** `now rel as rules`: for a call of `rel` that is made as
`as` says, an evaluation may try `rules`. These are all clauses of the procedure, or those that an
index leaves (`Sifts`). If there are no such `rules`, the call is not evaluated. So a program may
have large tables that no evaluation enters, and a procedure may be evaluated for some patterns of
known arguments and not for others.

`lasting rel as rules`: the same at every later moment. When a clause has returned, the later ones
are refuted at once, but the search comes to them only after all that follows the call; and that may
change the program. **So a refutation may inspect only procedures that cannot change**, and only
`depth` calls deep: then its cost is bounded by the text, and none goes on for ever. By default it
inspects no call. -/
structure ClausesTried (Rel Ω : Type) {Term Store Op : Type} {L : TemplateLanguage Term}
    {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) : Type where
  now : Rel → Pattern Ω V.Value → List (Rule L (Text L Rel Op)) → Prop
  lasting : Rel → Pattern Ω V.Value → List (Rule L (Text L Rel Op)) → Prop := fun _ _ _ => False
  depth : ℕ := 0

instance : CoeFun (ClausesTried Rel Ω V)
    fun _ => Rel → Pattern Ω V.Value → List (Rule L (Text L Rel Op)) → Prop :=
  ⟨ClausesTried.now⟩

variable (D : Set Ω) (R : Errors Term Store Rel Op ε) (tries : ClausesTried Rel Ω V)

/-- **What is inspected**: a body whose variables have the leeway `K`, or some clauses for a call whose
arguments have the leeway `P`. -/
inductive Inspected (Rel Ω : Type) {Term Store Op : Type} {L : TemplateLanguage Term}
    {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) : Type where
  | body {k : ℕ} (text : Text L Rel Op k) (K : Leeway Ω (Fin k → V.Value))
  | clauses (rules : List (Rule L (Text L Rel Op))) (P : Leeway Ω (List V.Value))

/-- **A call may be inspected**, of `rel` with the arguments `args`, if the variables have the leeway
`K`: the procedure exists, the arguments have the leeway `P`, and `rules` are the clauses that are
tried at every later moment, for a pattern `as` that is right for all of these arguments. -/
structure Inspectable {k : ℕ} (K : Leeway Ω (Fin k → V.Value)) (rel : Rel) (args : List (L.Tmpl k))
    (rules : List (Rule L (Text L Rel Op))) (P : Leeway Ω (List V.Value)) : Prop where
  known : R.unknown rel = none
  passes : Passes V D K args P
  tried : ∃ as, (∀ ω ∈ D, ∀ l, P ω l l → Meets as ω l) ∧ tries.lasting rel as rules

/-- **What is refuted by inspection**, at every later moment: `Refuted … done depth m q`, with `m` units
of work and calls that go at most `depth` deep in one another. If not `done`, the inspection may have
ended anywhere, and nothing is said.

* **A body is refuted** if its first goals are equations, which are remembered (`unify`, `value`), and
  tests that are decided to hold (`holds`), and then comes one that cannot hold (`clash`, `fails`,
  `differs`, `noValue`, `fail`), or a call of which all clauses are refuted (`call`).
* **Clauses are refuted** if each of them does not match the call (`misses`), or its body is refuted
  (`clause`).

The arguments of such a call need be neither known nor unbound variables: they are taken with the
leeway that they have. An equation need not hold either: if it does not, the clause fails there. But
the leeway decides what a test comes to (`Decides`): that an argument is an unbound variable is so only
if it may become anything. No condition, no negation and no cut is passed. -/
inductive Refuted : Bool → ℕ → ℕ → Inspected Rel Ω V → Prop
  | stops {depth : ℕ} {q : Inspected Rel Ω V} : Refuted false depth 0 q
  | fail {done : Bool} {depth k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {rest : Text L Rel Op k} :
      Refuted done depth 1 (.body (.fail rest) K)
  | unify {done : Bool} {depth m k : ℕ} {K K' : Leeway Ω (Fin k → V.Value)} {l r : L.Tmpl k}
      {rest : Text L Rel Op k} : Narrows D K (fun f => V.inst l f = V.inst r f) K' →
        Refuted done depth m (.body rest K') →
          Refuted done depth (m + 1) (.body (.atom (.op (.unify l r)) rest) K)
  | clash {done : Bool} {depth k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {l r : L.Tmpl k}
      {rest : Text L Rel Op k} : (∀ ω ∈ D, ∀ f, K ω f f → V.inst l f ≠ V.inst r f) →
        Refuted done depth 1 (.body (.atom (.op (.unify l r)) rest) K)
  | holds {done : Bool} {depth m k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {op : Op}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} :
      Decides V R op (Possible V D K args) true → Refuted done depth m (.body rest K) →
        Refuted done depth (m + 1) (.body (.atom (.op (.test op args)) rest) K)
  | fails {done : Bool} {depth k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {op : Op}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} :
      Decides V R op (Possible V D K args) false →
        Refuted done depth 1 (.body (.atom (.op (.test op args)) rest) K)
  | value {done : Bool} {depth m k : ℕ} {K K' : Leeway Ω (Fin k → V.Value)} {op : Op}
      {args : List (L.Tmpl k)} {result : L.Tmpl k} {g : List V.Value → V.Value}
      {rest : Text L Rel Op k} : Computes V R op (Possible V D K args) g →
        Narrows D K (fun f => V.inst result f = g (valuesAt V args f)) K' →
          Refuted done depth m (.body rest K') →
            Refuted done depth (m + 1) (.body (.atom (.op (.prim op args result)) rest) K)
  | differs {done : Bool} {depth k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {op : Op}
      {args : List (L.Tmpl k)} {result : L.Tmpl k} {g : List V.Value → V.Value}
      {rest : Text L Rel Op k} : Computes V R op (Possible V D K args) g →
        (∀ ω ∈ D, ∀ f, K ω f f → V.inst result f ≠ g (valuesAt V args f)) →
          Refuted done depth 1 (.body (.atom (.op (.prim op args result)) rest) K)
  | noValue {done : Bool} {depth k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {op : Op}
      {args : List (L.Tmpl k)} {result : L.Tmpl k} {rest : Text L Rel Op k} :
      HasNoValue V R op (Possible V D K args) →
        Refuted done depth 1 (.body (.atom (.op (.prim op args result)) rest) K)
  | call {done : Bool} {depth m k : ℕ} {K : Leeway Ω (Fin k → V.Value)} {rel : Rel}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {rules : List (Rule L (Text L Rel Op))}
      {P : Leeway Ω (List V.Value)} : Inspectable V D R tries K rel args rules P →
        Refuted done depth m (.clauses rules P) →
          Refuted done (depth + 1) (m + 1) (.body (.atom (.call rel args) rest) K)
  | noClause {done : Bool} {depth : ℕ} {P : Leeway Ω (List V.Value)} :
      Refuted done depth 1 (.clauses [] P)
  | misses {done : Bool} {depth m : ℕ} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {P : Leeway Ω (List V.Value)} :
      (∀ ω ∈ D, ∀ f, ¬ P ω (valuesAt V rule.params f) (valuesAt V rule.params f)) →
        Refuted done depth m (.clauses rules P) →
          Refuted done depth (m + 1) (.clauses (rule :: rules) P)
  | clause {done : Bool} {depth m m' : ℕ} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {P : Leeway Ω (List V.Value)}
      {K : Leeway Ω (Fin rule.slots → V.Value)} : Receives V D P rule.params K →
        Refuted done depth m (.body rule.body K) → Refuted done depth m' (.clauses rules P) →
          Refuted done depth (m + m' + 1) (.clauses (rule :: rules) P)

/-- **The evaluation of a call as a function.** It runs the clauses from the first to the last, each
body from left to right, and never comes back to a goal that it has left. `tries` says which clauses
it may try for a call (`ClausesTried`).

`Evaluates … c m n b claim`: it finds out `claim` with `m` units of work, and the general search
needs at least `n` steps for the same. A unit is a rule: one goal, one clause that is tried, or the
end of a body or of the clauses. With `c = false` no clause is entered for a call.

There is a rule for each case in which what is known decides what happens. **Where no rule applies,
the evaluation declines**, and the general machine runs the call from its beginning.

If only one answer is asked for (`Demand.only`), a clause that returns without a cut leaves the
later clauses to be tried. The evaluation has to see that they fail, and that without entering a
clause (`returnsOnly`, `onlyLeft`). **A later clause fails** by its head (`misses`), by a goal of its
body that enters no clause (`goalFails`), or by a call of which all clauses are refuted by inspection
(`callRefuted`).

**The mark `b`** says whether the search leaves something waiting when it comes to the same answer.
Something waits if a clause returns without a cut and there are later clauses to be tried
(`returnsOnly`), or if the left part of a disjunction has succeeded without a cut (`onlyLeft`). What
a goal has left waits until a cut of its clause is passed (`call`, `softThenBranch`). If only the
first answer was asked for, or there is none, the mark says nothing. -/
inductive Evaluates : Bool → ℕ → ℕ → Bool → Claim Rel Ω V → Prop
  | done {c : Bool} {k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k} :
      Evaluates c 1 0 false (.body d .nil env false (some env))
  | fail {c : Bool} {k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k} {rest : Text L Rel Op k} :
      Evaluates c 1 1 false (.body d (.fail rest) env false none)
  | cut {c : Bool} {m n k : ℕ} {b : Bool} {d : Demand} {env : Knowledge Ω V.Value k}
      {rest : Text L Rel Op k} {passed : Bool} {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body d rest env passed result) →
        Evaluates c (m + 1) (n + 1) b (.body d (.cut rest) env true result)
  | goal {c : Bool} {m n k : ℕ} {b : Bool} {d : Demand} {env env' : Knowledge Ω V.Value k}
      {goal : Local (L.Tmpl k) Op} {rest : Text L Rel Op k} {passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Performs V D R env goal (some env') → Evaluates c m n b (.body d rest env' passed result) →
        Evaluates c (m + 1) (n + 1) b (.body d (.atom (.op goal) rest) env passed result)
  | goalFails {c : Bool} {k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k}
      {goal : Local (L.Tmpl k) Op} {rest : Text L Rel Op k} :
      Performs V D R env goal none →
        Evaluates c 1 1 false (.body d (.atom (.op goal) rest) env false none)
  | call {m m' n n' k : ℕ} {b b' : Bool} {d : Demand} {env env' : Knowledge Ω V.Value k} {rel : Rel}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {as : Pattern Ω V.Value}
      {rules : List (Rule L (Text L Rel Op))} {out : List (Ω → V.Value)} {passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      R.unknown rel = none → Asks V D env args as → tries.now rel as rules →
        Evaluates true m n b (.clauses (rest.demand d) rules as (some out)) →
          Adds V D env (fun ω f => valuesAt V args f = out.map fun x => x ω) env' →
            Evaluates true m' n' b' (.body d rest env' passed result) →
              Evaluates true (m + m' + 1) (n + n' + 1) (b' || (!passed && b))
                (.body d (.atom (.call rel args) rest) env passed result)
  | callFails {m n k : ℕ} {b : Bool} {d d' : Demand} {env : Knowledge Ω V.Value k} {rel : Rel}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {as : Pattern Ω V.Value}
      {rules : List (Rule L (Text L Rel Op))} :
      R.unknown rel = none → Asks V D env args as → tries.now rel as rules →
        Evaluates true m n b (.clauses d' rules as none) →
          Evaluates true (m + 1) (n + 1) false
            (.body d (.atom (.call rel args) rest) env false none)
  | callRefuted {c : Bool} {depth m k : ℕ} {d : Demand} {env : Knowledge Ω V.Value k} {rel : Rel}
      {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {rules : List (Rule L (Text L Rel Op))}
      {P : Leeway Ω (List V.Value)} : Inspectable V D R tries env.leeway rel args rules P →
        tries.depth = depth + 1 → Refuted V D R tries true depth m (.clauses rules P) →
          Evaluates c (m + 1) 1 false (.body d (.atom (.call rel args) rest) env false none)
  | left {c : Bool} {m n k : ℕ} {b : Bool} {d : Demand} {env env' : Knowledge Ω V.Value k}
      {l r rest : Text L Rel Op k} {passed : Bool} :
      Evaluates c m n b (.body d (l.append rest) env passed (some env')) →
        passed = true ∨ d = .first →
          Evaluates c (m + 1) (n + 1) b (.body d (.disj l r rest) env passed (some env'))
  | onlyLeft {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d' : Demand}
      {env env' : Knowledge Ω V.Value k} {l r rest : Text L Rel Op k} {passed : Bool} :
      Evaluates c m n b (.body .only (l.append rest) env false (some env')) →
        Evaluates false m' n' b' (.body d' (r.append rest) env passed none) →
          Evaluates c (m + m' + 1) (n + 1) true
            (.body .only (.disj l r rest) env passed (some env'))
  | leftCuts {c : Bool} {m n k : ℕ} {b : Bool} {d d' : Demand} {env : Knowledge Ω V.Value k}
      {l r rest : Text L Rel Op k} :
      Evaluates c m n b (.body d' (l.append rest) env true none) →
        Evaluates c (m + 1) (n + 1) false (.body d (.disj l r rest) env true none)
  | right {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d d' : Demand}
      {env : Knowledge Ω V.Value k} {l r rest : Text L Rel Op k} {passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body d' (l.append rest) env false none) →
        Evaluates c m' n' b' (.body d (r.append rest) env passed result) →
          Evaluates c (m + m' + 1) (n + n' + 1) b' (.body d (.disj l r rest) env passed result)
  | ifThen {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d : Demand}
      {env env' : Knowledge Ω V.Value k} {test yes rest : Text L Rel Op k} {inner passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body .first test env inner (some env')) →
        Evaluates c m' n' b' (.body d (yes.append rest) env' passed result) →
          Evaluates c (m + m' + 1) (n + n' + 2) b'
            (.body d (.ifThen test yes rest) env passed result)
  | ifThenFails {c : Bool} {m n k : ℕ} {b : Bool} {d d' : Demand} {env : Knowledge Ω V.Value k}
      {test yes rest : Text L Rel Op k} {inner : Bool} :
      Evaluates c m n b (.body d' test env inner none) →
        Evaluates c (m + 1) (n + 1) false (.body d (.ifThen test yes rest) env false none)
  | thenBranch {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d : Demand}
      {env env' : Knowledge Ω V.Value k} {test yes no rest : Text L Rel Op k} {inner passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body .first test env inner (some env')) →
        Evaluates c m' n' b' (.body d (yes.append rest) env' passed result) →
          Evaluates c (m + m' + 1) (n + n' + 2) b'
            (.body d (.ifThenElse test yes no rest) env passed result)
  | elseBranch {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d d' : Demand}
      {env : Knowledge Ω V.Value k} {test yes no rest : Text L Rel Op k} {inner passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body d' test env inner none) →
        Evaluates c m' n' b' (.body d (no.append rest) env passed result) →
          Evaluates c (m + m' + 1) (n + n' + 1) b'
            (.body d (.ifThenElse test yes no rest) env passed result)
  | softThenBranch {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d : Demand}
      {env env' : Knowledge Ω V.Value k} {test yes no rest : Text L Rel Op k} {inner passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body ((yes.append rest).demand d) test env inner (some env')) →
        Evaluates c m' n' b' (.body d (yes.append rest) env' passed result) →
          Evaluates c (m + m' + 1) (n + n' + 2) (b' || (!passed && b))
            (.body d (.softIfThenElse test yes no rest) env passed result)
  | softElseBranch {c : Bool} {m m' n n' k : ℕ} {b b' : Bool} {d d' : Demand}
      {env : Knowledge Ω V.Value k} {test yes no rest : Text L Rel Op k} {inner passed : Bool}
      {result : Option (Knowledge Ω V.Value k)} :
      Evaluates c m n b (.body d' test env inner none) →
        Evaluates c m' n' b' (.body d (no.append rest) env passed result) →
          Evaluates c (m + m' + 1) (n + n' + 1) b'
            (.body d (.softIfThenElse test yes no rest) env passed result)
  | noClause {c : Bool} {d : Demand} {as : Pattern Ω V.Value} :
      Evaluates c 1 0 false (.clauses d [] as none)
  | misses {c : Bool} {m n : ℕ} {b : Bool} {d : Demand} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {result : Option (List (Ω → V.Value))} :
      Misses V D as rule.params → Evaluates c m n b (.clauses d rules as result) →
        Evaluates c (m + 1) n b (.clauses d (rule :: rules) as result)
  | nextClause {c : Bool} {m m' n n' : ℕ} {b b' : Bool} {d d' : Demand}
      {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
      {as : Pattern Ω V.Value} {env : Knowledge Ω V.Value rule.slots}
      {result : Option (List (Ω → V.Value))} :
      Enters V D as rule.params env → Evaluates c m n b (.body d' rule.body env false none) →
        Evaluates c m' n' b' (.clauses d rules as result) →
          Evaluates c (m + m' + 1) (n + n') b' (.clauses d (rule :: rules) as result)
  | clauseCuts {c : Bool} {m n : ℕ} {b : Bool} {d d' : Demand} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {env : Knowledge Ω V.Value rule.slots} :
      Enters V D as rule.params env → Evaluates c m n b (.body d' rule.body env true none) →
        Evaluates c (m + 1) n false (.clauses d (rule :: rules) as none)
  | returns {c : Bool} {m n : ℕ} {b : Bool} {d : Demand} {rule : Rule L (Text L Rel Op)}
      {rules : List (Rule L (Text L Rel Op))} {as : Pattern Ω V.Value}
      {env env' : Knowledge Ω V.Value rule.slots} {passed : Bool} {out : List (Ω → V.Value)} :
      Enters V D as rule.params env →
        Evaluates c m n b (.body d rule.body env passed (some env')) →
          passed = true ∨ d = .first → Yields V D env' rule.params out →
            Evaluates c (m + 1) n b (.clauses d (rule :: rules) as (some out))
  | returnsOnly {c : Bool} {m m' n n' : ℕ} {b b' : Bool} {d' : Demand}
      {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
      {as : Pattern Ω V.Value} {env env' : Knowledge Ω V.Value rule.slots}
      {out : List (Ω → V.Value)} :
      Enters V D as rule.params env →
        Evaluates c m n b (.body .only rule.body env false (some env')) →
          Yields V D env' rule.params out → Evaluates false m' n' b' (.clauses d' rules as none) →
            Evaluates c (m + m' + 1) n (b || !rules.isEmpty)
              (.clauses .only (rule :: rules) as (some out))

/-! ### An index -/

/-- **Clauses that are left out before they are tried**: only such as the call does not match. The
others stay, in their order. -/
inductive Sifted (as : Pattern Ω V.Value) :
    List (Rule L (Text L Rel Op)) → List (Rule L (Text L Rel Op)) → Prop
  | nil : Sifted as [] []
  | keep {rule : Rule L (Text L Rel Op)} {rules kept : List (Rule L (Text L Rel Op))} :
      Sifted as rules kept → Sifted as (rule :: rules) (rule :: kept)
  | skip {rule : Rule L (Text L Rel Op)} {rules kept : List (Rule L (Text L Rel Op))} :
      Misses V D as rule.params → Sifted as rules kept → Sifted as (rule :: rules) kept

/-- **What is tried are the clauses of the program**, without some that the call does not match, after
the answers `found`. What a refutation may call exists then and later, and what is tried there are the
clauses of every later program. -/
structure Sifts [DecidableEq Rel] (W : World L Store Rel Op ε (Text L Rel Op)) (found : List Store) :
    Prop where
  now : ∀ rel as rules, tries.now rel as rules → Sifted V D as (rulesOf (W.program found) rel) rules
  lasting : ∀ found', found <+: found' → ∀ rel as rules, tries.lasting rel as rules →
    (W.errors found).unknown rel = none → (W.errors found').unknown rel = none ∧
      Sifted V D as (rulesOf (W.program found') rel) rules

variable {V D tries} in
/-- Nothing has to be left out. -/
theorem Sifted.all {as : Pattern Ω V.Value} (rules : List (Rule L (Text L Rel Op))) :
    Sifted V D as rules rules := by
  induction rules with
  | nil => exact .nil
  | cons rule rules ih => exact .keep ih

end Evaluation

/-! ### The work -/

/-- **What a body can cost without calls**: how many goals and ends of bodies are looked at at most,
if what comes after the body costs `k`. This depends on the text alone. -/
def Body.cost {A : Type} : Body A → ℕ → ℕ
  | .nil, k => k
  | .fail _, _ => 1
  | .cut rest, k => rest.cost k + 1
  | .atom _ rest, k => rest.cost k + 1
  | .disj l r rest, k => l.cost (rest.cost k) + r.cost (rest.cost k) + 1
  | .ifThen test yes rest, k => test.cost 1 + yes.cost (rest.cost k) + 1
  | .ifThenElse test yes no rest, k =>
      test.cost 1 + yes.cost (rest.cost k) + no.cost (rest.cost k) + 1
  | .softIfThenElse test yes no rest, k =>
      test.cost 1 + yes.cost (rest.cost k) + no.cost (rest.cost k) + 1

theorem Body.cost_append {A : Type} (b b' : Body A) (k : ℕ) :
    (b.append b').cost k = b.cost (b'.cost k) := by
  induction b <;> simp_all [Body.append, Body.cost]

section Work

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {R : Errors Term Store Rel Op ε}
  {tries : ClausesTried Rel Ω V}

/-- **What it can cost to try some clauses and to call nothing**: their heads, and the goals of
their bodies. For a procedure with a thousand facts this is more than a thousand, unless an index
leaves out most of them. -/
def rulesCost : List (Rule L (Text L Rel Op)) → ℕ
  | [] => 1
  | rule :: rules => rule.body.cost 1 + rulesCost rules + 1

/-- What a claim can cost, if nothing is called. -/
def Claim.cost : Claim Rel Ω V → ℕ
  | .body _ text _ _ _ => text.cost 1
  | .clauses _ rules _ _ => rulesCost rules

/-- What an answer can cost, if nothing is called. -/
def Question.cost : Question Rel Ω V → ℕ
  | .body text _ => text.cost 1
  | .clauses rules _ => rulesCost rules

/-- What an inspection can cost without calls. -/
def Inspected.cost : Inspected Rel Ω V → ℕ
  | .body text _ => text.cost 1
  | .clauses rules _ => rulesCost rules

/-- **What one goal can cost in a refutation**, if inspections go `depth` calls deep, and the clauses
that are tried for one call cost at most `T` by their text: its own unit, and for a call all goals of
these clauses. This is a number that the text gives. -/
def inspectCost (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 => T * inspectCost T depth + 1

theorem inspectCost_pos (T : ℕ) : ∀ depth, 0 < inspectCost T depth
  | 0 => Nat.one_pos
  | _ + 1 => Nat.succ_pos _

/-- The clauses that are tried for one call cost at most `T` by their text. Procedures that are not
evaluated do not count. -/
structure ClausesTried.Costs (tries : ClausesTried Rel Ω V) (T : ℕ) : Prop where
  now : ∀ rel as rules, tries.now rel as rules → rulesCost rules ≤ T
  lasting : ∀ rel as rules, tries.lasting rel as rules → rulesCost rules ≤ T

/-- An inspection that has come to its end was one that had begun. -/
theorem Refuted.begun {done : Bool} {depth m : ℕ} {q : Inspected Rel Ω V}
    (refuted : Refuted V D R tries done depth m q) : Refuted V D R tries false depth m q := by
  induction refuted with
  | stops => exact .stops
  | fail => exact .fail
  | unify narrows _ ih => exact .unify narrows ih
  | clash never => exact .clash never
  | holds decides _ ih => exact .holds decides ih
  | fails decides => exact .fails decides
  | value computes narrows _ ih => exact .value computes narrows ih
  | differs computes never => exact .differs computes never
  | noValue without => exact .noValue without
  | call inspectable _ ih => exact .call inspectable ih
  | noClause => exact .noClause
  | misses never _ ih => exact .misses never ih
  | clause receives _ _ ih ih' => exact .clause receives ih ih'

/-- **The work of an inspection**, whether it comes to its end or not: a constant for each goal of the
text. So none goes on for ever. -/
theorem Refuted.work_le {T : ℕ} (costs : tries.Costs T) {done : Bool} {depth m : ℕ}
    {q : Inspected Rel Ω V} (refuted : Refuted V D R tries done depth m q) :
    m ≤ inspectCost T depth * q.cost := by
  induction refuted with
  | stops => exact Nat.zero_le _
  | @call _ depth _ _ _ _ _ _ _ _ looks _ ih =>
      obtain ⟨as, -, tried⟩ := looks.tried
      have fits := Nat.mul_le_mul_left (inspectCost T depth) (costs.lasting _ _ _ tried)
      rw [Nat.mul_comm _ T] at fits
      simp only [Inspected.cost, Body.cost, inspectCost, Nat.mul_add, Nat.mul_one] at *
      omega
  | @fail _ depth | @unify _ depth | @clash _ depth | @holds _ depth | @fails _ depth
  | @value _ depth | @differs _ depth | @noValue _ depth | @noClause _ depth | @misses _ depth
  | @clause _ depth =>
      have own := inspectCost_pos T depth
      simp only [Inspected.cost, Body.cost, rulesCost, Nat.mul_add, Nat.mul_one] at *
      omega

/-- **The work of an evaluation.** If no clause is entered for a call, it is bounded by the text. If
clauses are entered, each step of the general search pays for a constant number of units, if `T` bounds
what the clauses that are tried for one call can cost by their text. This includes all that it costs to
refute the clauses after the one that returns, with the calls in them that are inspected. -/
theorem Evaluates.work_le {T : ℕ} (costs : tries.Costs T) {c b : Bool} {m n : ℕ}
    {claim : Claim Rel Ω V} (eval : Evaluates V D R tries c m n b claim) :
    m ≤ cond c (T * inspectCost T tries.depth + 1) 0 * n + inspectCost T tries.depth * claim.cost := by
  have own := inspectCost_pos T tries.depth
  induction eval with
  | call _ _ tried _ _ _ ih ih' =>
      have fits := Nat.mul_le_mul_left (inspectCost T tries.depth) (costs.now _ _ _ tried)
      rw [Nat.mul_comm _ T] at fits
      simp only [Claim.cost, Body.cost, Bool.cond_true, Nat.mul_add, Nat.mul_one] at *
      omega
  | callFails _ _ tried _ ih =>
      have fits := Nat.mul_le_mul_left (inspectCost T tries.depth) (costs.now _ _ _ tried)
      rw [Nat.mul_comm _ T] at fits
      simp only [Claim.cost, Body.cost, Bool.cond_true, Nat.mul_add, Nat.mul_one] at *
      omega
  | @callRefuted _ depth _ _ _ _ _ _ _ _ _ looks deep refuted =>
      obtain ⟨as, -, tried⟩ := looks.tried
      have look := refuted.work_le costs
      have fits := Nat.mul_le_mul_left (inspectCost T depth) (costs.lasting _ _ _ tried)
      rw [Nat.mul_comm _ T] at fits
      simp only [Claim.cost, Inspected.cost, Body.cost, deep, inspectCost, Nat.mul_add, Nat.mul_one] at *
      omega
  | _ =>
      simp only [Claim.cost, Body.cost, Body.cost_append, rulesCost, Bool.cond_false, Nat.zero_mul,
        Nat.mul_add, Nat.mul_one] at *
      omega

/-- **What the clauses that are tried for one call can cost**, with everything that has to be refuted,
is at most `bound`. If refutations inspect no calls, this is what the clauses cost by their text. -/
def ClausesTried.Within (tries : ClausesTried Rel Ω V) (bound : ℕ) : Prop :=
  ∃ T, tries.Costs T ∧ T * inspectCost T tries.depth ≤ bound

end Work

/-! ## What the store says while a clause runs -/

section Data

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (D : Set Ω) (world : X.Valuation → Ω)

/-- **How the variables of a clause hang together with its call.** `σ₀` is the store at the call.
`C v f` says that the head of the clause is the call, if `f` are the values of its variables and `v`
gives the values of all that was there before. `env` is what is known of the variables.

`reach` is what makes a call with outputs a function: all values that agree with what is known are
possible, because the outputs can take the values that the head then has. -/
structure Linked {k : ℕ} (σ₀ : Store) (C : X.Valuation → (Fin k → V.Value) → Prop)
    (env : Knowledge Ω V.Value k) : Prop where
  inside : ∀ v ∈ X.solutions σ₀, world v ∈ D
  reach : ∀ v ∈ X.solutions σ₀, ∀ f, Fits env (world v) f →
    ∃ v' ∈ X.solutions σ₀, world v' = world v ∧ C v' f
  stable : ∀ v v', V.Alike σ₀ v v' → world v = world v' ∧ ∀ f, C v f ↔ C v' f

/-- **The store `σ` tells of the variables of a clause exactly what is known of them.** -/
structure Tells {k : ℕ} (σ₀ : Store) (C : X.Valuation → (Fin k → V.Value) → Prop)
    (frame : Fin k → Term) (env : Knowledge Ω V.Value k) (σ : Store) : Prop where
  linked : Linked V D world σ₀ C env
  told : V.Says σ₀ frame (fun v f => Fits env (world v) f ∧ C v f) σ

/-- **The arguments of a call lie within `as`**: whatever values they have together, `as` allows
them. -/
structure Bounded (σ : Store) (args : List Term) (as : Pattern Ω V.Value) : Prop where
  good : V.Good σ
  known : ∀ a ∈ args, V.Knows σ a
  inside : ∀ v ∈ X.solutions σ, world v ∈ D ∧ Meets as (world v) (args.map (V.value v))

/-- **The call is made as `as` says.** The inputs have the values that `as` gives them. The outputs
may have any values together, whatever else is there. -/
structure Called (σ : Store) (args : List Term) (as : Pattern Ω V.Value) : Prop
    extends Bounded V D world σ args as where
  free : ∀ v ∈ X.solutions σ, ∀ l, Meets as (world v) l →
    ∃ v' ∈ X.solutions σ, world v' = world v ∧ args.map (V.value v') = l
  stable : ∀ v v', V.Alike σ v v' → world v = world v'

/-- **The call has returned `out`**, in the store `σ'`: of all that the store `σ` at the call knew,
`σ'` says that the arguments have these values, and nothing else. -/
abbrev Returned (σ : Store) (args : List Term) (out : List (Ω → V.Value)) (σ' : Store) : Prop :=
  V.Says σ (Fin.elim0 : Fin 0 → Term)
    (fun v _ => args.map (V.value v) = out.map fun x => x (world v)) σ'

variable {V D world} {k : ℕ} {σ₀ σ σ' : Store} {C : X.Valuation → (Fin k → V.Value) → Prop}
  {frame : Fin k → Term} {env env' : Knowledge Ω V.Value k} {R : Errors Term Store Rel Op ε}

theorem Linked.adds {E : Ω → (Fin k → V.Value) → Prop} (linked : Linked V D world σ₀ C env)
    (adds : Adds V D env E env') : Linked V D world σ₀ C env' where
  inside := linked.inside
  reach v member f fits :=
    linked.reach v member f ((adds _ (linked.inside v member) f).mp fits).1
  stable := linked.stable

/-- Values that agree with what is known are there. -/
theorem Tells.possible (tells : Tells V D world σ₀ C frame env σ)
    (fewer : ∀ ω ∈ D, ∀ f, Fits env' ω f → Fits env ω f) :
    ∃ v ∈ X.solutions σ₀, ∃ f, Fits env' (world v) f ∧ Fits env (world v) f ∧ C v f := by
  obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed tells.told.good)
  have start := (tells.told.sound v member).1
  obtain ⟨f, fits⟩ := env'.possible (world v) fun i => V.value v (frame i)
  have before := fewer _ (tells.linked.inside v start) _ fits
  obtain ⟨v', inside, same, holds⟩ := tells.linked.reach v start _ before
  refine ⟨v', inside, _, ?_, ?_, holds⟩
  · rw [same]
    exact fits
  · rw [same]
    exact before

section Unify

variable {t u : Term} {left right : (Fin k → V.Value) → V.Value}

/-- An equation that is decided by what is known, and holds. -/
theorem Tells.unify_yes (tells : Tells V D world σ₀ C frame env σ) (knownT : V.Knows σ t)
    (knownU : V.Knows σ u)
    (valueT : ∀ v ∈ X.solutions σ, V.value v t = left fun i => V.value v (frame i))
    (valueU : ∀ v ∈ X.solutions σ, V.value v u = right fun i => V.value v (frame i))
    (adds : Adds V D env (fun _ f => left f = right f) env') :
    ∃ σ', S.unify t u σ = some σ' ∧ Tells V D world σ₀ C frame env' σ' := by
  obtain ⟨yes, no⟩ := tells.told.unify knownT knownU valueT valueU
  cases unified : S.unify t u σ with
  | none =>
      obtain ⟨v, member, f, fits, before, holds⟩ :=
        tells.possible fun ω inside f fits => ((adds ω inside f).mp fits).1
      exact absurd ((adds _ (tells.linked.inside v member) f).mp fits).2
        (no unified v member f ⟨before, holds⟩)
  | some σ' =>
      refine ⟨σ', rfl, tells.linked.adds adds, (yes σ' unified).iff fun v member f => ?_⟩
      have exactly : Fits env' (world v) f ↔ Fits env (world v) f ∧ left f = right f :=
        adds _ (tells.linked.inside v member) f
      tauto

/-- An equation that is excluded by what is known. -/
theorem Tells.unify_no (tells : Tells V D world σ₀ C frame env σ) (knownT : V.Knows σ t)
    (knownU : V.Knows σ u)
    (valueT : ∀ v ∈ X.solutions σ, V.value v t = left fun i => V.value v (frame i))
    (valueU : ∀ v ∈ X.solutions σ, V.value v u = right fun i => V.value v (frame i))
    (excludes : Excludes V D env fun _ f => left f = right f) : S.unify t u σ = none := by
  cases unified : S.unify t u σ with
  | none => rfl
  | some σ' =>
      have told := (tells.told.unify knownT knownU valueT valueU).1 σ' unified
      obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed told.good)
      obtain ⟨start, ⟨fits, -⟩, same⟩ := told.sound v member
      exact absurd same (excludes _ (tells.linked.inside v start) _ fits)

end Unify

/-! ### The leeway that a store leaves -/

variable (V D world) in
/-- **The store `σ` leaves some values the leeway `K`.** `read v` are these values under the solution
`v`. All values that they have are possible, and they may become all that `K` says, while the world
stays the same. -/
structure Leaves {I : Type} (K : Leeway Ω I) (read : X.Valuation → I) (σ : Store) : Prop where
  good : V.Good σ
  inside : ∀ v ∈ X.solutions σ, world v ∈ D ∧ K (world v) (read v) (read v)
  become : ∀ v ∈ X.solutions σ, ∀ f, K (world v) (read v) f →
    ∃ v' ∈ X.solutions σ, world v' = world v ∧ read v' = f
  stable : ∀ v v', V.Alike σ v v' → world v = world v'

/-- If exactly `env` is known, the variables have this leeway. -/
theorem Tells.leaves (tells : Tells V D world σ₀ C frame env σ) :
    Leaves V D world env.leeway (fun v i => V.value v (frame i)) σ where
  good := tells.told.good
  inside v member :=
    let ⟨start, fits, _⟩ := tells.told.sound v member
    ⟨tells.linked.inside v start, fits, fits⟩
  become v member f next := by
    obtain ⟨start, -⟩ := tells.told.sound v member
    obtain ⟨v₁, start₁, same₁, holds⟩ := tells.linked.reach v start f next.2
    obtain ⟨v₂, inside, alike, values⟩ :=
      tells.told.complete v₁ start₁ f ⟨by rw [same₁]; exact next.2, holds⟩
    exact ⟨v₂, inside, (tells.linked.stable v₂ v₁ alike).1.trans same₁, funext values⟩
  stable v v' alike :=
    (tells.linked.stable v v' fun t known => alike t (tells.told.keeps t known)).1

section Leaves

variable {I : Type} {K K' : Leeway Ω I} {read : X.Valuation → I} {t u : Term} {E : I → Prop}

/-- After an equation that holds, the store leaves the leeway that is left then. -/
theorem Leaves.unify_some (leaves : Leaves V D world K read σ) (knownT : V.Knows σ t)
    (knownU : V.Knows σ u)
    (means : ∀ v ∈ X.solutions σ, V.value v t = V.value v u ↔ E (read v))
    (narrows : Narrows D K E K') (unified : S.unify t u σ = some σ') :
    Leaves V D world K' read σ' := by
  obtain ⟨good, keeps⟩ := V.unify_good leaves.good knownT knownU unified
  have solutions := X.unify_some (V.wellFormed leaves.good) unified
  refine ⟨good, fun v member => ?_, fun v member f next => ?_, fun v v' alike =>
    leaves.stable v v' fun t known => alike t (keeps t known)⟩
  · rw [solutions] at member
    obtain ⟨inside, possible⟩ := leaves.inside v member.1
    exact ⟨inside, (narrows _ inside _ possible
      ((means v member.1).mp (V.solves_iff.mp member.2))).1⟩
  · rw [solutions] at member
    obtain ⟨inside, possible⟩ := leaves.inside v member.1
    obtain ⟨before, holds⟩ := (narrows _ inside _ possible
      ((means v member.1).mp (V.solves_iff.mp member.2))).2 f next
    obtain ⟨v', member', same, reads⟩ := leaves.become v member.1 f before
    refine ⟨v', ?_, same, reads⟩
    rw [solutions]
    exact ⟨member', V.solves_iff.mpr ((means v' member').mpr (reads ▸ holds))⟩

/-- An equation that no possible values fulfil. -/
theorem Leaves.unify_no (leaves : Leaves V D world K read σ) (knownT : V.Knows σ t)
    (knownU : V.Knows σ u)
    (means : ∀ v ∈ X.solutions σ, V.value v t = V.value v u ↔ E (read v))
    (never : ∀ ω ∈ D, ∀ f, K ω f f → ¬ E f) : S.unify t u σ = none := by
  cases unified : S.unify t u σ with
  | none => rfl
  | some σ' =>
      obtain ⟨v, member⟩ := X.wellFormed_nonempty
        (V.wellFormed (V.unify_good leaves.good knownT knownU unified).1)
      rw [X.unify_some (V.wellFormed leaves.good) unified] at member
      obtain ⟨inside, possible⟩ := leaves.inside v member.1
      exact absurd ((means v member.1).mp (V.solves_iff.mp member.2)) (never _ inside _ possible)

end Leaves

/-- The values of templates over the variables of a clause make up one of the sets that are
possible. -/
theorem Leaves.among {K : Leeway Ω (Fin k → V.Value)}
    (leaves : Leaves V D world K (fun v i => V.value v (frame i)) σ)
    (knows : ∀ i, V.Knows σ (frame i)) (ts : List (L.Tmpl k)) :
    Among V (Possible V D K ts) (instArgs L ts frame) σ where
  good := leaves.good
  known := V.knows_instArgs ts knows
  inside v member := by
    obtain ⟨inside, possible⟩ := leaves.inside v member
    refine ⟨_, ⟨world v, inside, _, possible, rfl⟩,
      ⟨_, possible, (V.values_inst v ts frame).symm⟩, ?_⟩
    rintro _ ⟨f, next, rfl⟩
    obtain ⟨v', member', -, reads⟩ := leaves.become v member f next
    refine ⟨v', member', (V.values_inst v' ts frame).trans ?_⟩
    rw [reads]
    rfl

/-- **The arguments of a call** in the body of a clause have the leeway that the variables pass on. -/
theorem Leaves.passes {K : Leeway Ω (Fin k → V.Value)} {P : Leeway Ω (List V.Value)}
    (leaves : Leaves V D world K (fun v i => V.value v (frame i)) σ) {ts : List (L.Tmpl k)}
    (passes : Passes V D K ts P) :
    Leaves V D world P (fun v => (instArgs L ts frame).map (V.value v)) σ where
  good := leaves.good
  inside v member := by
    obtain ⟨inside, possible⟩ := leaves.inside v member
    refine ⟨inside, ?_⟩
    rw [V.values_inst]
    exact (passes _ inside _ possible).1
  become v member l next := by
    obtain ⟨inside, possible⟩ := leaves.inside v member
    rw [V.values_inst] at next
    obtain ⟨f, next', rfl⟩ := (passes _ inside _ possible).2 l next
    obtain ⟨v', member', same, reads⟩ := leaves.become v member f next'
    refine ⟨v', member', same, (V.values_inst v' ts frame).trans ?_⟩
    rw [reads]
    rfl
  stable := leaves.stable

/-! ### Goals that enter no clause -/

theorem Tells.among (tells : Tells V D world σ₀ C frame env σ) (ts : List (L.Tmpl k)) :
    Among V (Possible V D env.leeway ts) (instArgs L ts frame) σ :=
  tells.leaves.among tells.told.knows ts

/-- **A goal that enters no clause succeeds as was found out.** -/
theorem Performs.yes {goal : Local (L.Tmpl k) Op} (performs : Performs V D R env goal (some env'))
    (tells : Tells V D world σ₀ C frame env σ) :
    ∃ σ', perform S R (goal.map fun t => L.inst t frame) σ = .yes σ' ∧
      Tells V D world σ₀ C frame env' σ' := by
  have value : ∀ t : L.Tmpl k, ∀ v ∈ X.solutions σ,
      V.value v (L.inst t frame) = V.inst t fun i => V.value v (frame i) :=
    fun t v _ => V.value_inst v t frame
  have known : ∀ t : L.Tmpl k, V.Knows σ (L.inst t frame) := fun t =>
    V.knows_inst t tells.told.knows
  cases performs with
  | @unify l r _ adds =>
      obtain ⟨σ', unified, tells'⟩ := tells.unify_yes (known l) (known r) (value l) (value r) adds
      exact ⟨σ', congrArg Outcome.ofOption unified, tells'⟩
  | @holds op args decides =>
      obtain ⟨calm, yes⟩ := decides _ σ (tells.among args)
      have calm' : R.test op (args.map fun t => L.inst t frame) σ = none := calm
      have yes' : S.test op (args.map fun t => L.inst t frame) σ = some true := yes.mpr rfl
      exact ⟨σ, by simp only [Local.map, perform, calm', yes'], tells⟩
  | @value op args result g _ computes adds =>
      obtain ⟨calm, r, computed, knownR, same⟩ := computes _ σ (tells.among args)
      obtain ⟨σ', unified, tells'⟩ := tells.unify_yes (known result) knownR (value result)
        (right := fun f => g (valuesAt V args f))
        (fun v member => (same v member).trans (congrArg g (V.values_inst v args frame))) adds
      have calm' : R.prim op (args.map fun t => L.inst t frame) σ = none := calm
      have computed' : S.prim op (args.map fun t => L.inst t frame) σ = some r := computed
      exact ⟨σ', by simp only [Local.map, perform, calm', computed', unified, Outcome.ofOption],
        tells'⟩

/-- **A goal that enters no clause fails as was found out.** -/
theorem Performs.no {goal : Local (L.Tmpl k) Op} (performs : Performs V D R env goal none)
    (tells : Tells V D world σ₀ C frame env σ) :
    perform S R (goal.map fun t => L.inst t frame) σ = .no := by
  have value : ∀ t : L.Tmpl k, ∀ v ∈ X.solutions σ,
      V.value v (L.inst t frame) = V.inst t fun i => V.value v (frame i) :=
    fun t v _ => V.value_inst v t frame
  have known : ∀ t : L.Tmpl k, V.Knows σ (L.inst t frame) := fun t =>
    V.knows_inst t tells.told.knows
  cases performs with
  | @clash l r excludes =>
      exact congrArg Outcome.ofOption
        (tells.unify_no (known l) (known r) (value l) (value r) excludes)
  | @fails op args decides =>
      obtain ⟨calm, yes⟩ := decides _ σ (tells.among args)
      have calm' : R.test op (args.map fun t => L.inst t frame) σ = none := calm
      cases tested : S.test op (args.map fun t => L.inst t frame) σ with
      | none => simp only [Local.map, perform, calm', tested]
      | some b =>
          cases b with
          | false => simp only [Local.map, perform, calm', tested]
          | true => exact absurd (yes.mp tested) Bool.false_ne_true
  | @differs op args result g computes excludes =>
      obtain ⟨calm, r, computed, knownR, same⟩ := computes _ σ (tells.among args)
      have calm' : R.prim op (args.map fun t => L.inst t frame) σ = none := calm
      have computed' : S.prim op (args.map fun t => L.inst t frame) σ = some r := computed
      have clash := tells.unify_no (known result) knownR (value result)
        (right := fun f => g (valuesAt V args f))
        (fun v member => (same v member).trans (congrArg g (V.values_inst v args frame))) excludes
      simp only [Local.map, perform, calm', computed', clash, Outcome.ofOption]
  | @noValue op args result without =>
      obtain ⟨calm, noResult⟩ := without _ σ (tells.among args)
      have calm' : R.prim op (args.map fun t => L.inst t frame) σ = none := calm
      have noResult' : S.prim op (args.map fun t => L.inst t frame) σ = none := noResult
      simp only [Local.map, perform, calm', noResult']

/-- A goal that enters no clause sees nothing of a world but the errors of primitives and tests. -/
theorem perform_congr {R' : Errors Term Store Rel Op ε} (prim : R'.prim = R.prim)
    (test : R'.test = R.test) (goal : Local Term Op) (σ : Store) :
    perform S R' goal σ = perform S R goal σ := by
  cases goal <;> simp only [perform, prim, test]

/-! ### Entering a clause, and returning from it -/

section Clause

variable {args : List Term} {as : Pattern Ω V.Value} {Y : ℕ → Type} {rule : Rule L Y}

/-- **A clause that a call enters as was found out.** -/
theorem Called.enters {env : Knowledge Ω V.Value rule.slots} (called : Called V D world σ args as)
    (enters : Enters V D as rule.params env) :
    ∃ frame σ', enterOne S args σ rule = some ⟨rule.slots, frame, σ', rule.body⟩ ∧
      Tells V D world σ (fun v f => valuesAt V rule.params f = args.map (V.value v)) frame env
        σ' := by
  obtain ⟨yes, no⟩ := V.says_enter called.good called.known rule.params
  have linked : Linked V D world σ
      (fun v f => valuesAt V rule.params f = args.map (V.value v)) env := by
    refine ⟨fun v member => (called.inside v member).1, fun v member f fits => ?_,
      fun v v' alike => ⟨called.stable v v' alike, fun f => ?_⟩⟩
    · obtain ⟨v', inside, same, values⟩ :=
        called.free v member _ ((enters _ (called.inside v member).1 f).mp fits)
      exact ⟨v', inside, same, values.symm⟩
    · rw [TermValues.Alike.values alike called.known]
  cases unified : unifyAll S (instArgs L rule.params (S.fresh σ rule.slots).1) args
      (S.fresh σ rule.slots).2 with
  | none =>
      obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed called.good)
      obtain ⟨f, fits⟩ := env.possible (world v) fun i => V.value v ((S.fresh σ rule.slots).1 i)
      obtain ⟨v', inside, -, values⟩ := linked.reach v member _ fits
      exact absurd values (no unified v' inside _)
  | some σ' =>
      refine ⟨(S.fresh σ rule.slots).1, σ', ?_, linked, (yes σ' unified).iff fun v member f => ?_⟩
      · simp only [enterOne, unified, Option.map_some]
      · obtain ⟨inside, meets⟩ := called.inside v member
        refine ⟨fun same => ⟨(enters _ inside f).mpr ?_, same⟩, fun both => both.2⟩
        have same' : valuesAt V rule.params f = args.map (V.value v) := same
        rw [same']
        exact meets

/-- **A clause that a call does not enter.** -/
theorem Bounded.misses (bounded : Bounded V D world σ args as) (misses : Misses V D as rule.params) :
    enterOne S args σ rule = none := by
  cases unified : unifyAll S (instArgs L rule.params (S.fresh σ rule.slots).1) args
      (S.fresh σ rule.slots).2 with
  | none => simp only [enterOne, unified, Option.map_none]
  | some σ' =>
      have told := (V.says_enter bounded.good bounded.known rule.params).1 σ' unified
      obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed told.good)
      obtain ⟨start, same⟩ := told.sound v member
      obtain ⟨inside, meets⟩ := bounded.inside v start
      have same' : valuesAt V rule.params (fun i => V.value v ((S.fresh σ rule.slots).1 i)) =
        args.map (V.value v) := same
      exact absurd (same' ▸ meets) (misses _ inside _)

/-- **A clause that a call enters whose arguments have the leeway `P`**: its variables have the leeway
that they receive. -/
theorem Leaves.enters {P : Leeway Ω (List V.Value)} {K : Leeway Ω (Fin rule.slots → V.Value)}
    (leaves : Leaves V D world P (fun v => args.map (V.value v)) σ)
    (known : ∀ a ∈ args, V.Knows σ a) (receives : Receives V D P rule.params K)
    {a : Activation Term Store Y} (entered : enterOne S args σ rule = some a) :
    ∃ frame σ', a = ⟨rule.slots, frame, σ', rule.body⟩ ∧ (∀ i, V.Knows σ' (frame i)) ∧
      Leaves V D world K (fun v i => V.value v (frame i)) σ' := by
  cases unified : unifyAll S (instArgs L rule.params (S.fresh σ rule.slots).1) args
      (S.fresh σ rule.slots).2 with
  | none =>
      simp only [enterOne, unified, Option.map_none, reduceCtorEq] at entered
  | some σ' =>
      simp only [enterOne, unified, Option.map_some, Option.some.injEq] at entered
      have told := (V.says_enter leaves.good known rule.params).1 σ' unified
      have received : ∀ v ∈ X.solutions σ', v ∈ X.solutions σ ∧ world v ∈ D ∧
          valuesAt V rule.params (fun i => V.value v ((S.fresh σ rule.slots).1 i)) =
            args.map (V.value v) ∧
          P (world v) (valuesAt V rule.params fun i => V.value v ((S.fresh σ rule.slots).1 i))
            (valuesAt V rule.params fun i => V.value v ((S.fresh σ rule.slots).1 i)) := by
        intro v member
        obtain ⟨start, same⟩ := told.sound v member
        have same' : valuesAt V rule.params (fun i => V.value v ((S.fresh σ rule.slots).1 i)) =
          args.map (V.value v) := same
        obtain ⟨inside, possible⟩ := leaves.inside v start
        exact ⟨start, inside, same', same'.symm ▸ possible⟩
      refine ⟨(S.fresh σ rule.slots).1, σ', entered.symm, told.knows, told.good,
        fun v member => ?_, fun v member f next => ?_, fun v v' alike =>
          leaves.stable v v' fun t known' => alike t (told.keeps t known')⟩
      · obtain ⟨-, inside, -, possible⟩ := received v member
        exact ⟨inside, (receives _ inside _ possible).1⟩
      · obtain ⟨start, inside, same, possible⟩ := received v member
        have next' := (receives _ inside _ possible).2 f next
        rw [same] at next'
        obtain ⟨v₁, start₁, same₁, values₁⟩ := leaves.become v start _ next'
        obtain ⟨v₂, member₂, alike, values₂⟩ := told.complete v₁ start₁ f values₁.symm
        exact ⟨v₂, member₂, (leaves.stable v₂ v₁ alike).trans same₁, funext values₂⟩

/-- A clause whose head is no call that is possible is not entered. -/
theorem Leaves.misses {P : Leeway Ω (List V.Value)}
    (leaves : Leaves V D world P (fun v => args.map (V.value v)) σ)
    (known : ∀ a ∈ args, V.Knows σ a)
    (never : ∀ ω ∈ D, ∀ f, ¬ P ω (valuesAt V rule.params f) (valuesAt V rule.params f)) :
    enterOne S args σ rule = none := by
  cases entered : enterOne S args σ rule with
  | none => rfl
  | some a =>
      obtain ⟨frame, σ', -, -, leaves'⟩ := leaves.enters known (Receives.self P rule.params) entered
      obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed leaves'.good)
      obtain ⟨inside, possible⟩ := leaves'.inside v member
      exact absurd possible (never _ inside _)

/-- **A clause returns**: what its store says of its variables, it says of the call. -/
theorem Tells.returns {params : List (L.Tmpl k)} {out : List (Ω → V.Value)}
    (tells : Tells V D world σ (fun v f => valuesAt V params f = args.map (V.value v)) frame env σ')
    (yields : Yields V D env params out) : Returned V world σ args out σ' where
  good := tells.told.good
  keeps := tells.told.keeps
  knows i := i.elim0
  sound v member := by
    obtain ⟨start, fits, same⟩ := tells.told.sound v member
    exact ⟨start, same.symm.trans (yields _ (tells.linked.inside v start) _ fits)⟩
  complete v₀ member _ same := by
    obtain ⟨f, fits⟩ := env.possible (world v₀) fun i => V.value v₀ (frame i)
    obtain ⟨v, inside, alike, -⟩ := tells.told.complete v₀ member _
      ⟨fits, (yields _ (tells.linked.inside v₀ member) _ fits).trans same.symm⟩
    exact ⟨v, inside, alike, fun i => i.elim0⟩

/-- **A call in the body of a clause** is made as was found out. -/
theorem Tells.called (tells : Tells V D world σ₀ C frame env σ) {ts : List (L.Tmpl k)}
    (asks : Asks V D env ts as) : Called V D world σ (instArgs L ts frame) as where
  good := tells.told.good
  known := V.knows_instArgs ts tells.told.knows
  inside v member := by
    obtain ⟨start, fits, -⟩ := tells.told.sound v member
    have inside := tells.linked.inside v start
    exact ⟨inside, (asks _ inside _).mp ⟨_, fits, (V.values_inst v ts frame).symm⟩⟩
  free v member l meets := by
    obtain ⟨start, -⟩ := tells.told.sound v member
    obtain ⟨f, fits, rfl⟩ := (asks _ (tells.linked.inside v start) l).mpr meets
    obtain ⟨v₁, start₁, same₁, holds⟩ := tells.linked.reach v start f fits
    obtain ⟨v₂, inside, alike, values⟩ :=
      tells.told.complete v₁ start₁ f ⟨by rw [same₁]; exact fits, holds⟩
    refine ⟨v₂, inside, (tells.linked.stable v₂ v₁ alike).1.trans same₁, ?_⟩
    rw [V.values_inst, funext values]
    rfl
  stable v v' alike :=
    (tells.linked.stable v v' fun t known => alike t (tells.told.keeps t known)).1

/-- **The call comes back**, and the clause goes on with what it knows then. -/
theorem Tells.returned (tells : Tells V D world σ₀ C frame env σ) {ts : List (L.Tmpl k)}
    {out : List (Ω → V.Value)}
    (adds : Adds V D env (fun ω f => valuesAt V ts f = out.map fun x => x ω) env')
    (returned : Returned V world σ (instArgs L ts frame) out σ') :
    Tells V D world σ₀ C frame env' σ' where
  linked := tells.linked.adds adds
  told := by
    refine tells.told.within returned (fun v member before => ?_) (fun v member f after => ?_)
      fun v v' f alike => ?_
    · have start := (tells.told.sound v member).1
      have exactly : Fits env' (world v) (fun i => V.value v (frame i)) ↔
          Fits env (world v) (fun i => V.value v (frame i)) ∧
            valuesAt V ts (fun i => V.value v (frame i)) = out.map fun x => x (world v) :=
        adds _ (tells.linked.inside v start) _
      have values : (instArgs L ts frame).map (V.value v) =
          valuesAt V ts fun i => V.value v (frame i) := V.values_inst v ts frame
      rw [values]
      tauto
    · exact ⟨((adds _ (tells.linked.inside v member) f).mp after.1).1, after.2⟩
    · obtain ⟨same, holds⟩ := tells.linked.stable v v' alike
      rw [same, holds]

end Clause

end Data

/-! ## Steps of the search -/

section Steps

variable {A σ ε : Type} {does : Atomic A σ ε} {u w s : List ℕ} {τ : σ}
  {K : List (Pending A (List ℕ))} {others : Waiting (Branch A σ) σ}

/-- **Prolog's goals at one moment**, when the atomic goals do what `does` says. -/
abbrev moment (does : Atomic A σ ε) : GoalLanguage (Pending A) σ σ ε := prologLanguage fun _ => does

/-- **Steps that Prolog's goals make by themselves.** -/
abbrev Goes (does : Atomic A σ ε) (u : List ℕ) (n : ℕ) (c d : Waiting (Branch A σ) σ) : Prop :=
  InnerSteps (moment does) u [] n c d

theorem goes_step {p : Pending A (List ℕ)} {next : Waiting (Branch A σ) σ}
    (within : ∀ s b, control does (List ℕ) ⟨p :: K, τ⟩ = .commit s b → u <+: s)
    (one : addresses.act [] none w others (control does (List ℕ) ⟨p :: K, τ⟩) =
      ⟨[], next, none⟩) : Goes does u 1 ((w, .inr ⟨p :: K, τ⟩) :: others) next := by
  have rules := congrFun (congrFun (congrFun (prologLanguage_rules fun _ : List σ => does) [])
    (List ℕ)) ⟨p :: K, τ⟩
  refine .one (.intro (fun s b move => within s b (rules.symm.trans move)) ?_)
  change addresses.act [] none w others ((moment does).rules [] (List ℕ) ⟨p :: K, τ⟩) = _
  rw [rules]
  exact one

theorem back_from_split (K : List (Pending A (List ℕ))) :
    (K.map (rename some)).map (rename (addresses.inSplit w)) = K := by
  rw [map_rename_rename]
  exact map_rename_id K

theorem back_from_fork (K : List (Pending A (List ℕ))) :
    (K.map (rename Inside.outer)).map (rename (addresses.inFork w)) = K := by
  rw [map_rename_rename]
  exact map_rename_id K

theorem goes_fail : Goes does u 1 ((w, .inr ⟨.fail :: K, τ⟩) :: others) others :=
  goes_step (fun s b same => by simp [control] at same) rfl

theorem goes_commit (within : u <+: s) :
    Goes does u 1 ((w, .inr ⟨.commit s :: K, τ⟩) :: others)
      ((w, .inr ⟨K, τ⟩) :: others.filter fun e => !addresses.covers s e.1) :=
  goes_step (fun s' b same => by cases same; exact within) rfl

theorem goes_disj {l r : Body A} :
    Goes does u 1 ((w, .inr ⟨.disj l r s :: K, τ⟩) :: others)
      ((w ++ [0], .inr ⟨l.goals s ++ K, τ⟩) :: (w ++ [1], .inr ⟨r.goals s ++ K, τ⟩) :: others) := by
  refine goes_step (fun s b same => by simp [control] at same) ?_
  simp only [control, Naming.act, Naming.place, renameItem_inr, rename_agenda, List.map_append,
    Body.map_goals, back_from_split]
  rfl

theorem goes_ifThen {t y : Body A} :
    Goes does u 1 ((w, .inr ⟨.ifThen t y s :: K, τ⟩) :: others)
      ((w ++ [0], .inr ⟨t.goals w ++ .commit w :: (y.goals s ++ K), τ⟩) :: others) := by
  refine goes_step (fun s b same => by simp [control] at same) ?_
  simp only [control, Naming.act, Naming.place, renameItem_inr, rename_agenda, List.map_append,
    List.map_cons, rename_commit, Body.map_goals, back_from_split]
  rfl

theorem goes_ifThenElse {t y n : Body A} :
    Goes does u 1 ((w, .inr ⟨.ifThenElse t y n s :: K, τ⟩) :: others)
      ((w ++ [0], .inr ⟨t.goals (w ++ [0]) ++ .commit w :: (y.goals s ++ K), τ⟩) ::
        (w ++ [1], .inr ⟨n.goals s ++ K, τ⟩) :: others) := by
  refine goes_step (fun s b same => by simp [control] at same) ?_
  simp only [control, Naming.act, rename_agenda, List.map_append, List.map_cons, rename_commit,
    Body.map_goals, back_from_fork]
  rfl

theorem goes_softIfThenElse {t y n : Body A} :
    Goes does u 1 ((w, .inr ⟨.softIfThenElse t y n s :: K, τ⟩) :: others)
      ((w ++ [0], .inr ⟨t.goals (w ++ [0]) ++ .commit (w ++ [1]) :: (y.goals s ++ K), τ⟩) ::
        (w ++ [1], .inr ⟨n.goals s ++ K, τ⟩) :: others) := by
  refine goes_step (fun s b same => by simp [control] at same) ?_
  simp only [control, Naming.act, rename_agenda, List.map_append, List.map_cons, rename_commit,
    Body.map_goals, back_from_fork]
  rfl

/-- The branches that an atomic goal leaves, before their node is known. -/
def branches (bodies : List (Body A × σ)) : List (σ ⊕ Branch A σ (Option (List ℕ))) :=
  bodies.map fun next => .inr ⟨next.1.goals none, next.2⟩

theorem goes_atom {a : A} {bodies : List (Body A × σ)} (step : does a τ = .ok bodies) :
    Goes does u 1 ((w, .inr ⟨.atom a :: K, τ⟩) :: others)
      ((addresses.place w 0 (branches bodies)).map (continuedBy K) ++ others) := by
  have move : control does (List ℕ) ⟨.atom a :: K, τ⟩ =
      .split ((branches bodies).map (Sum.map id fun b => b.andThen (K.map (rename some)))) := by
    simp only [control, step, branches, List.map_map]
    rfl
  refine goes_step (fun s b same => by rw [move] at same; cases same) ?_
  rw [move]
  simp only [Naming.act, place_continued]

theorem place_branch {body : Body A} {bodies : List (Body A × σ)} (i : ℕ) :
    addresses.place u i (branches ((body, τ) :: bodies)) =
      (u ++ [i], .inr ⟨body.goals u, τ⟩) :: addresses.place u (i + 1) (branches bodies) := by
  simp only [branches, List.map_cons, Naming.place, renameItem_inr, rename_agenda, Body.map_goals]
  rfl

theorem place_ne_nil {bodies : List (Body A × σ)} {i : ℕ} :
    addresses.place u i (branches bodies) ≠ [] ↔ bodies ≠ [] := by
  rcases bodies with _ | ⟨⟨body, τ⟩, bodies⟩
  · simp [branches, Naming.place]
  · simp [place_branch]

end Steps

section Calls

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {R : Errors Term Store Rel Op ε} {does : Atomic (Atom Rel Op Term) Store ε} {u w : List ℕ}
  {τ τ' : Store} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {others : Waiting (Branch (Atom Rel Op Term) Store) Store}

theorem goes_op {goal : Local Term Op} (same : does (.op goal) τ = (perform S R goal τ).bodies)
    (yes : perform S R goal τ = .yes τ') :
    Goes does u 1 ((w, .inr ⟨.atom (.op goal) :: K, τ⟩) :: others)
      ((w ++ [0], .inr ⟨K, τ'⟩) :: others) := by
  rw [yes] at same
  have go := goes_atom (u := u) (w := w) (K := K) (others := others) same
  rw [place_branch] at go
  exact go

theorem goes_op_fails {goal : Local Term Op}
    (same : does (.op goal) τ = (perform S R goal τ).bodies) (no : perform S R goal τ = .no) :
    Goes does u 1 ((w, .inr ⟨.atom (.op goal) :: K, τ⟩) :: others) others := by
  rw [no] at same
  exact goes_atom same

/-- The goals of a clause that a call has entered, and the store in which they start. -/
def entering (a : Activation Term Store (Text L Rel Op)) : Body (Atom Rel Op Term) × Store :=
  (a.body.map (instAtom L a.frame), a.store)

variable (S) in
/-- **What becomes of the clauses that are tried for a call.** A clause that the call matches leads
to its body. A clause that the call does not match leads to nothing. Or it leads to a branch that
fails when its turn comes, if the search has not looked closely enough to see this at once. -/
inductive Tried (args : List Term) (σ : Store) :
    List (Rule L (Text L Rel Op)) → List (Body (Atom Rel Op Term) × Store) → Prop
  | nil : Tried args σ [] []
  | enters {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
      {a : Activation Term Store (Text L Rel Op)} {bodies : List (Body (Atom Rel Op Term) × Store)} :
      enterOne S args σ rule = some a → Tried args σ rules bodies →
        Tried args σ (rule :: rules) (entering a :: bodies)
  | fails {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
      {rest : Body (Atom Rel Op Term)} {τ : Store}
      {bodies : List (Body (Atom Rel Op Term) × Store)} :
      enterOne S args σ rule = none → Tried args σ rules bodies →
        Tried args σ (rule :: rules) ((.fail rest, τ) :: bodies)
  | nothing {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
      {bodies : List (Body (Atom Rel Op Term) × Store)} :
      enterOne S args σ rule = none → Tried args σ rules bodies →
        Tried args σ (rule :: rules) bodies

theorem Tried.length_le {args : List Term} {rules : List (Rule L (Text L Rel Op))}
    {bodies : List (Body (Atom Rel Op Term) × Store)} (tried : Tried S args τ rules bodies) :
    bodies.length ≤ rules.length := by
  induction tried with
  | nil => exact le_rfl
  | enters _ _ ih => exact Nat.succ_le_succ ih
  | fails _ _ ih => exact Nat.succ_le_succ ih
  | nothing _ _ ih => exact ih.trans (Nat.le_succ _)

/-- A clause that the call matches is the next branch. -/
theorem Tried.entered {args : List Term} {rule : Rule L (Text L Rel Op)}
    {rules : List (Rule L (Text L Rel Op))} {a : Activation Term Store (Text L Rel Op)}
    {bodies : List (Body (Atom Rel Op Term) × Store)}
    (tried : Tried S args τ (rule :: rules) bodies) (enters : enterOne S args τ rule = some a) :
    ∃ later, bodies = entering a :: later ∧ Tried S args τ rules later := by
  cases tried with
  | enters enters' rest =>
      obtain rfl := Option.some.inj (enters.symm.trans enters')
      exact ⟨_, rfl, rest⟩
  | fails none_ _ => exact absurd (none_.symm.trans enters) nofun
  | nothing none_ _ => exact absurd (none_.symm.trans enters) nofun

/-- The goals of a clause's text, over the terms of its frame. Its cuts commit to `s`. -/
abbrev textGoals {T : Type} {k : ℕ} (frame : Fin k → Term) (s : T) (text : Text L Rel Op k) :
    List (Pending (Atom Rel Op Term) T) := (text.map (instAtom L frame)).goals s

theorem textGoals_append {T : Type} {k : ℕ} (frame : Fin k → Term) (s : T)
    (a b : Text L Rel Op k) :
    textGoals frame s (a.append b) = textGoals frame s a ++ textGoals frame s b := by
  rw [textGoals, Body.map_append, Body.goals_append]

/-- The clauses that Prolog's search enters, if some that the call does not match are left out. -/
theorem Bounded.tried {Ω : Type} {X : ExactStore S} {V : TermValues L X} {D : Set Ω}
    {world : X.Valuation → Ω} {args : List Term} {as : Pattern Ω V.Value}
    (bounded : Bounded V D world τ args as) {rules kept : List (Rule L (Text L Rel Op))}
    (sifted : Sifted V D as rules kept) :
    Tried S args τ kept ((rules.filterMap (enterOne S args τ)).map entering) := by
  induction sifted with
  | nil => exact .nil
  | @keep rule rules kept _ ih =>
      cases enters : enterOne S args τ rule with
      | none =>
          rw [List.filterMap_cons_none enters]
          exact .nothing enters ih
      | some a =>
          rw [List.filterMap_cons_some enters]
          exact .enters enters ih
  | skip misses _ ih =>
      rw [List.filterMap_cons_none (bounded.misses misses)]
      exact ih

theorem filter_inside {B : Type → Type} {α : Type} {c : Waiting B α} {s : List ℕ}
    (inside : ∀ e ∈ c, s <+: e.1) : c.filter (fun e => !addresses.covers s e.1) = [] :=
  List.filter_eq_nil_iff.mpr fun e member => by simp [addresses, inside e member]

theorem filter_outside {B : Type → Type} {α : Type} {c : Waiting B α} {s : List ℕ}
    (outside : ∀ e ∈ c, ¬ s <+: e.1) : c.filter (fun e => !addresses.covers s e.1) = c :=
  List.filter_eq_self.mpr fun e member => by simp [addresses, outside e member]

section Opened

variable {k : ℕ} {frame : Fin k → Term} {s : List ℕ} {l r t y e rest : Text L Rel Op k}

theorem opens_disj : Goes does u 1 ((w, .inr ⟨textGoals frame s (.disj l r rest), τ⟩) :: others)
    ((w ++ [0], .inr ⟨textGoals frame s (l.append rest), τ⟩) ::
      (w ++ [1], .inr ⟨textGoals frame s (r.append rest), τ⟩) :: others) := by
  rw [textGoals_append, textGoals_append]
  exact goes_disj

theorem opens_ifThen : Goes does u 1
    ((w, .inr ⟨textGoals frame s (.ifThen t y rest), τ⟩) :: others)
    ((w ++ [0], .inr ⟨textGoals frame w t ++ .commit w :: textGoals frame s (y.append rest), τ⟩) ::
      others) := by
  rw [textGoals_append]
  exact goes_ifThen

theorem opens_ifThenElse : Goes does u 1
    ((w, .inr ⟨textGoals frame s (.ifThenElse t y e rest), τ⟩) :: others)
    ((w ++ [0], .inr ⟨textGoals frame (w ++ [0]) t ++
        .commit w :: textGoals frame s (y.append rest), τ⟩) ::
      (w ++ [1], .inr ⟨textGoals frame s (e.append rest), τ⟩) :: others) := by
  rw [textGoals_append, textGoals_append]
  exact goes_ifThenElse

theorem opens_softIfThenElse : Goes does u 1
    ((w, .inr ⟨textGoals frame s (.softIfThenElse t y e rest), τ⟩) :: others)
    ((w ++ [0], .inr ⟨textGoals frame (w ++ [0]) t ++
        .commit (w ++ [1]) :: textGoals frame s (y.append rest), τ⟩) ::
      (w ++ [1], .inr ⟨textGoals frame s (e.append rest), τ⟩) :: others) := by
  rw [textGoals_append, textGoals_append]
  exact goes_softIfThenElse

end Opened

end Calls

/-! ## What an evaluation means -/

section Meaning

variable {Term Store Rel Op ε Ω : Type} {ι : Type*} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) (D : Set Ω)
  (world : X.Valuation → Ω)

/-- **A search that does for the goals of an evaluation what Prolog does.** `moments` are the ways in
which atomic goals may be done from now on, and `i₀` is the present one.

* `op`: unifications, tests and primitives do at every moment what they do now, with the errors `R`.
* `call`: a call of a procedure that exists leads at present to the clauses that are tried for it
  (`Tried`). About calls at later moments nothing is assumed. If the evaluation is `precise`, it
  tries exactly the clauses for which the search makes a branch.
* `lasting`: a call that a refutation may inspect leads to these clauses at every moment, also if more
  is known of its arguments than the pattern says.

Everything else that the search may have to do is left open. -/
structure Does (R : Errors Term Store Rel Op ε) (tries : ClausesTried Rel Ω V)
    (moments : ι → Atomic (Atom Rel Op Term) Store ε) (i₀ : ι) (precise : Prop) : Prop where
  op : ∀ i (goal : Local Term Op) (σ : Store),
    moments i (.op goal) σ = (perform S R goal σ).bodies
  call : ∀ {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
    {args : List Term} {σ : Store}, R.unknown rel = none → tries.now rel as rules →
      Called V D world σ args as → ∃ bodies, moments i₀ (.call rel args) σ = .ok bodies ∧
        Tried S args σ rules bodies ∧ (precise → bodies.length = rules.length)
  lasting : ∀ i {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
    {args : List Term} {σ : Store}, R.unknown rel = none → tries.lasting rel as rules →
      Bounded V D world σ args as → ∃ bodies, moments i (.call rel args) σ = .ok bodies ∧
        Tried S args σ rules bodies

variable (moments : ι → Atomic (Atom Rel Op Term) Store ε) (precise : Prop)

/-- **What it means that a body comes to a result**, at the moment `i`. Wherever a store tells of the
clause's variables what is known of them, the search of the body, at the node `w`, with cuts that
commit to `s`, comes to this result, whatever else waits in `s`. If a cut was passed, nothing else
waits then. `b` says whether anything of its own waits. -/
def BodyHolds (i : ι) (n : ℕ) (b : Bool) {k : ℕ} (d : Demand) (text : Text L Rel Op k)
    (env : Knowledge Ω V.Value k) (cut : Bool) (result : Option (Knowledge Ω V.Value k)) : Prop :=
  ∀ (σ₀ σ : Store) (C : X.Valuation → (Fin k → V.Value) → Prop) (frame : Fin k → Term)
    (s w : List ℕ) (others : Waiting (Branch (Atom Rel Op Term) Store) Store),
    Tells V D world σ₀ C frame env σ → Beside s w others →
      Comes (moment (moments i)) (fun j => moment (moments j)) precise s n
        ((w, .inr ⟨textGoals frame s text, σ⟩) :: others) d w others cut b
          (result.map fun env' => Tells V D world σ₀ C frame env')

/-- **What it means that some clauses come to a result**, at the moment `i`. Wherever the call is
made as `as` says, the search of what the clauses lead to comes to this result. -/
def ClausesHold (i : ι) (n : ℕ) (b : Bool) (d : Demand) (rules : List (Rule L (Text L Rel Op)))
    (as : Pattern Ω V.Value) (result : Option (List (Ω → V.Value))) : Prop :=
  ∀ (σ : Store) (args : List Term) (u : List ℕ) (j : ℕ)
    (bodies : List (Body (Atom Rel Op Term) × Store)), Called V D world σ args as →
      Tried S args σ rules bodies → (precise → bodies.length = rules.length) →
        Comes (moment (moments i)) (fun j => moment (moments j)) precise u n
          (addresses.place u j (branches bodies)) d u [] false b
            (result.map fun out => Returned V world σ args out)

/-- The meaning of what an evaluation finds out, at the moment `i`. The search makes at least `n`
steps for it, and leaves something waiting if `b` says so. -/
def Claim.Holds (i : ι) (n : ℕ) (b : Bool) : Claim Rel Ω V → Prop
  | .body d text env cut result =>
      BodyHolds V D world moments precise i n b d text env cut result
  | .clauses d rules as result =>
      ClausesHold V D world moments precise i n b d rules as result

/-- **The search comes from the goals `text` of a body to its goals `text'`**, after at least `n`
steps, and then `env'` is known. What it leaves behind on the way (`left`) waits below the node
where the body was. If the only answer was `asked` of what lies between, nothing comes of this
whenever its turn comes, and `b` says whether there is anything. -/
def Arrives (i : ι) (n : ℕ) (b : Bool) (asked : Demand) {k : ℕ} (text : Text L Rel Op k)
    (env : Knowledge Ω V.Value k) (text' : Text L Rel Op k) (env' : Knowledge Ω V.Value k) : Prop :=
  ∀ (σ₀ σ : Store) (C : X.Valuation → (Fin k → V.Value) → Prop) (frame : Fin k → Term)
    (s w : List ℕ) (others : Waiting (Branch (Atom Rel Op Term) Store) Store),
    Tells V D world σ₀ C frame env σ → Beside s w others →
      ∃ m w' σ' left, n ≤ m ∧ Tells V D world σ₀ C frame env' σ' ∧ Beside w w' left ∧
        Goes (moments i) s m ((w, .inr ⟨textGoals frame s text, σ⟩) :: others)
            ((w', .inr ⟨textGoals frame s text', σ'⟩) :: (left ++ others)) ∧
          (asked = .only → Whenever (fun j => moment (moments j)) s (left ++ others) others) ∧
            (asked = .only → left ≠ [] → b = true) ∧
              (asked = .only → precise → b = true → left ≠ [])

variable {V D world moments precise} {i : ι} {n n' : ℕ} {b b' : Bool} {d d' asked : Demand}

section Bodies

variable {k : ℕ} {env env' : Knowledge Ω V.Value k} {inner passed : Bool}
  {result : Option (Knowledge Ω V.Value k)} {l r t y e rest : Text L Rel Op k}
  {R : Errors Term Store Rel Op ε}

/-- Where nothing is left behind, nothing has to be said of it. -/
theorem nothing_left {s : List ℕ} {others : Waiting (Branch (Atom Rel Op Term) Store) Store} :
    (asked = .only → Whenever (fun j => moment (moments j)) s ([] ++ others) others) ∧
      (asked = .only → ([] : Waiting (Branch (Atom Rel Op Term) Store) Store) ≠ [] →
        false = true) ∧
        (asked = .only → precise → false = true →
          ([] : Waiting (Branch (Atom Rel Op Term) Store) Store) ≠ []) :=
  ⟨fun _ _ => ⟨0, .same _⟩, fun _ none_ => (none_ rfl).elim, fun _ _ => nofun⟩

theorem BodyHolds.done : BodyHolds V D world moments precise i 0 false d (.nil : Text L Rel Op k)
    env false (some env) := by
  intro σ₀ σ C frame s w others tells beside
  exact ⟨w, σ, [], false, ⟨⟨0, le_rfl, .same _⟩, tells, List.prefix_rfl, by simp, beside, nofun,
    fun _ _ => ⟨0, .same _⟩, fun _ => nofun, fun _ none_ => (none_ rfl).elim, fun _ _ => nofun⟩⟩

theorem BodyHolds.fail :
    BodyHolds V D world moments precise i 1 b d (.fail rest) env false none := by
  intro σ₀ σ C frame s w others tells beside
  exact ⟨1, le_rfl, goes_fail⟩

theorem BodyHolds.cut (after : BodyHolds V D world moments precise i n b d rest env passed result) :
    BodyHolds V D world moments precise i (n + 1) b d (.cut rest) env true result := by
  intro σ₀ σ C frame s w others tells beside
  have first := goes_commit (does := moments i) (u := s) (w := w) (s := s)
    (K := textGoals frame s rest) (τ := σ) (others := others) List.prefix_rfl
  rw [filter_inside beside.inside] at first
  exact ((after σ₀ σ C frame s w [] tells (Beside.nil beside.above)).passed beside).after first
    (by omega)

/-- **What the goals come to where the search arrives, the body comes to.** If something may be left
behind on the way, it has to be cut away, or nobody may ask for it. -/
theorem Arrives.holds {m : ℕ} {text text' : Text L Rel Op k}
    (arrives : Arrives V D world moments precise i n b asked text env text' env')
    (after : BodyHolds V D world moments precise i n' b' d text' env' passed result)
    (why : asked = .only ∨ passed = true ∨ d = .first ∧ result.isSome = true)
    (total : m ≤ n + n') :
    BodyHolds V D world moments precise i m (b' || (!passed && b)) d text env passed result := by
  intro σ₀ σ C frame s w others tells beside
  obtain ⟨k, w', σ', left, enough, tells', below, goes, later, seen, truly⟩ :=
    arrives σ₀ σ C frame s w others tells beside
  exact (Comes.behind ⟨i, rfl⟩ below.above below.inside later seen truly
    (by simpa only [Option.isSome_map] using why)
      (after _ _ _ _ _ _ _ tells' (below.join beside))).after goes (by omega)

/-- The same, if nothing is left behind. -/
theorem Arrives.holds_clean {m : ℕ} {text text' : Text L Rel Op k}
    (arrives : Arrives V D world moments precise i n false asked text env text' env')
    (after : BodyHolds V D world moments precise i n' b' d text' env' passed result)
    (why : asked = .only ∨ passed = true ∨ d = .first ∧ result.isSome = true)
    (total : m ≤ n + n') :
    BodyHolds V D world moments precise i m b' d text env passed result := by
  have holds := arrives.holds after why total
  rwa [Bool.and_false, Bool.or_false] at holds

theorem Arrives.goal {goal : Local (L.Tmpl k) Op}
    (same : ∀ goal σ, moments i (.op goal) σ = (perform S R goal σ).bodies)
    (performs : Performs V D R env goal (some env')) :
    Arrives V D world moments precise i 1 false .only (.atom (.op goal) rest) env rest env' := by
  intro σ₀ σ C frame s w others tells beside
  obtain ⟨σ', yes, tells'⟩ := performs.yes tells
  exact ⟨1, w ++ [0], σ', [], le_rfl, tells', Beside.nil (List.prefix_append ..),
    goes_op (same _ _) yes, nothing_left⟩

theorem BodyHolds.goalFails {goal : Local (L.Tmpl k) Op}
    (same : ∀ goal σ, moments i (.op goal) σ = (perform S R goal σ).bodies)
    (performs : Performs V D R env goal none) :
    BodyHolds V D world moments precise i 1 b d (.atom (.op goal) rest) env false none := by
  intro σ₀ σ C frame s w others tells beside
  exact ⟨1, le_rfl, goes_op_fails (same _ _) (performs.no tells)⟩

/-- **The search comes back from a call.** `calls`: at this moment the call leads to the clauses
`rules`. -/
theorem Arrives.returned {rel : Rel} {args : List (L.Tmpl k)} {as : Pattern Ω V.Value}
    {rules : List (Rule L (Text L Rel Op))} {out : List (Ω → V.Value)}
    (calls : ∀ {args : List Term} {σ : Store}, Called V D world σ args as →
      ∃ bodies, moments i (.call rel args) σ = .ok bodies ∧ Tried S args σ rules bodies ∧
        (precise → bodies.length = rules.length))
    (asks : Asks V D env args as)
    (callee : ClausesHold V D world moments precise i n b asked rules as (some out))
    (adds : Adds V D env (fun ω f => valuesAt V args f = out.map fun x => x ω) env') :
    Arrives V D world moments precise i (n + 1) b asked (.atom (.call rel args) rest) env rest
      env' := by
  intro σ₀ σ C frame s w others tells beside
  have called := tells.called asks
  obtain ⟨bodies, step, tried, all⟩ := calls called
  obtain ⟨m, w', σ', left, enough, returned, -, below, goes, later, seen, truly⟩ :=
    (callee σ _ w 0 bodies called tried all).succeeds_within (others := others) beside.above
      (textGoals frame s rest) fun e member => (beside.apart e member).1
  exact ⟨1 + m, w', σ', left, by omega, tells.returned adds returned, below,
    (goes_atom step).trans goes, fun only_ => later only_ others fun e member =>
      (beside.apart e member).1, seen, truly⟩

theorem BodyHolds.callFails {rel : Rel} {args : List (L.Tmpl k)} {as : Pattern Ω V.Value}
    {rules : List (Rule L (Text L Rel Op))}
    (calls : ∀ {args : List Term} {σ : Store}, Called V D world σ args as →
      ∃ bodies, moments i (.call rel args) σ = .ok bodies ∧ Tried S args σ rules bodies ∧
        (precise → bodies.length = rules.length))
    (asks : Asks V D env args as)
    (callee : ClausesHold V D world moments precise i n b d' rules as none) :
    BodyHolds V D world moments precise i (n + 1) b' d (.atom (.call rel args) rest) env false
      none := by
  intro σ₀ σ C frame s w others tells beside
  have called := tells.called asks
  obtain ⟨bodies, step, tried, all⟩ := calls called
  obtain ⟨m, enough, fails⟩ := (callee σ _ w 0 bodies called tried all).fails_within
    (others := others) beside.above (textGoals frame s rest) fun e member => (beside.apart e member).1
  exact ⟨1 + m, by omega, (goes_atom step).trans fails⟩

/-- The second of two branches waits beside the first. -/
theorem beside_second {B : Type → Type} {α : Type} (w : List ℕ) (x : α ⊕ B (List ℕ)) :
    Beside w (w ++ [0]) [(w ++ [1], x)] where
  above := List.prefix_append ..
  inside e member := by
    obtain rfl := List.mem_singleton.mp member
    exact List.prefix_append ..
  apart e member := by
    obtain rfl := List.mem_singleton.mp member
    exact children_separate w (by decide)
  separate := List.pairwise_singleton _ _

/-- The left part of a disjunction is searched while the right part waits. -/
theorem Arrives.left : Arrives V D world moments precise i 1 false .first (.disj l r rest) env
    (l.append rest) env := by
  intro σ₀ σ C frame s w others tells beside
  exact ⟨1, w ++ [0], σ, [(w ++ [1], .inr ⟨textGoals frame s (r.append rest), σ⟩)], le_rfl, tells,
    beside_second w _, opens_disj, nofun, nofun, nofun⟩

/-- The left part of a disjunction has succeeded. The right part waits, and comes to nothing whenever
its turn comes. -/
theorem BodyHolds.onlyLeft
    (first : BodyHolds V D world moments precise i n b .only (l.append rest) env false (some env'))
    (refuted : ∀ j, BodyHolds V D world moments precise j n' b' d' (r.append rest) env passed none) :
    BodyHolds V D world moments precise i (n + 1) true .only (.disj l r rest) env passed
      (some env') := by
  intro σ₀ σ C frame s w others tells beside
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (r.append rest), σ⟩)
  have go := Comes.alone (waits₁ := true) second.above second.inside
    (first _ _ _ _ _ _ _ tells (second.join beside))
      (fun j =>
        let ⟨m, _, steps⟩ := refuted j σ₀ σ C frame s (w ++ [1]) others tells
          (beside.down (List.prefix_append ..))
        ⟨m, steps⟩)
      (fun _ => List.cons_ne_nil _ _) (fun _ => rfl) fun _ _ => List.cons_ne_nil _ _
  rw [Bool.or_true] at go
  exact go.after opens_disj (by omega)

/-- The left part of a disjunction has failed without a cut, and the right part is searched. -/
theorem Arrives.right
    (first : BodyHolds V D world moments precise i n b d' (l.append rest) env false none) :
    Arrives V D world moments precise i (n + 1) false .only (.disj l r rest) env (r.append rest)
      env := by
  intro σ₀ σ C frame s w others tells beside
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (r.append rest), σ⟩)
  obtain ⟨m, enough, fails⟩ := first _ _ _ _ _ _ _ tells (second.join beside)
  exact ⟨1 + m, w ++ [1], σ, [], by omega, tells, Beside.nil (List.prefix_append ..),
    opens_disj.trans fails, nothing_left⟩

/-- **The arrow after a condition** that has succeeded: what is left of the condition is gone, and
what waits beside the node to which the arrow commits is still there. -/
theorem goes_arrow {s x w' : List ℕ} {K : List (Pending (Atom Rel Op Term) (List ℕ))} {σ' : Store}
    {does : Atomic (Atom Rel Op Term) Store ε}
    {left others : Waiting (Branch (Atom Rel Op Term) Store) Store} (above : s <+: x)
    (inside : ∀ e ∈ left, x <+: e.1) (outside : ∀ e ∈ others, ¬ x <+: e.1) :
    Goes does s 1 ((w', .inr ⟨.commit x :: K, σ'⟩) :: (left ++ others))
      ((w', .inr ⟨K, σ'⟩) :: others) := by
  have first := goes_commit (does := does) (w := w') (K := K) (τ := σ') (others := left ++ others)
    above
  rwa [List.filter_append, filter_inside inside, filter_outside outside, List.nil_append] at first

/-- A condition has succeeded, and what else it could answer is cut away. -/
theorem Arrives.ifThen
    (first : BodyHolds V D world moments precise i n b .first t env inner (some env')) :
    Arrives V D world moments precise i (n + 2) false .only (.ifThen t y rest) env (y.append rest)
      env' := by
  intro σ₀ σ C frame s w others tells beside
  have below : w <+: w ++ [0] := List.prefix_append ..
  obtain ⟨m, w', σ', left, enough, tells', below', beside', goes, -⟩ :=
    (first σ₀ σ C frame w (w ++ [0]) [] tells (Beside.nil below)).succeeds_within
      (others := others) beside.above (.commit w :: textGoals frame s (y.append rest))
        fun e member => (beside.apart e member).1
  exact ⟨1 + m + 1, w', σ', [], by omega, tells', Beside.nil (below.trans below'),
    (opens_ifThen.trans goes).trans (goes_arrow beside.above beside'.inside
      fun e member => (beside.apart e member).1), nothing_left⟩

theorem BodyHolds.ifThenFails
    (first : BodyHolds V D world moments precise i n b d' t env inner none) :
    BodyHolds V D world moments precise i (n + 1) b' d (.ifThen t y rest) env false none := by
  intro σ₀ σ C frame s w others tells beside
  obtain ⟨m, enough, fails⟩ :=
    (first σ₀ σ C frame w (w ++ [0]) [] tells (Beside.nil (List.prefix_append ..))).fails_within
      (others := others) beside.above (.commit w :: textGoals frame s (y.append rest))
        fun e member => (beside.apart e member).1
  exact ⟨1 + m, by omega, opens_ifThen.trans fails⟩

theorem Arrives.thenBranch
    (first : BodyHolds V D world moments precise i n b .first t env inner (some env')) :
    Arrives V D world moments precise i (n + 2) false .only (.ifThenElse t y e rest) env
      (y.append rest) env' := by
  intro σ₀ σ C frame s w others tells beside
  have below : w <+: w ++ [0] := List.prefix_append ..
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (e.append rest), σ⟩)
  obtain ⟨m, w', σ', left, enough, tells', below', beside', goes, -⟩ :=
    (first σ₀ σ C frame (w ++ [0]) (w ++ [0]) [] tells (Beside.nil List.prefix_rfl)).succeeds_within
      (others := _ ++ others) (beside.above.trans below)
        (.commit w :: textGoals frame s (y.append rest))
          fun e member => ((second.join beside).apart e member).1
  have arrow := goes_arrow (does := moments i) (w' := w') (σ' := σ')
    (K := textGoals frame s (y.append rest)) (left := left ++ _) (others := others) beside.above
      (fun e member => (List.mem_append.mp member).elim
        (fun member => below.trans (beside'.inside e member)) (second.inside e))
      fun e member => (beside.apart e member).1
  rw [List.append_assoc] at arrow
  exact ⟨1 + m + 1, w', σ', [], by omega, tells', Beside.nil (below.trans below'),
    (opens_ifThenElse.trans goes).trans arrow, nothing_left⟩

/-- A condition has failed. -/
theorem Arrives.elseBranch
    (first : BodyHolds V D world moments precise i n b d' t env inner none) :
    Arrives V D world moments precise i (n + 1) false .only (.ifThenElse t y e rest) env
      (e.append rest) env := by
  intro σ₀ σ C frame s w others tells beside
  have below : w <+: w ++ [0] := List.prefix_append ..
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (e.append rest), σ⟩)
  obtain ⟨m, enough, fails⟩ :=
    (first σ₀ σ C frame (w ++ [0]) (w ++ [0]) [] tells (Beside.nil List.prefix_rfl)).fails_within
      (others := _ ++ others) (beside.above.trans below)
        (.commit w :: textGoals frame s (y.append rest))
          fun e member => ((second.join beside).apart e member).1
  exact ⟨1 + m, w ++ [1], σ, [], by omega, tells, Beside.nil (List.prefix_append ..),
    opens_ifThenElse.trans fails, nothing_left⟩

/-- A soft condition has succeeded. What else it could answer is still there. -/
theorem Arrives.softThenBranch
    (first : BodyHolds V D world moments precise i n b asked t env inner (some env')) :
    Arrives V D world moments precise i (n + 2) b asked (.softIfThenElse t y e rest) env
      (y.append rest) env' := by
  intro σ₀ σ C frame s w others tells beside
  have below : w <+: w ++ [0] := List.prefix_append ..
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (e.append rest), σ⟩)
  obtain ⟨m, w', σ', left, enough, tells', below', beside', goes, later, seen, truly⟩ :=
    (first σ₀ σ C frame (w ++ [0]) (w ++ [0]) [] tells (Beside.nil List.prefix_rfl)).succeeds_within
      (others := [(w ++ [1], .inr ⟨textGoals frame s (e.append rest), σ⟩)] ++ others)
        (beside.above.trans below) (.commit (w ++ [1]) :: textGoals frame s (y.append rest))
          fun e member => ((second.join beside).apart e member).1
  have arrow := goes_commit (does := moments i) (u := s) (w := w') (s := w ++ [1])
    (K := textGoals frame s (y.append rest)) (τ := σ')
    (others := left ++ ([(w ++ [1], .inr ⟨textGoals frame s (e.append rest), σ⟩)] ++ others))
    (beside.above.trans (List.prefix_append ..))
  rw [List.filter_append, List.filter_append, filter_outside fun e member =>
      (below_separate (beside'.inside e member) (children_separate w (i := 0) (j := 1)
        (by decide))).2,
    filter_inside fun e member => (List.mem_singleton.mp member) ▸ List.prefix_rfl,
    filter_outside fun e member => (child_separate (beside.apart e member) 1).1,
    List.nil_append] at arrow
  exact ⟨1 + m + 1, w', σ', left, by omega, tells', ⟨below.trans below', fun e member =>
    below.trans (beside'.inside e member), beside'.apart, beside'.separate⟩,
      (opens_softIfThenElse.trans goes).trans arrow, fun only_ => later only_ others
        fun e member => (child_separate (beside.apart e member) 0).1, seen, truly⟩

theorem Arrives.softElseBranch
    (first : BodyHolds V D world moments precise i n b d' t env inner none) :
    Arrives V D world moments precise i (n + 1) false .only (.softIfThenElse t y e rest) env
      (e.append rest) env := by
  intro σ₀ σ C frame s w others tells beside
  have below : w <+: w ++ [0] := List.prefix_append ..
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (e.append rest), σ⟩)
  obtain ⟨m, enough, fails⟩ :=
    (first σ₀ σ C frame (w ++ [0]) (w ++ [0]) [] tells (Beside.nil List.prefix_rfl)).fails_within
      (others := _ ++ others) (beside.above.trans below)
        (.commit (w ++ [1]) :: textGoals frame s (y.append rest))
          fun e member => ((second.join beside).apart e member).1
  exact ⟨1 + m, w ++ [1], σ, [], by omega, tells, Beside.nil (List.prefix_append ..),
    opens_softIfThenElse.trans fails, nothing_left⟩

end Bodies

section Clauses

variable {rule : Rule L (Text L Rel Op)} {rules : List (Rule L (Text L Rel Op))}
  {as : Pattern Ω V.Value} {env env' : Knowledge Ω V.Value rule.slots} {passed : Bool}
  {result : Option (List (Ω → V.Value))} {out : List (Ω → V.Value)}

theorem ClausesHold.noClause : ClausesHold V D world moments precise i 0 b d
    ([] : List (Rule L (Text L Rel Op))) as none := by
  intro σ args u j bodies called tried all
  cases tried
  exact ⟨0, le_rfl, .same _⟩

theorem ClausesHold.misses (misses : Misses V D as rule.params)
    (later : ClausesHold V D world moments precise i n b d rules as result) :
    ClausesHold V D world moments precise i n b d (rule :: rules) as result := by
  intro σ args u j bodies called tried all
  cases tried with
  | enters enters _ => exact absurd ((called.misses misses).symm.trans enters) nofun
  | fails _ rest =>
      rw [place_branch]
      exact (later σ args u (j + 1) _ called rest fun sharp =>
        Nat.succ_injective (all sharp)).after goes_fail (by omega)
  | nothing _ rest =>
      refine later σ args u j _ called rest fun sharp => ?_
      have := all sharp
      have := rest.length_le
      simp only [List.length_cons] at *
      omega

theorem ClausesHold.nextClause (enters : Enters V D as rule.params env)
    (fails : BodyHolds V D world moments precise i n b d' rule.body env false none)
    (later : ClausesHold V D world moments precise i n' b' d rules as result) :
    ClausesHold V D world moments precise i (n + n') b' d (rule :: rules) as result := by
  intro σ args u j bodies called tried all
  obtain ⟨frame, σ', entersOne, tells⟩ := called.enters enters
  obtain ⟨bodies, rfl, rest⟩ := tried.entered entersOne
  rw [entering, place_branch]
  obtain ⟨m, enough, gone⟩ := fails _ _ _ _ _ _ _ tells (Beside.place u j (branches bodies))
  exact (later σ args u (j + 1) bodies called rest fun sharp =>
    Nat.succ_injective (all sharp)).after gone (by omega)

theorem ClausesHold.clauseCuts (enters : Enters V D as rule.params env)
    (fails : BodyHolds V D world moments precise i n b d' rule.body env true none) :
    ClausesHold V D world moments precise i n b' d (rule :: rules) as none := by
  intro σ args u j bodies called tried all
  obtain ⟨frame, σ', entersOne, tells⟩ := called.enters enters
  obtain ⟨bodies, rfl, -⟩ := tried.entered entersOne
  rw [entering, place_branch]
  exact fails _ _ _ _ _ _ _ tells (Beside.place u j _)

theorem ClausesHold.returns (enters : Enters V D as rule.params env)
    (body : BodyHolds V D world moments precise i n b d rule.body env passed (some env'))
    (why : passed = true ∨ d = .first) (yields : Yields V D env' rule.params out) :
    ClausesHold V D world moments precise i n b d (rule :: rules) as (some out) := by
  intro σ args u j bodies called tried all
  obtain ⟨frame, σ', entersOne, tells⟩ := called.enters enters
  obtain ⟨bodies, rfl, -⟩ := tried.entered entersOne
  rw [entering, place_branch]
  have beside := Beside.place (B := Branch (Atom Rel Op Term) Store) u j (branches bodies)
  exact Comes.close beside.above beside.inside (why.imp_right fun one => ⟨one, rfl⟩)
    ((body _ _ _ _ _ _ _ tells beside).imp (P' := Returned V world σ args out)
      fun τ tells => tells.returns yields)

theorem ClausesHold.returnsOnly (enters : Enters V D as rule.params env)
    (body : BodyHolds V D world moments precise i n b .only rule.body env false (some env'))
    (yields : Yields V D env' rule.params out)
    (refuted : ∀ j, ClausesHold V D world moments precise j n' b' d' rules as none) :
    ClausesHold V D world moments precise i n (b || !rules.isEmpty) .only (rule :: rules) as
      (some out) := by
  intro σ args u j bodies called tried all
  obtain ⟨frame, σ', entersOne, tells⟩ := called.enters enters
  obtain ⟨bodies, rfl, rest⟩ := tried.entered entersOne
  rw [entering, place_branch]
  have beside := Beside.place (B := Branch (Atom Rel Op Term) Store) u j (branches bodies)
  have comes := (body _ _ _ _ _ _ _ tells beside).imp (P' := Returned V world σ args out)
    fun τ tells => tells.returns yields
  have sharply : precise → bodies.length = rules.length := fun sharp =>
    Nat.succ_injective (all sharp)
  refine Comes.alone (cut := false) (others := []) beside.above beside.inside
    (by rw [List.append_nil]; exact comes) (fun later => ?_) nofun (fun some_ => ?_)
      fun sharp marked => ?_
  · obtain ⟨m, -, steps⟩ := refuted later σ args u (j + 1) bodies called rest sharply
    rw [List.append_nil]
    exact ⟨m, steps⟩
  · have less := rest.length_le
    cases rules with
    | nil =>
        exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp less)) (place_ne_nil.mp some_)
    | cons _ _ => rfl
  · refine place_ne_nil.mpr fun none_ => ?_
    have := sharply sharp
    rw [none_, List.length_nil, eq_comm, List.length_eq_zero_iff] at this
    rw [this] at marked
    cases marked

end Clauses

variable {m : ℕ} {tries : ClausesTried Rel Ω V} {R : Errors Term Store Rel Op ε} {i₀ : ι}

/-- Who asks for the only answer asks each goal for its only answer, unless a cut comes next. -/
theorem Evaluates.why {c : Bool} {k : ℕ} {text : Text L Rel Op k}
    {env : Knowledge Ω V.Value k} {passed : Bool} {result : Option (Knowledge Ω V.Value k)}
    (eval : Evaluates V D R tries c m n b (.body d text env passed result)) :
    text.demand d = .only ∨ passed = true ∨ d = .first ∧ result.isSome = true := by
  cases eval with
  | done =>
      cases d with
      | only => exact .inl rfl
      | first => exact .inr (.inr ⟨rfl, rfl⟩)
  | cut => exact .inr (.inl rfl)
  | _ => exact .inl rfl

/-! ### What is refuted by inspection -/

variable (V D world moments) in
/-- **What it means that something fails**, at the moment `i`: wherever a store leaves the values at most
this leeway, the search of the body, or of what the clauses lead to, comes to its end and shows
nothing. -/
def Inspected.Fails (i : ι) : Inspected Rel Ω V → Prop
  | .body (k := k) text K =>
      ∀ (σ : Store) (frame : Fin k → Term) (s w : List ℕ)
        (others : Waiting (Branch (Atom Rel Op Term) Store) Store),
        (∀ i, V.Knows σ (frame i)) → Leaves V D world K (fun v i => V.value v (frame i)) σ →
          Beside s w others →
            ∃ m, Goes (moments i) s m ((w, .inr ⟨textGoals frame s text, σ⟩) :: others) others
  | .clauses rules P =>
      ∀ (σ : Store) (args : List Term) (u : List ℕ) (j : ℕ)
        (bodies : List (Body (Atom Rel Op Term) × Store)), (∀ a ∈ args, V.Knows σ a) →
          Leaves V D world P (fun v => args.map (V.value v)) σ → Tried S args σ rules bodies →
            ∃ m, Goes (moments i) u m (addresses.place u j (branches bodies)) []

/-- A call that may be inspected leads to the clauses that are tried, at every moment. -/
theorem Inspectable.leads (does : Does V D world R tries moments i₀ precise) {k : ℕ}
    {K : Leeway Ω (Fin k → V.Value)} {rel : Rel} {args : List (L.Tmpl k)}
    {rules : List (Rule L (Text L Rel Op))} {P : Leeway Ω (List V.Value)}
    (looks : Inspectable V D R tries K rel args rules P) {σ : Store} {frame : Fin k → Term}
    (knows : ∀ i, V.Knows σ (frame i))
    (leaves : Leaves V D world K (fun v i => V.value v (frame i)) σ) (i : ι) :
    (∀ a ∈ instArgs L args frame, V.Knows σ a) ∧
      Leaves V D world P (fun v => (instArgs L args frame).map (V.value v)) σ ∧
        ∃ bodies, moments i (.call rel (instArgs L args frame)) σ = .ok bodies ∧
          Tried S (instArgs L args frame) σ rules bodies := by
  obtain ⟨as, allowed, tried⟩ := looks.tried
  have passed := leaves.passes looks.passes
  have known := V.knows_instArgs args knows
  refine ⟨known, passed, does.lasting i looks.known tried ⟨leaves.good, known, fun v member => ?_⟩⟩
  obtain ⟨inside, possible⟩ := passed.inside v member
  exact ⟨inside, allowed _ inside _ possible⟩

/-- **What is refuted by inspection fails at every moment**: the search comes to its end, and shows
nothing. -/
theorem Refuted.comes_to_nothing (does : Does V D world R tries moments i₀ precise) {done : Bool}
    {depth : ℕ} {q : Inspected Rel Ω V} (refuted : Refuted V D R tries done depth m q)
    (ended : done = true) (i : ι) : q.Fails V D world moments i := by
  have down : ∀ {s w : List ℕ} {others : Waiting (Branch (Atom Rel Op Term) Store) Store},
      Beside s w others → Beside s (w ++ [0]) others := fun beside =>
    beside.down (List.prefix_append ..)
  induction refuted with
  | stops => cases ended
  | fail => exact fun _ _ _ _ _ _ _ _ => ⟨1, goes_fail⟩
  | @unify _ _ _ _ _ _ l r _ narrows _ ih =>
      intro σ frame s w others knows leaves beside
      have knownL := V.knows_inst l knows
      have knownR := V.knows_inst r knows
      cases unified : S.unify (L.inst l frame) (L.inst r frame) σ with
      | none =>
          have no : perform S R ((Local.unify l r).map fun t => L.inst t frame) σ = .no :=
            congrArg Outcome.ofOption unified
          exact ⟨1, goes_op_fails (does.op i _ _) no⟩
      | some σ' =>
          have yes : perform S R ((Local.unify l r).map fun t => L.inst t frame) σ = .yes σ' :=
            congrArg Outcome.ofOption unified
          obtain ⟨m, steps⟩ := ih ended σ' frame s (w ++ [0]) others
            (fun i => (V.unify_good leaves.good knownL knownR unified).2 _ (knows i))
            (leaves.unify_some knownL knownR (fun v _ => by rw [V.value_inst, V.value_inst])
              narrows unified) (down beside)
          exact ⟨1 + m, (goes_op (does.op i _ _) yes).trans steps⟩
  | @clash _ _ _ _ l r _ never =>
      intro σ frame s w others knows leaves beside
      have none_ := leaves.unify_no (V.knows_inst l knows) (V.knows_inst r knows)
        (E := fun f => V.inst l f = V.inst r f) (fun v _ => by rw [V.value_inst, V.value_inst]) never
      have no : perform S R ((Local.unify l r).map fun t => L.inst t frame) σ = .no :=
        congrArg Outcome.ofOption none_
      exact ⟨1, goes_op_fails (does.op i _ _) no⟩
  | @holds _ _ _ _ _ op args _ decides _ ih =>
      intro σ frame s w others knows leaves beside
      obtain ⟨calm, yes⟩ := decides _ σ (leaves.among knows args)
      have calm' : R.test op (args.map fun t => L.inst t frame) σ = none := calm
      have yes' : S.test op (args.map fun t => L.inst t frame) σ = some true := yes.mpr rfl
      have holds : perform S R ((Local.test op args).map fun t => L.inst t frame) σ = .yes σ := by
        simp only [Local.map, perform, calm', yes']
      obtain ⟨m, steps⟩ := ih ended σ frame s (w ++ [0]) others knows leaves (down beside)
      exact ⟨1 + m, (goes_op (does.op i _ _) holds).trans steps⟩
  | @fails _ _ _ _ op args _ decides =>
      intro σ frame s w others knows leaves beside
      obtain ⟨calm, yes⟩ := decides _ σ (leaves.among knows args)
      have calm' : R.test op (args.map fun t => L.inst t frame) σ = none := calm
      have no : perform S R ((Local.test op args).map fun t => L.inst t frame) σ = .no := by
        cases tested : S.test op (args.map fun t => L.inst t frame) σ with
        | none => simp only [Local.map, perform, calm', tested]
        | some b =>
            cases b with
            | false => simp only [Local.map, perform, calm', tested]
            | true => exact absurd (yes.mp tested) Bool.false_ne_true
      exact ⟨1, goes_op_fails (does.op i _ _) no⟩
  | @value _ _ _ _ _ _ op args result g _ computes narrows _ ih =>
      intro σ frame s w others knows leaves beside
      obtain ⟨calm, r, computed, knownR, same⟩ := computes _ σ (leaves.among knows args)
      have calm' : R.prim op (args.map fun t => L.inst t frame) σ = none := calm
      have computed' : S.prim op (args.map fun t => L.inst t frame) σ = some r := computed
      have known := V.knows_inst result knows
      cases unified : S.unify (L.inst result frame) r σ with
      | none =>
          have no : perform S R ((Local.prim op args result).map fun t => L.inst t frame) σ =
              .no := by
            simp only [Local.map, perform, calm', computed', unified, Outcome.ofOption]
          exact ⟨1, goes_op_fails (does.op i _ _) no⟩
      | some σ' =>
          have yes : perform S R ((Local.prim op args result).map fun t => L.inst t frame) σ =
              .yes σ' := by
            simp only [Local.map, perform, calm', computed', unified, Outcome.ofOption]
          obtain ⟨m, steps⟩ := ih ended σ' frame s (w ++ [0]) others
            (fun i => (V.unify_good leaves.good known knownR unified).2 _ (knows i))
            (leaves.unify_some known knownR (fun v member => by
              rw [V.value_inst, same v member, V.values_inst]
              exact Iff.rfl) narrows unified) (down beside)
          exact ⟨1 + m, (goes_op (does.op i _ _) yes).trans steps⟩
  | @differs _ _ _ _ op args result g _ computes never =>
      intro σ frame s w others knows leaves beside
      obtain ⟨calm, r, computed, knownR, same⟩ := computes _ σ (leaves.among knows args)
      have calm' : R.prim op (args.map fun t => L.inst t frame) σ = none := calm
      have computed' : S.prim op (args.map fun t => L.inst t frame) σ = some r := computed
      have none_ := leaves.unify_no (V.knows_inst result knows) knownR
        (E := fun f => V.inst result f = g (valuesAt V args f)) (fun v member => by
          rw [V.value_inst, same v member, V.values_inst]
          exact Iff.rfl) never
      have no : perform S R ((Local.prim op args result).map fun t => L.inst t frame) σ = .no := by
        simp only [Local.map, perform, calm', computed', none_, Outcome.ofOption]
      exact ⟨1, goes_op_fails (does.op i _ _) no⟩
  | @noValue _ _ _ _ op args result _ without =>
      intro σ frame s w others knows leaves beside
      obtain ⟨calm, noResult⟩ := without _ σ (leaves.among knows args)
      have calm' : R.prim op (args.map fun t => L.inst t frame) σ = none := calm
      have noResult' : S.prim op (args.map fun t => L.inst t frame) σ = none := noResult
      have no : perform S R ((Local.prim op args result).map fun t => L.inst t frame) σ = .no := by
        simp only [Local.map, perform, calm', noResult']
      exact ⟨1, goes_op_fails (does.op i _ _) no⟩
  | @call _ _ _ _ _ _ _ rest _ _ looks _ ih =>
      intro σ frame s w others knows leaves beside
      obtain ⟨known, passed, bodies, step, led⟩ := looks.leads does knows leaves i
      obtain ⟨m, steps⟩ := ih ended σ _ w 0 bodies known passed led
      exact ⟨1 + m, (goes_atom step).trans (steps.within beside.above (textGoals frame s rest)
        fun e member => (beside.apart e member).1)⟩
  | noClause =>
      intro σ args u j bodies _ _ led
      cases led
      exact ⟨0, .same _⟩
  | misses never _ ih =>
      intro σ args u j bodies known leaves led
      cases led with
      | enters entered _ => exact absurd ((leaves.misses known never).symm.trans entered) nofun
      | fails _ rest =>
          rw [place_branch]
          obtain ⟨m, steps⟩ := ih ended σ args u (j + 1) _ known leaves rest
          exact ⟨1 + m, goes_fail.trans steps⟩
      | nothing _ rest => exact ih ended σ args u j _ known leaves rest
  | clause receives _ _ ih ih' =>
      intro σ args u j bodies known leaves led
      cases led with
      | enters entered rest =>
          obtain ⟨frame, σ', rfl, knows, leaves'⟩ := leaves.enters known receives entered
          rw [entering, place_branch]
          obtain ⟨m, steps⟩ := ih ended σ' frame u (u ++ [j]) _ knows leaves' (Beside.place u j _)
          obtain ⟨m', steps'⟩ := ih' ended σ args u (j + 1) _ known leaves rest
          exact ⟨m + m', steps.trans steps'⟩
      | fails _ rest =>
          rw [place_branch]
          obtain ⟨m, steps⟩ := ih' ended σ args u (j + 1) _ known leaves rest
          exact ⟨1 + m, goes_fail.trans steps⟩
      | nothing _ rest => exact ih' ended σ args u j _ known leaves rest

/-- A call fails of which all clauses are refuted by inspection. -/
theorem BodyHolds.callRefuted (does : Does V D world R tries moments i₀ precise) {k depth : ℕ}
    {rel : Rel} {args : List (L.Tmpl k)} {rest : Text L Rel Op k} {env : Knowledge Ω V.Value k}
    {rules : List (Rule L (Text L Rel Op))} {P : Leeway Ω (List V.Value)}
    (looks : Inspectable V D R tries env.leeway rel args rules P)
    (refuted : Refuted V D R tries true depth m (.clauses rules P)) :
    BodyHolds V D world moments precise i 1 b d (.atom (.call rel args) rest) env false none := by
  intro σ₀ σ C frame s w others tells beside
  obtain ⟨known, passed, bodies, step, led⟩ := looks.leads does tells.told.knows tells.leaves i
  obtain ⟨m, steps⟩ := refuted.comes_to_nothing does rfl i σ _ w 0 bodies known passed led
  exact ⟨1 + m, by omega, (goes_atom step).trans (steps.within beside.above
    (textGoals frame s rest) fun e member => (beside.apart e member).1)⟩

/-- **What an evaluation finds out, the search finds out**, and the mark says whether the search
leaves anything waiting. If the evaluation has entered clauses for a call, this holds at the present
moment. If it has not, it holds at every later moment. -/
theorem Evaluates.holds (does : Does V D world R tries moments i₀ precise) {c : Bool}
    {claim : Claim Rel Ω V} (eval : Evaluates V D R tries c m n b claim) :
    ∀ i, (c = true → i = i₀) → claim.Holds V D world moments precise i n b := by
  induction eval with
  | done => exact fun _ _ => BodyHolds.done
  | fail => exact fun _ _ => BodyHolds.fail
  | cut _ ih => exact fun i same => BodyHolds.cut (ih i same)
  | goal did _ ih =>
      exact fun i same => (Arrives.goal (does.op i) did).holds_clean (ih i same) (.inl rfl)
        (by omega)
  | goalFails did => exact fun i _ => BodyHolds.goalFails (does.op i) did
  | call known asks tried _ adds after ih ih' =>
      intro i same
      obtain rfl := same rfl
      exact (Arrives.returned (does.call known tried) asks (ih i same) adds).holds (ih' i same)
        after.why (by omega)
  | callFails known asks tried _ ih =>
      intro i same
      obtain rfl := same rfl
      exact BodyHolds.callFails (does.call known tried) asks (ih i same)
  | callRefuted looks _ refuted => exact fun i _ => BodyHolds.callRefuted does looks refuted
  | left _ why ih =>
      exact fun i same => Arrives.left.holds_clean (ih i same)
        (.inr (why.imp_right fun one => ⟨one, rfl⟩)) (by omega)
  | onlyLeft _ _ ih ih' =>
      exact fun i same => BodyHolds.onlyLeft (ih i same) fun j => ih' j nofun
  | leftCuts _ ih =>
      exact fun i same => Arrives.left.holds_clean (ih i same) (.inr (.inl rfl)) (by omega)
  | right _ _ ih ih' =>
      exact fun i same => (Arrives.right (ih i same)).holds_clean (ih' i same) (.inl rfl) (by omega)
  | ifThen _ _ ih ih' =>
      exact fun i same => (Arrives.ifThen (ih i same)).holds_clean (ih' i same) (.inl rfl)
        (by omega)
  | ifThenFails _ ih => exact fun i same => BodyHolds.ifThenFails (ih i same)
  | thenBranch _ _ ih ih' =>
      exact fun i same => (Arrives.thenBranch (ih i same)).holds_clean (ih' i same) (.inl rfl)
        (by omega)
  | elseBranch _ _ ih ih' =>
      exact fun i same => (Arrives.elseBranch (ih i same)).holds_clean (ih' i same) (.inl rfl)
        (by omega)
  | softThenBranch _ after ih ih' =>
      exact fun i same => (Arrives.softThenBranch (ih i same)).holds (ih' i same) after.why
        (by omega)
  | softElseBranch _ _ ih ih' =>
      exact fun i same => (Arrives.softElseBranch (ih i same)).holds_clean (ih' i same) (.inl rfl)
        (by omega)
  | noClause => exact fun _ _ => ClausesHold.noClause
  | misses none_ _ ih => exact fun i same => ClausesHold.misses none_ (ih i same)
  | nextClause enters _ _ ih ih' =>
      exact fun i same => ClausesHold.nextClause enters (ih i same) (ih' i same)
  | clauseCuts enters _ ih => exact fun i same => ClausesHold.clauseCuts enters (ih i same)
  | returns enters _ why yields ih =>
      exact fun i same => ClausesHold.returns enters (ih i same) why yields
  | returnsOnly enters _ yields _ ih ih' =>
      exact fun i same => ClausesHold.returnsOnly enters (ih i same) yields fun j => ih' j nofun

section Calls

variable {c : Bool} {rel : Rel} {as : Pattern Ω V.Value} {σ : Store} {args : List Term}
  {rules : List (Rule L (Text L Rel Op))}

/-- **What the evaluation of a call finds out, the call comes to**, by steps of its own. The step
that makes the call is one of them. If the call has the only answer that was found, nothing comes of
what it leaves waiting, whenever its turn comes; and the mark `b` says whether there is anything. -/
theorem Evaluates.comes {result : Option (List (Ω → V.Value))}
    (does : Does V D world R tries moments i₀ precise) (tried : tries rel as rules)
    (eval : Evaluates V D R tries c m n b (.clauses d rules as result))
    (known : R.unknown rel = none) (called : Called V D world σ args as) (u : List ℕ) :
    Comes (moment (moments i₀)) (fun j => moment (moments j)) precise u (n + 1)
      [(u, .inr ⟨[.atom (.call rel args)], σ⟩)] d u [] false b
        (result.map fun out => Returned V world σ args out) := by
  obtain ⟨bodies, step, led, all⟩ := does.call known tried called
  have first := goes_atom (u := u) (w := u) (K := []) (others := []) step
  rw [continued_nil, List.append_nil] at first
  have holds : ClausesHold V D world moments precise i₀ n b d rules as result :=
    eval.holds does i₀ fun _ => rfl
  exact (holds σ args u 0 bodies called led all).after first (by omega)

end Calls

/-! ### At any moment of Prolog's search -/

/-- **Primitives and tests raise the same errors at every later moment.** -/
def Steady (W : World L Store Rel Op ε (Text L Rel Op)) (found₀ : List Store) : Prop :=
  ∀ found, found₀ <+: found →
    (W.errors found).prim = (W.errors found₀).prim ∧ (W.errors found).test = (W.errors found₀).test

section InPlace

variable [DecidableEq Rel] {W : World L Store Rel Op ε (Text L Rel Op)} {found : List Store}
  {c : Bool} {rel : Rel} {as : Pattern Ω V.Value} {out : List (Ω → V.Value)} {σ : Store}
  {args : List Term} {u : List ℕ} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {rules : List (Rule L (Text L Rel Op))}

variable (S W found) in
/-- What atomic goals do from now on, after `found` has been shown: Prolog's search with the program
and the errors that are in force then. -/
abbrev fromNowOn (later : {found' // found <+: found'}) : Atomic (Atom Rel Op Term) Store ε :=
  solve L S (W.program later) (W.errors later)

/-- **Prolog's search does what Prolog does.** An index may leave out clauses that the call does not
match. -/
theorem does_prolog (steady : Steady W found) (sifts : Sifts V D tries W found) :
    Does V D world (W.errors found) tries (fromNowOn S W found) ⟨found, List.prefix_rfl⟩ False where
  op later goal σ := by
    have same : perform S (W.errors later) goal σ = perform S (W.errors found) goal σ :=
      perform_congr (steady later later.2).1 (steady later later.2).2 goal σ
    simp only [fromNowOn, solve, same]
    cases perform S (W.errors found) goal σ <;> rfl
  call known tried called := by
    refine ⟨_, ?_, called.tried (sifts.now _ _ _ tried), False.elim⟩
    simp only [fromNowOn, solve, known, enter_eq]
    rfl
  lasting := by
    intro later rel as rules args σ known tried bounded
    obtain ⟨knownLater, sifted⟩ := sifts.lasting later later.2 rel as rules tried known
    refine ⟨_, ?_, bounded.tried sifted⟩
    simp only [fromNowOn, solve, knownLater, enter_eq]
    rfl

/-- The steps of Prolog's goals at a moment are those of the search at this moment. -/
theorem Goes.search {later : {found' // found <+: found'}} {c d : Waiting (Branch _ Store) Store}
    (goes : Goes (fromNowOn S W found later) u n c d) :
    InnerSteps (searchGoals L S W) u later n c d :=
  InnerSteps.of_same (L := moment (fromNowOn S W found later)) (found := []) rfl rfl goes

/-- **A call with one answer and no other.** At any moment of a search, whatever comes after the
call and whatever else waits, the search may go on after the call, in a store that says of the
arguments that they have the values found. No alternative of the call is left. The search shows the
same answers in the same order and number, and has the same end, and `n + 1` of its steps are
saved. -/
theorem Evaluates.only_answer (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses .only rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest)) (raised : Option ε) :
    ∃ w σ', u <+: w ∧ Returned V world σ args out σ' ∧
      (treeMachine (prologRules L S W)).Saves (n + 1)
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
        ⟨found, (w, .inr ⟨K, σ'⟩) :: rest, raised⟩ := by
  obtain ⟨w, σ', left, gone, come⟩ := eval.comes (does_prolog steady sifts) tried known called u
  obtain ⟨m, enough, steps⟩ := come.steps
  have beside := come.beside
  have later := come.later rfl
  rw [Bool.cond_self, List.append_nil] at steps later
  rw [List.append_nil] at beside
  have worth := InnerSteps.worth_answer (prologLanguage_natural _) enough (Goes.search steps) beside
    fun found' more =>
      let ⟨m, nothing⟩ := later ⟨found', more⟩
      ⟨m, Goes.search nothing⟩
  have goes := Worth.in_place apart worth raised
  rw [searchGoals_rules] at goes
  exact ⟨w, σ', come.below, come.holds, goes⟩

/-- **A call without an answer.** The search may go on with what else waits. -/
theorem Evaluates.no_answer (steady : Steady W found) (sifts : Sifts V D tries W found)
    (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses d rules as none))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest)) (raised : Option ε) :
    (treeMachine (prologRules L S W)).Saves (n + 1)
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
      ⟨found, rest, raised⟩ := by
  obtain ⟨m, enough, steps⟩ := eval.comes (does_prolog steady sifts) tried known called u
  have goes := Worth.in_place apart ((Goes.search steps).worth enough) raised
  rw [searchGoals_rules] at goes
  exact goes

/-- **A call of which only the first answer counts**, because a commitment comes next: that of a
cut, of a condition, of `\+` or of `once`. The search may go on after the commitment. Whether the
call has more answers was not asked. -/
theorem Evaluates.first_answer {s : List ℕ} (within : s <+: u) (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses .first rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest))
    (raised : Option ε) :
    ∃ w σ', u <+: w ∧ Returned V world σ args out σ' ∧
      (treeMachine (prologRules L S W)).Saves (n + 2)
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest, raised⟩
        ⟨found, (w, .inr ⟨K, σ'⟩) :: rest.filter (fun e => !addresses.covers s e.1), raised⟩ := by
  obtain ⟨w, σ', left, gone, come⟩ := eval.comes (does_prolog steady sifts) tried known called u
  obtain ⟨m, enough, steps⟩ := come.steps
  rw [Bool.cond_self, List.append_nil] at steps
  have goes := Worth.in_place apart ((Goes.search steps).worth enough) raised
  rw [searchGoals_rules] at goes
  have cut : ∀ e ∈ left.map (continuedBy (Pending.commit s :: K)), s <+: e.1 := by
    intro e member
    obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
    exact within.trans (come.inside e' there)
  have one : (treeMachine (prologRules L S W)).run 1
      ⟨found, (w, .inr ⟨.commit s :: K, σ'⟩) ::
        (left.map (continuedBy (.commit s :: K)) ++ rest), raised⟩ =
      some ⟨found, (w, .inr ⟨K, σ'⟩) :: (left.map (continuedBy (.commit s :: K)) ++
        rest).filter (fun e => !addresses.covers s e.1), raised⟩ := rfl
  rw [List.filter_append, filter_inside cut, List.nil_append] at one
  exact ⟨w, σ', come.below, come.holds, goes.trans (.of_run one rfl)⟩

end InPlace

end Meaning

/-! ## Parts that nobody looks at -/

section Unknown

variable {Ω Ω' : Type}

/-- What is known of some variables, if the unknown parts are given by `g`. -/
def Knowledge.along {Value : Type} {k : ℕ} (g : Ω' → Ω) (env : Knowledge Ω Value k) :
    Knowledge Ω' Value k where
  holds ω f := env.holds (g ω) f
  possible ω f := env.possible (g ω) f

/-- How a call is made, if the unknown parts are given by `g`. -/
def Pattern.along {Value : Type} (g : Ω' → Ω) (as : Pattern Ω Value) : Pattern Ω' Value :=
  as.map (Option.map fun x ω => x (g ω))

theorem fits_along {Value : Type} {k : ℕ} {g : Ω' → Ω} {env : Knowledge Ω Value k} {ω : Ω'}
    {f : Fin k → Value} : Fits (env.along g) ω f ↔ Fits env (g ω) f := Iff.rfl

theorem meets_along {Value : Type} {g : Ω' → Ω} {as : Pattern Ω Value} {ω : Ω'} {l : List Value} :
    Meets (Pattern.along g as) ω l ↔ Meets as (g ω) l := by
  rw [Meets, Pattern.along, List.forall₂_map_left_iff]
  refine iff_of_eq (congrArg (List.Forall₂ · as l) (funext fun a => funext fun y => ?_))
  cases a <;> simp

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {D' : Set Ω'} {R : Errors Term Store Rel Op ε}
  {tries : ClausesTried Rel Ω V} {tries' : ClausesTried Rel Ω' V} {g : Ω' → Ω}

theorem map_along {out : List (Ω → V.Value)} (ω : Ω') :
    (out.map fun x (ω : Ω') => x (g ω)).map (fun x => x ω) = out.map fun x => x (g ω) := by
  rw [List.map_map]
  rfl

/-- What an evaluation finds out, if the unknown parts are given by `g`. -/
def Claim.along (g : Ω' → Ω) : Claim Rel Ω V → Claim Rel Ω' V
  | .body d text env cut result => .body d text (env.along g) cut (result.map (Knowledge.along g))
  | .clauses d rules as result =>
      .clauses d rules (Pattern.along g as) (result.map (List.map fun x ω => x (g ω)))

theorem Adds.along {k : ℕ} {env env' : Knowledge Ω V.Value k} {E : Ω → (Fin k → V.Value) → Prop}
    (into : ∀ ω ∈ D', g ω ∈ D) (adds : Adds V D env E env') :
    Adds V D' (env.along g) (fun ω => E (g ω)) (env'.along g) := fun ω member f => by
  rw [fits_along, fits_along]
  exact adds (g ω) (into ω member) f

theorem Excludes.along {k : ℕ} {env : Knowledge Ω V.Value k} {E : Ω → (Fin k → V.Value) → Prop}
    (into : ∀ ω ∈ D', g ω ∈ D) (excludes : Excludes V D env E) :
    Excludes V D' (env.along g) fun ω => E (g ω) := fun ω member f fits =>
  excludes (g ω) (into ω member) f (fits_along.mp fits)

/-- The leeway, if the unknown parts are given by `g`. -/
def Leeway.along {I : Type} (g : Ω' → Ω) (K : Leeway Ω I) : Leeway Ω' I := fun ω => K (g ω)

theorem leeway_along {Value : Type} {k : ℕ} {env : Knowledge Ω Value k} {g : Ω' → Ω} :
    (env.along g).leeway = env.leeway.along g := by
  funext ω f f'
  exact propext (and_congr fits_along fits_along)

theorem possible_along {k : ℕ} {K : Leeway Ω (Fin k → V.Value)} (into : ∀ ω ∈ D', g ω ∈ D)
    (ts : List (L.Tmpl k)) : Possible V D' (K.along g) ts ⊆ Possible V D K ts := by
  rintro _ ⟨ω, member, f, possible, rfl⟩
  exact ⟨g ω, into ω member, f, possible, rfl⟩

theorem Among.larger {A A' : Set (Set (List V.Value))} (less : A ⊆ A') {args : List Term}
    {σ : Store} (among : Among V A args σ) : Among V A' args σ :=
  ⟨among.good, among.known, fun v member =>
    let ⟨B, listed, rest⟩ := among.inside v member
    ⟨B, less listed, rest⟩⟩

theorem Asks.along {k : ℕ} {env : Knowledge Ω V.Value k} {ts : List (L.Tmpl k)}
    {as : Pattern Ω V.Value} (into : ∀ ω ∈ D', g ω ∈ D) (asks : Asks V D env ts as) :
    Asks V D' (env.along g) ts (Pattern.along g as) := fun ω member l => by
  rw [meets_along, ← asks (g ω) (into ω member) l]
  exact exists_congr fun f => and_congr_left fun _ => fits_along

theorem Enters.along {k : ℕ} {as : Pattern Ω V.Value} {ps : List (L.Tmpl k)}
    {env : Knowledge Ω V.Value k} (into : ∀ ω ∈ D', g ω ∈ D) (enters : Enters V D as ps env) :
    Enters V D' (Pattern.along g as) ps (env.along g) := fun ω member f => by
  rw [fits_along, meets_along]
  exact enters (g ω) (into ω member) f

theorem Misses.along {k : ℕ} {as : Pattern Ω V.Value} {ps : List (L.Tmpl k)}
    (into : ∀ ω ∈ D', g ω ∈ D) (misses : Misses V D as ps) :
    Misses V D' (Pattern.along g as) ps := fun ω member f meets =>
  misses (g ω) (into ω member) f (meets_along.mp meets)

theorem Performs.along {k : ℕ} {env : Knowledge Ω V.Value k} (into : ∀ ω ∈ D', g ω ∈ D)
    {goal : Local (L.Tmpl k) Op} {result : Option (Knowledge Ω V.Value k)}
    (performs : Performs V D R env goal result) :
    Performs V D' R (env.along g) goal (result.map (Knowledge.along g)) := by
  have larger : ∀ (ts : List (L.Tmpl k)) {args : List Term} {σ : Store},
      Among V (Possible V D' (env.along g).leeway ts) args σ →
        Among V (Possible V D env.leeway ts) args σ := fun ts _ _ among => by
    rw [leeway_along] at among
    exact among.larger (possible_along into ts)
  cases performs with
  | unify adds => exact .unify (adds.along into)
  | clash excludes => exact .clash (excludes.along into)
  | holds decides => exact .holds fun args σ among => decides args σ (larger _ among)
  | fails decides => exact .fails fun args σ among => decides args σ (larger _ among)
  | value computes adds =>
      exact .value (fun args σ among => computes args σ (larger _ among)) (adds.along into)
  | differs computes excludes =>
      exact .differs (fun args σ among => computes args σ (larger _ among)) (excludes.along into)
  | noValue without => exact .noValue fun args σ among => without args σ (larger _ among)

variable (tries tries' g) in
/-- The same clauses may be tried if the unknown parts are given by `g`. -/
structure ClausesTried.Along : Prop where
  now : ∀ rel as rules, tries.now rel as rules → tries'.now rel (Pattern.along g as) rules
  lasting : ∀ rel as rules, tries.lasting rel as rules →
    tries'.lasting rel (Pattern.along g as) rules
  depth : tries'.depth = tries.depth

/-- What is inspected, if the unknown parts are given by `g`. -/
def Inspected.along (g : Ω' → Ω) : Inspected Rel Ω V → Inspected Rel Ω' V
  | .body text K => .body text (K.along g)
  | .clauses rules P => .clauses rules (P.along g)

theorem Inspectable.along (into : ∀ ω ∈ D', g ω ∈ D) (same : ClausesTried.Along tries tries' g) {k : ℕ}
    {K : Leeway Ω (Fin k → V.Value)} {rel : Rel} {args : List (L.Tmpl k)}
    {rules : List (Rule L (Text L Rel Op))} {P : Leeway Ω (List V.Value)}
    (looks : Inspectable V D R tries K rel args rules P) :
    Inspectable V D' R tries' (K.along g) rel args rules (P.along g) where
  known := looks.known
  passes ω member := looks.passes (g ω) (into ω member)
  tried :=
    let ⟨as, allowed, tried⟩ := looks.tried
    ⟨Pattern.along g as, fun ω member l possible =>
      meets_along.mpr (allowed (g ω) (into ω member) l possible), same.lasting _ _ _ tried⟩

theorem Refuted.along (into : ∀ ω ∈ D', g ω ∈ D) (same : ClausesTried.Along tries tries' g)
    {done : Bool} {depth m : ℕ} {q : Inspected Rel Ω V}
    (refuted : Refuted V D R tries done depth m q) :
    Refuted V D' R tries' done depth m (q.along g) := by
  induction refuted with
  | stops => exact .stops
  | fail => exact .fail
  | unify narrows _ ih => exact .unify (fun ω member => narrows (g ω) (into ω member)) ih
  | clash never => exact .clash fun ω member => never (g ω) (into ω member)
  | holds decides _ ih =>
      exact .holds (fun args σ among => decides args σ (among.larger (possible_along into _))) ih
  | fails decides =>
      exact .fails fun args σ among => decides args σ (among.larger (possible_along into _))
  | value computes narrows _ ih =>
      exact .value (fun args σ among => computes args σ (among.larger (possible_along into _)))
        (fun ω member => narrows (g ω) (into ω member)) ih
  | differs computes never =>
      exact .differs (fun args σ among => computes args σ (among.larger (possible_along into _)))
        fun ω member => never (g ω) (into ω member)
  | noValue without =>
      exact .noValue fun args σ among => without args σ (among.larger (possible_along into _))
  | call looks _ ih => exact .call (looks.along into same) ih
  | noClause => exact .noClause
  | misses never _ ih => exact .misses (fun ω member => never (g ω) (into ω member)) ih
  | clause receives _ _ ih ih' =>
      exact .clause (fun ω member => receives (g ω) (into ω member)) ih ih'

/-- **An evaluation that never looks at a part is the same for every value of this part**: the same
goals, the same clauses, the same work; and the result is the one that was found, with this value
put in. `g` gives the parts; a constant `g` gives one value to each. The same clauses may be tried
(`same`); so an index must not look at these parts either. -/
theorem Evaluates.along (into : ∀ ω ∈ D', g ω ∈ D) (same : ClausesTried.Along tries tries' g)
    {c b : Bool} {m n : ℕ} {claim : Claim Rel Ω V}
    (eval : Evaluates V D R tries c m n b claim) :
    Evaluates V D' R tries' c m n b (claim.along g) := by
  have yields : ∀ {k : ℕ} {ps : List (L.Tmpl k)} {env : Knowledge Ω V.Value k}
      {out : List (Ω → V.Value)}, Yields V D env ps out →
        Yields V D' (env.along g) ps (out.map fun x ω => x (g ω)) := by
    intro k ps env out yields ω member f fits
    rw [map_along]
    exact yields (g ω) (into ω member) f (fits_along.mp fits)
  induction eval with
  | done => exact .done
  | fail => exact .fail
  | cut _ ih => exact .cut ih
  | goal did _ ih => exact .goal (did.along into) ih
  | goalFails did => exact .goalFails (did.along into)
  | call known asks tried _ adds _ ih ih' =>
      refine .call known (asks.along into) (same.now _ _ _ tried) ih (fun ω member f => ?_) ih'
      beta_reduce
      rw [map_along]
      exact adds.along into ω member f
  | callFails known asks tried _ ih =>
      exact .callFails known (asks.along into) (same.now _ _ _ tried) ih
  | callRefuted looks deep refuted =>
      refine .callRefuted ?_ (same.depth.trans deep) (refuted.along into same)
      rw [leeway_along]
      exact looks.along into same
  | left _ why ih => exact .left ih why
  | onlyLeft _ _ ih ih' => exact .onlyLeft ih ih'
  | leftCuts _ ih => exact .leftCuts ih
  | right _ _ ih ih' => exact .right ih ih'
  | ifThen _ _ ih ih' => exact .ifThen ih ih'
  | ifThenFails _ ih => exact .ifThenFails ih
  | thenBranch _ _ ih ih' => exact .thenBranch ih ih'
  | elseBranch _ _ ih ih' => exact .elseBranch ih ih'
  | softThenBranch _ _ ih ih' => exact .softThenBranch ih ih'
  | softElseBranch _ _ ih ih' => exact .softElseBranch ih ih'
  | noClause => exact .noClause
  | misses none_ _ ih => exact .misses (none_.along into) ih
  | nextClause enters _ _ ih ih' => exact .nextClause (enters.along into) ih ih'
  | clauseCuts enters _ ih => exact .clauseCuts (enters.along into) ih
  | returns enters _ why yield ih => exact .returns (enters.along into) ih why (yields yield)
  | returnsOnly enters _ yield _ ih ih' =>
      exact .returnsOnly (enters.along into) ih (yields yield) ih'

end Unknown

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.Evaluates.work_le
#print axioms ISOProlog.ClausesWithControl.Refuted.comes_to_nothing
#print axioms ISOProlog.ClausesWithControl.Evaluates.holds
#print axioms ISOProlog.ClausesWithControl.Evaluates.comes
#print axioms ISOProlog.ClausesWithControl.Evaluates.only_answer
#print axioms ISOProlog.ClausesWithControl.Evaluates.no_answer
#print axioms ISOProlog.ClausesWithControl.Evaluates.first_answer
#print axioms ISOProlog.ClausesWithControl.Evaluates.along

end Axioms
