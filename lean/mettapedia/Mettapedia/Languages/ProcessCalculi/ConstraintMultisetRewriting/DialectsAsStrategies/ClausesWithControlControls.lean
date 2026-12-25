module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.DecidedConditions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithoutControl
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesAsEquationsControls

/-!
# Controls for clauses with control

Named programs for `ClausesWithControl` and `DecidedConditions`, over a small concrete store. For
each, the kernel runs Prolog's search and the machine and compares what their caller sees with the
answers written here, which are those of ISO Prolog.

* **Cuts** (`cuts`): a cut in each position of a body: at the start, after a call, before and after
  a disjunction and in each of its branches, in the condition, the `then` and the `else` of `->` and
  of `*->`, in `\+` and in `once`. Where the cut is local, the second clause still answers.
  `called`: the cut of a called clause. `endless`: an endless search that is cut.
* **Conditions** (`conditions`): that answer twice, bind and then fail, call nothing, stand in
  another condition; negation and `once`.
* **Errors** (`raising`): in a condition, in `\+`, in the second branch of a disjunction, after a
  goal that binds, and an unknown procedure in a condition.
* **The height of a cut** (`barrier_is_exact`): one too high keeps a clause that is cut, one too low
  drops a clause of the caller. **Dead places** (`dead_place_has_to_stay`): taken out of the middle
  of the stack, they make a later commitment drop a branch that Prolog's search keeps; at the top
  they go, and an endless loop through `*->` stays in two places (`soft_loop_in_constant_room`).
* **Handing over** at each of the first twenty steps (`handed_over_at_any_step`).
* **Conditions without an alternative**: which code is a plain branch (`plain_condition`,
  `waiting_condition`), when the store has to be put back (`when_to_undo`), and when the alternative
  for `else` can be left out (`else_left_out`). A test without a value fails as a condition, and
  `else` runs (`test_without_value`).
* **A machine that can do less**: a declined binding taken for a failure gives a wrong answer, and
  with the check all is right (`declined_binding`); errors come out of the search that takes over
  (`errors_by_the_check`); a query with which the machine never hands over, and one with which it
  does (`never_hands_over_on_called`).
* **Hypotheses that are needed**: heights go wrong where a branch commits to a scope that it has
  given up (`heights_need_nesting`), and so does a rule that compares the names of scopes
  (`comparing_names`).
* **Against the evaluator of `Languages.Prolog`**: without the cut the answers of a clause change
  (`cut_dropped`). In that evaluator a disjunction catches a cut in its first branch, since it
  writes the clauses of a procedure as a disjunction; in ISO Prolog, and here, the cut goes on to
  the clause (`cut_goes_through_disjunctions`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.Controls

open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies
  (Tm Tp St Op templates store unifyDepth)
open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (inspectCode)
open Search.Commitment
open ClausesAsEquations (Truth Cautious StrictRun asSequenceOrError)
open ClausesAsEquations.Controls (Proc truth prologStore cautious cautiousTruth)

/-! ## Programs and what their callers see -/

/-- Goals of a clause with `k` variables. -/
abbrev G (k : ℕ) := Goal (Atom Proc Op (Tp k))

abbrev Clauses := Program templates Proc (Text templates Proc Op)

local infixr:45 " ,, " => Goal.conj
local infixr:40 " ;; " => Goal.disj

/-- The first variable of a clause. -/
abbrev X {k : ℕ} : Tp (k + 1) := .slot 0

/-- `rel(X)`. -/
def call (rel : Proc) : G 1 := .atom (.call rel [X])

/-- `X = name`. -/
def is (name : String) : G 1 := .atom (.op (.unify X (.atom name)))

/-- `X < n`. -/
def less (n : ℤ) : G 1 := .atom (.op (.test .lt [X, .num n]))

/-- `1 < 2`. -/
def holds : G 1 := .atom (.op (.test .lt [.num 1, .num 2]))

def clause (rel : Proc) (body : G 1) : Proc × Rule templates (Text templates Proc Op) :=
  (rel, ⟨1, [X], body.body⟩)

def fact (rel : Proc) (name : String) : Proc × Rule templates (Text templates Proc Op) :=
  (rel, ⟨0, [.atom name], .nil⟩)

/-- The errors of the controls: an argument of a comparison is unbound, or is no number; a procedure
has no clause. -/
inductive Err where
  | unbound
  | notNumber
  | unknown (rel : Proc)
  deriving DecidableEq, Repr

/-- The first argument that is no number raises an error. -/
def numbers (args : List Tm) (σ : St) : Option Err :=
  args.findSome? fun t =>
    match σ.resolve t with
    | .num _ => none
    | .var _ => some .unbound
    | _ => some .notNumber

/-- What raises an error under a program. -/
def errors (P : Clauses) : Errors Tm St Proc Op Err where
  prim _ args σ := numbers args σ
  test _ args σ := numbers args σ
  unknown rel := if P.any (fun c => c.1 == rel) then none else some (.unknown rel)

/-- A query with one variable. -/
def ask (P : Clauses) (query : G 1) : Input templates St Proc Op Err (Text templates Proc Op) :=
  ⟨⟨fun _ => P, fun _ => errors P⟩, ⟨1, query.body, fun i => .var i.val, ⟨[], 1⟩⟩⟩

/-- `p(X) :- BODY.  p(e).  r(a).  r(b).`, asked `?- p(X).` -/
def asked (body : G 1) : Input templates St Proc Op Err (Text templates Proc Op) :=
  ask [clause .p body, fact .p "e", fact .r "a", fact .r "b"] (call .p)

/-- What the caller sees of Prolog's search after `k` steps: the answers for `X`, whether the search
has stopped, and its error. -/
def searchShows (i : Input templates St Proc Op Err (Text templates Proc Op)) (k : ℕ) :
    List Tm × Bool × Option Err :=
  ((prologAt store i k).found.map fun σ => σ.resolve (.var 0),
    (prologAt store i k).pending.isEmpty, (prologAt store i k).raised)

/-- What the caller sees of the machine after `n` steps. -/
def machineShows (i : Input templates St Proc Op Err (Text templates Proc Op)) (n : ℕ) :
    List Tm × Bool × Option Err :=
  ((machineAt store (compile truth i) n).found.map fun a => a.2.resolve (.var 0),
    (machineAt store (compile truth i) n).places.isEmpty,
    (machineAt store (compile truth i) n).raised)

/-- Both stop, within 40 steps, with these answers for `X` and this error. -/
abbrev Shows (i : Input templates St Proc Op Err (Text templates Proc Op)) (answers : List String)
    (error : Option Err := none) : Prop :=
  searchShows i 40 = (answers.map Tm.atom, true, error) ∧
    machineShows i 40 = (answers.map Tm.atom, true, error)

/-! ## A cut in every position -/

/-- Bodies with a cut, and what `p(X) :- BODY.  p(e).` answers. Where `e` is among the answers the
cut was local; where it is not, the cut has cut the clause. -/
def cuts : List (G 1 × List String) :=
  [ -- `r(X), !`
    (call .r ,, .cut, ["a"]),
    -- `!, r(X)`
    (.cut ,, call .r, ["a", "b"]),
    -- `( X = a, ! ; X = b )`
    (is "a" ,, .cut ;; is "b", ["a"]),
    -- `( X = a ; X = b, ! ; X = c )`
    (is "a" ;; is "b" ,, .cut ;; is "c", ["a", "b"]),
    -- `!, ( X = a ; X = b )`
    (.cut ,, (is "a" ;; is "b"), ["a", "b"]),
    -- `( X = a ; X = b ), !`
    ((is "a" ;; is "b") ,, .cut, ["a"]),
    -- `( r(X), ! -> true )`
    (.ifThen (call .r ,, .cut) .succeed, ["a", "e"]),
    -- `( true -> r(X), ! )`
    (.ifThen .succeed (call .r ,, .cut), ["a"]),
    -- `( r(X), ! -> true ; X = d )`
    (.ifThenElse (call .r ,, .cut) .succeed (is "d"), ["a", "e"]),
    -- `( ( !, fail ; true ) -> X = a ; X = b )`
    (.ifThenElse (.cut ,, .fail ;; .succeed) (is "a") (is "b"), ["b", "e"]),
    -- `( true -> r(X), ! ; X = c )`
    (.ifThenElse .succeed (call .r ,, .cut) (is "c"), ["a"]),
    -- `( fail -> X = c ; r(X), ! )`
    (.ifThenElse .fail (is "c") (call .r ,, .cut), ["a"]),
    -- `( r(X), ! *-> true ; X = c )`
    (.softIfThenElse (call .r ,, .cut) .succeed (is "c"), ["a", "e"]),
    -- `( r(X) *-> ! ; X = c )`
    (.softIfThenElse (call .r) .cut (is "c"), ["a"]),
    -- `( fail *-> X = c ; r(X), ! )`
    (.softIfThenElse .fail (is "c") (call .r ,, .cut), ["a"]),
    -- `\+ ( !, fail ), X = a`
    (.neg (.cut ,, .fail) ,, is "a", ["a", "e"]),
    -- `once(( r(X), ! ))`
    (.once (call .r ,, .cut), ["a", "e"]),
    -- `once(r(X)), !`
    (.once (call .r) ,, .cut, ["a"])]

theorem cuts_answer : ∀ c ∈ cuts, Shows (asked c.1) c.2 := by decide +kernel

/-! ## Conditions, negation and `once` -/

/-- Bodies without a cut, and what `p(X) :- BODY.  p(e).` answers. -/
def conditions : List (G 1 × List String) :=
  [ -- `r(X)`
    (call .r, ["a", "b", "e"]),
    -- `( r(X) -> true ; X = c )`: the condition answers twice, and the first answer counts
    (.ifThenElse (call .r) .succeed (is "c"), ["a", "e"]),
    -- `( r(X) -> fail ; X = c )`: neither the second answer of the condition nor `else` is tried
    (.ifThenElse (call .r) .fail (is "c"), ["e"]),
    -- `( r(X) *-> true ; X = c )`: the condition keeps its answers
    (.softIfThenElse (call .r) .succeed (is "c"), ["a", "b", "e"]),
    -- `( r(X) *-> X = b ; X = c )`: its second answer is tried, `else` is not
    (.softIfThenElse (call .r) (is "b") (is "c"), ["b", "e"]),
    -- `( fail *-> true ; X = c )`
    (.softIfThenElse .fail .succeed (is "c"), ["c", "e"]),
    -- `( X = a, X = b -> true ; X = c )`: the condition binds `X` and fails; `X` is unbound again
    (.ifThenElse (is "a" ,, is "b") .succeed (is "c"), ["c", "e"]),
    -- `( ( r(X) -> true ; X = c ) -> true ; X = d )`
    (.ifThenElse (.ifThenElse (call .r) .succeed (is "c")) .succeed (is "d"), ["a", "e"]),
    -- `( r(X) -> true ; X = c ), X = b`: there is no way back into the condition
    (.ifThenElse (call .r) .succeed (is "c") ,, is "b", ["e"]),
    -- `( 1 < 2 -> X = a ; X = b )`
    (.ifThenElse holds (is "a") (is "b"), ["a", "e"]),
    -- `\+ r(X)`
    (.neg (call .r), ["e"]),
    -- `\+ \+ X = a, X = b`: negation binds nothing
    (.neg (.neg (is "a")) ,, is "b", ["b", "e"]),
    -- `once(r(X))`
    (.once (call .r), ["a", "e"]),
    -- `once(fail)`
    (.once .fail, ["e"])]

theorem conditions_answer : ∀ c ∈ conditions, Shows (asked c.1) c.2 := by decide +kernel

/-! ## Cuts across calls -/

/-- `p(X) :- q(X).  p(e).  q(X) :- r(X), !.  q(c).` -/
def called : Input templates St Proc Op Err (Text templates Proc Op) :=
  ask [clause .p (call .q), fact .p "e", clause .q (call .r ,, .cut), fact .q "c", fact .r "a",
    fact .r "b"] (call .p)

/-- The cut of a called clause drops the clauses of its own procedure and keeps those of the
caller. -/
theorem called_answers : Shows called ["a", "e"] := by decide +kernel

/-- `?- r(X), !.` -/
theorem cut_in_the_query : Shows (ask [fact .r "a", fact .r "b"] (call .r ,, .cut)) ["a"] := by
  decide +kernel

/-- `p(X) :- nat(X), !.  p(e).`, over the endless `nat(z).  nat(s(X)) :- nat(X).` -/
def endless : Input templates St Proc Op Err (Text templates Proc Op) :=
  ask [clause .p (call .nat ,, .cut), fact .p "e", fact .nat "z",
    (.nat, ⟨1, [.pair (.atom "s") X], (call .nat).body⟩)] (call .p)

/-- **An endless search that is cut ends**, with its first answer. -/
theorem endless_answers : Shows endless ["z"] := by decide +kernel

/-! ## Errors -/

/-- Bodies that raise an error, the answers before it, and the error. -/
def raising : List (G 1 × List String × Err) :=
  [ -- `( X < 3 -> true ; X = c )`: the condition raises
    (.ifThenElse (less 3) .succeed (is "c"), [], .unbound),
    -- `\+ X < 3`
    (.neg (less 3), [], .unbound),
    -- `( X = a ; X < 3 )`
    (is "a" ;; less 3, ["a"], .unbound),
    -- `X = a, X < 3`
    (is "a" ,, less 3, [], .notNumber),
    -- `( q(X) -> true ; X = c )`, where `q` has no clause
    (.ifThenElse (call .q) .succeed (is "c"), [], .unknown .q)]

/-- **An error ends the search**, after the answers that come before it, and no `else` and no later
clause is tried. -/
theorem errors_end_the_search : ∀ c ∈ raising, Shows (asked c.1) c.2.1 (some c.2.2) := by
  decide +kernel

/-! ## The height a cut commits to -/

/-- The height that the cuts of the clause that runs now commit to. -/
def barrier (m : EquationState templates Proc Op St Err) : Option Height :=
  match m.places with
  | some (.inr t) :: _ => some t.cutTo
  | _ => none

/-- The same state, but the cuts of the clause that runs now commit to the height `h`. -/
def withBarrier (h : ℕ) (m : EquationState templates Proc Op St Err) :
    EquationState templates Proc Op St Err :=
  match m.places with
  | some (.inr t) :: below =>
      ⟨m.found, some (.inr { t with cutTo := .upFrom h }) :: below, m.raised⟩
  | _ => m

/-- The answers of the machine when it goes on from a state for 40 steps. -/
def goingOn (i : Input templates St Proc Op Err (Text templates Proc Op))
    (m : EquationState templates Proc Op St Err) : List Tm :=
  ((equationStep templates store (compile truth i).world)^[40] m).found.map fun a =>
    a.2.resolve (.var 0)

/-- **The height is exact.** After two steps of `called` the first clause of `q` runs, the second
waits at height 1, and the second clause of `p` at height 0. The cut of `q` commits to height 1. One
too high, it keeps `q(c)`; one too low, it drops `p(e)`. -/
theorem barrier_is_exact :
    barrier (machineAt store (compile truth called) 2) = some (.upFrom 1) ∧
      goingOn called (withBarrier 1 (machineAt store (compile truth called) 2)) =
        [.atom "a", .atom "e"] ∧
      goingOn called (withBarrier 2 (machineAt store (compile truth called) 2)) =
        [.atom "a", .atom "c", .atom "e"] ∧
      goingOn called (withBarrier 0 (machineAt store (compile truth called) 2)) = [.atom "a"] := by
  decide +kernel

/-! ## Dead places -/

/-- `p(X) :- ( q(X) *-> true ; X = d ).  p(e).  q(a).  q(b).  q(c).` -/
def softened : Input templates St Proc Op Err (Text templates Proc Op) :=
  ask [clause .p (.softIfThenElse (call .q) .succeed (is "d")), fact .p "e", fact .q "a",
    fact .q "b", fact .q "c"] (call .p)

theorem softened_answers : Shows softened ["a", "b", "c", "e"] := by decide +kernel

/-- The state with its dead places taken out. -/
def closed (m : EquationState templates Proc Op St Err) : EquationState templates Proc Op St Err :=
  ⟨m.found, m.places.filter Option.isSome, m.raised⟩

/-- **A dead place in the middle has to stay.** After four steps of `softened` the first answer of
`q` has dropped the branch of `else`, which waits below two clauses of `q`. If its place is taken
out, these clauses sink by one, and the second answer of `q`, whose arrow commits to the place of
`else`, drops `q(c)`. -/
theorem dead_place_has_to_stay :
    dead (machineAt store (compile truth softened) 4).places = 1 ∧
      goingOn softened (machineAt store (compile truth softened) 4) =
        [.atom "a", .atom "b", .atom "c", .atom "e"] ∧
      goingOn softened (closed (machineAt store (compile truth softened) 4)) =
        [.atom "a", .atom "b", .atom "e"] := by
  decide +kernel

/-- `p(X) :- ( q(X) *-> true ; X = d ).  p(e).  q(a).  q(X) :- r(X), !.  q(c).` -/
def softenedCut : Input templates St Proc Op Err (Text templates Proc Op) :=
  ask [clause .p (.softIfThenElse (call .q) .succeed (is "d")), fact .p "e", fact .q "a",
    clause .q (call .r ,, .cut), fact .q "c", fact .r "a", fact .r "b"] (call .p)

/-- **Handed over at any step**, with dead places in the stack and cuts to come, Prolog's search
gives the same answers. -/
theorem handed_over_at_any_step : ∀ n < 20,
    ((prologStep templates store softenedCut.world)^[30]
        (handOver (machineAt store (compile truth softenedCut) n))).found.map
      (fun σ => σ.resolve (.var 0)) = [.atom "a", .atom "a", .atom "e"] := by
  decide +kernel

/-- `p(X) :- ( 1 < 2 *-> p(X) ; X = c ).` -/
def softLoop : Input templates St Proc Op Err (Text templates Proc Op) :=
  ask [clause .p (.softIfThenElse holds (call .p) (is "c"))] (call .p)

/-- How much a state holds: the places of its stack, and the return frames of the task that runs. -/
def room (m : EquationState templates Proc Op St Err) : ℕ × ℕ :=
  (m.places.length, match m.places with
    | some (.inr t) :: _ => t.returns.length
    | _ => 0)

/-- A dead place that is the topmost goes at once: in the first 60 steps of an endless loop whose
last call comes after `*->`, the stack never has more than two places, and no return frame. -/
theorem soft_loop_in_constant_room :
    ∀ n < 60, room (machineAt store (compile truth softLoop) n) = (1, 0) ∨
      room (machineAt store (compile truth softLoop) n) = (2, 0) := by
  decide +kernel

/-! ## Conditions that need no alternative -/

/-- The code of a body. -/
def codeOf (body : G 1) : Code templates Proc Op 1 := Body.code truth body.body

/-- A condition that calls nothing is a plain branch. -/
theorem plain_condition : codeOf (.ifThenElse (holds ,, is "a") .succeed .fail) =
    .branch [.test .lt [.num 1, .num 2], .unify X (.atom "a")] (.ret (.atom "true")) .fail := rfl

/-- A condition that calls is not. -/
theorem waiting_condition : codeOf (.ifThenElse (call .r) .succeed .fail) =
    .ifThenElse (.call .r [X]) (.ret (.atom "true")) .fail := rfl

/-- What a unification that fails has bound on the way. -/
def boundN : ℕ → Tm → Tm → St → St
  | 0, _, _, σ => σ
  | fuel + 1, s, t, σ =>
      match σ.walk s, σ.walk t with
      | .pair a b, .pair c d =>
          match Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies.unifyN fuel a c σ with
          | some σ' => boundN fuel b d σ'
          | none => boundN fuel a c σ
      | _, _ => σ

/-- What a goal that fails leaves in the store if nobody undoes it. -/
def broken : Local Tm Op → St → St
  | .unify a b, σ => boundN unifyDepth a b σ
  | .prim op args result, σ =>
      match store.prim op args σ with
      | some value => boundN unifyDepth result value σ
      | none => σ
  | .test _ _, σ => σ

/-- The rules of the search over no clauses. -/
abbrev none' : List St → Rules (Branch (Atom Proc Op Tm) St) St Err :=
  prologRules templates store ⟨fun _ => [], fun _ => errors []⟩

/-- `( GOALS -> true ; X = c )` in the empty store, where `X` is the variable 0. -/
def tried (goals : List (Local Tm Op)) : Outcome St Err :=
  performAll store (errors []) goals ⟨[], 2⟩

/-- The store in which `GOALS` stop if nobody undoes what they bound. -/
def left (goals : List (Local Tm Op)) : St := lastStore store (errors []) broken goals ⟨[], 2⟩

/-- What the caller sees at `X` of `X = c` in a store: its answers, and that it ends. -/
def elseShows (σ : St) : List Tm × Bool :=
  (((readBy (fun σ => σ.resolve (.var 0)) (runFrom none'
      ⟨[], [.inr ⟨[.atom (.op (.unify (.var 0) (.atom "c")))], σ⟩], none⟩)).run.answers 9),
    ((viewStep none')^[9]
      ⟨[], [.inr ⟨[.atom (.op (.unify (.var 0) (.atom "c")))], σ⟩], none⟩).waiting.isEmpty)

/-- `X = a, X = b`. -/
def bindsAndFails : List (Local Tm Op) :=
  [.unify (.var 0) (.atom "a"), .unify (.var 0) (.atom "b")]

/-- `f(X, b) = f(a, c)`. -/
def failsHalfWay : List (Local Tm Op) :=
  [.unify (.pair (.var 0) (.atom "b")) (.pair (.atom "a") (.atom "c"))]

/-- `1 < 2, a = b`. -/
def failsAsAWhole : List (Local Tm Op) :=
  [.test .lt [.num 1, .num 2], .unify (.atom "a") (.atom "b")]

/-- `f(Y, b) = f(a, c)`, where `Y` is the variable 1. -/
def bindsAnother : List (Local Tm Op) :=
  [.unify (.pair (.var 1) (.atom "b")) (.pair (.atom "a") (.atom "c"))]

/-- **When the store has to be put back** before `X = c` runs as `else`. All four conditions fail,
and Prolog answers `c`.

* `X = a, X = b` leaves `X` bound, and `else` fails.
* `f(X, b) = f(a, c)`: one unification that fails half-way does the same.
* `1 < 2, a = b`: a test and a unification that fails as a whole leave nothing.
* `f(Y, b) = f(a, c)` leaves `Y` bound, and a caller who looks only at `X` sees no difference. -/
theorem when_to_undo :
    elseShows ⟨[], 2⟩ = ([.atom "c"], true) ∧
    (tried bindsAndFails matches .no) = true ∧ elseShows (left bindsAndFails) = ([], true) ∧
    (tried failsHalfWay matches .no) = true ∧ elseShows (left failsHalfWay) = ([], true) ∧
    (tried failsAsAWhole matches .no) = true ∧ left failsAsAWhole = ⟨[], 2⟩ ∧
    (tried bindsAnother matches .no) = true ∧ left bindsAnother ≠ ⟨[], 2⟩ ∧
      elseShows (left bindsAnother) = ([.atom "c"], true) := by
  decide +kernel

/-! ## A machine that can do less -/

/-- `p(X) :- ( X = f(X) -> true ; X = c ).  p(e).`, where Prolog's unifier has no occurs check. -/
def cyclic : Input templates St Proc Op Err (Text templates Proc Op) :=
  asked (.ifThenElse (.atom (.op (.unify X (.pair (.atom "f") X)))) .succeed (is "c"))

/-- **A declined binding is no failure.** Prolog's search binds `X` in the condition, and answers
twice. A machine that declines the binding and takes this for a failure goes to `else`, and its
first answer is wrong; with the check, it leaves the step to Prolog's search and all is right. -/
theorem declined_binding :
    (prologRun prologStore cyclic).run.answers 20 =
        [⟨[(0, .pair (.atom "f") (.var 1)), (1, .var 0)], 2⟩, ⟨[(0, .atom "e")], 1⟩] ∧
      (checkedRun cautious (compile cautiousTruth cyclic)).run.answers 20 =
        (prologRun prologStore cyclic).run.answers 20 ∧
      (equationRun cautious.algebra (compile cautiousTruth cyclic)).run.answers 20 ≠
        (prologRun prologStore cyclic).run.answers 20 := by
  decide +kernel

/-- **An error is no failure either.** The machine has no errors of its own; where Prolog's search
raises one, it hands over, and the error is there. -/
theorem errors_by_the_check : ∀ c ∈ raising,
    (checkedRun cautious (compile cautiousTruth (asked c.1))).raised 40 = some c.2.2 ∧
      ((checkedRun cautious (compile cautiousTruth (asked c.1))).run.answers 40).map
        (fun σ => σ.resolve (.var 0)) = c.2.1.map Tm.atom := by
  decide +kernel

/-- **A query on which the machine never hands over**: the check passes at each of the first 40
steps, and by then the machine has stopped. On `cyclic` it hands over. -/
theorem never_hands_over_on_called :
    (∀ n, ∃ m, (checkedStep cautious (compile cautiousTruth called).world)^[n]
        (.inl (equationStart (compile cautiousTruth called).query)) = .inl m) ∧
      ∃ n c, (checkedStep cautious (compile cautiousTruth cyclic).world)^[n]
        (.inl (equationStart (compile cautiousTruth cyclic).query)) = .inr c := by
  refine ⟨(never_hands_over_iff cautious cautiousTruth (compile_clausal _ called)).mpr fun k => ?_,
    20, _, rfl⟩
  by_cases early : k < 40
  · revert k
    decide +kernel
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    have done : (addresses.view (prologAt prologStore
        (compile (truthOf cautious cautiousTruth) called).clauses 40)).waiting = [] :=
      (view_waiting (N := addresses) _).mpr (List.eq_nil_of_length_eq_zero (by decide +kernel))
    rw [view_prologAt] at done
    rw [view_prologAt, Nat.add_comm, Function.iterate_add_apply, viewSteps_ended done, nextAble,
      done]

/-! ## A test without a value -/

/-- An input for a caller to whom no goal raises an error. -/
def quietly (i : Input templates St Proc Op Err (Text templates Proc Op)) :
    Input templates St Proc Op Err (Text templates Proc Op) := ⟨i.world.quiet, i.query⟩

/-- `( X < 3 -> true ; X = c )`, where a comparison with an unbound variable raises no error and has
no value. As a condition it fails, and `else` runs. An equation that branches on the value of the
test has no branch to take, so there the whole call fails; it is the same as a condition only on
tests that have a value. -/
theorem test_without_value :
    Shows (quietly (asked (.ifThenElse (less 3) .succeed (is "c")))) ["c", "e"] ∧
      inspectCode (Rel := Proc) templates store (fun _ : Fin 1 => Tm.var 0) ⟨[], 1⟩
        (.ite .lt [X, .num 3] (.ret (.atom "true")) (.ret (.atom "true"))) = .fail :=
  ⟨by decide +kernel, rfl⟩

/-! ## Leaving the alternative out -/

/-- Conditionals with and without their `else`, and what they answer. -/
def elses : List (G 1 × List String) :=
  [ -- the condition has an answer
    (.ifThenElse (call .r) .succeed (is "c"), ["a", "e"]),
    (.ifThen (call .r) .succeed, ["a", "e"]),
    -- the condition fails, and `else` has no answer
    (.ifThenElse (call .r ,, .fail) .succeed .fail, ["e"]),
    (.ifThen (call .r ,, .fail) .succeed, ["e"]),
    -- the condition fails, and `else` has an answer
    (.ifThenElse (call .r ,, .fail) .succeed (is "c"), ["c", "e"])]

/-- **Only a condition that fails needs the alternative for `else`.** `( C -> T ; E )` and
`( C -> T )` answer alike where `C` has an answer, and where `E` has none; they differ where `C`
fails and `E` has an answer. -/
theorem else_left_out : ∀ c ∈ elses, Shows (asked c.1) c.2 := by decide +kernel

/-! ## Names of scopes -/

/-- Atomic goals that are words; the store is the last one said. -/
def spoken : Atomic String String Empty := fun word _ => .ok [(.nil, word)]

/-- The branch `commit outer, ( a ; b ), commit inner`, and two that wait after it. -/
def unnested {T S : Type} (t u v : T) (outer inner : S) :
    Progress T String (Branch String String S) Empty :=
  ⟨[], [(t, .inr
      ⟨[.commit outer, .disj (.atom "a" .nil) (.atom "b" .nil) outer, .commit inner], ""⟩),
    (u, .inl "c"), (v, .inl "d")], none⟩

/-- **Heights need nested scopes.** Here a branch gives up everything above the root, and still
commits afterwards to a node below it. By addresses and by heights the scopes cover the same
branches, so the two searches look alike; but the height of the inner scope is above the stack as
soon as the outer one is given up. By addresses the search has one answer, by heights two. The code
of a clause never does this (`equationRules_nesting`). -/
theorem heights_need_nesting :
    addresses.view (unnested [0, 0] [0, 1] [1] [] [0]) =
        heights.view (unnested 2 1 0 (.upFrom 0) (.upFrom 1)) ∧
      ((step addresses fun _ => control spoken)^[12] (unnested [0, 0] [0, 1] [1] [] [0])).found =
        ["a"] ∧
      ((step heights fun _ => control spoken)^[12]
        (unnested 2 1 0 (.upFrom 0) (.upFrom 1))).found = ["a", "b"] :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

open Classical in
/-- A rule that compares the scopes of two cuts. -/
noncomputable def comparing : Rules (Branch String String) String Empty := fun _ b =>
  match b.goals with
  | [.commit s, .commit s'] => if s = s' then .answer "the same" else .answer "two"
  | _ => .answer b.store

/-- **Rules may not look at the names of scopes**, not even to compare two of them: two nodes of the
search tree can be one height of the stack, and then the rule answers differently. -/
theorem comparing_names :
    ¬ comparing.Natural ∧
      ∃ (c : Progress (List ℕ) String (Branch String String (List ℕ)) Empty)
        (c' : Progress ℕ String (Branch String String Height) Empty),
        addresses.view c = heights.view c' ∧
          (step addresses (fun _ => comparing) c).found = ["two"] ∧
          (step heights (fun _ => comparing) c').found = ["the same"] := by
  refine ⟨fun natural => ?_, ⟨[], [([0], .inr ⟨[.commit [], .commit [0]], ""⟩)], none⟩,
    ⟨[], [(0, .inr ⟨[.commit (.upFrom 0), .commit (.upFrom 0)], ""⟩)], none⟩, rfl, ?_, ?_⟩
  · have moved := natural Bool Unit (fun _ => ()) ⟨[.commit true, .commit false], ""⟩
    simp [comparing, rename, Move.rename] at moved
  · simp [step, comparing, Naming.act]
  · simp [step, comparing, Naming.act]

/-! ## The tree's evaluator on a cut in a disjunction -/

open Mettapedia.Languages.Prolog (PrologEval EvalOracle PEnv)

/-- `( ( !, fail ; true ) ; true )`. The tree's evaluator writes the clauses of a procedure as a
disjunction, so its disjunction catches a cut, and the goal has an answer. As the body of a clause
it has none: the cut goes through both disjunctions. -/
theorem cut_goes_through_disjunctions (oracle : EvalOracle) (env : PEnv) :
    PrologEval oracle (.disj (.disj (.conj .cut .fail) .succeed) .succeed) env (.normal [env]) ∧
      Shows (asked ((.cut ,, .fail ;; .succeed) ;; .succeed)) [] :=
  ⟨ISOProlog.Controls.cut_scoped oracle env, by decide +kernel⟩

/-- `p(X) :- !, fail.  p(e).` has no answer, and `p(X) :- true, fail.  p(e).` has one, as in the
tree's evaluator. -/
theorem cut_dropped (oracle : EvalOracle) (env : PEnv) :
    ((∀ r, PrologEval oracle (.disj (.conj .cut .fail) .succeed) env r → r.answers = []) ∧
        Shows (asked (.cut ,, .fail)) []) ∧
      PrologEval oracle (.disj (.conj .succeed .fail) .succeed) env (.normal [env]) ∧
        Shows (asked (.succeed ,, .fail)) ["e"] :=
  ⟨⟨(ISOProlog.Controls.cut_changes_answers oracle env).1, by decide +kernel⟩,
    (ISOProlog.Controls.cut_changes_answers oracle env).2, by decide +kernel⟩

/-! ## Axioms -/

#print axioms cuts_answer
#print axioms conditions_answer
#print axioms called_answers
#print axioms cut_in_the_query
#print axioms endless_answers
#print axioms errors_end_the_search
#print axioms barrier_is_exact
#print axioms softened_answers
#print axioms dead_place_has_to_stay
#print axioms handed_over_at_any_step
#print axioms soft_loop_in_constant_room
#print axioms plain_condition
#print axioms waiting_condition
#print axioms when_to_undo
#print axioms declined_binding
#print axioms errors_by_the_check
#print axioms never_hands_over_on_called
#print axioms test_without_value
#print axioms else_left_out
#print axioms heights_need_nesting
#print axioms comparing_names
#print axioms cut_goes_through_disjunctions
#print axioms cut_dropped

end ISOProlog.ClausesWithControl.Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
