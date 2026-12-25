module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalLanguages
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesAsEquations

/-!
# Clauses with control run as equations of value `true`

`ClausesAsEquations` runs the definite clauses of Prolog, whose bodies are lists of calls, as
equations of value `true`. This module does the same for clause bodies with control: calls, `true`,
`fail`, `,`, `;`, `!`, `->`, `->` with `;`, `*->` with `;`, `\+` and `once`, unifications, and tests
and primitives, which may raise errors. Definite clauses are the part without control, and what was
proved of them follows from what is proved here (`ClausesWithoutControl`).

## The two evaluators

* **Prolog** (`control`, `prologStep`, `prologRun`): the search of the tree, depth first, with the
  clauses in program order. A branch is a list of goals and a store. A goal is written with the
  scope that its cuts commit to, as in the execution model of the standard, and a scope is a node of
  the search tree (`Search.Commitment.addresses`). `control` says what the first goal of a branch
  does, once for any atomic goals. A cut forgets the branches that wait below the node where its
  clause was entered. A cut in a condition, in `\+` or in `once` forgets branches of that condition
  only; a cut in a `then`, in an `else` or in a disjunction commits the clause.
* **Equations** (`runCode`, `equationStep`, `equationRun`): a machine for the bodies of equations
  (`Code`), which return a value to what waits for it. A clause is an equation of value `true`
  (`Body.code`). A `let` matches the value and goes on, and a condition commits and goes on
  (`Segment`). A call in the last place pushes no return frame. A condition made only of tests,
  primitives and unifications is a plain branch, one step that leaves no alternative
  (`Code.branch`). Tasks wait on a stack, and the scope of a cut is a height of that stack
  (`Search.Commitment.heights`).

Both take their terms from one `TemplateLanguage`, unification, renaming apart, primitives and tests
from one `StoreAlgebra`, and the errors from one table (`Errors`). An answer is the store in which a
branch ends. The caller may change the program and the table between two answers.

## What is proved

For every program, every such caller and every query, whether the search ends, answers for ever, or
does neither:

* `machine_at_a_state_of_the_search`: after any number of steps the machine is at a state of
  Prolog's search. The answers are the same, and so are the goals and the store of every branch that
  waits, and the branches that each cut in these goals covers.
* `equations_hand_over`: the machine can stop there and give its state to Prolog's search, which
  goes on, step for step, as it does on the query from the start; to the caller it is one run of
  Prolog (`handed_over_equivalent`).
* `prolog_answers_are_delivered`: what the search has delivered after `k` steps, the machine has
  delivered after at most `4 * k + 1`, in the same order and number.
* `same_end`: the one ends exactly when the other does. If no condition that calls nothing has more
  than `w` goals, the machine ends within `4 * (k + w + 2)` steps when the search ends after `k`
  (`ends_within`), and one of its steps is at most `w + 2` steps of the search (`stepsDone_le`).
* `clauses_with_control_admissible`: so the two are the same to a caller who sees the answers one
  after the other, the end and the error, but no clock. In the terms of `RegionPortfolio` the
  equations are an available plan for every input.
* `keeps_exactly_the_alternatives`, `length_places`: the alternatives on the machine's stack are,
  one for one and in order, those of the search. Nothing that a cut has dropped is kept; where it
  was in the middle of the stack, a dead place stays, which holds nothing.
* `equations_return_true`: every answer has the value `true`.

**A machine that can do less.** Its unifier may decline, and it may have no errors of its own.
`checkedStep` looks at each step before it takes it, and leaves the first that it cannot take to
Prolog's search, with its whole state.

* `checked_machine_admissible`: this machine is Prolog's search on every query, errors included.
* `never_hands_over_iff`: it runs a query wholly by itself exactly when Prolog's search never does a
  goal that this machine could not do.

## How it is proved

One step of the machine is some steps of the search, as many as its state says (`Task.steps`): none
where a `let` receives its value and where a dead place is taken away, several for a condition that
calls nothing (`equationStep_simulates`). The steps that are none are paid for by the others
(`potential`), and this gives the linear bounds, for any machine and any search (`Implements`). The
two sides have other names for the scopes of cuts. Both are read as what the scopes cover
(`Search.Commitment.view_steps`); that a height stays right needs that the scopes in a task are
nested (`equationRules_nesting`).

## What is assumed

* `Truth`: the value `true` is a closed template, and unifies with itself without changing the
  store.
* `Cautious`: where the machine's unifier answers, Prolog's gives the same answer, with the same
  store. The two also rename clauses apart alike, since there is one `fresh`.
* Nothing is asked of the program, the query, the errors, the primitives and the tests. A primitive
  or a test that has no value, and raises no error, fails.

## What is not covered

* `catch/3` and `throw/1`. An error ends the search, and nobody catches it.
* `call/N`, `findall/3` and other goals that run a term as a goal.
* `assert/1` and `retract/1` as goals. The program changes only between two answers.
* Goals that wait for a variable, `setarg/3` and global variables.
* Cyclic terms, except that the machine's unifier may decline to make one.
* Time and space. Steps are counted, not what they cost: a call tries all its clauses at once, so
  only clauses whose heads match are alternatives, and every branch has a store of its own. How
  alternatives share one store and undo what was bound is the subject of `Machines.MarkedUndoLog`.

## Related work

Rules for the cut and for `->`, with a node of the search tree for every scope, are in E. Börger and
D. Rosenzweig, *A mathematical definition of full Prolog*, Science of Computer Programming 24(3),
1995; the control constructs are those of ISO/IEC 13211-1:1995. That compiled Prolog implements such
a search has been proved for the Warren machine, by hand in Börger and Rosenzweig, *The WAM:
definition and compiler correctness* (in Beierle and Plümer, eds., *Logic Programming: Formal
Methods and Practical Applications*, 1995), and by machine for the first half of its refinements by
Schellhorn and Ahrendt, *The WAM case study: verifying compiler correctness for Prolog with KIV*,
1998. There the target is an instruction set for clauses. Here it is a machine for functions, whose
return frames wait for values. Not found there are the condition as a segment that commits when its
value comes back, the hand-over after any step, the bounds, and the check before each step for a
unifier that may decline. `Machines.EquationCut` has the barrier of a cut for equations over
abstract states, with a bound on nested calls and without local cuts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs instArgs_congr argsSupport unifyAll capture reconstruct
    reconstruct_capture)
open Mettapedia.GSLT.Dynamics.ObservationQualified
open Search.Commitment
open ClausesAsEquations (Truth Evaluator StrictRun asSequenceOrError covers_of_potential Verdict
  Cautious HeadDecided unifyAll_cautious)

/-! ## Goals and clause bodies -/

/-- A goal, over atomic goals `A`. -/
inductive Goal (A : Type) : Type where
  | succeed
  | fail
  | cut
  | atom (goal : A)
  | conj (left right : Goal A)
  | disj (left right : Goal A)
  | ifThen (test yes : Goal A)
  | ifThenElse (test yes no : Goal A)
  | softIfThenElse (test yes no : Goal A)
  | neg (goal : Goal A)
  | once (goal : Goal A)

/-- A clause body as a sequence of goals. Conjunctions are sequences, `true` is the empty one, and
negation and `once` are conditions (`Goal.andThen`). -/
inductive Body (A : Type) : Type where
  | nil
  | fail (rest : Body A)
  | cut (rest : Body A)
  | atom (goal : A) (rest : Body A)
  | disj (left right rest : Body A)
  | ifThen (test yes rest : Body A)
  | ifThenElse (test yes no rest : Body A)
  | softIfThenElse (test yes no rest : Body A)

namespace Body

variable {A A' A'' : Type}

/-- One body and then another. -/
def append : Body A → Body A → Body A
  | .nil, c => c
  | .fail rest, c => .fail (rest.append c)
  | .cut rest, c => .cut (rest.append c)
  | .atom a rest, c => .atom a (rest.append c)
  | .disj l r rest, c => .disj l r (rest.append c)
  | .ifThen t y rest, c => .ifThen t y (rest.append c)
  | .ifThenElse t y n rest, c => .ifThenElse t y n (rest.append c)
  | .softIfThenElse t y n rest, c => .softIfThenElse t y n (rest.append c)

/-- Change the atomic goals. -/
def map (f : A → A') : Body A → Body A'
  | .nil => .nil
  | .fail rest => .fail (rest.map f)
  | .cut rest => .cut (rest.map f)
  | .atom a rest => .atom (f a) (rest.map f)
  | .disj l r rest => .disj (l.map f) (r.map f) (rest.map f)
  | .ifThen t y rest => .ifThen (t.map f) (y.map f) (rest.map f)
  | .ifThenElse t y n rest => .ifThenElse (t.map f) (y.map f) (n.map f) (rest.map f)
  | .softIfThenElse t y n rest => .softIfThenElse (t.map f) (y.map f) (n.map f) (rest.map f)

theorem map_append (f : A → A') (b c : Body A) :
    (b.append c).map f = (b.map f).append (c.map f) := by
  induction b <;> simp_all [append, map]

theorem append_nil (b : Body A) : b.append .nil = b := by
  induction b <;> simp_all [append]

theorem append_assoc (b c d : Body A) : (b.append c).append d = b.append (c.append d) := by
  induction b <;> simp_all [append]

end Body

/-- A goal and then a body, as one body. -/
def Goal.andThen {A : Type} : Goal A → Body A → Body A
  | .succeed, rest => rest
  | .fail, rest => .fail rest
  | .cut, rest => .cut rest
  | .atom a, rest => .atom a rest
  | .conj g h, rest => g.andThen (h.andThen rest)
  | .disj g h, rest => .disj (g.andThen .nil) (h.andThen .nil) rest
  | .ifThen t y, rest => .ifThen (t.andThen .nil) (y.andThen .nil) rest
  | .ifThenElse t y n, rest =>
      .ifThenElse (t.andThen .nil) (y.andThen .nil) (n.andThen .nil) rest
  | .softIfThenElse t y n, rest =>
      .softIfThenElse (t.andThen .nil) (y.andThen .nil) (n.andThen .nil) rest
  | .neg g, rest => .ifThenElse (g.andThen .nil) (.fail .nil) .nil rest
  | .once g, rest => .ifThen (g.andThen .nil) .nil rest

/-- The clause body that a goal is. -/
def Goal.body {A : Type} (g : Goal A) : Body A := g.andThen .nil

/-! ## Prolog's control -/

/-- A goal that waits. Where a cut can reach out of it, it carries the scope that the cut commits
to; a cut itself is that commitment, and so is the arrow that ends a condition. -/
inductive Pending (A S : Type) : Type where
  | fail
  | commit (scope : S)
  | atom (goal : A)
  | disj (left right : Body A) (cutTo : S)
  | ifThen (test yes : Body A) (cutTo : S)
  | ifThenElse (test yes no : Body A) (cutTo : S)
  | softIfThenElse (test yes no : Body A) (cutTo : S)

/-- The scope that a waiting goal mentions. -/
def Pending.scope? {A S : Type} : Pending A S → Option S
  | .fail => none
  | .commit s => some s
  | .atom _ => none
  | .disj _ _ s => some s
  | .ifThen _ _ s => some s
  | .ifThenElse _ _ _ s => some s
  | .softIfThenElse _ _ _ s => some s

/-- The goals of a body whose cuts commit to `cutTo`. -/
def Body.goals {A S : Type} (cutTo : S) : Body A → List (Pending A S)
  | .nil => []
  | .fail rest => .fail :: rest.goals cutTo
  | .cut rest => .commit cutTo :: rest.goals cutTo
  | .atom a rest => .atom a :: rest.goals cutTo
  | .disj l r rest => .disj l r cutTo :: rest.goals cutTo
  | .ifThen t y rest => .ifThen t y cutTo :: rest.goals cutTo
  | .ifThenElse t y n rest => .ifThenElse t y n cutTo :: rest.goals cutTo
  | .softIfThenElse t y n rest => .softIfThenElse t y n cutTo :: rest.goals cutTo

theorem Body.goals_append {A S : Type} (s : S) (b c : Body A) :
    (b.append c).goals s = b.goals s ++ c.goals s := by
  induction b <;> simp_all [append, goals]

instance (A : Type) : Scoped (Pending A) where
  rename f
    | .fail => .fail
    | .commit s => .commit (f s)
    | .atom a => .atom a
    | .disj l r s => .disj l r (f s)
    | .ifThen t y s => .ifThen t y (f s)
    | .ifThenElse t y n s => .ifThenElse t y n (f s)
    | .softIfThenElse t y n s => .softIfThenElse t y n (f s)
  Mentions p s := p.scope? = some s
  rename_id p := by cases p <;> rfl
  rename_rename g f p := by cases p <;> rfl
  mentions_rename {_ _ f p t} mentioned := by
    cases p <;> simp_all [Pending.scope?]
  restrict {S} p P inside := by
    cases p with
    | fail => exact ⟨.fail, rfl⟩
    | atom a => exact ⟨.atom a, rfl⟩
    | commit s => exact ⟨.commit ⟨s, inside s rfl⟩, rfl⟩
    | disj l r s => exact ⟨.disj l r ⟨s, inside s rfl⟩, rfl⟩
    | ifThen t y s => exact ⟨.ifThen t y ⟨s, inside s rfl⟩, rfl⟩
    | ifThenElse t y n s => exact ⟨.ifThenElse t y n ⟨s, inside s rfl⟩, rfl⟩
    | softIfThenElse t y n s => exact ⟨.softIfThenElse t y n ⟨s, inside s rfl⟩, rfl⟩

theorem Body.map_goals {A S T : Type} (f : S → T) (s : S) (b : Body A) :
    (b.goals s).map (rename f) = b.goals (f s) := by
  induction b <;> simp_all [goals, rename]

/-- A branch of Prolog's search: the goals that are left, and the store. -/
abbrev Branch (A σ : Type) : Type → Type := Agenda (Pending A) σ

/-- What an atomic goal does in a store: it raises an error, or it leaves these alternatives, each
the body of a clause, whose cuts are its own, in a new store. -/
abbrev Atomic (A σ ε : Type) : Type := A → σ → Except ε (List (Body A × σ))

/-- **Prolog's control.** What a branch does next, in the notation of the standard's execution
model, where a goal is written with the scope that its cuts commit to:

* no goal left: the store is an answer;
* `fail`: the branch ends;
* a cut, or the arrow after a condition: commit to its scope;
* an atomic goal: one branch for each clause it enters. The new scope, all these branches, is what
  the cuts of the clauses commit to;
* `( L ; R )`: two branches. A cut in either commits the clause;
* `( C -> T )`: one branch, `C`, the arrow, `T`. A cut in `C` commits to the alternatives of `C`,
  the arrow too, and a cut in `T` commits the clause;
* `( C -> T ; E )`: two branches, `C`, the arrow, `T`, and `E`. The arrow commits to both, a cut in
  `C` to the first, and a cut in `T` or `E` commits the clause;
* `( C *-> T ; E )`: the same, but the arrow only forgets `E`, and the other alternatives of `C`
  stay. -/
def control {A σ ε : Type} (atomic : Atomic A σ ε) : Rules (Branch A σ) σ ε := fun _ b =>
  match b with
  | ⟨[], σ⟩ => .split [.inl σ]
  | ⟨.fail :: _, _⟩ => .split []
  | ⟨.commit s :: left, σ⟩ => .commit s ⟨left, σ⟩
  | ⟨.atom a :: left, σ⟩ =>
      match atomic a σ with
      | .error e => .raise e
      | .ok bodies => .split (bodies.map fun next =>
          .inr ⟨next.1.goals none ++ left.map (rename some), next.2⟩)
  | ⟨.disj l r s :: left, σ⟩ =>
      .split [.inr ⟨l.goals (some s) ++ left.map (rename some), σ⟩,
        .inr ⟨r.goals (some s) ++ left.map (rename some), σ⟩]
  | ⟨.ifThen t y s :: left, σ⟩ =>
      .split [.inr ⟨t.goals none ++ .commit none ::
        (y.goals (some s) ++ left.map (rename some)), σ⟩]
  | ⟨.ifThenElse t y n s :: left, σ⟩ =>
      .fork ⟨t.goals .first ++ .commit .whole ::
          (y.goals (.outer s) ++ left.map (rename .outer)), σ⟩
        ⟨n.goals s ++ left, σ⟩
  | ⟨.softIfThenElse t y n s :: left, σ⟩ =>
      .fork ⟨t.goals .first ++ .commit .second ::
          (y.goals (.outer s) ++ left.map (rename .outer)), σ⟩
        ⟨n.goals s ++ left, σ⟩

theorem rename_some {B : Type → Type} [Scoped B] {S T : Type} (f : S → T) (b : B S) :
    rename (Option.map f) (rename some b) = rename some (rename f b) := by
  rw [Scoped.rename_rename, Scoped.rename_rename]
  rfl

theorem rename_outer {B : Type → Type} [Scoped B] {S T : Type} (f : S → T) (b : B S) :
    rename (Inside.map f) (rename Inside.outer b) = rename Inside.outer (rename f b) := by
  rw [Scoped.rename_rename, Scoped.rename_rename]
  rfl

/-- A branch under other names. -/
theorem rename_branch {A σ S T : Type} (f : S → T) (goals : List (Pending A S)) (store : σ) :
    rename f (⟨goals, store⟩ : Branch A σ S) = ⟨goals.map (rename f), store⟩ := rfl

section RenameGoals

variable {A S T : Type} (f : S → T)

theorem rename_fail : rename f (.fail : Pending A S) = .fail := rfl

theorem rename_commit (s : S) : rename f (.commit s : Pending A S) = .commit (f s) := rfl

theorem rename_atom (a : A) : rename f (.atom a : Pending A S) = .atom a := rfl

theorem rename_disj (l r : Body A) (s : S) :
    rename f (.disj l r s : Pending A S) = .disj l r (f s) := rfl

theorem rename_ifThen (t y : Body A) (s : S) :
    rename f (.ifThen t y s : Pending A S) = .ifThen t y (f s) := rfl

theorem rename_ifThenElse (t y n : Body A) (s : S) :
    rename f (.ifThenElse t y n s : Pending A S) = .ifThenElse t y n (f s) := rfl

theorem rename_softIfThenElse (t y n : Body A) (s : S) :
    rename f (.softIfThenElse t y n s : Pending A S) = .softIfThenElse t y n (f s) := rfl

end RenameGoals

/-- Prolog's control uses scopes only as names. -/
theorem control_natural {A σ ε : Type} (atomic : Atomic A σ ε) : (control atomic).Natural := by
  rintro S T f ⟨_ | ⟨p, left⟩, σ⟩
  · rfl
  cases p with
  | fail => rfl
  | commit s => rfl
  | atom a =>
      simp only [rename_branch, List.map_cons, rename_atom, control]
      cases atomic a σ with
      | error e => rfl
      | ok bodies =>
          simp only [Move.rename, List.map_map, Move.split.injEq]
          refine List.map_congr_left fun next _ => ?_
          simp [rename_branch, Body.map_goals, rename_some]
  | disj l r s =>
      simp [rename_branch, rename_disj, control, Move.rename, Body.map_goals, rename_some]
  | ifThen t y s =>
      simp [rename_branch, rename_ifThen, control, Move.rename, Body.map_goals, rename_some,
        rename_commit]
  | ifThenElse t y n s =>
      simp [rename_branch, rename_ifThenElse, control, Move.rename, Body.map_goals, rename_outer,
        rename_commit, Inside.map]
  | softIfThenElse t y n s =>
      simp [rename_branch, rename_softIfThenElse, control, Move.rename, Body.map_goals,
        rename_outer, rename_commit, Inside.map]

/-! ## Atomic goals: calls, tests, primitives and unifications -/

/-- A goal that enters no clause. `prim op args result` is a primitive that computes a value and
unifies the result with it, as `X is E` does; `test op args` is a test, which changes no store. -/
inductive Local (X Op : Type) : Type where
  | prim (op : Op) (args : List X) (result : X)
  | test (op : Op) (args : List X)
  | unify (left right : X)

/-- An atomic goal: the call of a procedure, or a goal that enters no clause. -/
inductive Atom (Rel Op X : Type) : Type where
  | call (rel : Rel) (args : List X)
  | op (goal : Local X Op)

def Local.map {X Y Op : Type} (f : X → Y) : Local X Op → Local Y Op
  | .prim op args result => .prim op (args.map f) (f result)
  | .test op args => .test op (args.map f)
  | .unify left right => .unify (f left) (f right)

def Atom.map {Rel Op X Y : Type} (f : X → Y) : Atom Rel Op X → Atom Rel Op Y
  | .call rel args => .call rel (args.map f)
  | .op goal => .op (goal.map f)

/-- What a goal that enters no clause comes to: a store, failure, or an error. -/
inductive Outcome (σ ε : Type) : Type where
  | yes (store : σ)
  | no
  | raise (error : ε)

def Outcome.ofOption {σ ε : Type} : Option σ → Outcome σ ε
  | some σ => .yes σ
  | none => .no

variable {Term Store Rel Op ε : Type}

/-- Which primitives and tests raise an error, on which arguments in which store, and the calls of
which procedures do. -/
structure Errors (Term Store Rel Op ε : Type) : Type where
  prim : Op → List Term → Store → Option ε
  test : Op → List Term → Store → Option ε
  unknown : Rel → Option ε

/-- Do a goal that enters no clause. A primitive or a test that has no value, and raises no error,
fails. -/
def perform (S : StoreAlgebra Term Store Op) (R : Errors Term Store Rel Op ε) :
    Local Term Op → Store → Outcome Store ε
  | .prim op args result, σ =>
      match R.prim op args σ with
      | some e => .raise e
      | none =>
          match S.prim op args σ with
          | some value => .ofOption (S.unify result value σ)
          | none => .no
  | .test op args, σ =>
      match R.test op args σ with
      | some e => .raise e
      | none =>
          match S.test op args σ with
          | some true => .yes σ
          | _ => .no
  | .unify left right, σ => .ofOption (S.unify left right σ)

/-- Do several such goals, one after the other. -/
def performAll (S : StoreAlgebra Term Store Op) (R : Errors Term Store Rel Op ε) :
    List (Local Term Op) → Store → Outcome Store ε
  | [], σ => .yes σ
  | goal :: goals, σ =>
      match perform S R goal σ with
      | .yes σ' => performAll S R goals σ'
      | .no => .no
      | .raise e => .raise e

/-- How many of these goals are tried: all, or as many as lead to the first that fails or raises. -/
def tried (S : StoreAlgebra Term Store Op) (R : Errors Term Store Rel Op ε) :
    List (Local Term Op) → Store → ℕ
  | [], _ => 0
  | goal :: goals, σ =>
      match perform S R goal σ with
      | .yes σ' => tried S R goals σ' + 1
      | _ => 1

theorem tried_le (S : StoreAlgebra Term Store Op) (R : Errors Term Store Rel Op ε)
    (goals : List (Local Term Op)) (σ : Store) : tried S R goals σ ≤ goals.length := by
  induction goals generalizing σ with
  | nil => exact le_rfl
  | cons goal goals ih =>
      simp only [tried, List.length_cons]
      split
      · next σ' _ => exact Nat.succ_le_succ (ih σ')
      · omega

/-- These goals as a clause body. -/
def ofLocals {X : Type} : List (Local X Op) → Body (Atom Rel Op X)
  | [] => .nil
  | goal :: goals => .atom (.op goal) (ofLocals goals)

theorem ofLocals_goals {X T : Type} (s : T) (goals : List (Local X Op)) :
    (ofLocals goals : Body (Atom Rel Op X)).goals s = goals.map fun goal => .atom (.op goal) := by
  induction goals with
  | nil => rfl
  | cons goal goals ih => simp only [ofLocals, Body.goals, ih, List.map_cons]

/-! ## Programs -/

/-- A clause or an equation: a head, whose arguments are templates over activation slots, and what
it runs. -/
structure Rule (L : TemplateLanguage Term) (X : ℕ → Type) : Type where
  slots : ℕ
  params : List (L.Tmpl slots)
  body : X slots

/-- A program: its rules in program order, each under the relation of its head. -/
abbrev Program (L : TemplateLanguage Term) (Rel : Type) (X : ℕ → Type) := List (Rel × Rule L X)

/-- A rule that a call has entered: its variables renamed apart, its head unified with the call. -/
structure Activation (Term Store : Type) (X : ℕ → Type) : Type where
  slots : ℕ
  frame : Fin slots → Term
  store : Store
  body : X slots

/-- The rules that a call enters, in program order. -/
def enter [DecidableEq Rel] {X : ℕ → Type} (L : TemplateLanguage Term)
    (S : StoreAlgebra Term Store Op) (P : Program L Rel X) (rel : Rel) (args : List Term)
    (σ : Store) : List (Activation Term Store X) :=
  (P.filter fun rule => rule.1 == rel).filterMap fun rule =>
    let fresh := S.fresh σ rule.2.slots
    (unifyAll S (instArgs L rule.2.params fresh.1) args fresh.2).map fun σ' =>
      ⟨rule.2.slots, fresh.1, σ', rule.2.body⟩

def Rule.map {L : TemplateLanguage Term} {X Y : ℕ → Type} (f : {k : ℕ} → X k → Y k)
    (rule : Rule L X) : Rule L Y := ⟨rule.slots, rule.params, f rule.body⟩

def Activation.map {X Y : ℕ → Type} (f : {k : ℕ} → X k → Y k) (a : Activation Term Store X) :
    Activation Term Store Y := ⟨a.slots, a.frame, a.store, f a.body⟩

/-- Which rules are entered does not depend on what they run. -/
theorem enter_map [DecidableEq Rel] {X Y : ℕ → Type} (f : {k : ℕ} → X k → Y k)
    (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op) (P : Program L Rel X) (rel : Rel)
    (args : List Term) (σ : Store) :
    enter L S (P.map fun rule => (rule.1, rule.2.map f)) rel args σ =
      (enter L S P rel args σ).map (Activation.map f) := by
  simp only [enter, List.filter_map, List.filterMap_map, List.map_filterMap, Function.comp_def,
    Rule.map, Option.map_map, Activation.map]

/-! ## Prolog's search -/

/-- Put a frame's terms into an atomic goal. -/
abbrev instAtom (L : TemplateLanguage Term) {k : ℕ} (frame : Fin k → Term) :
    Atom Rel Op (L.Tmpl k) → Atom Rel Op Term := Atom.map fun t => L.inst t frame

/-- Clause bodies over templates. -/
abbrev Text (L : TemplateLanguage Term) (Rel Op : Type) (k : ℕ) := Body (Atom Rel Op (L.Tmpl k))

/-- What an atomic goal does under a program. -/
def solve [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (P : Program L Rel (Text L Rel Op)) (R : Errors Term Store Rel Op ε) :
    Atomic (Atom Rel Op Term) Store ε
  | .call rel args, σ =>
      match R.unknown rel with
      | some e => .error e
      | none =>
          .ok ((enter L S P rel args σ).map fun a => (a.body.map (instAtom L a.frame), a.store))
  | .op goal, σ =>
      match perform S R goal σ with
      | .yes σ' => .ok [(.nil, σ')]
      | .no => .ok []
      | .raise e => .error e

/-- What is in force while a query runs: the program, and which goals raise an error. Its caller may
change both between two answers. -/
structure World (L : TemplateLanguage Term) (Store Rel Op ε : Type) (X : ℕ → Type) : Type where
  program : List Store → Program L Rel X
  errors : List Store → Errors Term Store Rel Op ε

/-- The rules of Prolog's search. -/
def prologRules [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (W : World L Store Rel Op ε (Text L Rel Op)) :
    List Store → Rules (Branch (Atom Rel Op Term) Store) Store ε :=
  fun answers => control (solve L S (W.program answers) (W.errors answers))

/-- A state of Prolog's search: the store of every answer found, the branches that wait, each at its
node of the search tree, and the error that stopped the search, if one did. -/
abbrev PrologState (Term Store Rel Op ε : Type) :=
  Progress (List ℕ) Store (Branch (Atom Rel Op Term) Store (List ℕ)) ε

/-- **One step of Prolog's search**: depth first, the leftmost goal, the clauses in program order,
and a cut forgets the branches that wait below the node where its clause was entered. -/
def prologStep [DecidableEq Rel] (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)
    (W : World L Store Rel Op ε (Text L Rel Op)) :
    PrologState Term Store Rel Op ε → PrologState Term Store Rel Op ε :=
  step addresses (prologRules L S W)

/-- A query: what it runs, over the slots of its own frame, and the store it starts in. -/
structure Query (Term Store : Type) (X : ℕ → Type) : Type where
  slots : ℕ
  body : X slots
  frame : Fin slots → Term
  store : Store

/-- The start of the search. A cut in the query itself commits to the whole search. -/
def prologStart {L : TemplateLanguage Term} (q : Query Term Store (Text L Rel Op)) :
    PrologState Term Store Rel Op ε :=
  ⟨[], [([], .inr ⟨(q.body.map (instAtom L q.frame)).goals [], q.store⟩)], none⟩

/-! ## Compiled equations with control -/

/-- **The body of an equation.** A value, a call, a primitive, `let` and a test are those of the
equation language (`LanguageDef.DefunctionalizedEquationBodies.Source`); `cut`, `disj` and the
conditions are new. `branch goals yes no` is a condition that calls nothing: a plain branch. A call
in the last place is a last call, and what follows a `let` waits in one place, however its first
part comes to its value. -/
inductive Code (L : TemplateLanguage Term) (Rel Op : Type) (k : ℕ) : Type where
  | ret (value : L.Tmpl k)
  | fail
  | call (rel : Rel) (args : List (L.Tmpl k))
  | run (goal : Local (L.Tmpl k) Op) (rest : Code L Rel Op k)
  | branch (goals : List (Local (L.Tmpl k) Op)) (yes no : Code L Rel Op k)
  | letE (pattern : L.Tmpl k) (bound rest : Code L Rel Op k)
  | cut (rest : Code L Rel Op k)
  | disj (left right : Code L Rel Op k)
  | ifThen (test yes : Code L Rel Op k)
  | ifThenElse (test yes no : Code L Rel Op k)
  | softIfThenElse (test yes no : Code L Rel Op k)

/-- What waits for a value inside an activation. `bind`: the value has to match the pattern, and the
rest goes on. `commit`: a condition has succeeded, its value does not matter, and the machine
commits to the scope and goes on. -/
inductive Segment (L : TemplateLanguage Term) (Rel Op : Type) (k : ℕ) (T : Type) : Type where
  | bind (pattern : L.Tmpl k) (rest : Code L Rel Op k) (cutTo : T)
  | commit (scope : T) (rest : Code L Rel Op k) (cutTo : T)

/-- A return frame: the segments of an activation that wait for the value of a call, at least one,
and the slots that they read. -/
structure ReturnFrame (L : TemplateLanguage Term) (Rel Op : Type) (T : Type) : Type where
  slots : ℕ
  first : Segment L Rel Op slots T
  later : List (Segment L Rel Op slots T)
  captured : Fin slots → Option Term

/-- A task of the machine: an activation, with the code it runs now, the scope of its cuts, the
segments that wait for the value of that code, and the return frames of the calls around it. -/
structure Task (L : TemplateLanguage Term) (Rel Op Store : Type) (T : Type) : Type where
  slots : ℕ
  frame : Fin slots → Term
  store : Store
  code : Code L Rel Op slots
  cutTo : T
  later : List (Segment L Rel Op slots T)
  returns : List (ReturnFrame L Rel Op T)

section Scopes

variable {L : TemplateLanguage Term}

instance (k : ℕ) : Scoped (Segment L Rel Op k) where
  rename f
    | .bind p rest s => .bind p rest (f s)
    | .commit t rest s => .commit (f t) rest (f s)
  Mentions g s :=
    match g with
    | .bind _ _ s' => s' = s
    | .commit t _ s' => t = s ∨ s' = s
  rename_id g := by cases g <;> rfl
  rename_rename g f b := by cases b <;> rfl
  mentions_rename {_ _ f g t} mentioned := by
    cases g with
    | bind p rest s => exact ⟨s, rfl, mentioned⟩
    | commit t rest s =>
        rcases mentioned with same | same
        · exact ⟨t, .inl rfl, same⟩
        · exact ⟨s, .inr rfl, same⟩
  restrict g P inside := by
    cases g with
    | bind p rest s => exact ⟨.bind p rest ⟨s, inside s rfl⟩, rfl⟩
    | commit t rest s =>
        exact ⟨.commit ⟨t, inside t (.inl rfl)⟩ rest ⟨s, inside s (.inr rfl)⟩, rfl⟩

instance : Scoped (ReturnFrame L Rel Op) where
  rename f r := ⟨r.slots, rename f r.first, r.later.map (rename f), r.captured⟩
  Mentions r s := Mentions r.first s ∨ ∃ g ∈ r.later, Mentions g s
  rename_id r := by rw [Scoped.rename_id, map_rename_id]
  rename_rename g f r := by
    simp only [Scoped.rename_rename, List.map_map, ReturnFrame.mk.injEq, heq_eq_eq, true_and,
      and_true]
    exact List.map_congr_left fun s _ => Scoped.rename_rename g f s
  mentions_rename := by
    rintro _ _ f r t (mentioned | ⟨g, member, mentioned⟩)
    · obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inl named, rfl⟩
    · obtain ⟨g', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr ⟨g', inside, named⟩, rfl⟩
  restrict r P inside := by
    obtain ⟨first, sameFirst⟩ := Scoped.restrict r.first P fun s named => inside s (.inl named)
    obtain ⟨later, sameLater⟩ := restrict_list r.later fun g member s named =>
      inside s (.inr ⟨g, member, named⟩)
    exact ⟨⟨r.slots, first, later, r.captured⟩, by rw [sameFirst, sameLater]⟩

instance : Scoped (Task L Rel Op Store) where
  rename f t := ⟨t.slots, t.frame, t.store, t.code, f t.cutTo, t.later.map (rename f),
    t.returns.map (rename f)⟩
  Mentions t s := t.cutTo = s ∨ (∃ g ∈ t.later, Mentions g s) ∨ ∃ r ∈ t.returns, Mentions r s
  rename_id t := by rw [map_rename_id, map_rename_id, id_eq]
  rename_rename g f t := by
    simp only [List.map_map, Task.mk.injEq, heq_eq_eq, true_and, Function.comp_apply]
    exact ⟨List.map_congr_left fun s _ => Scoped.rename_rename g f s,
      List.map_congr_left fun s _ => Scoped.rename_rename g f s⟩
  mentions_rename := by
    rintro _ _ f t u (same | ⟨g, member, mentioned⟩ | ⟨r, member, mentioned⟩)
    · exact ⟨t.cutTo, .inl rfl, same⟩
    · obtain ⟨g', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr (.inl ⟨g', inside, named⟩), rfl⟩
    · obtain ⟨r', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr (.inr ⟨r', inside, named⟩), rfl⟩
  restrict t P inside := by
    obtain ⟨later, sameLater⟩ := restrict_list t.later fun g member s named =>
      inside s (.inr (.inl ⟨g, member, named⟩))
    obtain ⟨returns, sameReturns⟩ := restrict_list t.returns fun r member s named =>
      inside s (.inr (.inr ⟨r, member, named⟩))
    exact ⟨⟨t.slots, t.frame, t.store, t.code, ⟨t.cutTo, inside _ (.inl rfl)⟩, later, returns⟩,
      by simp [sameLater, sameReturns]⟩

end Scopes

/-! ### The slots that code reads -/

section Support

variable (L : TemplateLanguage Term)

def Local.support {k : ℕ} : Local (L.Tmpl k) Op → Finset (Fin k)
  | .prim _ args result => argsSupport L args ∪ L.support result
  | .test _ args => argsSupport L args
  | .unify left right => L.support left ∪ L.support right

def localsSupport {k : ℕ} : List (Local (L.Tmpl k) Op) → Finset (Fin k)
  | [] => ∅
  | goal :: goals => goal.support L ∪ localsSupport goals

def Code.support {k : ℕ} : Code L Rel Op k → Finset (Fin k)
  | .ret v => L.support v
  | .fail => ∅
  | .call _ args => argsSupport L args
  | .run goal rest => goal.support L ∪ rest.support
  | .branch goals yes no => localsSupport L goals ∪ yes.support ∪ no.support
  | .letE p c rest => L.support p ∪ c.support ∪ rest.support
  | .cut rest => rest.support
  | .disj l r => l.support ∪ r.support
  | .ifThen t y => t.support ∪ y.support
  | .ifThenElse t y n => t.support ∪ y.support ∪ n.support
  | .softIfThenElse t y n => t.support ∪ y.support ∪ n.support

def Segment.support {k : ℕ} {T : Type} : Segment L Rel Op k T → Finset (Fin k)
  | .bind p rest _ => L.support p ∪ rest.support L
  | .commit _ rest _ => rest.support L

def segmentsSupport {k : ℕ} {T : Type} : List (Segment L Rel Op k T) → Finset (Fin k)
  | [] => ∅
  | segment :: segments => segment.support L ∪ segmentsSupport segments

/-- The return frames of a call: a last call pushes none. -/
def push {k : ℕ} {T : Type} (frame : Fin k → Term) :
    List (Segment L Rel Op k T) → List (ReturnFrame L Rel Op T) → List (ReturnFrame L Rel Op T)
  | [], returns => returns
  | first :: later, returns =>
      ⟨k, first, later, capture frame (segmentsSupport L (first :: later))⟩ :: returns

end Support

/-! ### The machine -/

section Machine

variable (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)

variable [Inhabited Term]

/-- A segment receives the value it waits for. -/
def Segment.receive {k : ℕ} {T : Type} (frame : Fin k → Term) (σ : Store) (value : Term)
    (later : List (Segment L Rel Op k T)) (returns : List (ReturnFrame L Rel Op T)) :
    Segment L Rel Op k T → Move (Task L Rel Op Store) (Term × Store) ε T
  | .bind p rest s =>
      match S.unify (L.inst p frame) value σ with
      | some σ' => .next ⟨k, frame, σ', rest, s, later, returns⟩
      | none => .split []
  | .commit scope rest s => .commit scope ⟨k, frame, σ, rest, s, later, returns⟩

/-- A value goes to the segment that waits for it, in the activation or in the topmost return frame;
if there is none, it is an answer. -/
def giveBack {k : ℕ} {T : Type} (frame : Fin k → Term) (σ : Store) (value : Term) :
    List (Segment L Rel Op k T) → List (ReturnFrame L Rel Op T) →
      Move (Task L Rel Op Store) (Term × Store) ε T
  | segment :: later, returns => segment.receive L S frame σ value later returns
  | [], ⟨_, first, later, captured⟩ :: returns =>
      first.receive L S (reconstruct captured) σ value later returns
  | [], [] => .answer (value, σ)

variable [DecidableEq Rel]

/-- **What a task does next**, by its code. A call opens one task for each equation it enters, and
their cuts commit to all of them. A condition puts `commit` where its value will come back. -/
def runCode (E : Program L Rel (Code L Rel Op)) (R : Errors Term Store Rel Op ε) {k : ℕ} {T : Type}
    (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op T)) :
    Code L Rel Op k → T → List (Segment L Rel Op k T) →
      Move (Task L Rel Op Store) (Term × Store) ε T
  | .ret v, _, later => giveBack L S frame σ (L.inst v frame) later returns
  | .fail, _, _ => .split []
  | .call rel args, _, later =>
      match R.unknown rel with
      | some e => .raise e
      | none => .split ((enter L S E rel (instArgs L args frame) σ).map fun a =>
          .inr ⟨a.slots, a.frame, a.store, a.body, none, [],
            (push L frame later returns).map (rename some)⟩)
  | .run goal rest, s, later =>
      match perform S R (goal.map fun t => L.inst t frame) σ with
      | .yes σ' => .next ⟨k, frame, σ', rest, s, later, returns⟩
      | .no => .split []
      | .raise e => .raise e
  | .branch goals yes no, s, later =>
      match performAll S R (goals.map (Local.map fun t => L.inst t frame)) σ with
      | .yes σ' => .next ⟨k, frame, σ', yes, s, later, returns⟩
      | .no => .next ⟨k, frame, σ, no, s, later, returns⟩
      | .raise e => .raise e
  | .letE p c rest, s, later => runCode E R frame σ returns c s (.bind p rest s :: later)
  | .cut rest, s, later => .commit s ⟨k, frame, σ, rest, s, later, returns⟩
  | .disj l r, s, later =>
      .split [.inr ⟨k, frame, σ, l, some s, later.map (rename some), returns.map (rename some)⟩,
        .inr ⟨k, frame, σ, r, some s, later.map (rename some), returns.map (rename some)⟩]
  | .ifThen t y, s, later =>
      .split [.inr ⟨k, frame, σ, t, none, .commit none y (some s) :: later.map (rename some),
        returns.map (rename some)⟩]
  | .ifThenElse t y n, s, later =>
      .fork ⟨k, frame, σ, t, .first, .commit .whole y (.outer s) :: later.map (rename .outer),
          returns.map (rename .outer)⟩
        ⟨k, frame, σ, n, s, later, returns⟩
  | .softIfThenElse t y n, s, later =>
      .fork ⟨k, frame, σ, t, .first, .commit .second y (.outer s) :: later.map (rename .outer),
          returns.map (rename .outer)⟩
        ⟨k, frame, σ, n, s, later, returns⟩

/-- The rules of the machine. -/
def equationRules (W : World L Store Rel Op ε (Code L Rel Op)) :
    List (Term × Store) → Rules (Task L Rel Op Store) (Term × Store) ε :=
  fun answers _ t =>
    runCode L S (W.program (answers.map Prod.snd)) (W.errors (answers.map Prod.snd)) t.frame t.store
      t.returns t.code t.cutTo t.later

/-- A state of the machine: a stack of tasks. -/
abbrev EquationState (L : TemplateLanguage Term) (Rel Op Store ε : Type) :=
  Stack (Term × Store) (Task L Rel Op Store Height) ε

/-- **One step of the machine**, on a stack where a scope is a height. -/
def equationStep (W : World L Store Rel Op ε (Code L Rel Op)) :
    EquationState L Rel Op Store ε → EquationState L Rel Op Store ε :=
  stackStep (equationRules L S W)

end Machine

/-- The start of the machine on a query. -/
def equationStart {L : TemplateLanguage Term} (q : Query Term Store (Code L Rel Op)) :
    EquationState L Rel Op Store ε :=
  ⟨[], [some (.inr ⟨q.slots, q.frame, q.store, q.body, .upFrom 0, [], []⟩)], none⟩

/-! ## The machine read as Prolog's search -/

/-- **What code says as a clause body.** Returning a value says nothing more, and a `let` says its
first part and then its rest. -/
def Code.text {L : TemplateLanguage Term} {k : ℕ} : Code L Rel Op k → Text L Rel Op k
  | .ret _ => .nil
  | .fail => .fail .nil
  | .call rel args => .atom (.call rel args) .nil
  | .run goal rest => .atom (.op goal) rest.text
  | .branch goals yes no => .ifThenElse (ofLocals goals) yes.text no.text .nil
  | .letE _ c rest => c.text.append rest.text
  | .cut rest => .cut rest.text
  | .disj l r => .disj l.text r.text .nil
  | .ifThen t y => .ifThen t.text y.text .nil
  | .ifThenElse t y n => .ifThenElse t.text y.text n.text .nil
  | .softIfThenElse t y n => .softIfThenElse t.text y.text n.text .nil

section ReadBack

variable (L : TemplateLanguage Term)

/-- The goals that code is, in a frame. -/
def Code.goals {k : ℕ} {T : Type} (frame : Fin k → Term) (s : T) (code : Code L Rel Op k) :
    List (Pending (Atom Rel Op Term) T) := (code.text.map (instAtom L frame)).goals s

/-- The goals that a segment is: what is left of its body, after the commitment it waits for. -/
def Segment.goals {k : ℕ} {T : Type} (frame : Fin k → Term) :
    Segment L Rel Op k T → List (Pending (Atom Rel Op Term) T)
  | .bind _ rest s => rest.goals L frame s
  | .commit scope rest s => .commit scope :: rest.goals L frame s

theorem Code.goals_letE {k : ℕ} {T : Type} (frame : Fin k → Term) (s : T) (p : L.Tmpl k)
    (c rest : Code L Rel Op k) :
    (Code.letE p c rest).goals L frame s = c.goals L frame s ++ rest.goals L frame s := by
  simp only [Code.goals, Code.text, Body.map_append, Body.goals_append]

theorem Segment.goals_rename {k : ℕ} {T T' : Type} (f : T → T') (frame : Fin k → Term)
    (g : Segment L Rel Op k T) :
    (rename f g).goals L frame = (g.goals L frame).map (rename f) := by
  cases g with
  | bind p rest s => exact (Body.map_goals f s _).symm
  | commit t rest s => exact congrArg (Pending.commit (f t) :: ·) (Body.map_goals f s _).symm

variable [Inhabited Term]

/-- The goals that a return frame is. -/
def ReturnFrame.goals {T : Type} (r : ReturnFrame L Rel Op T) :
    List (Pending (Atom Rel Op Term) T) :=
  (r.first :: r.later).flatMap (Segment.goals L (reconstruct r.captured))

/-- The goals that wait behind the code of a task. -/
def waiting {k : ℕ} {T : Type} (frame : Fin k → Term) (later : List (Segment L Rel Op k T))
    (returns : List (ReturnFrame L Rel Op T)) : List (Pending (Atom Rel Op Term) T) :=
  later.flatMap (Segment.goals L frame) ++ returns.flatMap (ReturnFrame.goals L)

/-- **The goals that a task is.** -/
def Task.goals {T : Type} (t : Task L Rel Op Store T) : List (Pending (Atom Rel Op Term) T) :=
  t.code.goals L t.frame t.cutTo ++ waiting L t.frame t.later t.returns

theorem waiting_cons {k : ℕ} {T : Type} (frame : Fin k → Term) (g : Segment L Rel Op k T)
    (later : List (Segment L Rel Op k T)) (returns : List (ReturnFrame L Rel Op T)) :
    waiting L frame (g :: later) returns = g.goals L frame ++ waiting L frame later returns := by
  simp only [waiting, List.flatMap_cons, List.append_assoc]

theorem waiting_frame {k : ℕ} {T : Type} (frame : Fin k → Term) (r : ReturnFrame L Rel Op T)
    (returns : List (ReturnFrame L Rel Op T)) :
    waiting L frame [] (r :: returns) = r.first.goals L (reconstruct r.captured) ++
      waiting L (reconstruct r.captured) r.later returns := by
  simp only [waiting, List.flatMap_nil, List.nil_append, List.flatMap_cons, ReturnFrame.goals,
    List.append_assoc]

theorem ReturnFrame.goals_rename {T T' : Type} (f : T → T') (r : ReturnFrame L Rel Op T) :
    (rename f r).goals L = (r.goals L).map (rename f) := by
  change (rename f r.first :: r.later.map (rename f)).flatMap
    (Segment.goals L (reconstruct r.captured)) = _
  rw [← List.map_cons, List.flatMap_map, ReturnFrame.goals, List.map_flatMap]
  simp only [Segment.goals_rename]

theorem waiting_rename {k : ℕ} {T T' : Type} (f : T → T') (frame : Fin k → Term)
    (later : List (Segment L Rel Op k T)) (returns : List (ReturnFrame L Rel Op T)) :
    waiting L frame (later.map (rename f)) (returns.map (rename f)) =
      (waiting L frame later returns).map (rename f) := by
  simp only [waiting, List.flatMap_map, List.map_append, List.map_flatMap, Segment.goals_rename,
    ReturnFrame.goals_rename]

/-- **The reading of the machine as Prolog's search**: a task is a branch, with the goals that its
code, its segments and its return frames are. -/
def reading : Reading (Task L Rel Op Store) (Branch (Atom Rel Op Term) Store) where
  read t := ⟨t.goals L, t.store⟩
  rename_read f t := by
    change (⟨(t.goals L).map (rename f), t.store⟩ : Branch _ _ _) =
      ⟨t.code.goals L t.frame (f t.cutTo) ++
        waiting L t.frame (t.later.map (rename f)) (t.returns.map (rename f)), t.store⟩
    rw [waiting_rename, Task.goals, List.map_append, Code.goals, Body.map_goals]
    rfl

end ReadBack

/-! ### A frame keeps what its goals need -/

section Support

variable (L : TemplateLanguage Term) {k : ℕ} {frame frame' : Fin k → Term}

theorem Local.inst_congr (goal : Local (L.Tmpl k) Op)
    (agree : ∀ i ∈ goal.support L, frame i = frame' i) :
    (goal.map fun t => L.inst t frame) = goal.map fun t => L.inst t frame' := by
  cases goal with
  | prim op args result =>
      have sameArgs := instArgs_congr L args frame frame' fun i member =>
        agree i (by simp [Local.support, member])
      have sameResult := L.inst_congr result frame frame' fun i member =>
        agree i (by simp [Local.support, member])
      simp only [Local.map, sameResult]
      exact congrArg (fun args => Local.prim op args _) sameArgs
  | test op args =>
      exact congrArg (Local.test op) (instArgs_congr L args frame frame' agree)
  | unify left right =>
      have sameLeft := L.inst_congr left frame frame' fun i member =>
        agree i (by simp [Local.support, member])
      have sameRight := L.inst_congr right frame frame' fun i member =>
        agree i (by simp [Local.support, member])
      simp only [Local.map, sameLeft, sameRight]

theorem ofLocals_map {X Y : Type} (f : X → Y) (goals : List (Local X Op)) :
    (ofLocals goals : Body (Atom Rel Op X)).map (Atom.map f) =
      ofLocals (goals.map (Local.map f)) := by
  induction goals with
  | nil => rfl
  | cons goal goals ih => simp only [ofLocals, Body.map, ih, List.map_cons, Atom.map]

theorem locals_inst_congr (goals : List (Local (L.Tmpl k) Op))
    (agree : ∀ i ∈ localsSupport L goals, frame i = frame' i) :
    goals.map (Local.map fun t => L.inst t frame) =
      goals.map (Local.map fun t => L.inst t frame') := by
  induction goals with
  | nil => rfl
  | cons goal goals ih =>
      simp only [List.map_cons,
        goal.inst_congr L fun i member => agree i (by simp [localsSupport, member]),
        ih fun i member => agree i (by simp [localsSupport, member])]

/-- Code says the same in two frames that agree on the slots it reads. -/
theorem Code.inst_congr (code : Code L Rel Op k)
    (agree : ∀ i ∈ code.support L, frame i = frame' i) :
    code.text.map (instAtom L frame) = code.text.map (instAtom L frame') := by
  induction code with
  | ret v => rfl
  | fail => rfl
  | call rel args =>
      exact congrArg (fun args => Body.atom (Atom.call rel args) .nil)
        (instArgs_congr L args frame frame' agree)
  | run goal rest ih =>
      simp only [Code.text, Body.map, instAtom, Atom.map,
        goal.inst_congr L fun i member => agree i (by simp [Code.support, member])]
      exact congrArg _ (ih fun i member => agree i (by simp [Code.support, member]))
  | branch goals yes no ihYes ihNo =>
      simp only [Code.text, Body.map, instAtom, ofLocals_map,
        locals_inst_congr L goals fun i member => agree i (by simp [Code.support, member])]
      exact congrArg₂ (fun yes no => Body.ifThenElse _ yes no .nil)
        (ihYes fun i member => agree i (by simp [Code.support, member]))
        (ihNo fun i member => agree i (by simp [Code.support, member]))
  | letE p c rest ihBound ihRest =>
      simp only [Code.text, Body.map_append,
        ihBound fun i member => agree i (by simp [Code.support, member]),
        ihRest fun i member => agree i (by simp [Code.support, member])]
  | cut rest ih => exact congrArg Body.cut (ih agree)
  | disj l r ihLeft ihRight =>
      simp only [Code.text, Body.map,
        ihLeft fun i member => agree i (by simp [Code.support, member]),
        ihRight fun i member => agree i (by simp [Code.support, member])]
  | ifThen t y ihTest ihYes =>
      simp only [Code.text, Body.map,
        ihTest fun i member => agree i (by simp [Code.support, member]),
        ihYes fun i member => agree i (by simp [Code.support, member])]
  | ifThenElse t y n ihTest ihYes ihNo =>
      simp only [Code.text, Body.map,
        ihTest fun i member => agree i (by simp [Code.support, member]),
        ihYes fun i member => agree i (by simp [Code.support, member]),
        ihNo fun i member => agree i (by simp [Code.support, member])]
  | softIfThenElse t y n ihTest ihYes ihNo =>
      simp only [Code.text, Body.map,
        ihTest fun i member => agree i (by simp [Code.support, member]),
        ihYes fun i member => agree i (by simp [Code.support, member]),
        ihNo fun i member => agree i (by simp [Code.support, member])]

theorem segments_goals_congr {T : Type} (segments : List (Segment L Rel Op k T))
    (agree : ∀ i ∈ segmentsSupport L segments, frame i = frame' i) :
    segments.flatMap (Segment.goals L frame) = segments.flatMap (Segment.goals L frame') := by
  induction segments with
  | nil => rfl
  | cons segment segments ih =>
      simp only [List.flatMap_cons, ih fun i member => agree i (by simp [segmentsSupport, member])]
      congr 1
      cases segment with
      | bind p rest s =>
          simp only [Segment.goals, Code.goals, rest.inst_congr L fun i member =>
            agree i (by simp [segmentsSupport, Segment.support, member])]
      | commit t rest s =>
          simp only [Segment.goals, Code.goals, rest.inst_congr L fun i member =>
            agree i (by simp [segmentsSupport, Segment.support, member])]

/-- A return frame is the segments that it was made of. -/
theorem goals_push [Inhabited Term] {T : Type} (frame : Fin k → Term)
    (later : List (Segment L Rel Op k T)) (returns : List (ReturnFrame L Rel Op T)) :
    (push L frame later returns).flatMap (ReturnFrame.goals L) = waiting L frame later returns := by
  cases later with
  | nil => rfl
  | cons first later =>
      simp only [push, List.flatMap_cons (f := ReturnFrame.goals L), ReturnFrame.goals, waiting]
      congr 1
      exact segments_goals_congr L _ fun i member => reconstruct_capture frame _ i member

end Support

/-! ### Properties of code that a run keeps -/

section Parts

variable {L : TemplateLanguage Term}

/-- A property holds of code and of all its parts. -/
def Code.All (P : ∀ {k : ℕ}, Code L Rel Op k → Prop) {k : ℕ} : Code L Rel Op k → Prop
  | .run goal rest => P (.run goal rest) ∧ rest.All P
  | .branch goals yes no => P (.branch goals yes no) ∧ yes.All P ∧ no.All P
  | .letE p c rest => P (.letE p c rest) ∧ c.All P ∧ rest.All P
  | .cut rest => P (.cut rest) ∧ rest.All P
  | .disj l r => P (.disj l r) ∧ l.All P ∧ r.All P
  | .ifThen t y => P (.ifThen t y) ∧ t.All P ∧ y.All P
  | .ifThenElse t y n => P (.ifThenElse t y n) ∧ t.All P ∧ y.All P ∧ n.All P
  | .softIfThenElse t y n => P (.softIfThenElse t y n) ∧ t.All P ∧ y.All P ∧ n.All P
  | code => P code

variable {P : ∀ {k : ℕ}, Code L Rel Op k → Prop}

/-- A segment comes from code with the property. -/
def Segment.All (P : ∀ {k : ℕ}, Code L Rel Op k → Prop) {k : ℕ} {T : Type} :
    Segment L Rel Op k T → Prop
  | .bind p rest _ => ∃ bound, (Code.letE p bound rest).All P
  | .commit _ rest _ => rest.All P

def ReturnFrame.All (P : ∀ {k : ℕ}, Code L Rel Op k → Prop) {T : Type}
    (r : ReturnFrame L Rel Op T) : Prop := ∀ g ∈ r.first :: r.later, g.All P

/-- All the code of a task has the property. -/
structure Task.All (P : ∀ {k : ℕ}, Code L Rel Op k → Prop) {T : Type}
    (t : Task L Rel Op Store T) : Prop where
  code : t.code.All P
  later : ∀ g ∈ t.later, g.All P
  returns : ∀ r ∈ t.returns, r.All P

theorem Segment.all_rename {k : ℕ} {T T' : Type} (f : T → T') (g : Segment L Rel Op k T) :
    (rename f g).All P ↔ g.All P := by
  cases g <;> exact Iff.rfl

theorem segments_all_rename {k : ℕ} {T T' : Type} (f : T → T')
    (later : List (Segment L Rel Op k T)) :
    (∀ g ∈ later.map (rename f), g.All P) ↔ ∀ g ∈ later, g.All P := by
  simp only [List.forall_mem_map, Segment.all_rename]

theorem ReturnFrame.all_rename {T T' : Type} (f : T → T') (r : ReturnFrame L Rel Op T) :
    (rename f r).All P ↔ r.All P :=
  segments_all_rename f (r.first :: r.later)

theorem returns_all_rename {T T' : Type} (f : T → T') (returns : List (ReturnFrame L Rel Op T)) :
    (∀ r ∈ returns.map (rename f), r.All P) ↔ ∀ r ∈ returns, r.All P := by
  simp only [List.forall_mem_map, ReturnFrame.all_rename]

/-- No split of a task has an answer among its branches: an answer is recorded at once. -/
theorem runCode_no_answer [Inhabited Term] [DecidableEq Rel] {S : StoreAlgebra Term Store Op}
    (E : Program L Rel (Code L Rel Op)) (R : Errors Term Store Rel Op ε) {k : ℕ} {T : Type}
    (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op T))
    (code : Code L Rel Op k) (s : T) (later : List (Segment L Rel Op k T))
    {xs : List ((Term × Store) ⊕ Task L Rel Op Store (Option T))}
    (move : runCode L S E R frame σ returns code s later = .split xs) : ∀ a, .inl a ∉ xs := by
  have receive : ∀ {k : ℕ} (frame : Fin k → Term) (value : Term) (g : Segment L Rel Op k T)
      (later : List (Segment L Rel Op k T)) (returns : List (ReturnFrame L Rel Op T)),
      g.receive (ε := ε) L S frame σ value later returns = .split xs → ∀ a, .inl a ∉ xs := by
    intro k frame value g later returns move
    cases g with
    | bind p rest s =>
        simp only [Segment.receive] at move
        split at move <;> cases move
        simp
    | commit scope rest s => cases move
  induction code generalizing s later with
  | ret v =>
      match later, returns, move with
      | g :: later, returns, move => exact receive frame _ g later returns move
      | [], ⟨_, g, later, captured⟩ :: returns, move => exact receive _ _ g later returns move
      | [], [], move => cases move
  | fail =>
      cases move
      simp
  | call rel args =>
      simp only [runCode] at move
      cases unknown : R.unknown rel with
      | some e =>
          rw [unknown] at move
          cases move
      | none =>
          rw [unknown] at move
          cases move
          simp
  | run goal rest _ =>
      simp only [runCode] at move
      split at move <;> cases move
      simp
  | branch goals yes no _ _ =>
      simp only [runCode] at move
      split at move <;> cases move
  | letE p bound rest ih _ => exact ih s _ move
  | cut rest _ => cases move
  | disj l r _ _ =>
      cases move
      simp
  | ifThen t y _ _ =>
      cases move
      simp
  | ifThenElse t y n _ _ _ => cases move
  | softIfThenElse t y n _ _ _ => cases move

/-- The property is blind to the names of scopes. -/
theorem Task.all_rename {T T' : Type} (f : T → T') (t : Task L Rel Op Store T) :
    (rename f t).All P ↔ t.All P :=
  ⟨fun all => ⟨all.code, (segments_all_rename f _).mp all.later,
      (returns_all_rename f _).mp all.returns⟩,
    fun all => ⟨all.code, (segments_all_rename f _).mpr all.later,
      (returns_all_rename f _).mpr all.returns⟩⟩

theorem push_all {k : ℕ} {T : Type} {frame : Fin k → Term} {later : List (Segment L Rel Op k T)}
    {returns : List (ReturnFrame L Rel Op T)} (laterAll : ∀ g ∈ later, g.All P)
    (returnsAll : ∀ r ∈ returns, r.All P) : ∀ r ∈ push L frame later returns, r.All P := by
  cases later with
  | nil => exact returnsAll
  | cons first later => exact List.forall_mem_cons.mpr ⟨laterAll, returnsAll⟩

/-- What a call enters is a rule of the program. -/
theorem mem_enter [DecidableEq Rel] {X : ℕ → Type} {S : StoreAlgebra Term Store Op}
    {E : Program L Rel X} {rel : Rel} {args : List Term} {σ : Store} {a : Activation Term Store X}
    (entered : a ∈ enter L S E rel args σ) :
    ∃ rule ∈ E, ∃ frame σ', a = ⟨rule.2.slots, frame, σ', rule.2.body⟩ := by
  obtain ⟨rule, member, found⟩ := List.mem_filterMap.mp entered
  obtain ⟨σ', _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨rule, (List.mem_filter.mp member).1, _, _, rfl⟩

theorem receive_all {S : StoreAlgebra Term Store Op} {k : ℕ} {T : Type} {frame : Fin k → Term}
    {σ : Store} {value : Term} {g : Segment L Rel Op k T} {later : List (Segment L Rel Op k T)}
    {returns : List (ReturnFrame L Rel Op T)} (first : g.All P) (laterAll : ∀ g ∈ later, g.All P)
    (returnsAll : ∀ r ∈ returns, r.All P) :
    (g.receive (ε := ε) L S frame σ value later returns).All (Task.All P) := by
  cases g with
  | bind p rest s =>
      obtain ⟨bound, _, _, restAll⟩ := first
      simp only [Segment.receive]
      split
      · exact ⟨restAll, laterAll, returnsAll⟩
      · simp [Move.All]
  | commit scope rest s => exact ⟨first, laterAll, returnsAll⟩

/-- **A run goes on only with code of the program and the query.** -/
theorem runCode_all [Inhabited Term] [DecidableEq Rel] {S : StoreAlgebra Term Store Op}
    {E : Program L Rel (Code L Rel Op)} (program : ∀ rule ∈ E, rule.2.body.All P)
    (R : Errors Term Store Rel Op ε) {k : ℕ} {T : Type} (frame : Fin k → Term) (σ : Store)
    {returns : List (ReturnFrame L Rel Op T)} (returnsAll : ∀ r ∈ returns, r.All P)
    (code : Code L Rel Op k) (s : T) {later : List (Segment L Rel Op k T)} (codeAll : code.All P)
    (laterAll : ∀ g ∈ later, g.All P) :
    (runCode L S E R frame σ returns code s later).All (Task.All P) := by
  induction code generalizing s later with
  | ret v =>
      match later, returns with
      | g :: later, _ =>
          obtain ⟨first, others⟩ := List.forall_mem_cons.mp laterAll
          exact receive_all first others returnsAll
      | [], ⟨_, g, later, captured⟩ :: returns =>
          obtain ⟨here, others⟩ := List.forall_mem_cons.mp returnsAll
          obtain ⟨first, later⟩ := List.forall_mem_cons.mp here
          exact receive_all first later others
      | [], [] => simp [runCode, giveBack, Move.All]
  | fail => simp [runCode, Move.All]
  | call rel args =>
      simp only [runCode]
      cases R.unknown rel with
      | some e => simp [Move.All]
      | none =>
          intro b member
          obtain ⟨a, entered, same⟩ := List.mem_map.mp member
          obtain ⟨rule, inProgram, frame', σ', rfl⟩ := mem_enter entered
          rw [← Sum.inr.inj same]
          exact ⟨program rule inProgram, by simp,
            (returns_all_rename some _).mpr (push_all laterAll returnsAll)⟩
  | run goal rest _ =>
      simp only [runCode]
      cases perform S R (goal.map fun t => L.inst t frame) σ with
      | yes σ' => exact ⟨codeAll.2, laterAll, returnsAll⟩
      | no => simp [Move.All]
      | raise e => simp [Move.All]
  | branch goals yes no _ _ =>
      simp only [runCode]
      cases performAll S R (goals.map (Local.map fun t => L.inst t frame)) σ with
      | yes σ' => exact ⟨codeAll.2.1, laterAll, returnsAll⟩
      | no => exact ⟨codeAll.2.2, laterAll, returnsAll⟩
      | raise e => simp [Move.All]
  | letE p bound rest ih _ =>
      exact ih s codeAll.2.1 (List.forall_mem_cons.mpr ⟨⟨bound, codeAll⟩, laterAll⟩)
  | cut rest _ => exact ⟨codeAll.2, laterAll, returnsAll⟩
  | disj l r _ _ =>
      have later' := (segments_all_rename some later).mpr laterAll
      have returns' := (returns_all_rename some returns).mpr returnsAll
      intro b member
      rcases List.mem_cons.mp member with same | member
      · exact Sum.inr.inj same ▸ ⟨codeAll.2.1, later', returns'⟩
      · exact Sum.inr.inj (List.mem_singleton.mp member) ▸ ⟨codeAll.2.2, later', returns'⟩
  | ifThen t y _ _ =>
      have later' := (segments_all_rename some later).mpr laterAll
      have returns' := (returns_all_rename some returns).mpr returnsAll
      intro b member
      exact Sum.inr.inj (List.mem_singleton.mp member) ▸
        ⟨codeAll.2.1, List.forall_mem_cons.mpr ⟨codeAll.2.2, later'⟩, returns'⟩
  | ifThenElse t y n _ _ _ =>
      exact ⟨⟨codeAll.2.1, List.forall_mem_cons.mpr
          ⟨codeAll.2.2.1, (segments_all_rename Inside.outer later).mpr laterAll⟩,
          (returns_all_rename Inside.outer returns).mpr returnsAll⟩,
        ⟨codeAll.2.2.2, laterAll, returnsAll⟩⟩
  | softIfThenElse t y n _ _ _ =>
      exact ⟨⟨codeAll.2.1, List.forall_mem_cons.mpr
          ⟨codeAll.2.2.1, (segments_all_rename Inside.outer later).mpr laterAll⟩,
          (returns_all_rename Inside.outer returns).mpr returnsAll⟩,
        ⟨codeAll.2.2.2, laterAll, returnsAll⟩⟩

end Parts

/-! ### Code of value `true` -/

section Clausal

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}

/-- The code runs something: it is not a bare value. -/
def Code.Runs {k : ℕ} : Code L Rel Op k → Prop
  | .ret _ => False
  | _ => True

/-- A value is `true`; a `let` expects `true`, and both its parts run something. -/
def Code.HereClausal (T : Truth L S) {k : ℕ} : Code L Rel Op k → Prop
  | .ret v => v = T.tmpl
  | .letE p bound rest => p = T.tmpl ∧ bound.Runs ∧ rest.Runs
  | _ => True

/-- **Code of value `true`**: every value it returns is `true`, and `true` is what every `let`
expects. No `let` waits for a value that is there, and no `let` is the last thing done, so a call in
the last place is a last call. -/
def Code.Clausal (T : Truth L S) {k : ℕ} (code : Code L Rel Op k) : Prop :=
  code.All (Code.HereClausal T)

/-- Every decided condition of the code has at most `w` goals. -/
def Code.HereWithin (w : ℕ) {k : ℕ} : Code L Rel Op k → Prop
  | .branch goals _ _ => goals.length ≤ w
  | _ => True

end Clausal

/-! ### How many steps of Prolog's search one step of the machine is -/

section Steps

variable {L : TemplateLanguage Term} (S : StoreAlgebra Term Store Op)

/-- A `let` that receives `true` goes on at once. The arrow after a condition is a step of Prolog's
search. -/
def Segment.steps {k : ℕ} {T : Type} : Segment L Rel Op k T → ℕ
  | .bind _ _ _ => 0
  | .commit _ _ _ => 1

/-- Prolog's search delivers an answer in two steps: the branch ends, and its store is recorded. -/
def returnSteps {k : ℕ} {T : Type} : List (Segment L Rel Op k T) → List (ReturnFrame L Rel Op T) → ℕ
  | segment :: _, _ => segment.steps
  | [], r :: _ => r.first.steps
  | [], [] => 2

/-- Prolog's search opens the two branches of a condition, tries its goals, and commits if they have
all succeeded. -/
def branchSteps (R : Errors Term Store Rel Op ε) (goals : List (Local Term Op)) (σ : Store) : ℕ :=
  (match performAll S R goals σ with
    | .yes _ => 1
    | _ => 0) + (tried S R goals σ + 1)

def Code.steps (R : Errors Term Store Rel Op ε) {k : ℕ} {T : Type} (frame : Fin k → Term)
    (σ : Store) (returns : List (ReturnFrame L Rel Op T)) :
    Code L Rel Op k → T → List (Segment L Rel Op k T) → ℕ
  | .ret _, _, later => returnSteps later returns
  | .branch goals _ _, _, _ => branchSteps S R (goals.map (Local.map fun t => L.inst t frame)) σ
  | .letE p bound rest, s, later => bound.steps R frame σ returns s (.bind p rest s :: later)
  | _, _, _ => 1

/-- **How many steps of Prolog's search the next step of a task is.** -/
def Task.steps (R : Errors Term Store Rel Op ε) {T : Type} (t : Task L Rel Op Store T) : ℕ :=
  t.code.steps S R t.frame t.store t.returns t.cutTo t.later

theorem returnSteps_rename {k : ℕ} {T T' : Type} (f : T → T') (later : List (Segment L Rel Op k T))
    (returns : List (ReturnFrame L Rel Op T)) :
    returnSteps (later.map (rename f)) (returns.map (rename f)) = returnSteps later returns := by
  match later, returns with
  | g :: _, _ => cases g <;> rfl
  | [], ⟨_, g, _, _⟩ :: _ => cases g <;> rfl
  | [], [] => rfl

theorem Code.steps_rename (R : Errors Term Store Rel Op ε) {k : ℕ} {T T' : Type} (f : T → T')
    (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op T))
    (code : Code L Rel Op k) (s : T) (later : List (Segment L Rel Op k T)) :
    code.steps S R frame σ (returns.map (rename f)) (f s) (later.map (rename f)) =
      code.steps S R frame σ returns s later := by
  induction code generalizing s later with
  | ret v => exact returnSteps_rename f later returns
  | letE p bound rest ih _ => exact ih s (.bind p rest s :: later)
  | _ => rfl

/-- The number does not depend on the names of scopes. -/
theorem Task.steps_rename (R : Errors Term Store Rel Op ε) {T T' : Type} (f : T → T')
    (t : Task L Rel Op Store T) : (rename f t).steps S R = t.steps S R :=
  Code.steps_rename S R f t.frame t.store t.returns t.code t.cutTo t.later

theorem Code.steps_le (R : Errors Term Store Rel Op ε) {k : ℕ} {T : Type} (frame : Fin k → Term)
    (σ : Store) (returns : List (ReturnFrame L Rel Op T)) {w : ℕ} (code : Code L Rel Op k)
    (within : code.All (Code.HereWithin w)) (s : T) (later : List (Segment L Rel Op k T)) :
    code.steps S R frame σ returns s later ≤ w + 2 := by
  induction code generalizing s later with
  | ret v =>
      match later, returns with
      | g :: _, _ => cases g <;> simp [Code.steps, returnSteps, Segment.steps]
      | [], ⟨_, g, _, _⟩ :: _ => cases g <;> simp [Code.steps, returnSteps, Segment.steps]
      | [], [] => simp [Code.steps, returnSteps]
  | branch goals yes no _ _ =>
      have length := tried_le S R (goals.map (Local.map fun t => L.inst t frame)) σ
      have bound : goals.length ≤ w := within.1
      simp only [List.length_map] at length
      simp only [Code.steps, branchSteps]
      split <;> omega
  | letE p bound rest ih _ => exact ih within.2.1 s _
  | _ => simp [Code.steps]

theorem Code.steps_pos {T : Truth L S} (R : Errors Term Store Rel Op ε) {k : ℕ} {X : Type}
    (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op X))
    (code : Code L Rel Op k) (runs : code.Runs) (clausal : code.Clausal T) (s : X)
    (later : List (Segment L Rel Op k X)) : 0 < code.steps S R frame σ returns s later := by
  induction code generalizing s later with
  | ret v => exact runs.elim
  | branch goals yes no _ _ =>
      simp only [Code.steps, branchSteps]
      omega
  | letE p bound rest ih _ => exact ih clausal.1.2.1 clausal.2.1 s _
  | _ => exact Nat.one_pos

end Steps

/-! ### Decided conditions on Prolog's search -/

section Decided

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [DecidableEq Rel]
  {P : Program L Rel (Text L Rel Op)} {R : Errors Term Store Rel Op ε}
  {rules : List Store → Rules (Branch (Atom Rel Op Term) Store) Store ε} {found : List Store}

/-- One goal that enters no clause. -/
theorem viewStep_local (same : rules found = control (solve L S P R)) (raised : Option ε)
    (goal : Local Term Op) (σ : Store) (left : List (Pending (Atom Rel Op Term) Cover))
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) :
    viewStep rules ⟨found, .inr ⟨.atom (.op goal) :: left, σ⟩ :: rest, raised⟩ =
      match perform S R goal σ with
      | .yes σ' => ⟨found, .inr ⟨left, σ'⟩ :: rest, raised⟩
      | .no => ⟨found, rest, raised⟩
      | .raise e => ⟨found, [], some e⟩ := by
  simp only [viewStep, same, control, solve]
  cases perform S R goal σ with
  | yes σ' => exact act_split_one found raised rest ⟨left, σ'⟩
  | no => rfl
  | raise e => rfl

/-- **Goals that enter no clause run one after the other**, without another branch. -/
theorem steps_performAll (same : rules found = control (solve L S P R)) (raised : Option ε)
    (goals : List (Local Term Op)) (σ : Store) (left : List (Pending (Atom Rel Op Term) Cover))
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) :
    (viewStep rules)^[tried S R goals σ]
        ⟨found, .inr ⟨(goals.map fun goal => .atom (.op goal)) ++ left, σ⟩ :: rest, raised⟩ =
      match performAll S R goals σ with
      | .yes σ' => ⟨found, .inr ⟨left, σ'⟩ :: rest, raised⟩
      | .no => ⟨found, rest, raised⟩
      | .raise e => ⟨found, [], some e⟩ := by
  induction goals generalizing σ with
  | nil => rfl
  | cons goal goals ih =>
      have one := viewStep_local same raised goal σ
        ((goals.map fun goal => .atom (.op goal)) ++ left) rest
      cases did : perform S R goal σ with
      | yes σ' =>
          rw [did] at one
          simp only [tried, performAll, did, List.map_cons, List.cons_append,
            Function.iterate_succ_apply, one, ih σ']
      | no =>
          rw [did] at one
          simp only [tried, performAll, did, List.map_cons, List.cons_append, Function.iterate_one,
            one]
      | raise e =>
          rw [did] at one
          simp only [tried, performAll, did, List.map_cons, List.cons_append, Function.iterate_one,
            one]

/-- Prolog's search opens a condition made of such goals: the goals, the arrow and `then` run first,
and `else` waits. -/
theorem viewStep_opens (same : rules found = control (solve L S P R)) (raised : Option ε)
    (goals : List (Local Term Op)) (yes no : Body (Atom Rel Op Term)) (s : Cover) (σ : Store)
    (left : List (Pending (Atom Rel Op Term) Cover))
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) :
    viewStep rules
      ⟨found, .inr ⟨.ifThenElse (ofLocals goals) yes no s :: left, σ⟩ :: rest, raised⟩ =
      ⟨found, .inr ⟨(goals.map fun goal => .atom (.op goal)) ++
          .commit (forkCover rest.length .whole) ::
            (yes.goals (forkCover rest.length (.outer s)) ++
              (left.map (rename Inside.outer)).map (rename (forkCover rest.length))), σ⟩ ::
        .inr ⟨no.goals s ++ left, σ⟩ :: rest, raised⟩ := by
  rw [← ofLocals_goals (Rel := Rel) (forkCover rest.length .first) goals]
  simp only [viewStep, same, control, Seen.act, rename_branch, List.map_append, Body.map_goals,
    List.map_cons, rename_commit]

/-- **A condition that calls nothing is a plain branch**: Prolog's search opens the alternative for
`else`, tries the goals, and either commits and is rid of the alternative or takes it at once, in
the store from before the condition. An error leaves nothing. -/
theorem steps_branch (same : rules found = control (solve L S P R)) (raised : Option ε)
    (goals : List (Local Term Op)) (yes no : Body (Atom Rel Op Term)) (s : Cover) (σ : Store)
    (left : List (Pending (Atom Rel Op Term) Cover))
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) :
    (viewStep rules)^[branchSteps S R goals σ]
        ⟨found, .inr ⟨.ifThenElse (ofLocals goals) yes no s :: left, σ⟩ :: rest, raised⟩ =
      match performAll S R goals σ with
      | .yes σ' => ⟨found, .inr ⟨yes.goals s ++ left, σ'⟩ :: rest, raised⟩
      | .no => ⟨found, .inr ⟨no.goals s ++ left, σ⟩ :: rest, raised⟩
      | .raise e => ⟨found, [], some e⟩ := by
  have closed (σ' : Store) : viewStep rules
      ⟨found, .inr ⟨.commit (forkCover rest.length .whole) ::
            (yes.goals (forkCover rest.length (.outer s)) ++
              (left.map (rename Inside.outer)).map (rename (forkCover rest.length))), σ'⟩ ::
        .inr ⟨no.goals s ++ left, σ⟩ :: rest, raised⟩ =
      ⟨found, .inr ⟨yes.goals s ++ left, σ'⟩ :: rest, raised⟩ := by
    have back : ((left.map (rename Inside.outer)).map (rename (forkCover rest.length))).map
        (rename (Cover.strike (true :: List.replicate rest.length false))) = left := by
      simp only [List.map_map, Function.comp_def, Scoped.rename_rename, strike_forkCover]
      exact map_rename_id left
    simp only [viewStep, same, control, Seen.act, rename_branch, List.map_append, Body.map_goals,
      show (forkCover rest.length .whole).2 = true :: List.replicate rest.length false from rfl,
      strikeWaiting_fork, strike_forkCover, back]
  simp only [branchSteps, Function.iterate_add_apply, Function.iterate_succ_apply,
    viewStep_opens same, steps_performAll same]
  cases performAll S R goals σ with
  | yes σ' => exact closed σ'
  | no => rfl
  | raise e => rfl

end Decided

/-! ### One step of the machine is steps of Prolog's search -/

section Simulation

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}

/-- The clauses that a program of the machine is. -/
def clausesOf (E : Program L Rel (Code L Rel Op)) : Program L Rel (Text L Rel Op) :=
  E.map fun rule => (rule.1, rule.2.map Code.text)

variable [Inhabited Term] [DecidableEq Rel] (T : Truth L S) {E : Program L Rel (Code L Rel Op)}
  {R : Errors Term Store Rel Op ε}
  {rules : List Store → Rules (Branch (Atom Rel Op Term) Store) Store ε}
  {found : List (Term × Store)}

/-- A move that is read as Prolog's move is one step of Prolog's search. -/
theorem one_step (same : rules (found.map Prod.snd) = control (solve L S (clausesOf E) R))
    (raised : Option ε) (rest : List ((Term × Store) ⊕ Task L Rel Op Store Cover))
    {move : Move (Task L Rel Op Store) (Term × Store) ε Cover}
    {goals : List (Pending (Atom Rel Op Term) Cover)} {σ : Store}
    (fits : move.map (reading L) Prod.snd =
      control (solve L S (clausesOf E) R) Cover ⟨goals, σ⟩) :
    (Seen.act found raised rest move).map (reading L) Prod.snd =
      viewStep rules ⟨found.map Prod.snd,
        .inr ⟨goals, σ⟩ :: rest.map ((reading L).item Prod.snd), raised⟩ := by
  rw [← act_map, fits, ← same]
  rfl

theorem receive_simulates (same : rules (found.map Prod.snd) = control (solve L S (clausesOf E) R))
    (raised : Option ε) (rest : List ((Term × Store) ⊕ Task L Rel Op Store Cover)) {k : ℕ}
    (frame : Fin k → Term) (σ : Store) (g : Segment L Rel Op k Cover)
    (clausal : g.All (Code.HereClausal T)) (later : List (Segment L Rel Op k Cover))
    (returns : List (ReturnFrame L Rel Op Cover)) :
    (Seen.act found raised rest (g.receive L S frame σ T.value later returns)).map
        (reading L) Prod.snd =
      (viewStep rules)^[g.steps] ⟨found.map Prod.snd,
        .inr ⟨g.goals L frame ++ waiting L frame later returns, σ⟩ ::
          rest.map ((reading L).item Prod.snd), raised⟩ := by
  cases g with
  | bind p next s =>
      obtain ⟨_, ⟨rfl, _⟩, _⟩ := clausal
      simp only [Segment.receive, T.inst_tmpl, T.unify_self]
      rfl
  | commit scope next s => exact one_step same raised rest rfl

/-- The value `true` goes to the segment that waits for it, and to Prolog's search the goals before
that segment are done. -/
theorem giveBack_simulates (same : rules (found.map Prod.snd) = control (solve L S (clausesOf E) R))
    (raised : Option ε) (rest : List ((Term × Store) ⊕ Task L Rel Op Store Cover)) {k : ℕ}
    (frame : Fin k → Term) (σ : Store) (later : List (Segment L Rel Op k Cover))
    (returns : List (ReturnFrame L Rel Op Cover))
    (laterClausal : ∀ g ∈ later, g.All (Code.HereClausal T))
    (returnsClausal : ∀ r ∈ returns, r.All (Code.HereClausal T)) :
    (Seen.act found raised rest (giveBack L S frame σ T.value later returns)).map
        (reading L) Prod.snd =
      (viewStep rules)^[returnSteps later returns] ⟨found.map Prod.snd,
        .inr ⟨waiting L frame later returns, σ⟩ ::
          rest.map ((reading L).item Prod.snd), raised⟩ := by
  match later, returns with
  | g :: later, returns =>
      rw [waiting_cons]
      exact receive_simulates T same raised rest frame σ g
        (laterClausal g (List.mem_cons_self ..)) later returns
  | [], ⟨_, g, later, captured⟩ :: returns =>
      rw [waiting_frame]
      exact receive_simulates T same raised rest (reconstruct captured) σ g
        (returnsClausal _ (List.mem_cons_self ..) g (List.mem_cons_self ..)) later returns
  | [], [] =>
      have ended : viewStep rules ⟨found.map Prod.snd,
          .inr ⟨waiting L frame [] [], σ⟩ :: rest.map ((reading L).item Prod.snd), raised⟩ =
          ⟨found.map Prod.snd, .inl σ :: rest.map ((reading L).item Prod.snd), raised⟩ := by
        simp only [viewStep, same]
        rfl
      simp only [returnSteps, Function.iterate_succ_apply, Function.iterate_zero_apply, ended]
      simp [viewStep, giveBack, Seen.act, Seen.map]

/-- **One step of a task is `Task.steps` steps of Prolog's search** on the goals that the task
is. -/
theorem runCode_simulates (same : rules (found.map Prod.snd) = control (solve L S (clausesOf E) R))
    (raised : Option ε) (rest : List ((Term × Store) ⊕ Task L Rel Op Store Cover)) {k : ℕ}
    (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op Cover))
    (returnsClausal : ∀ r ∈ returns, r.All (Code.HereClausal T)) (code : Code L Rel Op k)
    (s : Cover) (later : List (Segment L Rel Op k Cover)) (clausal : code.Clausal T)
    (laterClausal : ∀ g ∈ later, g.All (Code.HereClausal T)) :
    (Seen.act found raised rest (runCode L S E R frame σ returns code s later)).map
        (reading L) Prod.snd =
      (viewStep rules)^[code.steps S R frame σ returns s later] ⟨found.map Prod.snd,
        .inr ⟨code.goals L frame s ++ waiting L frame later returns, σ⟩ ::
          rest.map ((reading L).item Prod.snd), raised⟩ := by
  induction code generalizing s later with
  | ret v =>
      obtain rfl : v = T.tmpl := clausal
      simp only [runCode, T.inst_tmpl]
      exact giveBack_simulates T same raised rest frame σ later returns laterClausal returnsClausal
  | fail => exact one_step same raised rest rfl
  | call rel args =>
      refine one_step same raised rest ?_
      change _ = control (solve L S (clausesOf E) R) Cover
        ⟨.atom (.call rel (instArgs L args frame)) :: waiting L frame later returns, σ⟩
      simp only [runCode, control, solve]
      cases R.unknown rel with
      | some e => rfl
      | none =>
          simp only [Move.map, Move.split.injEq, List.map_map, clausesOf, enter_map]
          refine List.map_congr_left fun a _ => ?_
          have frames : waiting L a.frame [] ((push L frame later returns).map (rename some)) =
              (waiting L frame later returns).map (rename some) := by
            rw [← goals_push L frame later returns]
            exact waiting_rename L some a.frame [] (push L frame later returns)
          simp only [Function.comp_apply, Reading.item_inr, reading, Task.goals, frames,
            Activation.map, Code.goals]
  | run goal next _ =>
      have step := viewStep_local same raised (goal.map fun t => L.inst t frame) σ
        (next.goals L frame s ++ waiting L frame later returns)
        (rest.map ((reading L).item Prod.snd))
      refine Eq.trans ?_ step.symm
      simp only [runCode]
      cases perform S R (goal.map fun t => L.inst t frame) σ with
      | yes σ' => rfl
      | no => rfl
      | raise e => rfl
  | branch goals yes no _ _ =>
      have step := steps_branch same raised (goals.map (Local.map fun t => L.inst t frame))
        (yes.text.map (instAtom L frame)) (no.text.map (instAtom L frame)) s σ
        (waiting L frame later returns) (rest.map ((reading L).item Prod.snd))
      rw [← ofLocals_map] at step
      refine Eq.trans ?_ step.symm
      simp only [runCode]
      cases performAll S R (goals.map (Local.map fun t => L.inst t frame)) σ with
      | yes σ' => rfl
      | no => rfl
      | raise e => rfl
  | letE p bound next ih _ =>
      have along := ih s (.bind p next s :: later) clausal.2.1
        (List.forall_mem_cons.mpr ⟨⟨bound, clausal⟩, laterClausal⟩)
      rw [waiting_cons] at along
      simp only [runCode, Code.steps, Code.goals_letE, List.append_assoc]
      exact along
  | cut next _ => exact one_step same raised rest rfl
  | disj l r _ _ =>
      refine one_step same raised rest ?_
      simp only [runCode, Move.map, List.map_cons, List.map_nil, Reading.item_inr, reading,
        Task.goals, waiting_rename]
      rfl
  | ifThen t y _ _ =>
      refine one_step same raised rest ?_
      simp only [runCode, Move.map, List.map_cons, List.map_nil, Reading.item_inr, reading,
        Task.goals, waiting_cons, waiting_rename]
      rfl
  | ifThenElse t y n _ _ _ =>
      refine one_step same raised rest ?_
      simp only [runCode, Move.map, reading, Task.goals, waiting_cons, waiting_rename]
      rfl
  | softIfThenElse t y n _ _ _ =>
      refine one_step same raised rest ?_
      simp only [runCode, Move.map, reading, Task.goals, waiting_cons, waiting_rename]
      rfl

end Simulation

/-! ### The machine uses scopes only as names -/

section Naturality

variable {L : TemplateLanguage Term} {k : ℕ} {T T' : Type}

theorem segmentsSupport_rename (f : T → T') (segments : List (Segment L Rel Op k T)) :
    segmentsSupport L (segments.map (rename f)) = segmentsSupport L segments := by
  induction segments with
  | nil => rfl
  | cons segment segments ih =>
      simp only [List.map_cons, segmentsSupport, ih]
      cases segment <;> rfl

theorem push_rename (f : T → T') (frame : Fin k → Term) (later : List (Segment L Rel Op k T))
    (returns : List (ReturnFrame L Rel Op T)) :
    push L frame (later.map (rename f)) (returns.map (rename f)) =
      (push L frame later returns).map (rename f) := by
  cases later with
  | nil => rfl
  | cons first later =>
      have same := segmentsSupport_rename f (first :: later)
      simp only [List.map_cons] at same
      simp only [List.map_cons, push, same]
      rfl

variable {S : StoreAlgebra Term Store Op}

theorem receive_natural (f : T → T') (frame : Fin k → Term) (σ : Store) (value : Term)
    (g : Segment L Rel Op k T) (later : List (Segment L Rel Op k T))
    (returns : List (ReturnFrame L Rel Op T)) :
    ((rename f g).receive (ε := ε) L S frame σ value (later.map (rename f))
        (returns.map (rename f))) =
      (g.receive L S frame σ value later returns).rename f := by
  cases g with
  | bind p rest s =>
      change (match S.unify (L.inst p frame) value σ with
        | some σ' => _
        | none => _) = Move.rename f (match S.unify (L.inst p frame) value σ with
        | some σ' => _
        | none => _)
      cases S.unify (L.inst p frame) value σ <;> rfl
  | commit scope rest s => rfl

variable [Inhabited Term]

/-- A task under other names makes its move under these names. -/
theorem runCode_natural [DecidableEq Rel] (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) (f : T → T') (frame : Fin k → Term) (σ : Store)
    (returns : List (ReturnFrame L Rel Op T)) (code : Code L Rel Op k) (s : T)
    (later : List (Segment L Rel Op k T)) :
    runCode L S E R frame σ (returns.map (rename f)) code (f s) (later.map (rename f)) =
      (runCode L S E R frame σ returns code s later).rename f := by
  have someLater : (later.map (rename f)).map (rename some) =
      (later.map (rename some)).map (rename (Option.map f)) := by
    simp only [List.map_map, Function.comp_def, rename_some]
  have someReturns : (returns.map (rename f)).map (rename some) =
      (returns.map (rename some)).map (rename (Option.map f)) := by
    simp only [List.map_map, Function.comp_def, rename_some]
  have outerLater : (later.map (rename f)).map (rename Inside.outer) =
      (later.map (rename Inside.outer)).map (rename (Inside.map f)) := by
    simp only [List.map_map, Function.comp_def, rename_outer]
  have outerReturns : (returns.map (rename f)).map (rename Inside.outer) =
      (returns.map (rename Inside.outer)).map (rename (Inside.map f)) := by
    simp only [List.map_map, Function.comp_def, rename_outer]
  induction code generalizing s later with
  | ret v =>
      match later, returns with
      | g :: later, returns => exact receive_natural f frame σ (L.inst v frame) g later returns
      | [], ⟨_, g, later, captured⟩ :: returns =>
          exact receive_natural f (reconstruct captured) σ (L.inst v frame) g later returns
      | [], [] => rfl
  | fail => rfl
  | call rel args =>
      simp only [runCode]
      cases R.unknown rel with
      | some e => rfl
      | none =>
          simp only [Move.rename, List.map_map, Move.split.injEq, push_rename]
          refine List.map_congr_left fun a _ => ?_
          simp only [Function.comp_apply, renameItem_inr, Sum.inr.injEq]
          change _ = (⟨a.slots, a.frame, a.store, a.body, none, [],
            ((push L frame later returns).map (rename some)).map (rename (Option.map f))⟩ :
              Task L Rel Op Store (Option T'))
          simp only [List.map_map, Function.comp_def, rename_some]
  | run goal rest _ =>
      simp only [runCode]
      cases perform S R (goal.map fun t => L.inst t frame) σ <;> rfl
  | branch goals yes no _ _ =>
      simp only [runCode]
      cases performAll S R (goals.map (Local.map fun t => L.inst t frame)) σ <;> rfl
  | letE p bound rest ih _ =>
      refine ih s (.bind p rest s :: later) ?_ ?_
      · simp only [List.map_map, Function.comp_def, rename_some]
      · simp only [List.map_map, Function.comp_def, rename_outer]
  | cut rest _ => rfl
  | disj l r _ _ =>
      simp only [runCode, someLater, someReturns]
      rfl
  | ifThen t y _ _ =>
      simp only [runCode, someLater, someReturns]
      rfl
  | ifThenElse t y n _ _ _ =>
      simp only [runCode, outerLater, outerReturns]
      rfl
  | softIfThenElse t y n _ _ _ =>
      simp only [runCode, outerLater, outerReturns]
      rfl

theorem equationRules_natural [DecidableEq Rel] (W : World L Store Rel Op ε (Code L Rel Op))
    (answers : List (Term × Store)) : (equationRules L S W answers).Natural :=
  fun _ _ f t => runCode_natural _ _ f t.frame t.store t.returns t.code t.cutTo t.later

end Naturality

/-! ### The scopes of a task are nested -/

section Nesting

variable {L : TemplateLanguage Term}

def Segment.uses {k : ℕ} {T : Type} : Segment L Rel Op k T → List (Use T)
  | .bind _ _ s => [.cut s]
  | .commit scope _ s => [.arrow scope, .cut s]

/-- What waits may still commit to, in the order in which it is come to. -/
def waitingUses {k : ℕ} {T : Type} (later : List (Segment L Rel Op k T))
    (returns : List (ReturnFrame L Rel Op T)) : List (Use T) :=
  later.flatMap Segment.uses ++ returns.flatMap fun r => (r.first :: r.later).flatMap Segment.uses

/-- What a task may still commit to, in the order in which it comes to it. -/
def Task.uses {T : Type} (t : Task L Rel Op Store T) : List (Use T) :=
  .cut t.cutTo :: waitingUses t.later t.returns

theorem segments_mentions{k : ℕ} {T : Type} {later : List (Segment L Rel Op k T)} {s : T}
    (mentioned : ∃ g ∈ later, Mentions g s) :
    .cut s ∈ later.flatMap Segment.uses ∨ .arrow s ∈ later.flatMap Segment.uses := by
  obtain ⟨g, member, mentioned⟩ := mentioned
  cases g with
  | bind p rest s' =>
      cases mentioned
      exact .inl (List.mem_flatMap.mpr ⟨_, member, List.mem_singleton.mpr rfl⟩)
  | commit scope rest s' =>
      rcases mentioned with same | same <;> cases same
      · exact .inr (List.mem_flatMap.mpr ⟨_, member, List.mem_cons_self ..⟩)
      · exact .inl (List.mem_flatMap.mpr ⟨_, member, by simp [Segment.uses]⟩)

/-- A task mentions only what it may commit to. -/
theorem Task.mentions_uses {T : Type} {t : Task L Rel Op Store T} {s : T}
    (mentioned : Mentions t s) : .cut s ∈ t.uses ∨ .arrow s ∈ t.uses := by
  simp only [Task.uses, waitingUses, List.mem_cons, List.mem_append]
  rcases mentioned with same | mentioned | ⟨r, member, mentioned⟩
  · exact .inl (.inl (congrArg Use.cut same.symm))
  · exact (segments_mentions mentioned).imp (fun h => .inr (.inl h)) fun h => .inr (.inl h)
  · have inside : ∃ g ∈ r.first :: r.later, Mentions g s := by
      rcases mentioned with mentioned | ⟨g, here, mentioned⟩
      · exact ⟨r.first, List.mem_cons_self .., mentioned⟩
      · exact ⟨g, List.mem_cons_of_mem _ here, mentioned⟩
    exact (segments_mentions inside).imp
      (fun h => .inr (.inr (List.mem_flatMap.mpr ⟨r, member, h⟩)))
      fun h => .inr (.inr (List.mem_flatMap.mpr ⟨r, member, h⟩))

theorem push_uses {k : ℕ} {T : Type} (frame : Fin k → Term) (later : List (Segment L Rel Op k T))
    (returns : List (ReturnFrame L Rel Op T)) :
    waitingUses (k := k) [] (push L frame later returns) = waitingUses later returns := by
  cases later with
  | nil => rfl
  | cons first later => simp [waitingUses, push]

variable {S : StoreAlgebra Term Store Op}

theorem receive_keeps {k : ℕ} {frame : Fin k → Term} {σ : Store} {value : Term} {j : ℕ}
    {g : Segment L Rel Op k Height} {later : List (Segment L Rel Op k Height)}
    {returns : List (ReturnFrame L Rel Op Height)}
    (nested : Nested j (g.uses ++ waitingUses later returns)) :
    (g.receive (ε := ε) L S frame σ value later returns).Keeps
      (fun j (t : Task L Rel Op Store Height) => Nested j t.uses) j := by
  cases g with
  | bind p rest s =>
      simp only [Segment.receive]
      split
      · exact nested
      · simp [Move.Keeps]
  | commit scope rest s => exact nested.2

variable [Inhabited Term]

/-- **Every move of a task keeps its scopes nested.** -/
theorem runCode_keeps [DecidableEq Rel] (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) {k : ℕ} (frame : Fin k → Term) (σ : Store)
    (returns : List (ReturnFrame L Rel Op Height)) (code : Code L Rel Op k) (s : Height)
    (later : List (Segment L Rel Op k Height)) (j : ℕ)
    (nested : Nested j (.cut s :: waitingUses later returns)) :
    (runCode L S E R frame σ returns code s later).Keeps
      (fun j (t : Task L Rel Op Store Height) => Nested j t.uses) j := by
  induction code generalizing s later with
  | ret v =>
      match later, returns with
      | g :: later, returns =>
          refine receive_keeps ?_
          simpa only [waitingUses, List.flatMap_cons, List.append_assoc] using nested.tail
      | [], ⟨_, g, later, captured⟩ :: returns =>
          refine receive_keeps ?_
          simpa only [waitingUses, List.flatMap_nil, List.nil_append, List.flatMap_cons,
            List.append_assoc] using nested.tail
      | [], [] => simp [runCode, giveBack, Move.Keeps]
  | fail => simp [runCode, Move.Keeps]
  | call rel args =>
      simp only [runCode]
      cases R.unknown rel with
      | some e => simp [Move.Keeps]
      | none =>
          intro b member after
          obtain ⟨a, _, same⟩ := List.mem_map.mp member
          rw [← Sum.inr.inj same]
          change Nested (j + after) (.cut (.upFrom j) :: waitingUses (k := a.slots) []
            (((push L frame later returns).map (rename some)).map (rename (heights.inSplit j))))
          rw [inSplit_some]
          refine ⟨j, Nat.le_add_right .., rfl, ?_⟩
          have kept := nested.tail
          rwa [← push_uses frame] at kept
  | run goal rest _ =>
      simp only [runCode]
      cases perform S R (goal.map fun t => L.inst t frame) σ with
      | yes σ' => exact nested
      | no => simp [Move.Keeps]
      | raise e => simp [Move.Keeps]
  | branch goals yes no _ _ =>
      simp only [runCode]
      cases performAll S R (goals.map (Local.map fun t => L.inst t frame)) σ with
      | yes σ' => exact nested
      | no => exact nested
      | raise e => simp [Move.Keeps]
  | letE p bound rest ih _ => exact ih s (.bind p rest s :: later) nested.again
  | cut rest _ => exact nested.after_cut
  | disj l r _ _ =>
      intro b member after
      rcases List.mem_cons.mp member with same | member
      · rw [Sum.inr.inj same]
        change Nested (j + after) (.cut s ::
          waitingUses ((later.map (rename some)).map (rename (heights.inSplit j)))
            ((returns.map (rename some)).map (rename (heights.inSplit j))))
        rw [inSplit_some, inSplit_some]
        exact nested.mono (Nat.le_add_right ..)
      · rw [Sum.inr.inj (List.mem_singleton.mp member)]
        change Nested (j + after) (.cut s ::
          waitingUses ((later.map (rename some)).map (rename (heights.inSplit j)))
            ((returns.map (rename some)).map (rename (heights.inSplit j))))
        rw [inSplit_some, inSplit_some]
        exact nested.mono (Nat.le_add_right ..)
  | ifThen t y _ _ =>
      intro b member after
      rw [Sum.inr.inj (List.mem_singleton.mp member)]
      change Nested (j + after) (.cut (.upFrom j) :: .arrow (.upFrom j) :: .cut s ::
        waitingUses ((later.map (rename some)).map (rename (heights.inSplit j)))
          ((returns.map (rename some)).map (rename (heights.inSplit j))))
      rw [inSplit_some, inSplit_some]
      exact ⟨j, Nat.le_add_right .., rfl, le_refl j, by simpa [heights] using nested⟩
  | ifThenElse t y n _ _ _ =>
      refine ⟨?_, nested⟩
      change Nested (j + 1) (.cut (.upFrom (j + 1)) :: .arrow (.upFrom j) :: .cut s ::
        waitingUses ((later.map (rename Inside.outer)).map (rename (heights.inFork j)))
          ((returns.map (rename Inside.outer)).map (rename (heights.inFork j))))
      rw [inFork_outer, inFork_outer]
      exact ⟨j + 1, le_rfl, rfl, Nat.le_succ j, by simpa [heights] using nested⟩
  | softIfThenElse t y n _ _ _ =>
      refine ⟨?_, nested⟩
      change Nested (j + 1) (.cut (.upFrom (j + 1)) :: .arrow (.only j) :: .cut s ::
        waitingUses ((later.map (rename Inside.outer)).map (rename (heights.inFork j)))
          ((returns.map (rename Inside.outer)).map (rename (heights.inFork j))))
      rw [inFork_outer, inFork_outer]
      exact ⟨j + 1, le_rfl, rfl, Nat.lt_succ_self j, by simpa [heights] using nested⟩

/-- **No commitment of the machine goes wrong**: the scopes of its tasks are nested, under every
program. -/
theorem equationRules_nesting [DecidableEq Rel] (W : World L Store Rel Op ε (Code L Rel Op))
    (answers : List (Term × Store)) :
    Search.Commitment.Nesting (equationRules L S W answers)
      fun j (t : Task L Rel Op Store Height) => Nested j t.uses where
  below nested _ mentioned := nested.below (Task.mentions_uses mentioned)
  move {j t} nested := runCode_keeps _ _ t.frame t.store t.returns t.code t.cutTo t.later j nested

end Nesting

/-! ## Whole runs of the machine -/

section States

variable {L : TemplateLanguage Term}

/-- The clauses that the programs of the machine are. -/
def World.clauses (W : World L Store Rel Op ε (Code L Rel Op)) :
    World L Store Rel Op ε (Text L Rel Op) :=
  ⟨fun answers => clausesOf (W.program answers), W.errors⟩

/-- The query that a query of the machine is. -/
def Query.clauses (q : Query Term Store (Code L Rel Op)) : Query Term Store (Text L Rel Op) :=
  ⟨q.slots, q.body.text, q.frame, q.store⟩

/-- All the code of every program has the property. -/
def World.All (P : ∀ {k : ℕ}, Code L Rel Op k → Prop)
    (W : World L Store Rel Op ε (Code L Rel Op)) : Prop :=
  ∀ answers, ∀ rule ∈ W.program answers, rule.2.body.All P

variable [Inhabited Term]

/-- **Handing over**: the state of Prolog's search that a state of the machine is. The branch that
waits at a height gets the address that the height names. -/
def handOver (m : EquationState L Rel Op Store ε) : PrologState Term Store Rel Op ε :=
  m.search.readdress.map (reading L) Prod.snd

/-- What a state of the machine is to Prolog's search, without the names of scopes. -/
def seen (m : EquationState L Rel Op Store ε) :
    Seen (Branch (Atom Rel Op Term) Store) Store ε :=
  (heights.view m.search).map (reading L) Prod.snd

theorem view_handOver (m : EquationState L Rel Op Store ε) :
    addresses.view (handOver m) = seen m := by
  rw [handOver, view_map, view_readdress, seen]

/-- The states of the machine: the scopes of the tasks are nested, no answer waits, and all the code
is code of value `true`. -/
structure Sound {S : StoreAlgebra Term Store Op} (T : Truth L S)
    (m : EquationState L Rel Op Store ε) : Prop where
  nested : Stacked (fun j (t : Task L Rel Op Store Height) => Nested j t.uses) (tagged m.places)
  answers : ∀ a, some (.inl a) ∉ m.places
  clausal : ∀ t, some (.inr t) ∈ m.places → t.All (Code.HereClausal T)

omit [Inhabited Term] in
theorem sound_start {S : StoreAlgebra Term Store Op} (T : Truth L S)
    {q : Query Term Store (Code L Rel Op)} (query : q.body.Clausal T) :
    Sound T (equationStart q : EquationState L Rel Op Store ε) where
  nested := by
    refine stacked_cons.mpr ⟨by simp [tagged], ?_, ⟨List.Pairwise.nil, by simp [tagged]⟩⟩
    rintro _ ⟨rfl⟩
    exact ⟨0, le_rfl, rfl, trivial⟩
  answers := by simp [equationStart]
  clausal := by
    intro t member
    cases Sum.inr.inj (Option.some.inj (List.mem_singleton.mp member))
    exact ⟨query, by simp, by simp⟩

/-- A state that is handed over confuses no addresses. -/
theorem apart_handOver {S : StoreAlgebra Term Store Op} {T : Truth L S}
    {m : EquationState L Rel Op Store ε} (sound : Sound T m) : Apart (handOver m).pending :=
  (apart_readdress (fun nested _ mentioned => nested.below (Task.mentions_uses mentioned))
    (c := m.search) sound.nested).read (reading L) Prod.snd

omit [Inhabited Term] in
theorem apart_prologStart (q : Query Term Store (Text L Rel Op)) :
    Apart (prologStart q : PrologState Term Store Rel Op ε).pending := by
  refine apart_start _ ?_
  rintro _ ⟨rfl⟩ s ⟨p, member, mentioned⟩
  generalize q.body.map (instAtom L q.frame) = body at member
  induction body with
  | nil => simp [Body.goals] at member
  | fail rest ih | atom a rest ih =>
      rcases List.mem_cons.mp member with rfl | member
      · simp [Mentions, Pending.scope?] at mentioned
      · exact ih member
  | cut rest ih | disj l r rest _ _ ih | ifThen t y rest _ _ ih | ifThenElse t y n rest _ _ _ ih
  | softIfThenElse t y n rest _ _ _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact (Option.some.inj mentioned).symm
      · exact ih member

variable {S : StoreAlgebra Term Store Op}

theorem seen_start (q : Query Term Store (Code L Rel Op)) :
    seen (equationStart q : EquationState L Rel Op Store ε) =
      addresses.view (prologStart q.clauses : PrologState Term Store Rel Op ε) := by
  have root : addresses.cover ([] : List ℕ) [] [] = heights.cover 0 [] (.upFrom 0) := by
    simp [Naming.cover, addresses, heights]
  simp only [seen, equationStart, Stack.search, tagged, Naming.view, Naming.viewPending, Seen.map,
    prologStart, List.map_cons, List.map_nil, renameItem_inr, Reading.item_inr, Seen.mk.injEq,
    List.cons.injEq, Sum.inr.injEq, and_true, true_and, rename_branch, Body.map_goals,
    List.length_nil, root]
  change (⟨_ ++ waiting L q.frame [] [], q.store⟩ : Branch _ _ _) = _
  simp only [waiting, List.flatMap_nil, List.append_nil]
  rfl

end States

section Runs

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [Inhabited Term]
  [DecidableEq Rel]

/-- How many steps of Prolog's search the next step of the machine is. Taking a dead place away is
none. -/
def steps (S : StoreAlgebra Term Store Op) (W : World L Store Rel Op ε (Code L Rel Op))
    (m : EquationState L Rel Op Store ε) : ℕ :=
  match m.places with
  | none :: _ => 0
  | some (.inr t) :: _ => t.steps S (W.errors (m.found.map Prod.snd))
  | _ => 1

/-- **One step of the machine is `steps` steps of Prolog's search**, and leads to a state of the
machine. -/
theorem equationStep_simulates (T : Truth L S) {W : World L Store Rel Op ε (Code L Rel Op)}
    (program : W.All (Code.HereClausal T)) (m : EquationState L Rel Op Store ε)
    (sound : Sound T m) :
    seen (equationStep L S W m) =
        (viewStep (prologRules L S W.clauses))^[steps S W m] (seen m) ∧
      Sound T (equationStep L S W m) := by
  have keep := heights_keep (equationRules_nesting (S := S) W)
  have search := search_stackStep (equationRules L S W) m
  have view := view_step heights_lawful (equationRules_natural (S := S) W) m.search
    (keep.fits m.search sound.nested)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases m with ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩
    · rfl
    · rfl
    · exact absurd (List.mem_cons_self ..) (sound.answers a)
    · have front := sound.clausal t (List.mem_cons_self ..)
      have renamed := (Task.all_rename (P := Code.HereClausal T)
        (heights.cover below.length ((tagged below).map Prod.fst)) t).mpr front
      have simulated := runCode_simulates T (E := W.program (found.map Prod.snd))
        (R := W.errors (found.map Prod.snd)) (rules := prologRules L S W.clauses) rfl raised
        (heights.viewPending (tagged below)) t.frame t.store _ renamed.returns t.code
        (heights.cover below.length ((tagged below).map Prod.fst) t.cutTo) _ renamed.code
        renamed.later
      have cost : t.code.steps S (W.errors (found.map Prod.snd)) t.frame t.store
          (rename (heights.cover below.length ((tagged below).map Prod.fst)) t).returns
          (heights.cover below.length ((tagged below).map Prod.fst) t.cutTo)
          (rename (heights.cover below.length ((tagged below).map Prod.fst)) t).later =
          t.steps S (W.errors (found.map Prod.snd)) := Task.steps_rename S _ _ t
      rw [cost] at simulated
      simp only [seen, equationStep, search, Stack.idle, Bool.false_eq_true, ite_false, view]
      exact simulated
  · change Stacked _ (stackStep (equationRules L S W) m).search.pending
    rw [search]
    split
    · exact sound.nested
    · exact keep.step m.search sound.nested
  · refine no_answer_waits m (fun t xs move a member => ?_) sound.answers
    exact runCode_no_answer _ _ _ _ _ _ _ _ move a member
  · exact all_stackStep Task.all_rename m
      (fun t all => runCode_all (program _) _ _ _ all.returns _ _ all.code all.later) sound.clausal

end Runs

/-! ## What the caller of a search sees -/

section Caller

variable {B : Type → Type} [Scoped B] {α ε : Type} {rules : List α → Rules B α ε}

/-- What the caller of a search sees of its states: the answers, whether it has ended without an
error, and the error. -/
def seenRun (state : ℕ → Seen B α ε) (ended : ℕ → Prop) : StrictRun α ε where
  run := ⟨fun n => (state n).found, fun n => ended n ∧ (state n).raised = none⟩
  raised := fun n => (state n).raised

/-- What the caller of a search sees from the state `c` on: the answers, also those from before `c`,
whether it has ended without an error, and the error. -/
def searchRun (rules : List α → Rules B α ε) (c : Progress (List ℕ) α (B (List ℕ)) ε) :
    StrictRun α ε where
  run := ⟨fun k => ((step addresses rules)^[k] c).found,
    fun k => ((step addresses rules)^[k] c).pending = [] ∧
      ((step addresses rules)^[k] c).raised = none⟩
  raised := fun k => ((step addresses rules)^[k] c).raised

/-- The same from a state without names. -/
def runFrom (rules : List α → Rules B α ε) (v : Seen B α ε) : StrictRun α ε :=
  seenRun (fun k => (viewStep rules)^[k] v) fun k => ((viewStep rules)^[k] v).waiting = []

theorem searchRun_eq_runFrom (natural : ∀ found, (rules found).Natural)
    {c : Progress (List ℕ) α (B (List ℕ)) ε} (apart : Apart c.pending) :
    searchRun rules c = runFrom rules (addresses.view c) := by
  have along (k : ℕ) := (view_steps addresses_lawful natural (addresses_keep natural) k c apart).2
  simp only [runFrom, ← along, seenRun, view_waiting]
  rfl

/-- A search in which no branch waits stays as it is. -/
theorem viewSteps_ended {v : Seen B α ε} (done : v.waiting = []) (n : ℕ) :
    (viewStep rules)^[n] v = v := Function.iterate_fixed (viewStep_ended rules done) n

theorem viewSteps_grow (v : Seen B α ε) (n : ℕ) : v.found <+: ((viewStep rules)^[n] v).found := by
  induction n generalizing v with
  | zero => exact List.prefix_refl _
  | succ n ih => exact (viewStep_grows rules v).trans (ih (viewStep rules v))

/-- An error leaves no branch, at any time. -/
theorem viewSteps_raised {v : Seen B α ε} (quiet : v.raised ≠ none → v.waiting = []) (n : ℕ) :
    ((viewStep rules)^[n] v).raised ≠ none → ((viewStep rules)^[n] v).waiting = [] := by
  induction n generalizing v with
  | zero => exact quiet
  | succ n ih => exact ih (viewStep_raised rules quiet)

/-- **The caller does not count steps.** -/
theorem runFrom_later {v : Seen B α ε} (quiet : v.raised ≠ none → v.waiting = []) (k : ℕ) :
    (asSequenceOrError α ε).Equivalent (runFrom rules ((viewStep rules)^[k] v))
      (runFrom rules v) := by
  have shift (n : ℕ) : (viewStep rules)^[n] ((viewStep rules)^[k] v) =
      (viewStep rules)^[n + k] v := (Function.iterate_add_apply _ n k v).symm
  have more (n : ℕ) : (viewStep rules)^[n + k] v =
      (viewStep rules)^[k] ((viewStep rules)^[n] v) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  rintro (question | e)
  · cases question with
    | delivered xs =>
        refine propext ⟨?_, ?_⟩
        · rintro ⟨n, isPrefix⟩
          exact ⟨n + k, by simpa only [runFrom, seenRun, shift] using isPrefix⟩
        · rintro ⟨n, isPrefix⟩
          refine ⟨n, isPrefix.trans ?_⟩
          simp only [runFrom, seenRun, shift, more]
          exact viewSteps_grow _ k
    | completed xs =>
        refine propext ⟨?_, ?_⟩
        · rintro ⟨n, ended, all⟩
          exact ⟨n + k, by simpa only [runFrom, seenRun, shift] using ended,
            by simpa only [runFrom, seenRun, shift] using all⟩
        · rintro ⟨n, ⟨ended, calm⟩, all⟩
          have still : (viewStep rules)^[n] ((viewStep rules)^[k] v) = (viewStep rules)^[n] v := by
            rw [shift, more, viewSteps_ended ended]
          exact ⟨n, by simpa only [runFrom, seenRun, still] using ⟨ended, calm⟩,
            by simpa only [runFrom, seenRun, still] using all⟩
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨n, error⟩
      exact ⟨n + k, by simpa only [runFrom, seenRun, shift] using error⟩
    · rintro ⟨n, error⟩
      have ended := viewSteps_raised (rules := rules) quiet n (by
        simp only [runFrom, seenRun] at error
        rw [error]
        exact Option.some_ne_none e)
      have still : (viewStep rules)^[n] ((viewStep rules)^[k] v) = (viewStep rules)^[n] v := by
        rw [shift, more, viewSteps_ended ended]
      exact ⟨n, by simpa only [runFrom, seenRun, still] using error⟩

end Caller

/-! ## A machine for a search -/

section Implements

variable {B : Type → Type} [Scoped B] {α ε X : Type}

/-- **A machine for a search.** One step `f` of the machine is `cost x` steps of the search, as read
off its state `x`. A step that is no step of the search uses up some `potential`, and a step of the
search adds at most `gain` to it. The machine has `ended` when no branch waits and it has nothing
left to clear away. -/
structure Implements (rules : List α → Rules B α ε) (f : X → X) (read : X → Seen B α ε)
    (Good : X → Prop) (cost potential : X → ℕ) (gain : ℕ) (ended : X → Prop) : Prop where
  step : ∀ x, Good x → read (f x) = (viewStep rules)^[cost x] (read x) ∧ Good (f x)
  idle : ∀ x, Good x → cost x = 0 → potential (f x) < potential x
  paid : ∀ x, Good x → potential (f x) ≤ potential x + gain * cost x
  ended_waiting : ∀ x, ended x → (read x).waiting = []
  waiting_ended : ∀ x, Good x → (read x).waiting = [] → 0 < cost x → ended x

variable {rules : List α → Rules B α ε} {f : X → X} {read : X → Seen B α ε} {Good : X → Prop}
  {cost potential : X → ℕ} {gain : ℕ} {ended : X → Prop}

/-- **Every state of the machine is a state of the search**: the one after as many steps as those of
the machine were worth. -/
theorem Implements.follows (machine : Implements rules f read Good cost potential gain ended)
    (n : ℕ) {x : X} (good : Good x) :
    Good (f^[n] x) ∧
      read (f^[n] x) = (viewStep rules)^[∑ i ∈ Finset.range n, cost (f^[i] x)] (read x) := by
  induction n with
  | zero => exact ⟨good, rfl⟩
  | succ n ih =>
      obtain ⟨good', reach⟩ := ih
      obtain ⟨one, good''⟩ := machine.step _ good'
      have next : f^[n + 1] x = f (f^[n] x) := Function.iterate_succ_apply' f n x
      refine ⟨next ▸ good'', ?_⟩
      rw [next, one, reach, ← Function.iterate_add_apply, Finset.sum_range_succ, Nat.add_comm]

theorem sum_cost_le {most : ℕ} {x : X} (bounded : ∀ n, cost (f^[n] x) ≤ most) (n : ℕ) :
    ∑ i ∈ Finset.range n, cost (f^[i] x) ≤ most * n := by
  refine (Finset.sum_le_card_nsmul _ _ most fun i _ => bounded i).trans (le_of_eq ?_)
  rw [Finset.card_range, smul_eq_mul, Nat.mul_comm]

/-- **The machine gets beyond every state of the search**, within a number of steps that is linear
in the steps of the search. -/
theorem Implements.passes (machine : Implements rules f read Good cost potential gain ended) (k : ℕ)
    {x : X} (good : Good x) : ∃ n ≤ (gain + 1) * k + potential x + 1, ∃ i ≥ k,
      Good (f^[n] x) ∧ read (f^[n] x) = (viewStep rules)^[i] (read x) := by
  obtain ⟨n, bound, i, j, sum, reach, good', inside | ⟨_, impossible⟩⟩ :=
    covers_of_potential (Stopped := fun _ => False) machine.step (fun _ h => h.elim)
      (fun x good free => .inr (machine.idle x good free)) machine.paid k x good
  · obtain ⟨one, good''⟩ := machine.step _ good'
    refine ⟨n + 1, by omega, cost (f^[n] x) + i, by omega, ?_⟩
    rw [Function.iterate_succ_apply', one, reach, ← Function.iterate_add_apply]
    exact ⟨good'', rfl⟩
  · exact impossible.elim

/-- When the search has ended, the machine ends too, in the same state. -/
theorem Implements.ends (machine : Implements rules f read Good cost potential gain ended) {k : ℕ}
    {x : X} (good : Good x) (done : ((viewStep rules)^[k] (read x)).waiting = []) :
    ∃ n, ended (f^[n] x) ∧ read (f^[n] x) = (viewStep rules)^[k] (read x) := by
  obtain ⟨n, _, i, beyond, good', reach⟩ := machine.passes k good
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le beyond
  have same : read (f^[n] x) = (viewStep rules)^[k] (read x) := by
    rw [reach, Nat.add_comm, Function.iterate_add_apply, viewSteps_ended done]
  obtain ⟨m, _, i', j, sum, reach', good'', inside | ⟨_, impossible⟩⟩ :=
    covers_of_potential (Stopped := fun _ => False) machine.step (fun _ h => h.elim)
      (fun x good free => .inr (machine.idle x good free)) machine.paid 0 _ good'
  · have still : read (f^[m] (f^[n] x)) = (viewStep rules)^[k] (read x) := by
      rw [reach', same, viewSteps_ended done]
    refine ⟨m + n, ?_, by rw [Function.iterate_add_apply, still]⟩
    rw [Function.iterate_add_apply]
    exact machine.waiting_ended _ good'' (by rw [still, done]) (by omega)
  · exact impossible.elim

/-- **Within a number of steps that is linear in the steps of the search**, if no step of the
machine is more than `most` steps of the search. -/
theorem Implements.ends_within (machine : Implements rules f read Good cost potential gain ended)
    {k most : ℕ} {x : X} (good : Good x) (bounded : ∀ n, cost (f^[n] x) ≤ most)
    (done : ((viewStep rules)^[k] (read x)).waiting = []) :
    ∃ n ≤ (gain + 1) * (k + most) + potential x,
      ended (f^[n] x) ∧ read (f^[n] x) = (viewStep rules)^[k] (read x) := by
  obtain ⟨n, bound, i, j, sum, reach, good', inside | ⟨_, impossible⟩⟩ :=
    covers_of_potential (Stopped := fun _ => False) machine.step (fun _ h => h.elim)
      (fun x good free => .inr (machine.idle x good free)) machine.paid (k + most) x good
  · have := bounded n
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    have same : read (f^[n] x) = (viewStep rules)^[k] (read x) := by
      rw [reach, Nat.add_comm, Function.iterate_add_apply, viewSteps_ended done]
    exact ⟨n, bound, machine.waiting_ended _ good' (by rw [same, done]) (by omega), same⟩
  · exact impossible.elim

/-- **To its caller the machine is the search**: the same answers, in the same order and number, the
same end, and the same error. -/
theorem Implements.equivalent (machine : Implements rules f read Good cost potential gain ended)
    {x : X} (good : Good x) (quiet : (read x).raised ≠ none → (read x).waiting = []) :
    (asSequenceOrError α ε).Equivalent
      (seenRun (fun n => read (f^[n] x)) fun n => ended (f^[n] x)) (runFrom rules (read x)) := by
  change (asSequenceOrError α ε).Equivalent _ (seenRun (fun k => (viewStep rules)^[k] (read x))
    fun k => ((viewStep rules)^[k] (read x)).waiting = [])
  rintro (question | e)
  · cases question with
    | delivered xs =>
        refine propext ⟨?_, ?_⟩
        · rintro ⟨n, isPrefix⟩
          obtain ⟨_, same⟩ := machine.follows n good
          exact ⟨_, by simpa only [seenRun, same] using isPrefix⟩
        · rintro ⟨k, isPrefix⟩
          obtain ⟨n, _, i, beyond, _, reach⟩ := machine.passes k good
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le beyond
          refine ⟨n, isPrefix.trans ?_⟩
          simp only [seenRun, reach, Nat.add_comm k d, Function.iterate_add_apply]
          exact viewSteps_grow _ d
    | completed xs =>
        refine propext ⟨?_, ?_⟩
        · rintro ⟨n, ⟨done, noError⟩, all⟩
          obtain ⟨_, same⟩ := machine.follows n good
          have empty := machine.ended_waiting _ done
          simp only [seenRun, same] at noError all empty
          exact ⟨_, ⟨empty, noError⟩, all⟩
        · rintro ⟨k, ⟨done, noError⟩, all⟩
          obtain ⟨n, done', same⟩ := machine.ends good done
          simp only [seenRun, ← same] at noError all
          exact ⟨n, ⟨done', noError⟩, all⟩
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨n, error⟩
      obtain ⟨_, same⟩ := machine.follows n good
      exact ⟨_, by simpa only [seenRun, same] using error⟩
    · rintro ⟨k, error⟩
      have stopped := viewSteps_raised (rules := rules) quiet k (by
        simp only [seenRun] at error
        rw [error]
        exact Option.some_ne_none e)
      obtain ⟨n, _, same⟩ := machine.ends good stopped
      exact ⟨n, by simpa only [seenRun, same] using error⟩

end Implements

/-! ## The machine is Prolog's search -/

section Whole

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [Inhabited Term]
  [DecidableEq Rel]

/-- A return into a `let` is no step of Prolog's search, and after it something runs. -/
theorem runCode_free {T : Truth L S} (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) {k : ℕ} {X : Type} (frame : Fin k → Term) (σ : Store)
    (returns : List (ReturnFrame L Rel Op X))
    (returnsClausal : ∀ r ∈ returns, r.All (Code.HereClausal T)) (code : Code L Rel Op k) (s : X)
    (later : List (Segment L Rel Op k X)) (clausal : code.Clausal T)
    (laterClausal : ∀ g ∈ later, g.All (Code.HereClausal T))
    (free : code.steps S R frame σ returns s later = 0) :
    ∃ t', runCode L S E R frame σ returns code s later = .next t' ∧
      t'.code.Runs ∧ t'.code.Clausal T := by
  have receive : ∀ {k : ℕ} (frame : Fin k → Term) (g : Segment L Rel Op k X)
      (later : List (Segment L Rel Op k X)) (returns : List (ReturnFrame L Rel Op X)),
      g.All (Code.HereClausal T) → g.steps = 0 →
      ∃ t', g.receive (ε := ε) L S frame σ T.value later returns = .next t' ∧
        t'.code.Runs ∧ t'.code.Clausal T := by
    intro k frame g later returns clausal free
    cases g with
    | bind p rest s =>
        obtain ⟨_, ⟨rfl, _, runs⟩, _, restClausal⟩ := clausal
        exact ⟨⟨k, frame, σ, rest, s, later, returns⟩,
          by simp only [Segment.receive, T.inst_tmpl, T.unify_self], runs, restClausal⟩
    | commit scope rest s => simp [Segment.steps] at free
  cases code with
  | ret v =>
      obtain rfl : v = T.tmpl := clausal
      simp only [runCode, T.inst_tmpl]
      match later, returns with
      | g :: later, returns =>
          exact receive frame g later returns (laterClausal g (List.mem_cons_self ..)) free
      | [], ⟨_, g, later, captured⟩ :: returns =>
          exact receive _ g later returns
            (returnsClausal _ (List.mem_cons_self ..) g (List.mem_cons_self ..)) free
      | [], [] => simp [Code.steps, returnSteps] at free
  | _ => exact absurd free (Nat.pos_iff_ne_zero.mp
      (Code.steps_pos S R frame σ returns _ (by exact True.intro) clausal s later))

/-- What pays for the steps of the machine that are no steps of Prolog's search: every dead place is
taken away once, and after a return into a `let` something runs. -/
def potential (S : StoreAlgebra Term Store Op) (W : World L Store Rel Op ε (Code L Rel Op))
    (m : EquationState L Rel Op Store ε) : ℕ :=
  2 * dead m.places + if steps S W m = 0 then 1 else 0

omit [Inhabited Term] in
theorem prologRules_natural (W : World L Store Rel Op ε (Text L Rel Op)) (answers : List Store) :
    (prologRules L S W answers).Natural := control_natural _

/-- **The compiled equations are a machine for Prolog's search.** -/
theorem equations_implement (T : Truth L S) {W : World L Store Rel Op ε (Code L Rel Op)}
    (program : W.All (Code.HereClausal T)) :
    Implements (prologRules L S W.clauses) (equationStep L S W) seen (Sound T) (steps S W)
      (potential S W) 3 fun m => m.places = [] where
  step := fun m sound => equationStep_simulates T program m sound
  idle := by
    rintro ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩ sound free
    · simp [steps] at free
    · have less : dead (none :: below) = dead below + 1 := by simp [dead]
      simp only [potential, free, less, ite_true]
      change 2 * dead below + _ < _
      split <;> omega
    · exact absurd (List.mem_cons_self ..) (sound.answers a)
    · have clausal := sound.clausal t (List.mem_cons_self ..)
      obtain ⟨t', move, runs, clausal'⟩ := runCode_free (W.program (found.map Prod.snd))
        (W.errors (found.map Prod.snd)) t.frame t.store t.returns clausal.returns t.code t.cutTo
        t.later clausal.code clausal.later free
      have next : equationStep L S W ⟨found, some (.inr t) :: below, raised⟩ =
          ⟨found, some (.inr t') :: below, raised⟩ :=
        stackStep_next (rules := equationRules L S W) move
      have busy : steps S W ⟨found, some (.inr t') :: below, raised⟩ ≠ 0 :=
        Nat.pos_iff_ne_zero.mp (Code.steps_pos S _ t'.frame t'.store t'.returns t'.code runs
          clausal' t'.cutTo t'.later)
      rw [next]
      simp only [potential, free, busy, ite_true, ite_false, dead, List.countP_cons,
        Option.isNone_some, Bool.false_eq_true]
      omega
  paid := by
    intro m sound
    rcases Nat.eq_zero_or_pos (steps S W m) with free | busy
    · have := dead_stackStep_le (equationRules L S W) m
      rcases m with ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩
      · simp [steps] at free
      · have less : dead (none :: below) = dead below + 1 := by simp [dead]
        simp only [potential, free, less, ite_true]
        change 2 * dead below + _ ≤ _
        split <;> omega
      · exact absurd (List.mem_cons_self ..) (sound.answers a)
      · have clausal := sound.clausal t (List.mem_cons_self ..)
        obtain ⟨t', move, _⟩ := runCode_free (W.program (found.map Prod.snd))
          (W.errors (found.map Prod.snd)) t.frame t.store t.returns clausal.returns t.code t.cutTo
          t.later clausal.code clausal.later free
        have next : equationStep L S W ⟨found, some (.inr t) :: below, raised⟩ =
            ⟨found, some (.inr t') :: below, raised⟩ :=
          stackStep_next (rules := equationRules L S W) move
        rw [next]
        simp only [potential, free, ite_true, dead, List.countP_cons, Option.isNone_some,
          Bool.false_eq_true, ite_false]
        split <;> omega
    · have more := dead_stackStep_le (equationRules L S W) m
      change dead (equationStep L S W m).places ≤ dead m.places + 1 at more
      simp only [potential]
      split <;> split <;> omega
  ended_waiting := by
    rintro ⟨found, places, raised⟩ ended
    dsimp only at ended
    subst ended
    rfl
  waiting_ended := by
    rintro ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩ _ none busy
    · rfl
    · simp [steps] at busy
    · simp [seen, Seen.map, Naming.view, Stack.search, tagged, Naming.viewPending] at none
    · simp [seen, Seen.map, Naming.view, Stack.search, tagged, Naming.viewPending] at none

omit [Inhabited Term] in
/-- Prolog's search on views. -/
theorem view_prologSteps (W : World L Store Rel Op ε (Text L Rel Op))
    {c : PrologState Term Store Rel Op ε} (apart : Apart c.pending) (n : ℕ) :
    addresses.view ((prologStep L S W)^[n] c) =
      (viewStep (prologRules L S W))^[n] (addresses.view c) :=
  (view_steps addresses_lawful (prologRules_natural W) (addresses_keep (prologRules_natural W)) n c
    apart).2

end Whole

/-! ## The two evaluators -/

/-- An input: what is in force while a query runs, and the query. -/
structure Input (L : TemplateLanguage Term) (Store Rel Op ε : Type) (X : ℕ → Type) : Type where
  world : World L Store Rel Op ε X
  query : Query Term Store X

section Evaluators

variable {L : TemplateLanguage Term}

/-- The clauses and the query that an input of the machine is. -/
def Input.clauses (i : Input L Store Rel Op ε (Code L Rel Op)) :
    Input L Store Rel Op ε (Text L Rel Op) := ⟨i.world.clauses, i.query.clauses⟩

/-- All the code of the input is code of value `true`. -/
structure Input.Clausal {S : StoreAlgebra Term Store Op} (T : Truth L S)
    (i : Input L Store Rel Op ε (Code L Rel Op)) : Prop where
  world : i.world.All (Code.HereClausal T)
  query : i.query.body.Clausal T

variable (S : StoreAlgebra Term Store Op) [DecidableEq Rel]

/-- Prolog's search on a query, after `k` steps. -/
def prologAt (i : Input L Store Rel Op ε (Text L Rel Op)) (k : ℕ) :
    PrologState Term Store Rel Op ε := (prologStep L S i.world)^[k] (prologStart i.query)

/-- **The meaning of a query**: what the caller of Prolog's search sees. -/
def prologRun (i : Input L Store Rel Op ε (Text L Rel Op)) : StrictRun Store ε where
  run := ⟨fun k => (prologAt S i k).found,
    fun k => (prologAt S i k).pending = [] ∧ (prologAt S i k).raised = none⟩
  raised := fun k => (prologAt S i k).raised

variable [Inhabited Term]

/-- The machine on a query, after `n` steps. -/
def machineAt (i : Input L Store Rel Op ε (Code L Rel Op)) (n : ℕ) :
    EquationState L Rel Op Store ε := (equationStep L S i.world)^[n] (equationStart i.query)

/-- What the caller of the machine sees: the store of every answer, whether the machine has stopped
without an error, and the error. -/
def equationRun (i : Input L Store Rel Op ε (Code L Rel Op)) : StrictRun Store ε where
  run := ⟨fun n => (machineAt S i n).found.map Prod.snd,
    fun n => (machineAt S i n).places = [] ∧ (machineAt S i n).raised = none⟩
  raised := fun n => (machineAt S i n).raised

/-- How many steps of Prolog's search the first `n` steps of the machine are. -/
def stepsDone (i : Input L Store Rel Op ε (Code L Rel Op)) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, steps S i.world (machineAt S i m)

end Evaluators

section Results

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [DecidableEq Rel]

/-- Prolog's search on a query, without the names of its scopes. -/
theorem view_prologAt (i : Input L Store Rel Op ε (Text L Rel Op)) (k : ℕ) :
    addresses.view (prologAt S i k) =
      (viewStep (prologRules L S i.world))^[k] (addresses.view (prologStart i.query)) :=
  view_prologSteps i.world (apart_prologStart i.query) k

theorem prologRun_eq_runFrom (i : Input L Store Rel Op ε (Text L Rel Op)) :
    prologRun S i =
      runFrom (prologRules L S i.world) (addresses.view (prologStart i.query)) :=
  searchRun_eq_runFrom (prologRules_natural i.world) (apart_prologStart i.query)

variable [Inhabited Term] {T : Truth L S} {i : Input L Store Rel Op ε (Code L Rel Op)}

omit [DecidableEq Rel] [Inhabited Term] in
theorem steps_start (clausal : i.Clausal T) : 0 < steps S i.world (equationStart i.query) := by
  change 0 < i.query.body.steps S _ i.query.frame i.query.store [] (Height.upFrom 0) []
  have query := clausal.query
  cases shape : i.query.body with
  | ret v => simp [Code.steps, returnSteps]
  | _ =>
      rw [shape] at query
      exact Code.steps_pos S _ _ _ _ _ (by exact True.intro) query _ _

omit [DecidableEq Rel] [Inhabited Term] in
theorem potential_start (clausal : i.Clausal T) :
    potential S i.world (equationStart i.query) = 0 := by
  rw [potential, ite_eq_right (Nat.pos_iff_ne_zero.mp (steps_start clausal))]
  simp [equationStart, dead]

/-- **After any number of steps the machine is at a state of Prolog's search**: the answers, the
goals and the store of every branch that waits, the branches that every cut in them covers, and the
error are those of the search after `stepsDone` steps. -/
theorem machine_at_a_state_of_the_search (clausal : i.Clausal T) (n : ℕ) :
    Sound T (machineAt S i n) ∧
      seen (machineAt S i n) = addresses.view (prologAt S i.clauses (stepsDone S i n)) := by
  obtain ⟨sound, along⟩ := (equations_implement T clausal.world).follows n
    (sound_start T clausal.query)
  refine ⟨sound, along.trans ?_⟩
  rw [view_prologAt, seen_start]
  rfl

/-- **Handing over.** The machine can stop after any number `n` of steps and give its state to
Prolog's search. From there the search is, step for step, what it is on the query `stepsDone` steps
after its start: the same answers, the same goals and stores in the same order, with the same cuts,
and the same error. -/
theorem equations_hand_over (clausal : i.Clausal T) (n j : ℕ) :
    addresses.view ((prologStep L S i.world.clauses)^[j] (handOver (machineAt S i n))) =
      addresses.view (prologAt S i.clauses (stepsDone S i n + j)) := by
  obtain ⟨sound, same⟩ := machine_at_a_state_of_the_search clausal n
  rw [view_prologSteps _ (apart_handOver sound), view_handOver, same, view_prologAt, view_prologAt,
    Nat.add_comm (stepsDone S i n), Function.iterate_add_apply]
  rfl

/-- The machine finds only answers of Prolog's search, in its order and number. -/
theorem answers_of_the_search (clausal : i.Clausal T) (n : ℕ) :
    (machineAt S i n).found.map Prod.snd = (prologAt S i.clauses (stepsDone S i n)).found :=
  congrArg Seen.found (machine_at_a_state_of_the_search clausal n).2

/-- **Every answer is delivered**, in order and number, within a number of steps that is linear in
the steps of Prolog's search. -/
theorem prolog_answers_are_delivered (clausal : i.Clausal T) (k : ℕ) :
    ∃ n ≤ 4 * k + 1,
      (prologAt S i.clauses k).found <+: (machineAt S i n).found.map Prod.snd := by
  obtain ⟨n, bound, j, beyond, _, reach⟩ := (equations_implement T clausal.world).passes k
    (sound_start T clausal.query)
  rw [potential_start clausal] at bound
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le beyond
  refine ⟨n, by omega, ?_⟩
  rw [seen_start] at reach
  have here : (prologAt S i.clauses k).found = ((viewStep (prologRules L S i.world.clauses))^[k]
      (addresses.view (prologStart i.query.clauses))).found :=
    congrArg Seen.found (view_prologAt i.clauses k)
  have there : (machineAt S i n).found.map Prod.snd = _ := congrArg Seen.found reach
  rw [here, there, Nat.add_comm k d, Function.iterate_add_apply]
  exact viewSteps_grow _ d

/-- **The one ends exactly when the other does**, and with the same answers and the same error. -/
theorem same_end (clausal : i.Clausal T) :
    (∃ n, (machineAt S i n).places = []) ↔ ∃ k, (prologAt S i.clauses k).pending = [] := by
  constructor
  · rintro ⟨n, ended⟩
    refine ⟨stepsDone S i n, (view_waiting (N := addresses) _).mp ?_⟩
    rw [← (machine_at_a_state_of_the_search clausal n).2]
    exact (equations_implement T clausal.world).ended_waiting _ ended
  · rintro ⟨k, ended⟩
    have done := (view_waiting (N := addresses) _).mpr ended
    rw [view_prologAt] at done
    obtain ⟨n, ended', _⟩ := (equations_implement T clausal.world).ends (k := k)
      (sound_start T clausal.query) (by rw [seen_start]; exact done)
    exact ⟨n, ended'⟩

/-- **The machine is Prolog's search**: the same answers in the same order and number, the same end,
and the same error. -/
theorem equationRun_equivalent (clausal : i.Clausal T) :
    (asSequenceOrError Store ε).Equivalent (equationRun S i) (prologRun S i.clauses) := by
  rw [prologRun_eq_runFrom]
  have same := (equations_implement T clausal.world).equivalent (sound_start T clausal.query)
    (fun raised => absurd rfl raised)
  rw [seen_start] at same
  exact same

/-- **Whoever hands over loses nothing.** To the caller, who sees the answers found before and
after, the end and the error, a run that the machine begins and Prolog's search takes over after `n`
steps is Prolog's run of the query. -/
theorem handed_over_equivalent (clausal : i.Clausal T) (n : ℕ) :
    (asSequenceOrError Store ε).Equivalent
      (searchRun (prologRules L S i.world.clauses) (handOver (machineAt S i n)))
      (prologRun S i.clauses) := by
  obtain ⟨sound, same⟩ := machine_at_a_state_of_the_search clausal n
  rw [searchRun_eq_runFrom (prologRules_natural _) (apart_handOver sound), view_handOver, same,
    view_prologAt, prologRun_eq_runFrom]
  exact runFrom_later (fun raised => absurd rfl raised) (stepsDone S i n)

/-- Every decided condition of the input has at most `w` goals. -/
structure Input.Within (w : ℕ) (i : Input L Store Rel Op ε (Code L Rel Op)) : Prop where
  world : i.world.All (Code.HereWithin w)
  query : i.query.body.All (Code.HereWithin w)

theorem steps_le {w : ℕ} (within : i.Within w) (n : ℕ) :
    steps S i.world (machineAt S i n) ≤ w + 2 := by
  have inside : ∀ t, some (.inr t) ∈ (machineAt S i n).places → t.All (Code.HereWithin w) := by
    induction n with
    | zero =>
        intro t member
        cases Sum.inr.inj (Option.some.inj (List.mem_singleton.mp member))
        exact ⟨within.query, by simp, by simp⟩
    | succ n ih =>
        have next : machineAt S i (n + 1) = equationStep L S i.world (machineAt S i n) :=
          Function.iterate_succ_apply' _ n _
        rw [next]
        exact all_stackStep Task.all_rename _ (fun t all =>
          runCode_all (within.world _) _ _ _ all.returns _ _ all.code all.later) ih
  generalize machineAt S i n = m at inside
  rcases m with ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩
  · simp [steps]
  · simp [steps]
  · simp [steps]
  · exact Code.steps_le S _ _ _ _ _ (inside t (List.mem_cons_self ..)).code _ _

/-- One step of the machine is a bounded number of steps of Prolog's search: at most two more than
the longest decided condition has goals. -/
theorem stepsDone_le {w : ℕ} (within : i.Within w) (n : ℕ) : stepsDone S i n ≤ (w + 2) * n :=
  sum_cost_le (steps_le within) n

/-- **The machine stops soon after Prolog's search does**: within a number of steps that is linear
in the steps of the search. -/
theorem ends_within {w : ℕ} (clausal : i.Clausal T) (within : i.Within w) {k : ℕ}
    (ended : (prologAt S i.clauses k).pending = []) :
    ∃ n ≤ 4 * (k + w + 2), (machineAt S i n).places = [] ∧
      (machineAt S i n).found.map Prod.snd = (prologAt S i.clauses k).found ∧
      (machineAt S i n).raised = (prologAt S i.clauses k).raised := by
  have done := (view_waiting (N := addresses) _).mpr ended
  rw [view_prologAt] at done
  obtain ⟨n, bound, ended', reach⟩ := (equations_implement T clausal.world).ends_within (k := k)
    (sound_start T clausal.query) (steps_le within) (by rw [seen_start]; exact done)
  rw [potential_start clausal] at bound
  rw [seen_start] at reach
  have reach' : seen (machineAt S i n) = addresses.view (prologAt S i.clauses k) :=
    reach.trans (view_prologAt i.clauses k).symm
  exact ⟨n, by omega, ended', congrArg Seen.found reach', congrArg Seen.raised reach'⟩

/-! ### The value of every answer -/

/-- An answer of the machine is `true`. -/
theorem runCode_answer (E : Program L Rel (Code L Rel Op)) (R : Errors Term Store Rel Op ε) {k : ℕ}
    {X : Type} (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op X))
    (code : Code L Rel Op k) (s : X) (later : List (Segment L Rel Op k X))
    (clausal : code.Clausal T) {a : Term × Store}
    (move : runCode L S E R frame σ returns code s later = .answer a) :
    a.1 = T.value := by
  have receive : ∀ {k : ℕ} (frame : Fin k → Term) (value : Term) (g : Segment L Rel Op k X)
      (later : List (Segment L Rel Op k X)) (returns : List (ReturnFrame L Rel Op X)),
      g.receive (ε := ε) L S frame σ value later returns ≠ .answer a := by
    intro k frame value g later returns move
    cases g with
    | bind p rest s =>
        simp only [Segment.receive] at move
        split at move <;> cases move
    | commit scope rest s => cases move
  induction code generalizing s later with
  | ret v =>
      obtain rfl : v = T.tmpl := clausal
      match later, returns, move with
      | g :: later, returns, move => exact (receive frame _ g later returns move).elim
      | [], ⟨_, g, later, captured⟩ :: returns, move =>
          exact (receive _ _ g later returns move).elim
      | [], [], move =>
          cases move
          exact T.inst_tmpl frame
  | fail => cases move
  | call rel args =>
      simp only [runCode] at move
      cases unknown : R.unknown rel with
      | some e => rw [unknown] at move; cases move
      | none => rw [unknown] at move; cases move
  | run goal rest _ =>
      simp only [runCode] at move
      split at move <;> cases move
  | branch goals yes no _ _ =>
      simp only [runCode] at move
      split at move <;> cases move
  | letE p bound rest ih _ => exact ih s _ clausal.2.1 move
  | cut rest _ => cases move
  | disj l r _ _ => cases move
  | ifThen t y _ _ => cases move
  | ifThenElse t y n _ _ _ => cases move
  | softIfThenElse t y n _ _ _ => cases move

/-- Every answer has the value `true`. -/
theorem equations_return_true (clausal : i.Clausal T) (n : ℕ) :
    ∀ a ∈ (machineAt S i n).found, a.1 = T.value := by
  induction n with
  | zero => simp [machineAt, equationStart]
  | succ n ih =>
      have next : machineAt S i (n + 1) = equationStep L S i.world (machineAt S i n) :=
        Function.iterate_succ_apply' _ n _
      have sound := (machine_at_a_state_of_the_search clausal n).1
      rw [next]
      generalize machineAt S i n = m at ih sound
      rcases m with ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩
      · exact ih
      · exact ih
      · exact absurd (List.mem_cons_self ..) (sound.answers a)
      · have front := sound.clausal t (List.mem_cons_self ..)
        simp only [equationStep, stackStep]
        cases move : equationRules L S i.world found Height t with
        | answer a =>
            intro b member
            rcases List.mem_append.mp member with member | member
            · exact ih b member
            · rw [List.mem_singleton.mp member]
              exact runCode_answer _ _ _ _ _ _ _ _ front.code move
        | _ => exact ih

/-! ### The alternatives -/

/-- **The machine keeps exactly the alternatives of Prolog's search.** The places of its stack that
are not empty hold, one for one and in order, the branches that wait in the search after the same
number of steps, with their goals and stores; so nothing that a cut has dropped is kept, and nothing
else is missing. (Which of them each cut in these goals covers is part of
`machine_at_a_state_of_the_search`.) -/
theorem keeps_exactly_the_alternatives (clausal : i.Clausal T) (n : ℕ) :
    (machineAt S i n).places.filterMap
        (Option.map fun x => renameItem (fun _ => ()) ((reading L).item Prod.snd x)) =
      (prologAt S i.clauses (stepsDone S i n)).pending.map
        fun e => renameItem (fun _ => ()) e.2 := by
  have right (l : List (List ℕ × (Store ⊕ Branch (Atom Rel Op Term) Store (List ℕ)))) :
      (addresses.viewPending l).map (renameItem fun _ => ()) =
        l.map fun e => renameItem (fun _ => ()) e.2 := by
    induction l with
    | nil => rfl
    | cons e l ih => exact congrArg₂ List.cons (renameItem_renameItem _ _ e.2) ih
  have left (places : List (Option ((Term × Store) ⊕ Task L Rel Op Store Height))) :
      ((heights.viewPending (tagged places)).map ((reading L).item Prod.snd)).map
          (renameItem fun _ => ()) = places.filterMap
        (Option.map fun x => renameItem (fun _ => ()) ((reading L).item Prod.snd x)) := by
    induction places with
    | nil => rfl
    | cons p places ih =>
        cases p with
        | none => exact ih
        | some x =>
            exact congrArg₂ List.cons (((reading L).rename_item Prod.snd _ _).trans
              ((congrArg _ (renameItem_renameItem _ _ x)).trans
                ((reading L).rename_item Prod.snd _ x).symm)) ih
  have same := congrArg (fun v => v.waiting.map (renameItem fun _ => ()))
    (machine_at_a_state_of_the_search clausal n).2
  exact (left _).symm.trans (same.trans (right _))

/-- The stack has one place for every alternative of Prolog's search, and its dead places, which
hold nothing. -/
theorem length_places (clausal : i.Clausal T) (n : ℕ) :
    (machineAt S i n).places.length =
      (prologAt S i.clauses (stepsDone S i n)).pending.length + dead (machineAt S i n).places := by
  have same := congrArg List.length (keeps_exactly_the_alternatives clausal n)
  rw [List.length_map] at same
  rw [← same]
  generalize (machineAt S i n).places = places
  induction places with
  | nil => rfl
  | cons p places ih =>
      cases p with
      | none =>
          have more : dead (none :: places) = dead places + 1 := by simp [dead]
          rw [List.length_cons, ih, more]
          rfl
      | some x =>
          have more : dead (some x :: places) = dead places := by simp [dead]
          rw [List.length_cons, ih, more, Nat.add_right_comm]
          rfl

end Results

/-! ## From clauses to equations -/

section Compile

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}

/-- The goals of a body, if none of them calls and none branches. -/
def Body.locals? {X : Type} : Body (Atom Rel Op X) → Option (List (Local X Op))
  | .nil => some []
  | .atom (.op goal) rest => rest.locals?.map (goal :: ·)
  | _ => none

theorem Body.ofLocals_locals? {X : Type} {b : Body (Atom Rel Op X)} {goals : List (Local X Op)}
    (only : b.locals? = some goals) : ofLocals goals = b := by
  induction b generalizing goals with
  | nil => cases only; rfl
  | atom a rest ih =>
      cases a with
      | call rel args => cases only
      | op goal =>
          obtain ⟨goals', only', rfl⟩ := Option.map_eq_some_iff.mp only
          rw [ofLocals, ih only']
  | _ => cases only

/-- Code, and what follows it. If nothing follows, it is the last thing done, and a call in it is a
last call. -/
def Code.before {k : ℕ} (expected : L.Tmpl k) (first : Code L Rel Op k) :
    Code L Rel Op k → Code L Rel Op k
  | .ret _ => first
  | rest => .letE expected first rest

/-- **A clause body as the body of an equation of value `true`.** A condition made only of tests,
primitives and unifications is a plain branch. -/
def Body.code (T : Truth L S) {k : ℕ} : Text L Rel Op k → Code L Rel Op k
  | .nil => .ret T.tmpl
  | .fail rest => .before T.tmpl .fail (Body.code T rest)
  | .cut rest => .cut (Body.code T rest)
  | .atom (.call rel args) rest => .before T.tmpl (.call rel args) (Body.code T rest)
  | .atom (.op goal) rest => .run goal (Body.code T rest)
  | .disj l r rest => .before T.tmpl (.disj (Body.code T l) (Body.code T r)) (Body.code T rest)
  | .ifThen t y rest => .before T.tmpl (.ifThen (Body.code T t) (Body.code T y)) (Body.code T rest)
  | .ifThenElse t y n rest =>
      .before T.tmpl
        (match Body.locals? t with
          | some goals => .branch goals (Body.code T y) (Body.code T n)
          | none => .ifThenElse (Body.code T t) (Body.code T y) (Body.code T n))
        (Body.code T rest)
  | .softIfThenElse t y n rest =>
      .before T.tmpl (.softIfThenElse (Body.code T t) (Body.code T y) (Body.code T n))
        (Body.code T rest)

theorem Code.before_text {k : ℕ} (expected : L.Tmpl k) (first rest : Code L Rel Op k) :
    (Code.before expected first rest).text = first.text.append rest.text := by
  cases rest <;> simp only [Code.before, Code.text, Body.append_nil]

/-- The code of a body says what the body says. -/
theorem Body.code_text (T : Truth L S) {k : ℕ} (b : Text L Rel Op k) :
    (Body.code T b).text = b := by
  induction b with
  | nil => rfl
  | fail rest ih => simp only [Body.code, Code.before_text, Code.text, ih, Body.append]
  | cut rest ih => simp only [Body.code, Code.text, ih]
  | atom a rest ih =>
      cases a <;> simp only [Body.code, Code.before_text, Code.text, ih, Body.append]
  | disj l r rest ihLeft ihRight ih =>
      simp only [Body.code, Code.before_text, Code.text, ihLeft, ihRight, ih, Body.append]
  | ifThen t y rest ihTest ihYes ih =>
      simp only [Body.code, Code.before_text, Code.text, ihTest, ihYes, ih, Body.append]
  | ifThenElse t y n rest ihTest ihYes ihNo ih =>
      simp only [Body.code, Code.before_text, ih]
      cases only : Body.locals? t with
      | some goals =>
          simp only [Code.text, Body.ofLocals_locals? only, ihYes, ihNo, Body.append]
      | none => simp only [Code.text, ihTest, ihYes, ihNo, Body.append]
  | softIfThenElse t y n rest ihTest ihYes ihNo ih =>
      simp only [Body.code, Code.before_text, Code.text, ihTest, ihYes, ihNo, ih, Body.append]

theorem Code.before_clausal {T : Truth L S} {k : ℕ} {first rest : Code L Rel Op k}
    (runs : first.Runs) (firstClausal : first.Clausal T) (restClausal : rest.Clausal T) :
    (Code.before T.tmpl first rest).Clausal T := by
  cases rest with
  | ret v => exact firstClausal
  | _ => exact ⟨⟨rfl, runs, True.intro⟩, firstClausal, restClausal⟩

/-- The code of a body is code of value `true`. -/
theorem Body.code_clausal (T : Truth L S) {k : ℕ} (b : Text L Rel Op k) :
    (Body.code T b).Clausal T := by
  induction b with
  | nil => exact rfl
  | fail rest ih => exact Code.before_clausal (by exact True.intro) (by exact True.intro) ih
  | cut rest ih => exact ⟨True.intro, ih⟩
  | atom a rest ih =>
      cases a with
      | call rel args => exact Code.before_clausal (by exact True.intro) (by exact True.intro) ih
      | op goal => exact ⟨True.intro, ih⟩
  | disj l r rest ihLeft ihRight ih =>
      exact Code.before_clausal (by exact True.intro) ⟨True.intro, ihLeft, ihRight⟩ ih
  | ifThen t y rest ihTest ihYes ih =>
      exact Code.before_clausal (by exact True.intro) ⟨True.intro, ihTest, ihYes⟩ ih
  | ifThenElse t y n rest ihTest ihYes ihNo ih =>
      simp only [Body.code]
      cases Body.locals? t with
      | some goals => exact Code.before_clausal (by exact True.intro) ⟨True.intro, ihYes, ihNo⟩ ih
      | none =>
          exact Code.before_clausal (by exact True.intro) ⟨True.intro, ihTest, ihYes, ihNo⟩ ih
  | softIfThenElse t y n rest ihTest ihYes ihNo ih =>
      exact Code.before_clausal (by exact True.intro) ⟨True.intro, ihTest, ihYes, ihNo⟩ ih

/-- **Clauses and a query as equations of value `true`.** -/
def compile (T : Truth L S) (i : Input L Store Rel Op ε (Text L Rel Op)) :
    Input L Store Rel Op ε (Code L Rel Op) where
  world := ⟨fun answers => (i.world.program answers).map fun rule =>
    (rule.1, rule.2.map (Body.code T)), i.world.errors⟩
  query := ⟨i.query.slots, Body.code T i.query.body, i.query.frame, i.query.store⟩

/-- The equations say what the clauses say. -/
theorem compile_clauses (T : Truth L S) (i : Input L Store Rel Op ε (Text L Rel Op)) :
    (compile T i).clauses = i := by
  rcases i with ⟨⟨program, errors⟩, ⟨slots, body, frame, store⟩⟩
  simp only [Input.clauses, compile, World.clauses, Query.clauses, clausesOf, Body.code_text,
    List.map_map, Input.mk.injEq, World.mk.injEq, and_true]
  funext answers
  refine (List.map_congr_left fun rule _ => ?_).trans (List.map_id' _)
  rcases rule with ⟨rel, ⟨slots, params, body⟩⟩
  simp only [Function.comp_apply, Rule.map, Body.code_text]

theorem compile_clausal (T : Truth L S) (i : Input L Store Rel Op ε (Text L Rel Op)) :
    (compile T i).Clausal T where
  world := by
    intro answers rule member
    obtain ⟨clause, _, rfl⟩ := List.mem_map.mp member
    exact Body.code_clausal T clause.2.body
  query := Body.code_clausal T i.query.body

/-- The two ways to run clauses. -/
def evaluate [Inhabited Term] [DecidableEq Rel] (T : Truth L S) :
    Evaluator → Input L Store Rel Op ε (Text L Rel Op) → StrictRun Store ε
  | .prolog => prologRun S
  | .equations => fun i => equationRun S (compile T i)

/-- **Clauses with control run as compiled equations.** For every program, also one that its caller
changes between answers, every query, every unifier and every table of errors: to a caller who sees
the answers one after the other, the end and the error, the machine on the compiled equations is
Prolog's search on the clauses. -/
theorem clauses_with_control_admissible [Inhabited Term] [DecidableEq Rel] (T : Truth L S) :
    Evaluator.equations ∈ Applicability.available (evaluate (Rel := Rel) (ε := ε) T) (prologRun S)
      (asSequenceOrError Store ε) Set.univ := by
  intro i _
  have same := equationRun_equivalent (compile_clausal T i)
  rw [compile_clauses] at same
  exact same

end Compile

/-! ## A machine that can do less

A machine may be able to do less than Prolog's search: its unifier may decline, and it may have no
errors of its own. Such a machine looks at each step before it takes it, and leaves the first step
that it cannot take to Prolog's search, together with its whole state. -/

section Checks

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}

/-- No goal raises an error. -/
def Errors.none : Errors Term Store Rel Op ε :=
  ⟨fun _ _ _ => .none, fun _ _ _ => .none, fun _ => .none⟩

/-- The same programs, for a machine that has no errors. -/
def World.quiet {X : ℕ → Type} (W : World L Store Rel Op ε X) : World L Store Rel Op ε X :=
  ⟨W.program, fun _ => .none⟩

/-- The unifier has an answer: a store, or a clash. -/
def answered : Verdict Store → Bool
  | .declined => false
  | _ => true

theorem unify_of_answered (C : Cautious S) {a b : Term} {σ : Store}
    (able : answered (C.verdict a b σ) = true) : C.algebra.unify a b σ = S.unify a b σ := by
  cases found : C.verdict a b σ with
  | bound σ' => simp only [Cautious.algebra, found, C.bound_exact found]
  | clash => simp only [Cautious.algebra, found, C.clash_exact found]
  | declined => simp [found, answered] at able

/-- A truth value of the machine is one of Prolog's unifier. -/
def truthOf (C : Cautious S) (T' : Truth L C.algebra) : Truth L S where
  tmpl := T'.tmpl
  value := T'.value
  inst_tmpl := T'.inst_tmpl
  support_tmpl := T'.support_tmpl
  unify_self σ := by
    have self := T'.unify_self σ
    cases found : C.verdict T'.value T'.value σ with
    | bound σ' =>
        simp only [Cautious.algebra, found, Option.some.injEq] at self
        rw [C.bound_exact found, self]
    | clash => simp [Cautious.algebra, found] at self
    | declined => simp [Cautious.algebra, found] at self

/-- The code of a body depends on the unifier only through the truth value. -/
theorem code_truthOf (C : Cautious S) (T' : Truth L C.algebra) {k : ℕ} (b : Text L Rel Op k) :
    Body.code (truthOf C T') b = Body.code T' b := by
  have same : (truthOf C T').tmpl (k := k) = T'.tmpl := rfl
  induction b with
  | nil => exact congrArg Code.ret same
  | atom a rest ih => cases a <;> simp only [Body.code, same, ih]
  | _ => simp only [Body.code, *]

theorem compile_truthOf (C : Cautious S) (T' : Truth L C.algebra)
    (i : Input L Store Rel Op ε (Text L Rel Op)) : compile (truthOf C T') i = compile T' i := by
  simp only [compile, Rule.map, code_truthOf]

/-- The machine can do a goal that enters no clause: the goal raises no error, and the unifier has
an answer. -/
def Local.able (C : Cautious S) (R : Errors Term Store Rel Op ε) : Local Term Op → Store → Bool
  | .prim op args result, σ => (R.prim op args σ).isNone &&
      (match S.prim op args σ with
        | some value => answered (C.verdict result value σ)
        | none => true)
  | .test op args, σ => (R.test op args σ).isNone
  | .unify left right, σ => answered (C.verdict left right σ)

/-- The machine can do these goals, one after the other, up to the first that fails. -/
def ableAll (C : Cautious S) (R : Errors Term Store Rel Op ε) : List (Local Term Op) → Store → Bool
  | [], _ => true
  | goal :: goals, σ => goal.able C R σ &&
      (match perform C.algebra (Errors.none (Rel := Rel) (ε := ε)) goal σ with
        | .yes σ' => ableAll C R goals σ'
        | _ => true)

/-- The machine can make a call: the procedure is known, and the unifier has an answer for every
head that the call meets. -/
def callable [DecidableEq Rel] {X : ℕ → Type} (C : Cautious S) (P : Program L Rel X)
    (R : Errors Term Store Rel Op ε) (rel : Rel) (args : List Term) (σ : Store) : Bool :=
  (R.unknown rel).isNone && decide (∀ rule ∈ P, rule.1 = rel →
    HeadDecided C (instArgs L rule.2.params (S.fresh σ rule.2.slots).1) args
      (S.fresh σ rule.2.slots).2)

/-- **The check before a step**, by the code that runs next. A return, a cut, and the opening of a
disjunction or of a condition need none. -/
def Code.able [DecidableEq Rel] (C : Cautious S) (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) {k : ℕ} (frame : Fin k → Term) (σ : Store) :
    Code L Rel Op k → Bool
  | .call rel args => callable C E R rel (instArgs L args frame) σ
  | .run goal _ => (goal.map fun t => L.inst t frame).able C R σ
  | .branch goals _ _ => ableAll C R (goals.map (Local.map fun t => L.inst t frame)) σ
  | .letE _ bound _ => Code.able C E R frame σ bound
  | _ => true

theorem perform_of_able (C : Cautious S) (R : Errors Term Store Rel Op ε) (goal : Local Term Op)
    (σ : Store) (able : goal.able C R σ = true) :
    perform C.algebra (Errors.none (Rel := Rel) (ε := ε)) goal σ = perform S R goal σ := by
  cases goal with
  | prim op args result =>
      obtain ⟨quiet, able⟩ := Bool.and_eq_true_iff.mp able
      have quiet := Option.isNone_iff_eq_none.mp quiet
      simp only [perform, Errors.none, quiet, show C.algebra.prim = S.prim from rfl]
      cases found : S.prim op args σ with
      | none => rfl
      | some value =>
          rw [found] at able
          simp only [unify_of_answered C able]
  | test op args =>
      have quiet := Option.isNone_iff_eq_none.mp able
      simp only [perform, Errors.none, quiet, show C.algebra.test = S.test from rfl]
  | unify left right => simp only [perform, unify_of_answered C able]

theorem performAll_of_able (C : Cautious S) (R : Errors Term Store Rel Op ε)
    (goals : List (Local Term Op)) (σ : Store) (able : ableAll C R goals σ = true) :
    performAll C.algebra (Errors.none (Rel := Rel) (ε := ε)) goals σ = performAll S R goals σ := by
  induction goals generalizing σ with
  | nil => rfl
  | cons goal goals ih =>
      obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp able
      have same := perform_of_able C R goal σ first
      rw [same] at later
      simp only [performAll, same]
      cases did : perform S R goal σ with
      | yes σ' =>
          rw [did] at later
          exact ih σ' later
      | no => rfl
      | raise e => rfl

theorem enter_of_callable [DecidableEq Rel] {X : ℕ → Type} (C : Cautious S) (P : Program L Rel X)
    (R : Errors Term Store Rel Op ε) (rel : Rel) (args : List Term) (σ : Store)
    (able : callable C P R rel args σ = true) :
    R.unknown rel = Option.none ∧ enter L C.algebra P rel args σ = enter L S P rel args σ := by
  obtain ⟨known, decided⟩ := Bool.and_eq_true_iff.mp able
  refine ⟨Option.isNone_iff_eq_none.mp known, List.filterMap_congr fun rule member => ?_⟩
  obtain ⟨inProgram, head⟩ := List.mem_filter.mp member
  have same := unifyAll_cautious C _ _ _
    (of_decide_eq_true decided rule inProgram (by simpa using head))
  exact congrArg (Option.map _) same

variable [Inhabited Term]

theorem giveBack_cautious (C : Cautious S) (T' : Truth L C.algebra) {k : ℕ} {X : Type}
    (frame : Fin k → Term) (σ : Store) (later : List (Segment L Rel Op k X))
    (returns : List (ReturnFrame L Rel Op X))
    (laterClausal : ∀ g ∈ later, g.All (Code.HereClausal (truthOf C T')))
    (returnsClausal : ∀ r ∈ returns, r.All (Code.HereClausal (truthOf C T'))) :
    giveBack (ε := ε) L C.algebra frame σ T'.value later returns =
      giveBack L S frame σ T'.value later returns := by
  have receive : ∀ {k : ℕ} (frame : Fin k → Term) (g : Segment L Rel Op k X)
      (later : List (Segment L Rel Op k X)) (returns : List (ReturnFrame L Rel Op X)),
      g.All (Code.HereClausal (truthOf C T')) →
      g.receive (ε := ε) L C.algebra frame σ T'.value later returns =
        g.receive L S frame σ T'.value later returns := by
    intro k frame g later returns clausal
    cases g with
    | bind p rest s =>
        obtain ⟨_, ⟨same, _⟩, _⟩ := clausal
        have value : L.inst p frame = T'.value := by rw [same]; exact T'.inst_tmpl frame
        have self : S.unify T'.value T'.value σ = some σ := (truthOf C T').unify_self σ
        simp only [Segment.receive, value, T'.unify_self, self]
    | commit scope rest s => rfl
  match later, returns with
  | g :: later, returns =>
      exact receive frame g later returns (laterClausal g (List.mem_cons_self ..))
  | [], ⟨_, g, later, captured⟩ :: returns =>
      exact receive _ g later returns
        (returnsClausal _ (List.mem_cons_self ..) g (List.mem_cons_self ..))
  | [], [] => rfl

/-- **A step that passes the check is Prolog's**: with its own unifier and without errors, the
machine makes the move that it would make with Prolog's unifier and all errors. -/
theorem runCode_of_able [DecidableEq Rel] (C : Cautious S) (T' : Truth L C.algebra)
    (E : Program L Rel (Code L Rel Op)) (R : Errors Term Store Rel Op ε) {k : ℕ} {X : Type}
    (frame : Fin k → Term) (σ : Store) (returns : List (ReturnFrame L Rel Op X))
    (returnsClausal : ∀ r ∈ returns, r.All (Code.HereClausal (truthOf C T')))
    (code : Code L Rel Op k) (s : X) (later : List (Segment L Rel Op k X))
    (clausal : code.Clausal (truthOf C T'))
    (laterClausal : ∀ g ∈ later, g.All (Code.HereClausal (truthOf C T')))
    (able : code.able C E R frame σ = true) :
    runCode L C.algebra E .none frame σ returns code s later =
      runCode L S E R frame σ returns code s later := by
  induction code generalizing s later with
  | ret v =>
      obtain rfl : v = T'.tmpl := clausal
      simp only [runCode, T'.inst_tmpl]
      exact giveBack_cautious C T' frame σ later returns laterClausal returnsClausal
  | call rel args =>
      obtain ⟨known, same⟩ := enter_of_callable C E R rel (instArgs L args frame) σ able
      simp only [runCode, known, same, Errors.none]
  | run goal rest _ => simp only [runCode, perform_of_able C R _ σ able]
  | branch goals yes no _ _ => simp only [runCode, performAll_of_able C R _ σ able]
  | letE p bound rest ih _ =>
      exact ih s _ clausal.2.1 (List.forall_mem_cons.mpr ⟨⟨bound, clausal⟩, laterClausal⟩) able
  | _ => rfl

end Checks

/-! ### The machine that checks each step -/

section Checked

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [DecidableEq Rel]

/-- **The check before the machine's next step**, computed from its state. -/
def checks (C : Cautious S) (W : World L Store Rel Op ε (Code L Rel Op))
    (m : EquationState L Rel Op Store ε) : Bool :=
  match m.places with
  | some (.inr t) :: _ =>
      t.code.able C (W.program (m.found.map Prod.snd)) (W.errors (m.found.map Prod.snd)) t.frame
        t.store
  | _ => true

/-- A state of the checking machine: its own, or, once it has handed over, one of Prolog's
search. -/
abbrev CheckedState (L : TemplateLanguage Term) (Rel Op Store ε : Type) :=
  EquationState L Rel Op Store ε ⊕ PrologState Term Store Rel Op ε

variable [Inhabited Term]

/-- **One step of the checking machine.** It takes a step that passes the check with its own unifier
and without errors; the first that does not, it leaves to Prolog's search, which gets the whole
state and keeps it. -/
def checkedStep (C : Cautious S) (W : World L Store Rel Op ε (Code L Rel Op)) :
    CheckedState L Rel Op Store ε → CheckedState L Rel Op Store ε
  | .inl m =>
      if checks C W m then .inl (equationStep L C.algebra W.quiet m)
      else .inr (prologStep L S W.clauses (handOver m))
  | .inr c => .inr (prologStep L S W.clauses c)

/-- What a state of the checking machine is to Prolog's search, without names. -/
def checkedSeen : CheckedState L Rel Op Store ε → Seen (Branch (Atom Rel Op Term) Store) Store ε
  | .inl m => seen m
  | .inr c => addresses.view c

/-- The states of the checking machine. -/
def CheckedSound (T : Truth L S) : CheckedState L Rel Op Store ε → Prop
  | .inl m => Sound T m
  | .inr c => Apart c.pending

/-- The checking machine has stopped. -/
def checkedEnded : CheckedState L Rel Op Store ε → Prop
  | .inl m => m.places = []
  | .inr c => c.pending = []

/-- How many steps of Prolog's search the next step of the checking machine is. -/
def checkedSteps (C : Cautious S) (W : World L Store Rel Op ε (Code L Rel Op)) :
    CheckedState L Rel Op Store ε → ℕ
  | .inl m => if checks C W m then steps S W m else 1
  | .inr _ => 1

def checkedPotential (S : StoreAlgebra Term Store Op) (W : World L Store Rel Op ε (Code L Rel Op)) :
    CheckedState L Rel Op Store ε → ℕ
  | .inl m => potential S W m
  | .inr _ => 0

theorem equationStep_of_checks (C : Cautious S) (T' : Truth L C.algebra)
    {W : World L Store Rel Op ε (Code L Rel Op)} {m : EquationState L Rel Op Store ε}
    (sound : Sound (truthOf C T') m) (able : checks C W m = true) :
    equationStep L C.algebra W.quiet m = equationStep L S W m := by
  rcases m with ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩
  · rfl
  · rfl
  · rfl
  · have front := sound.clausal t (List.mem_cons_self ..)
    have same : equationRules L C.algebra W.quiet found Height t =
        equationRules L S W found Height t :=
      runCode_of_able C T' _ _ t.frame t.store t.returns front.returns t.code t.cutTo t.later
        front.code front.later able
    simp only [equationStep, stackStep, same]

omit [Inhabited Term] in
/-- One step of Prolog's search, without names. -/
theorem view_prologStep (W : World L Store Rel Op ε (Text L Rel Op))
    {c : PrologState Term Store Rel Op ε} (apart : Apart c.pending) :
    addresses.view (prologStep L S W c) = viewStep (prologRules L S W) (addresses.view c) ∧
      Apart (prologStep L S W c).pending :=
  (view_steps addresses_lawful (prologRules_natural W) (addresses_keep (prologRules_natural W)) 1 c
    apart).symm

/-- **The checking machine is a machine for Prolog's search.** -/
theorem checked_implement (C : Cautious S) (T' : Truth L C.algebra)
    {W : World L Store Rel Op ε (Code L Rel Op)}
    (program : W.All (Code.HereClausal (truthOf C T'))) :
    Implements (prologRules L S W.clauses) (checkedStep C W) checkedSeen
      (CheckedSound (truthOf C T')) (checkedSteps C W) (checkedPotential S W) 3 checkedEnded where
  step := by
    rintro (m | c) sound
    · cases able : checks C W m with
      | true =>
          simp only [checkedStep, able, ite_true, checkedSteps,
            equationStep_of_checks C T' sound able]
          exact (equations_implement (truthOf C T') program).step m sound
      | false =>
          simp only [checkedStep, able, Bool.false_eq_true, ite_false, checkedSteps]
          obtain ⟨same, apart⟩ := view_prologStep (S := S) W.clauses (apart_handOver sound)
          rw [view_handOver] at same
          exact ⟨same, apart⟩
    · exact view_prologStep W.clauses sound
  idle := by
    rintro (m | c) sound free
    · cases able : checks C W m with
      | true =>
          simp only [checkedSteps, able, ite_true] at free
          simp only [checkedStep, able, ite_true, equationStep_of_checks C T' sound able]
          exact (equations_implement (truthOf C T') program).idle m sound free
      | false => simp [checkedSteps, able] at free
    · simp [checkedSteps] at free
  paid := by
    rintro (m | c) sound
    · cases able : checks C W m with
      | true =>
          simp only [checkedStep, checkedSteps, able, ite_true,
            equationStep_of_checks C T' sound able]
          exact (equations_implement (truthOf C T') program).paid m sound
      | false => simp [checkedStep, able, checkedPotential]
    · simp [checkedStep, checkedPotential]
  ended_waiting := by
    rintro (m | c) ended
    · exact (equations_implement (truthOf C T') program).ended_waiting m ended
    · exact (view_waiting (N := addresses) c).mpr ended
  waiting_ended := by
    rintro (⟨found, _ | ⟨_ | a | t, below⟩, raised⟩ | c) _ none busy
    · rfl
    · simp [checkedSteps, checks, steps] at busy
    · simp [checkedSeen, seen, Seen.map, Naming.view, Stack.search, tagged, Naming.viewPending]
        at none
    · simp [checkedSeen, seen, Seen.map, Naming.view, Stack.search, tagged, Naming.viewPending]
        at none
    · exact (view_waiting (N := addresses) c).mp none

/-- What the caller of the checking machine sees. -/
def checkedRun (C : Cautious S) (i : Input L Store Rel Op ε (Code L Rel Op)) : StrictRun Store ε :=
  seenRun (fun n => checkedSeen ((checkedStep C i.world)^[n] (.inl (equationStart i.query))))
    fun n => checkedEnded ((checkedStep C i.world)^[n] (.inl (equationStart i.query)))

/-- **With the check, every query is Prolog's.** Whatever the program, also one that its caller
changes between answers, whatever the query, and whatever raises an error: a machine whose unifier
may decline and that has no errors of its own, but looks at each step before it takes it and leaves
the first it cannot take to Prolog's search, is Prolog's search to a caller who sees the answers,
the end and the error. -/
theorem checked_machine_admissible (C : Cautious S) (T' : Truth L C.algebra) :
    Evaluator.equations ∈ Applicability.available
      (fun p (i : Input L Store Rel Op ε (Text L Rel Op)) => match p with
        | .prolog => prologRun S i
        | .equations => checkedRun C (compile T' i))
      (prologRun S) (asSequenceOrError Store ε) Set.univ := by
  intro i _
  change (asSequenceOrError Store ε).Equivalent (checkedRun C (compile T' i)) (prologRun S i)
  rw [← compile_truthOf]
  have clausal := compile_clausal (truthOf C T') i
  have same := (checked_implement C T' clausal.world).equivalent
    (x := .inl (equationStart (compile (truthOf C T') i).query)) (sound_start _ clausal.query)
    (fun raised => absurd rfl raised)
  rw [prologRun_eq_runFrom]
  have start : checkedSeen (.inl (equationStart (compile (truthOf C T') i).query) :
      CheckedState L Rel Op Store ε) = addresses.view (prologStart i.query) := by
    have at_start := seen_start (Rel := Rel) (ε := ε) (compile (truthOf C T') i).query
    rw [show (compile (truthOf C T') i).query.clauses = i.query from
      congrArg Input.query (compile_clauses (truthOf C T') i)] at at_start
    exact at_start
  have world : (compile (truthOf C T') i).world.clauses = i.world :=
    congrArg Input.world (compile_clauses (truthOf C T') i)
  rw [start, world] at same
  exact same

end Checked

/-! ### When the machine never hands over -/

section NeverHandsOver

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [DecidableEq Rel]

/-- The machine could do this atomic goal itself. -/
def Atom.able (C : Cautious S) (P : Program L Rel (Text L Rel Op))
    (R : Errors Term Store Rel Op ε) : Atom Rel Op Term → Store → Bool
  | .call rel args, σ => callable C P R rel args σ
  | .op goal, σ => goal.able C R σ

/-- The atomic goal that Prolog's search does next, if it does one, is one that the machine could do
itself. -/
def nextAble (C : Cautious S) (W : World L Store Rel Op ε (Text L Rel Op))
    (v : Seen (Branch (Atom Rel Op Term) Store) Store ε) : Bool :=
  match v.waiting with
  | .inr ⟨.atom a :: _, σ⟩ :: _ => a.able C (W.program v.found) (W.errors v.found) σ
  | _ => true

theorem callable_clausesOf (C : Cautious S) (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) (rel : Rel) (args : List Term) (σ : Store) :
    callable C (clausesOf E) R rel args σ = callable C E R rel args σ := by
  simp only [callable, clausesOf, List.forall_mem_map, Rule.map]

variable {W : World L Store Rel Op ε (Text L Rel Op)} {found : List Store}

/-- Goals that enter no clause pass the check when Prolog's search does none that the machine could
not do. -/
theorem ableAll_iff (C : Cautious S) (raised : Option ε) (goals : List (Local Term Op)) (σ : Store)
    (left : List (Pending (Atom Rel Op Term) Cover))
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) :
    ableAll C (W.errors found) goals σ = true ↔ ∀ j < tried S (W.errors found) goals σ,
      nextAble C W ((viewStep (prologRules L S W))^[j]
        ⟨found, .inr ⟨(goals.map fun goal => .atom (.op goal)) ++ left, σ⟩ :: rest, raised⟩) =
          true := by
  induction goals generalizing σ with
  | nil => simp [ableAll, tried]
  | cons goal goals ih =>
      have one := viewStep_local (S := S) (rules := prologRules L S W) (found := found) rfl raised
        goal σ ((goals.map fun goal => .atom (.op goal)) ++ left) rest
      constructor
      · intro able
        obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp able
        rintro (_ | j) before
        · exact first
        · rw [perform_of_able C _ goal σ first] at later
          cases did : perform S (W.errors found) goal σ with
          | yes σ' =>
              rw [did] at one later
              rw [Function.iterate_succ_apply]
              simp only [List.map_cons, List.cons_append, one]
              exact (ih σ').mp later j (by
                simpa only [tried, did, Nat.add_lt_add_iff_right] using before)
          | no => simp [tried, did] at before
          | raise e => simp [tried, did] at before
      · intro all
        have first : goal.able C (W.errors found) σ = true := all 0 (by
          simp only [tried]
          split <;> omega)
        refine Bool.and_eq_true_iff.mpr ⟨first, ?_⟩
        rw [perform_of_able C _ goal σ first]
        cases did : perform S (W.errors found) goal σ with
        | yes σ' =>
            rw [did] at one
            refine (ih σ').mpr fun j before => ?_
            have next := all (j + 1) (by
              simpa only [tried, did, Nat.add_lt_add_iff_right] using before)
            rw [Function.iterate_succ_apply] at next
            simp only [List.map_cons, List.cons_append, one] at next
            exact next
        | no => rfl
        | raise e => rfl

variable [Inhabited Term]

/-- **A step passes the check exactly when Prolog's search, in the steps that it is, does no goal
that the machine could not do.** -/
theorem able_iff (C : Cautious S) {T : Truth L S} {W : World L Store Rel Op ε (Code L Rel Op)}
    (raised : Option ε) {k : ℕ} (frame : Fin k → Term) (σ : Store)
    (returns : List (ReturnFrame L Rel Op Cover)) (code : Code L Rel Op k) (s : Cover)
    (later : List (Segment L Rel Op k Cover)) (clausal : code.Clausal T)
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) :
    code.able C (W.program found) (W.errors found) frame σ = true ↔
      ∀ j < code.steps S (W.errors found) frame σ returns s later,
        nextAble C W.clauses ((viewStep (prologRules L S W.clauses))^[j]
          ⟨found, .inr ⟨code.goals L frame s ++ waiting L frame later returns, σ⟩ :: rest,
            raised⟩) = true := by
  have once {k : ℕ} (code : Code L Rel Op k) (frame : Fin k → Term) (s : Cover)
      (later : List (Segment L Rel Op k Cover)) (n : ℕ) (one : n = 1)
      (first : code.able C (W.program found) (W.errors found) frame σ =
        nextAble C W.clauses
          ⟨found, .inr ⟨code.goals L frame s ++ waiting L frame later returns, σ⟩ :: rest,
            raised⟩) :
      code.able C (W.program found) (W.errors found) frame σ = true ↔ ∀ j < n,
        nextAble C W.clauses ((viewStep (prologRules L S W.clauses))^[j]
          ⟨found, .inr ⟨code.goals L frame s ++ waiting L frame later returns, σ⟩ :: rest,
            raised⟩) = true := by
    subst one
    rw [first]
    exact ⟨fun able j before => by rw [Nat.lt_one_iff.mp before]; exact able,
      fun all => all 0 Nat.one_pos⟩
  induction code generalizing s later with
  | ret v =>
      refine iff_of_true rfl ?_
      match later, returns with
      | .bind p next s' :: later, returns => exact fun j before => absurd before (Nat.not_lt_zero j)
      | .commit scope next s' :: later, returns =>
          intro j before
          rw [Nat.lt_one_iff.mp before]
          rfl
      | [], ⟨_, .bind p next s', later, captured⟩ :: returns =>
          exact fun j before => absurd before (Nat.not_lt_zero j)
      | [], ⟨_, .commit scope next s', later, captured⟩ :: returns =>
          intro j before
          rw [Nat.lt_one_iff.mp before]
          rfl
      | [], [] =>
          rintro (_ | _ | j) before
          · rfl
          · rfl
          · exact absurd before (by simp [Code.steps, returnSteps])
  | call rel args =>
      exact once _ frame s later 1 rfl
        (callable_clausesOf C (W.program found) (W.errors found) rel (instArgs L args frame) σ).symm
  | run goal next _ => exact once _ frame s later 1 rfl rfl
  | branch goals yes no _ _ =>
      obtain ⟨scope, left, rest', opened⟩ : ∃ scope left rest',
          viewStep (prologRules L S W.clauses)
            ⟨found, .inr ⟨(Code.branch goals yes no).goals L frame s ++
              waiting L frame later returns, σ⟩ :: rest, raised⟩ =
          ⟨found, .inr ⟨((goals.map (Local.map fun t => L.inst t frame)).map
              fun goal => .atom (.op goal)) ++ .commit scope :: left, σ⟩ :: rest', raised⟩ := by
        refine ⟨_, _, _, Eq.trans ?_ (viewStep_opens (S := S) (R := W.errors found)
          (rules := prologRules L S W.clauses) (found := found) rfl raised
          (goals.map (Local.map fun t => L.inst t frame))
          (yes.text.map (instAtom L frame)) (no.text.map (instAtom L frame)) s σ
          (waiting L frame later returns) rest)⟩
        rw [← ofLocals_map]
        rfl
      have done := steps_performAll (S := S) (R := W.errors found)
        (rules := prologRules L S W.clauses) (found := found) rfl raised
        (goals.map (Local.map fun t => L.inst t frame)) σ (.commit scope :: left) rest'
      have tries : ableAll C (W.errors found) (goals.map (Local.map fun t => L.inst t frame)) σ =
          true ↔ ∀ j < tried S (W.errors found) (goals.map (Local.map fun t => L.inst t frame)) σ,
            nextAble C W.clauses ((viewStep (prologRules L S W.clauses))^[j]
              ⟨found, .inr ⟨((goals.map (Local.map fun t => L.inst t frame)).map
                fun goal => .atom (.op goal)) ++ .commit scope :: left, σ⟩ :: rest', raised⟩) =
                  true :=
        ableAll_iff (W := W.clauses) (found := found) C raised
          (goals.map (Local.map fun t => L.inst t frame)) σ (.commit scope :: left) rest'
      constructor
      · rintro able (_ | j) before
        · rfl
        · rw [Function.iterate_succ_apply]
          refine Eq.trans (congrArg (fun v => nextAble C W.clauses
            ((viewStep (prologRules L S W.clauses))^[j] v)) opened) ?_
          rcases Nat.lt_or_ge j (tried S (W.errors found)
            (goals.map (Local.map fun t => L.inst t frame)) σ) with inside | beyond
          · exact tries.mp able j inside
          · simp only [Code.steps, branchSteps] at before
            cases did : performAll S (W.errors found)
                (goals.map (Local.map fun t => L.inst t frame)) σ with
            | yes σ' =>
                rw [did] at before
                obtain rfl : j = tried S (W.errors found)
                  (goals.map (Local.map fun t => L.inst t frame)) σ := by
                  dsimp only at before
                  omega
                rw [done, did]
                rfl
            | no => rw [did] at before; dsimp only at before; omega
            | raise e => rw [did] at before; dsimp only at before; omega
      · intro all
        refine tries.mpr fun j before => ?_
        have next := all (j + 1) (by simp only [Code.steps, branchSteps]; omega)
        rw [Function.iterate_succ_apply] at next
        exact Eq.trans (congrArg (fun v => nextAble C W.clauses
          ((viewStep (prologRules L S W.clauses))^[j] v)) opened).symm next
  | letE p bound next ih _ =>
      have along := ih s (.bind p next s :: later) clausal.2.1
      rw [waiting_cons] at along
      simp only [Code.able, Code.steps, Code.goals_letE, List.append_assoc]
      exact along
  | _ => exact once _ frame s later 1 rfl rfl

theorem checks_iff (C : Cautious S) {T : Truth L S} {W : World L Store Rel Op ε (Code L Rel Op)}
    {m : EquationState L Rel Op Store ε} (sound : Sound T m) :
    checks C W m = true ↔ ∀ j < steps S W m,
      nextAble C W.clauses ((viewStep (prologRules L S W.clauses))^[j] (seen m)) = true := by
  rcases m with ⟨found, _ | ⟨_ | a | t, below⟩, raised⟩
  · refine iff_of_true rfl fun j before => ?_
    rw [Nat.lt_one_iff.mp before]
    rfl
  · exact iff_of_true rfl fun j before => absurd before (Nat.not_lt_zero j)
  · exact absurd (List.mem_cons_self ..) (sound.answers a)
  · have front := sound.clausal t (List.mem_cons_self ..)
    have along := able_iff (W := W) (found := found.map Prod.snd) C raised t.frame t.store
      (rename (heights.cover below.length ((tagged below).map Prod.fst)) t).returns t.code
      (heights.cover below.length ((tagged below).map Prod.fst) t.cutTo)
      (rename (heights.cover below.length ((tagged below).map Prod.fst)) t).later front.code
      ((heights.viewPending (tagged below)).map ((reading L).item Prod.snd))
    have cost : t.code.steps S (W.errors (found.map Prod.snd)) t.frame t.store
        (rename (heights.cover below.length ((tagged below).map Prod.fst)) t).returns
        (heights.cover below.length ((tagged below).map Prod.fst) t.cutTo)
        (rename (heights.cover below.length ((tagged below).map Prod.fst)) t).later =
        t.steps S (W.errors (found.map Prod.snd)) := Task.steps_rename S _ _ t
    rw [cost] at along
    exact along

/-- **When the machine never hands over**: exactly when Prolog's search, on this query, never does a
goal that the machine could not do: no procedure that is called is unknown, the unifier has an
answer for every head that a call meets and for every binding, and no test and no primitive raises
an error. A call opens all its clauses at once here, so a head counts even where the search never
comes to that clause. -/
theorem never_hands_over_iff (C : Cautious S) (T' : Truth L C.algebra)
    {i : Input L Store Rel Op ε (Code L Rel Op)} (clausal : i.Clausal (truthOf C T')) :
    (∀ n, ∃ m, (checkedStep C i.world)^[n] (.inl (equationStart i.query)) = .inl m) ↔
      ∀ k, nextAble C i.world.clauses (addresses.view (prologAt S i.clauses k)) = true := by
  have stays (n : ℕ) (safe : ∀ m < n, checks C i.world (machineAt S i m) = true) :
      (checkedStep C i.world)^[n] (.inl (equationStart i.query)) = .inl (machineAt S i n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        have next : machineAt S i (n + 1) = equationStep L S i.world (machineAt S i n) :=
          Function.iterate_succ_apply' _ n _
        rw [Function.iterate_succ_apply',
          ih fun m before => safe m (Nat.lt_succ_of_lt before), next]
        simp only [checkedStep, safe n (Nat.lt_succ_self n), ite_true]
        rw [equationStep_of_checks C T' (machine_at_a_state_of_the_search clausal n).1
          (safe n (Nat.lt_succ_self n))]
  have at_step (n j : ℕ) :
      (viewStep (prologRules L S i.world.clauses))^[j] (seen (machineAt S i n)) =
        addresses.view (prologAt S i.clauses (stepsDone S i n + j)) := by
    rw [(machine_at_a_state_of_the_search clausal n).2, view_prologAt, view_prologAt,
      Nat.add_comm (stepsDone S i n), Function.iterate_add_apply]
    rfl
  constructor
  · intro all k
    have safe : ∀ n, checks C i.world (machineAt S i n) = true := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n before =>
          by_contra fails
          obtain ⟨m, next⟩ := all (n + 1)
          rw [Function.iterate_succ_apply', stays n before] at next
          simp only [checkedStep, fails, ite_false, reduceCtorEq] at next
    obtain ⟨n, _, k', j, sum, reach, sound, inside | ⟨_, impossible⟩⟩ :=
      covers_of_potential (Stopped := fun _ => False)
        (equations_implement (truthOf C T') clausal.world).step (fun _ h => h.elim)
        (fun x good free =>
          .inr ((equations_implement (truthOf C T') clausal.world).idle x good free))
        (equations_implement (truthOf C T') clausal.world).paid k _
        (sound_start (truthOf C T') clausal.query)
    · have here := (checks_iff C sound).mp (safe n) j inside
      rw [reach, ← Function.iterate_add_apply, Nat.add_comm, sum, seen_start] at here
      rw [view_prologAt]
      exact here
    · exact impossible.elim
  · intro all n
    refine ⟨machineAt S i n, stays n fun m _ => ?_⟩
    refine (checks_iff C (machine_at_a_state_of_the_search clausal m).1).mpr fun j _ => ?_
    rw [at_step]
    exact all _

end NeverHandsOver

/-! ## Axioms -/

#print axioms control_natural
#print axioms equationRules_natural
#print axioms equationRules_nesting
#print axioms steps_branch
#print axioms runCode_simulates
#print axioms equationStep_simulates
#print axioms Implements.equivalent
#print axioms machine_at_a_state_of_the_search
#print axioms equations_hand_over
#print axioms handed_over_equivalent
#print axioms answers_of_the_search
#print axioms prolog_answers_are_delivered
#print axioms same_end
#print axioms equationRun_equivalent
#print axioms stepsDone_le
#print axioms ends_within
#print axioms equations_return_true
#print axioms keeps_exactly_the_alternatives
#print axioms length_places
#print axioms clauses_with_control_admissible
#print axioms checked_machine_admissible
#print axioms never_hands_over_iff

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
