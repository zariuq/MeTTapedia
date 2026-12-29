module

public import Mathlib.Data.Fin.VecNotation
public import Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies
public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.AlternativesOfCalls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsByReference

/-!
# Controls for calls that are functions

Named programs for `CallsAsFunctions` and the evaluator of `EvaluatorOfCalls`, over terms of first
order with atoms, whole numbers and pairs, and with the general unifier. For each of them the kernel
runs the evaluator, or Prolog's search, or both.

## Inside

* `fib_inside`, `append_inside`, `partition_inside`: one output, two outputs, a clause that is
  chosen by a test and a cut, and one that is chosen because the others do not match.
* `append_unknown`: the elements of the lists are unbound variables, and none of them is looked at.
* `both_get_it`, `not_two_values`: an equation between two unbound variables. Then one of them gets a
  value, and both have it.
* `member_inside`: `member/2` as a condition is a loop, since only its first answer counts.
  `member_walks`: it saves as many steps of the search as it walks.
* `table_with_index`: a call that may match only one fact of a table costs the same for every length
  of the table, if an index gives this fact.
* **`items_inside`**: a grammar for a list of items. At the end of the input a later clause is refuted
  by a call, which is only inspected. `partly_known_argument`: the same where an argument of this call
  is known only in part.
* **`every_query`**, `every_query_compiled`: with these terms and arithmetic, nothing is left to be
  assumed. Every program may be asked every query with evaluations, whatever the policy and the
  bound, also with all its clauses compiled.

## Just outside

Each time the first part is what a careless evaluator says, the second that the careful one
declines, and the third what Prolog's search does. The answers of the search were compared with
those of SWI-Prolog.

* `second_answer`: without a look at the later clauses the second answer is lost.
* `later_error`: a later clause raises an error. Who takes this for a failure misses it.
* `unknown_part`: who takes an unknown part for different from an atom finds no answer.
* `later_clause_changes`: a later clause is refuted by a call. What the call reads is changed before
  the search comes to the clause: a second answer is lost. So refutations may inspect only calls of
  procedures that nobody can change (`Fixed`, `q_is_not_fixed`).
* `later_clause_never_ends`: a later clause is refuted by evaluating a call that does not end. The
  evaluation hangs, and the search has had its answer long ago.
* `first_answer_too_early`: `member(X, [1, 2]), 1 < X` in a condition. If `member/2` is asked for
  its first answer, the condition fails.
* `flag_changes`: a flag decides whether a test in a later clause raises an error, and is changed
  before the search comes to it. This is what `Steady` excludes.

## The entry

Here the evaluator is careful, but the call was read in a wrong way.

* `bound_output`: an argument that is bound is taken for a place. The evaluation hangs where the
  search fails at once.
* `one_variable_twice`: one variable is taken for two places. The results cannot be bound.
* `place_in_an_input`: a variable that occurs in an input is taken for a place. The result cannot be
  bound, because of the occurs check.
* `goal_that_waits`: a goal waits for the variable. The evaluation hangs where the search fails at
  once.

## What an evaluator needs besides

* `names_are_seen`: a primitive that sees the name of a variable tells the state after an evaluation
  from the state after the call. This is what `SeesValues` excludes.
* `table_costs`: a procedure with many facts costs more than any fixed number of units for one step
  of the search, if there is no index.
* `lost_at_the_bottom`: an evaluation that declines at the bottom of a loop has done all the work of
  the loop, and would do it again at every call. This is what the account is for.

## Who can tell

* `alternatives_are_seen`: when the search comes back from a call, an alternative still waits, and
  after the evaluation of this call nothing does. Whoever asks for it sees a difference
  (`AlternativesOfCalls`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.FunctionControls

open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies (Tm Tp Op)
open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (StoreAlgebra unifyAll)
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
open Mettapedia.Logic.LP hiding Atom
open UnificationRenaming (rename)
open VariantMatching (Occurs VariantBatch)
open Search.Commitment (Demand)

/-! ## Terms, goals and programs -/

/-- Atoms and whole numbers are the constants, and there is one function symbol, for pairs. -/
abbrev terms : LPSignature.{0, 0, 0, 0} where
  constants := String ⊕ ℤ
  vars := ℕ
  relationSymbols := Unit
  relationArity _ := 0
  functionSymbols := Unit
  functionArity _ := 2

/-- A term as a tree that can be compared. -/
def tree : Term terms → Tm
  | .var x => .var x
  | .const (.inl s) => .atom s
  | .const (.inr z) => .num z
  | .app _ ts => .pair (tree (ts (0 : Fin 2))) (tree (ts (1 : Fin 2)))

/-- A template, from a tree with slots. -/
def ofTree {k : ℕ} : Tp k → HeadPattern terms (Fin k)
  | .slot i => .var i
  | .atom s => .const (.inl s)
  | .num z => .const (.inr z)
  | .pair a b => .app () ![ofTree a, ofTree b]

/-- A template as a tree with slots. -/
def toTree {k : ℕ} : HeadPattern terms (Fin k) → Tp k
  | .var i => .slot i
  | .const (.inl s) => .atom s
  | .const (.inr z) => .num z
  | .app _ ts => .pair (toTree (ts (0 : Fin 2))) (toTree (ts (1 : Fin 2)))

/-- The errors: an argument of a comparison or a sum is unbound, or is no number; a procedure has no
clause. -/
inductive Err where
  | unbound
  | notNumber
  | unknown
  deriving DecidableEq, Repr

/-- The number that a term is. -/
def number : Term terms → Option ℤ
  | .const (.inr z) => some z
  | _ => none

/-- The error that a term raises where a number is wanted. -/
def complaint : Term terms → Option Err
  | .const (.inr _) => none
  | .var _ => some .unbound
  | _ => some .notNumber

def compute : Op → List (Option ℤ) → Option ℤ
  | .add, [some a, some b] => some (a + b)
  | .sub, [some a, some b] => some (a - b)
  | _, _ => none

def compares : Op → List (Option ℤ) → Option Bool
  | .lt, [some a, some b] => some (decide (a < b))
  | _, _ => none

/-- **Sums, differences and comparisons** of whole numbers. The first argument that is no number
raises an error. -/
def arithmetic : TermGoals terms Op Err where
  value op ts := (compute op (ts.map number)).map fun z => .const (.inr z)
  holds op ts := compares op (ts.map number)
  primRaises _ ts := ts.findSome? complaint
  testRaises _ ts := ts.findSome? complaint

theorem numbers_rename (names : ℕ → ℕ) (ts : List (Term terms)) :
    (ts.map (rename names)).map number = ts.map number := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  cases t with
  | const c => cases c <;> rfl
  | _ => rfl

theorem complaints_rename (names : ℕ → ℕ) (ts : List (Term terms)) :
    (ts.map (rename names)).findSome? complaint = ts.findSome? complaint := by
  rw [List.findSome?_map]
  refine congrArg (fun f => ts.findSome? f) (funext fun t => ?_)
  cases t with
  | const c => cases c <;> rfl
  | _ => rfl

/-- **Arithmetic does not see the names of variables.** -/
theorem arithmetic_blind : arithmetic.Blind where
  value op ps names _ := by
    simp only [arithmetic, numbers_rename, Option.map_map]
    rfl
  old op ps t same x occurs := by
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp same
    exact absurd occurs Term.not_mem_freeVars_const
  holds op ps qs := by
    rintro ⟨names, -, rfl⟩
    exact congrArg (compares op) (numbers_rename names ps).symm
  primRaises op ps qs := by
    rintro ⟨names, -, rfl⟩
    exact (complaints_rename names ps).symm
  testRaises op ps qs := by
    rintro ⟨names, -, rfl⟩
    exact (complaints_rename names ps).symm

/-- The procedures of the programs below. -/
inductive Name where
  | p | q | r | loop | fib | append | partition | member
  deriving DecidableEq, Repr

abbrev Clauses := Program (headTemplates terms) Name (Text (headTemplates terms) Name Op)

/-- Goals of a clause with `k` variables. -/
abbrev G (k : ℕ) := Goal (Atom Name Op (Tp k))

local infixr:45 " ,, " => Goal.conj

section Goals

variable {k : ℕ}

def call (rel : Name) (args : List (Tp k)) : G k := .atom (.call rel args)

/-- `a = b`. -/
def same (a b : Tp k) : G k := .atom (.op (.unify a b))

/-- `a < b`. -/
def less (a b : Tp k) : G k := .atom (.op (.test .lt [a, b]))

/-- `r is a + b`. -/
def plus (a b r : Tp k) : G k := .atom (.op (.prim .add [a, b] r))

/-- `r is a - b`. -/
def minus (a b r : Tp k) : G k := .atom (.op (.prim .sub [a, b] r))

/-- `[a|b]`. -/
abbrev cons (a b : Tp k) : Tp k := .pair a b

/-- `[]`. -/
abbrev nil : Tp k := .atom "[]"

end Goals

/-- A clause with `k` variables. -/
def clause (rel : Name) (k : ℕ) (head : List (Tp k)) (body : G k := .succeed) :
    Name × Rule (headTemplates terms) (Text (headTemplates terms) Name Op) :=
  (rel, ⟨k, head.map ofTree, body.body.map (Atom.map ofTree)⟩)

/-- Calls of procedures without clauses raise an error, but for those that are dynamic. -/
def unknown (P : Clauses) (dynamic : List Name) (rel : Name) : Option Err :=
  if P.any (fun c => c.1 == rel) || dynamic.contains rel then none else some .unknown

/-! ## The evaluator on a call -/

/-- A clause of these programs. -/
abbrev Piece := Rule (headTemplates terms) (Text (headTemplates terms) Name Op)

/-- All clauses of each procedure are tried, as if there were no index. Refutations inspect the calls
of the procedures that `named` allows, `deep` of them one within another. -/
abbrev allOf (P : Clauses) (named : Name → Bool := fun _ => false) (deep : ℕ := 0) {k : ℕ} :
    ClauseIndex (headTemplates terms) Name Op k where
  now rel _ := some (rulesOf P rel)
  lasting rel _ := if named rel = true then some (rulesOf P rel) else none
  depth := deep

/-- **What the evaluator reports** for a call, whose inputs are known as `places` says, and whose
outputs are nothing there. `G` are the primitives and tests as the evaluator takes them. -/
def evaluate (h : Habits) (G : TermGoals terms Op Err) (P : Clauses) (dynamic : List Name)
    (depth : ℕ) (d : Demand) (rel : Name) {k : ℕ} (places : List (Option (Tp k)))
    (named : Name → Bool := fun _ => false) (deep : ℕ := 0) : Report (Option (List (Tp k))) :=
  ((evaluator (termInsight G (unknown P dynamic) k) h (allOf P named deep) depth).clauses true d
    (rulesOf P rel) (places.map (Option.map ofTree))).next 0 0 fun m n r =>
      .found m n (r.2.map (List.map toTree))

/-- What was found out, if anything was. -/
def finding {α : Type} : Report α → Option α
  | .found _ _ a => some a
  | _ => none

def declines {α : Type} : Report α → Bool
  | .declined _ _ => true
  | _ => false

def interrupted {α : Type} : Report α → Bool
  | .interrupted _ _ => true
  | _ => false

/-! ## Prolog's search on a query -/

/-- The stores of terms, with the unifier written so that the kernel can run it. -/
def kernelStore : StoreAlgebra (Term terms) (Subst terms × ℕ) Op where
  unify p a store := (unifyTotalStructural [(store.1.applyTerm p, store.1.applyTerm a)]).map
    fun unifier => (unifier ∘ₛ store.1, store.2)
  fresh store k := (freshVariables (σ := terms) id store.2 k, (store.1, store.2 + k))
  prim op args store := arithmetic.value op (args.map store.1.applyTerm)
  test op args store := arithmetic.holds op (args.map store.1.applyTerm)

/-- They are the stores of `termStore`. -/
theorem kernelStore_is : kernelStore = termStore (σ := terms) id arithmetic := by
  simp only [kernelStore, termStore, substitutionStore, unifyTotalStructural_eq_unifyTotal]

/-- A query with `k` variables. -/
def ask (k : ℕ) (body : G k) :
    Query (Term terms) (Subst terms × ℕ) (Text (headTemplates terms) Name Op) :=
  ⟨k, body.body.map (Atom.map ofTree), fun i => .var i.val, (Subst.id terms, k)⟩

/-- **What the caller sees of the search after `n` steps**: the answers, each as the values of the
variables of the query; whether the search has stopped; and its error. -/
def shows (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op)
    (W : World (headTemplates terms) (Subst terms × ℕ) Name Op Err
      (Text (headTemplates terms) Name Op))
    (q : Query (Term terms) (Subst terms × ℕ) (Text (headTemplates terms) Name Op)) (n : ℕ) :
    List (List Tm) × Bool × Option Err :=
  let x := prologAt S ⟨W, q⟩ n
  (x.found.map fun s => (List.finRange q.slots).map fun i => tree (s.1.applyTerm (q.frame i)),
    x.pending.isEmpty, x.raised)

/-- The world of a program that does not change. -/
abbrev fixed (P : Clauses) : World (headTemplates terms) (Subst terms × ℕ) Name Op Err
    (Text (headTemplates terms) Name Op) := termWorld P arithmetic (unknown P [])

/-! ## Programs inside -/

/-- `fib(N, F) :- N < 2, !, F = N.`
`fib(N, F) :- A is N - 1, B is N - 2, fib(A, X), fib(B, Y), F is X + Y.` -/
def fibs : Clauses :=
  [clause .fib 2 [.slot 0, .slot 1] (less (.slot 0) (.num 2) ,, .cut ,, same (.slot 1) (.slot 0)),
    clause .fib 6 [.slot 0, .slot 1] (minus (.slot 0) (.num 1) (.slot 2) ,,
      minus (.slot 0) (.num 2) (.slot 3) ,, call .fib [.slot 2, .slot 4] ,,
        call .fib [.slot 3, .slot 5] ,, plus (.slot 4) (.slot 5) (.slot 1))]

/-- `append([], L, L).  append([H|T], L, [H|R]) :- append(T, L, R).` -/
def appends : Clauses :=
  [clause .append 1 [nil, .slot 0, .slot 0],
    clause .append 4 [cons (.slot 0) (.slot 1), .slot 2, cons (.slot 0) (.slot 3)]
      (call .append [.slot 1, .slot 2, .slot 3])]

/-- `partition([], _, [], []).`
`partition([X|L], P, [X|S], B) :- X < P, !, partition(L, P, S, B).`
`partition([X|L], P, S, [X|B]) :- partition(L, P, S, B).` -/
def partitions : Clauses :=
  [clause .partition 1 [nil, .slot 0, nil, nil],
    clause .partition 5 [cons (.slot 0) (.slot 1), .slot 2, cons (.slot 0) (.slot 3), .slot 4]
      (less (.slot 0) (.slot 2) ,, .cut ,,
        call .partition [.slot 1, .slot 2, .slot 3, .slot 4]),
    clause .partition 5 [cons (.slot 0) (.slot 1), .slot 2, .slot 3, cons (.slot 0) (.slot 4)]
      (call .partition [.slot 1, .slot 2, .slot 3, .slot 4])]

/-- `member(X, [X|_]).  member(X, [_|T]) :- member(X, T).` -/
def members : Clauses :=
  [clause .member 2 [.slot 0, cons (.slot 0) (.slot 1)],
    clause .member 3 [.slot 0, cons (.slot 1) (.slot 2)] (call .member [.slot 0, .slot 2])]

/-- `fib(7, F)`: `F = 13`. -/
theorem fib_inside : finding (evaluate .careful arithmetic fibs [] 60 .only .fib (k := 0)
    [some (.num 7), none]) = some (some [.num 7, .num 13]) := by decide +kernel

/-- `append([1, 2, 3], [4, 5], X)`: `X = [1, 2, 3, 4, 5]`. -/
theorem append_inside : finding (evaluate .careful arithmetic appends [] 20 .only .append (k := 0)
    [some (cons (.num 1) (cons (.num 2) (cons (.num 3) nil))),
      some (cons (.num 4) (cons (.num 5) nil)), none]) =
    some (some [cons (.num 1) (cons (.num 2) (cons (.num 3) nil)),
      cons (.num 4) (cons (.num 5) nil),
      cons (.num 1) (cons (.num 2) (cons (.num 3) (cons (.num 4) (cons (.num 5) nil))))]) := by
  decide +kernel

/-- `append([A, B], [C|D], X)`, where nothing is known of `A`, `B`, `C` and `D`:
`X = [A, B, C|D]`. -/
theorem append_unknown : finding (evaluate .careful arithmetic appends [] 20 .only .append (k := 4)
    [some (cons (.slot 0) (cons (.slot 1) nil)), some (cons (.slot 2) (.slot 3)), none]) =
    some (some [cons (.slot 0) (cons (.slot 1) nil), cons (.slot 2) (.slot 3),
      cons (.slot 0) (cons (.slot 1) (cons (.slot 2) (.slot 3)))]) := by
  decide +kernel

/-- `partition([3, 1, 4, 1, 5], 3, S, B)`: `S = [1, 1]`, `B = [3, 4, 5]`. -/
theorem partition_inside : finding (evaluate .careful arithmetic partitions [] 40 .only .partition
    (k := 0) [some (cons (.num 3) (cons (.num 1) (cons (.num 4) (cons (.num 1) (cons (.num 5)
      nil))))), some (.num 3), none, none]) =
    some (some [cons (.num 3) (cons (.num 1) (cons (.num 4) (cons (.num 1) (cons (.num 5) nil)))),
      .num 3, cons (.num 1) (cons (.num 1) nil),
      cons (.num 3) (cons (.num 4) (cons (.num 5) nil))]) := by
  decide +kernel

/-- `p(N, A) :- ( member(N, [1, 2, 3, 2]) -> A = yes ; A = no ).` -/
def asCondition : Clauses := members ++
  [clause .p 2 [.slot 0, .slot 1] (.ifThenElse
    (call .member [.slot 0, cons (.num 1) (cons (.num 2) (cons (.num 3) (cons (.num 2) nil)))])
      (same (.slot 1) (.atom "yes")) (same (.slot 1) (.atom "no")))]

/-- `p(2, A)`: `A = yes`, although `member/2` would answer twice; `p(4, A)`: `A = no`. By itself,
`member(2, [1, 2, 3, 2])` has no only answer, and the evaluator declines. -/
theorem member_inside :
    finding (evaluate .careful arithmetic asCondition [] 40 .only .p (k := 0)
      [some (.num 2), none]) = some (some [.num 2, .atom "yes"]) ∧
    finding (evaluate .careful arithmetic asCondition [] 40 .only .p (k := 0)
      [some (.num 4), none]) = some (some [.num 4, .atom "no"]) ∧
    declines (evaluate .careful arithmetic asCondition [] 40 .only .member (k := 0)
      [some (.num 2), some (cons (.num 1) (cons (.num 2) (cons (.num 3) (cons (.num 2) nil))))]) =
        true := by
  decide +kernel

/-- The search finds the same. -/
theorem inside_in_the_search :
    shows (termStore (σ := terms) id arithmetic) (fixed fibs) (ask 1 (call .fib [.num 3, .slot 0]))
        60 = ([[.num 2]], true, none) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed appends)
        (ask 1 (call .append [cons (.num 1) nil, cons (.num 2) nil, .slot 0])) 20 =
          ([[.pair (.num 1) (.pair (.num 2) (.atom "[]"))]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-! ### Two unbound variables -/

/-- `p(A, X, Y) :- X = Y, X = A.` -/
def both : Clauses :=
  [clause .p 3 [.slot 0, .slot 1, .slot 2]
    (same (.slot 1) (.slot 2) ,, same (.slot 1) (.slot 0))]

/-- `p(A, B, X, Y) :- X = Y, X = A, Y = B.` -/
def apart : Clauses :=
  [clause .p 4 [.slot 0, .slot 1, .slot 2, .slot 3]
    (same (.slot 2) (.slot 3) ,, same (.slot 2) (.slot 0) ,, same (.slot 3) (.slot 1))]

section Unbound

/-- The values of terms. -/
abbrev inTerms := termValues (σ := terms) (name := id) Function.injective_id arithmetic

variable {Ω : Type} {D : Set Ω} {a b : Ω → Term terms}
  {R : Errors (Term terms) (Subst terms × ℕ) Name Op Err} {tries : ClausesTried Name Ω inTerms}

/-- **Two unbound variables become one, and what one of them gets the other has, too**: `p(A, X, Y)`
returns `X = A` and `Y = A`, whatever the known `A` is. -/
theorem both_get_it : Evaluates inTerms D R tries false 5 2 false
    (.clauses .only (rulesOf both .p) [some a, none, none] (some [a, a, a])) := by
  let known : Fin 3 → Option (Ω → Term terms) := ![some a, none, none]
  have enters : Enters inTerms D [some a, none, none] [ofTree (k := 3) (.slot 0),
      ofTree (.slot 1), ofTree (.slot 2)] (.of known) := by
    refine fun ω _ f => ⟨fun fits => ?_, fun meets => ?_⟩
    · exact .cons (fun x same => fits_of.mp fits 0 x same)
        (.cons (fun _ same => by cases same) (.cons (fun _ same => by cases same) .nil))
    · obtain ⟨first, -⟩ := List.forall₂_cons.mp meets
      refine fits_of.mpr fun i x same => ?_
      match i, same with
      | 0, same => exact first x same
      | 1, same => cases same
      | 2, same => cases same
  have one : Performs inTerms D R (.of known) (.unify (ofTree (.slot 1)) (ofTree (.slot 2)))
      (some ((Knowledge.of known).same 1 2 (Knowledge.free_of rfl 2))) :=
    .unify_unbound R (fun _ => rfl) (fun _ => rfl) (Knowledge.free_of rfl 2)
  have both_ : Performs inTerms D R ((Knowledge.of known).same 1 2 (Knowledge.free_of rfl 2))
      (.unify (ofTree (.slot 1)) (ofTree (.slot 0)))
      (some (.of (Function.update (Function.update known 1 (some a)) 2 (some a)))) :=
    .unify fun ω _ f => (fits_same rfl rfl).trans (and_congr_right fun fits => by
      have here : f 0 = a ω := fits_of.mp fits.1 0 a rfl
      change f 1 = a ω ↔ f 1 = f 0
      rw [here])
  have yields : Yields inTerms D (.of (Function.update (Function.update known 1 (some a)) 2 (some a)))
      [ofTree (.slot 0), ofTree (.slot 1), ofTree (.slot 2)] [a, a, a] := fun ω _ f fits => by
    have first : f 0 = a ω := fits_of.mp fits 0 a rfl
    have second : f 1 = a ω := fits_of.mp fits 1 a rfl
    have third : f 2 = a ω := fits_of.mp fits 2 a rfl
    exact List.cons_eq_cons.mpr ⟨first, List.cons_eq_cons.mpr ⟨second, List.cons_eq_cons.mpr
      ⟨third, rfl⟩⟩⟩
  exact .returnsOnly (rule := ⟨3, _, _⟩) (d' := .only) enters (.goal one (.goal both_ .done)) yields
    .noClause

/-- **So the two cannot get different values**: `p(A, B, X, Y)` fails if `A` and `B` differ. Who forgets
the equation of the two returns `X = A` and `Y = B`. -/
theorem not_two_values (differ : ∀ ω ∈ D, a ω ≠ b ω) : Evaluates inTerms D R tries false 5 3 false
    (.clauses .only (rulesOf apart .p) [some a, some b, none, none] none) := by
  let known : Fin 4 → Option (Ω → Term terms) := ![some a, some b, none, none]
  have enters : Enters inTerms D [some a, some b, none, none] [ofTree (k := 4) (.slot 0),
      ofTree (.slot 1), ofTree (.slot 2), ofTree (.slot 3)] (.of known) := by
    refine fun ω _ f => ⟨fun fits => ?_, fun meets => ?_⟩
    · exact .cons (fun x same => fits_of.mp fits 0 x same)
        (.cons (fun x same => fits_of.mp fits 1 x same)
          (.cons (fun _ same => by cases same) (.cons (fun _ same => by cases same) .nil)))
    · obtain ⟨first, rest⟩ := List.forall₂_cons.mp meets
      obtain ⟨second, -⟩ := List.forall₂_cons.mp rest
      refine fits_of.mpr fun i x same => ?_
      match i, same with
      | 0, same => exact first x same
      | 1, same => exact second x same
      | 2, same => cases same
      | 3, same => cases same
  have one : Performs inTerms D R (.of known) (.unify (ofTree (.slot 2)) (ofTree (.slot 3)))
      (some ((Knowledge.of known).same 2 3 (Knowledge.free_of rfl 3))) :=
    .unify_unbound R (fun _ => rfl) (fun _ => rfl) (Knowledge.free_of rfl 3)
  have both_ : Performs inTerms D R ((Knowledge.of known).same 2 3 (Knowledge.free_of rfl 3))
      (.unify (ofTree (.slot 2)) (ofTree (.slot 0)))
      (some (.of (Function.update (Function.update known 2 (some a)) 3 (some a)))) :=
    .unify fun ω _ f => (fits_same rfl rfl).trans (and_congr_right fun fits => by
      have here : f 0 = a ω := fits_of.mp fits.1 0 a rfl
      change f 2 = a ω ↔ f 2 = f 0
      rw [here])
  have clash : Performs inTerms D R (.of (Function.update (Function.update known 2 (some a)) 3
      (some a))) (.unify (ofTree (.slot 3)) (ofTree (.slot 1))) none :=
    .clash fun ω inside f fits same => by
      have second : f 1 = b ω := fits_of.mp fits 1 b rfl
      have last : f 3 = a ω := fits_of.mp fits 3 a rfl
      exact differ ω inside (last.symm.trans (Eq.trans same second))
  exact .nextClause (d' := .only) enters (.goal one (.goal both_ (.goalFails clash))) .noClause

end Unbound

/-- The search finds the same: `p(3, X, Y)` answers `X = 3`, `Y = 3`, and `p(1, 2, X, Y)` fails. The
evaluator of `EvaluatorOfCalls` declines here; it takes only equations with a known side. -/
theorem unbound_in_the_search :
    shows (termStore (σ := terms) id arithmetic) (fixed both)
        (ask 2 (call .p [.num 3, .slot 0, .slot 1])) 10 = ([[.num 3, .num 3]], true, none) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed apart)
        (ask 2 (call .p [.num 1, .num 2, .slot 0, .slot 1])) 10 = ([], true, none) ∧
      declines (evaluate .careful arithmetic both [] 10 .only .p (k := 0)
        [some (.num 3), none, none]) = true := by
  rw [← kernelStore_is]
  decide +kernel

/-! ## Programs just outside -/

/-- `p(a).  p(b).` -/
def two : Clauses := [clause .p 0 [.atom "a"], clause .p 0 [.atom "b"]]

/-- **A second answer is lost** without a look at the later clauses. -/
theorem second_answer :
    finding (evaluate ⟨true, true, false⟩ arithmetic two [] 10 .only .p (k := 0) [none]) =
        some (some [.atom "a"]) ∧
      declines (evaluate .careful arithmetic two [] 10 .only .p (k := 0) [none]) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed two) (ask 1 (call .p [.slot 0])) 10 =
        ([[.atom "a"], [.atom "b"]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-- `p(foo, a).  p(N, b) :- 0 < N.` -/
def raisesLater : Clauses :=
  [clause .p 0 [.atom "foo", .atom "a"], clause .p 1 [.slot 0, .atom "b"] (less (.num 0) (.slot 0))]

/-- **An error is missed** if it is taken for a failure: `p(foo, X)` answers `a`, and then the second
clause raises an error. -/
theorem later_error :
    finding (evaluate .careful { arithmetic with testRaises := fun _ _ => none } raisesLater [] 10
        .only .p (k := 0) [some (.atom "foo"), none]) = some (some [.atom "foo", .atom "a"]) ∧
      declines (evaluate .careful arithmetic raisesLater [] 10 .only .p (k := 0)
        [some (.atom "foo"), none]) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed raisesLater)
        (ask 1 (call .p [.atom "foo", .slot 0])) 10 = ([[.atom "a"]], true, some .notNumber) := by
  rw [← kernelStore_is]
  decide +kernel

/-- An evaluator that says no where it ought to decline: an unknown part is different from
everything. -/
def bold (P : Clauses) (k : ℕ) : Insight (headTemplates terms) Name Op k :=
  { termInsight arithmetic (unknown P []) k with
    matchWith := fun _ p a env =>
      match matchWith p a env with
      | none => some none
      | other => other }

/-- `p([a]).  p([b]).` -/
def twoLists : Clauses := [clause .p 0 [cons (.atom "a") nil], clause .p 0 [cons (.atom "b") nil]]

/-- **An unknown part is not different from an atom**: `p([X])` answers `X = a` and `X = b`. -/
theorem unknown_part :
    ((finding ((evaluator (bold twoLists 1) .careful (allOf twoLists) 10).clauses true .only
        (rulesOf twoLists .p) [some (ofTree (cons (.slot 0) nil))])).map fun r => r.2.isNone) =
          some true ∧
      declines (evaluate .careful arithmetic twoLists [] 10 .only .p (k := 1)
        [some (cons (.slot 0) nil)]) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed twoLists)
        (ask 1 (call .p [cons (.slot 0) nil])) 10 = ([[.atom "a"], [.atom "b"]], true, none) := by
  rw [← kernelStore_is]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- `p(1).  p(N) :- q(N), !.`, where `q/1` is dynamic, and has no clause. -/
def readsLater : Clauses :=
  [clause .p 0 [.num 1], clause .p 1 [.slot 0] (call .q [.slot 0] ,, .cut)]

/-- After the first answer there is the clause `q(1).` -/
def asserted : World (headTemplates terms) (Subst terms × ℕ) Name Op Err
    (Text (headTemplates terms) Name Op) where
  program found := if found.isEmpty then readsLater else readsLater ++ [clause .q 0 [.num 1]]
  errors _ := termErrors arithmetic (unknown readsLater [.q])

/-- **A later clause must not be refuted by a call of a procedure that may change.** Now `q(1)` fails, so
an evaluator that calls finds that `p(1)` has one answer, and so does one that only inspects the call.
But the caller adds `q(1)` after the first answer, and Prolog comes to the second clause then. If the
evaluator leaves `q/1` alone in refutations, it declines. -/
theorem later_clause_changes :
    finding (evaluate ⟨false, true, true⟩ arithmetic readsLater [.q] 10 .only .p (k := 0)
        [some (.num 1)]) = some (some [.num 1]) ∧
      finding (evaluate .careful arithmetic readsLater [.q] 10 .only .p (k := 0) [some (.num 1)]
        (named := fun _ => true) (deep := 1)) = some (some [.num 1]) ∧
      declines (evaluate .careful arithmetic readsLater [.q] 10 .only .p (k := 0) [some (.num 1)]
        (named := fun rel => rel != .q) (deep := 1)) = true ∧
      shows (termStore (σ := terms) id arithmetic) asserted (ask 0 (call .p [.num 1])) 10 =
        ([[], []], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-- Nobody may say of `q/1` that it is fixed. -/
theorem q_is_not_fixed : ¬ Fixed asserted .q := fun fixed_ => by
  have same := (fixed_ [] [(Subst.id terms, 0)] List.nil_prefix rfl).2
  have lengths := congrArg List.length same
  revert lengths
  decide +kernel

/-- `item(a, [a|S], S).  item(b, [b|S], S).  items([], S, S).
items([I|Is], S0, S) :- item(I, S0, S1), items(Is, S1, S).` The procedures are `q/3` and `p/3`. -/
def items : Clauses :=
  [clause .q 1 [.atom "a", cons (.atom "a") (.slot 0), .slot 0],
    clause .q 1 [.atom "b", cons (.atom "b") (.slot 0), .slot 0],
    clause .p 1 [nil, .slot 0, .slot 0],
    clause .p 5 [cons (.slot 0) (.slot 1), .slot 2, .slot 3]
      (call .q [.slot 0, .slot 2, .slot 4] ,, call .p [.slot 1, .slot 4, .slot 3])]

/-- **A list of items is read as a function, if refutations inspect calls.** At the end of the input the
first clause returns, and only the call `item(I, [], S1)` tells that the second one fails: no clause of
`item/3` matches it. This call has two outputs, of which nothing is known. Without inspections the
evaluator declines. -/
theorem items_inside :
    finding (evaluate .careful arithmetic items [] 20 .only .p (k := 0)
        [none, some (cons (.atom "a") (cons (.atom "b") nil)), some nil]
          (named := fun _ => true) (deep := 1)) =
        some (some [cons (.atom "a") (cons (.atom "b") nil), cons (.atom "a") (cons (.atom "b") nil),
          nil]) ∧
      declines (evaluate .careful arithmetic items [] 20 .only .p (k := 0)
        [none, some (cons (.atom "a") (cons (.atom "b") nil)), some nil]) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed items)
        (ask 1 (call .p [.slot 0, cons (.atom "a") (cons (.atom "b") nil), nil])) 40 =
          ([[.pair (.atom "a") (.pair (.atom "b") (.atom "[]"))]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-- `q(X, 1).  p(1, one).  p(1, Z) :- q([Z], 2), Z = two.` -/
def partly : Clauses :=
  [clause .q 1 [.slot 0, .num 1], clause .p 0 [.num 1, .atom "one"],
    clause .p 1 [.num 1, .slot 0]
      (call .q [cons (.slot 0) nil, .num 2] ,, same (.slot 0) (.atom "two"))]

/-- `q([a]).  p(1, one).  p(1, Z) :- q([Z]), Z = a.` -/
def partlyOpen : Clauses :=
  [clause .q 0 [cons (.atom "a") nil], clause .p 0 [.num 1, .atom "one"],
    clause .p 1 [.num 1, .slot 0]
      (call .q [cons (.slot 0) nil] ,, same (.slot 0) (.atom "a"))]

/-- **A call may be inspected although an argument is known only in part.** `q([Z], 2)` matches no
clause, whatever `Z` is. But `q([Z])` matches `q([a])`, so nothing is said of it, and the evaluator
declines: there is a second answer. -/
theorem partly_known_argument :
    finding (evaluate .careful arithmetic partly [] 10 .only .p (k := 0) [some (.num 1), none]
        (named := fun _ => true) (deep := 1)) = some (some [.num 1, .atom "one"]) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed partly)
        (ask 1 (call .p [.num 1, .slot 0])) 10 = ([[.atom "one"]], true, none) ∧
      declines (evaluate .careful arithmetic partlyOpen [] 10 .only .p (k := 0)
        [some (.num 1), none] (named := fun _ => true) (deep := 1)) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed partlyOpen)
        (ask 1 (call .p [.num 1, .slot 0])) 10 = ([[.atom "one"], [.atom "a"]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-- `loop(N) :- loop(N).` -/
def loops : Clauses := [clause .loop 1 [.slot 0] (call .loop [.slot 0])]

/-- `p(1).  p(N) :- loop(N), !.` -/
def loopsLater : Clauses := loops ++
  [clause .p 0 [.num 1], clause .p 1 [.slot 0] (call .loop [.slot 0] ,, .cut)]

/-- `member(X, [X|_]).  member(X, [_|T]) :- member(X, T).  p(X) :- member(X, [1, 2]), 1 < X.` -/
def tries : Clauses := members ++
  [clause .p 1 [.slot 0] (call .member [.slot 0, cons (.num 1) (cons (.num 2) nil)] ,,
    less (.num 1) (.slot 0))]

/-- **Only the last goal may be asked for its first answer.** `p(X)` as a condition: its first answer
is 2. An evaluator that asks `member/2` for its first answer gets 1, the comparison fails, and there
seems to be no answer. -/
theorem first_answer_too_early :
    finding (evaluate ⟨true, false, true⟩ arithmetic tries [] 20 .first .p (k := 0) [none]) =
        some none ∧
      declines (evaluate .careful arithmetic tries [] 20 .first .p (k := 0) [none]) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed tries)
        (ask 1 (.ifThenElse (call .p [.slot 0]) .succeed (same (.slot 0) (.atom "none")))) 20 =
          ([[.num 2]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-- `p(1).  p(N) :- N < 1.` -/
def testsLater : Clauses := [clause .p 0 [.num 1], clause .p 1 [.slot 0] (less (.slot 0) (.num 1))]

/-- After the first answer every comparison raises an error. -/
def flagged : World (headTemplates terms) (Subst terms × ℕ) Name Op Err
    (Text (headTemplates terms) Name Op) where
  program _ := testsLater
  errors found := { termErrors arithmetic (unknown testsLater []) with
    test := fun op args store => if found.isEmpty then arithmetic.testRaises op
      (args.map store.1.applyTerm) else some .notNumber }

/-- **What raises an error has to stay the same** until the search comes to the later clauses. The
evaluator is right about the present, and finds one answer; the search answers, and raises an error
then. -/
theorem flag_changes :
    finding (evaluate .careful arithmetic testsLater [] 10 .only .p (k := 0) [some (.num 1)]) =
        some (some [.num 1]) ∧
      shows (termStore (σ := terms) id arithmetic) flagged (ask 0 (call .p [.num 1])) 10 =
        ([[]], true, some .notNumber) ∧ ¬ Steady flagged [] := by
  rw [← kernelStore_is]
  refine ⟨by decide +kernel, by decide +kernel, fun steady => ?_⟩
  have same := congrFun (congrFun (congrFun (steady [(Subst.id terms, 0)] (List.nil_prefix)).2 .lt)
    [.const (.inr 0)]) (Subst.id terms, 0)
  cases same

/-! ## Evaluations that never end -/

section Endless

variable {α β : Type}

theorem interrupted_next {r : Report α} (stops : interrupted r = true) (m n : ℕ)
    (go : ℕ → ℕ → α → Report β) : interrupted (r.next m n go) = true := by
  cases r with
  | interrupted m' n' => rfl
  | _ => cases stops

theorem interrupted_refute {r : Report α} (stops : interrupted r = true) (m n : ℕ)
    (ok : α → Option β) : interrupted (r.refute m n ok) = true := by
  cases r with
  | interrupted m' n' => rfl
  | _ => cases stops

/-- **To evaluate `loop(A)` never ends**, however deep one goes and whatever one is careful about. -/
theorem loop_goes_on (h : Habits) {P : Clauses} (here : rulesOf P .loop = rulesOf loops .loop)
    (exists_ : (unknown P [] .loop).isNone = true) {k : ℕ} (a : HeadPattern terms (Fin k))
    (depth : ℕ) (d : Demand) :
    interrupted ((evaluator (termInsight arithmetic (unknown P []) k) h (allOf P) depth).clauses
      true d (rulesOf loops .loop) [some a]) = true := by
  induction depth using Nat.twoStepInduction generalizing d with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
      refine interrupted_next (r := evaluateBody (termInsight arithmetic (unknown P []) k) h
        (allOf P) (evaluator (termInsight arithmetic (unknown P []) k) h (allOf P) n) true d 1
          (.atom (.call .loop [(.var 0 : HeadPattern terms (Fin 1))]) .nil)
          (Function.update (fun _ => none) 0 (some a))) ?_ 1 0 _
      have known : (termInsight arithmetic (unknown P []) k).known .loop = true := exists_
      simp only [evaluateBody, known, Bool.true_eq_false, ite_true, ite_false]
      refine interrupted_next (r := (evaluator (termInsight arithmetic (unknown P []) k) h
        (allOf P) n).clauses true _ (rulesOf P .loop) [some a]) ?_ 1 1 _
      rw [here]
      exact ih _

/-- **A later clause that is refuted by evaluating a call may keep the evaluation for ever**, while the
search has its answer after a few steps, and with a cut after the call it ends. The careful evaluator
only inspects the call, down to a depth that was said before, and declines. -/
theorem later_clause_never_ends :
    (∀ depth, interrupted (evaluate ⟨false, true, true⟩ arithmetic loopsLater [] depth .only .p
        (k := 0) [some (.num 1)]) = true) ∧
      declines (evaluate .careful arithmetic loopsLater [] 10 .only .p (k := 0)
        [some (.num 1)] (named := fun _ => true) (deep := 5)) = true ∧
      shows (termStore (σ := terms) id arithmetic) (fixed loopsLater)
        (ask 0 (call .p [.num 1] ,, .cut)) 10 = ([[]], true, none) := by
  rw [← kernelStore_is]
  refine ⟨fun depth => ?_, by decide +kernel, by decide +kernel⟩
  match depth with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
      refine interrupted_next (interrupted_refute (interrupted_next (interrupted_next
        (loop_goes_on ⟨false, true, true⟩ (P := loopsLater) rfl rfl
          (.const (.inr 1) : HeadPattern terms (Fin 0)) n .first) 1 1 _) 1 0 _) 2 0 _) 0 0 _

end Endless

/-! ## Calls that are read in a wrong way -/

/-- `p(_, b) :- loop(1).` -/
def waitsFor : Clauses := loops ++ [clause .p 1 [.slot 0, .atom "b"] (call .loop [.num 1])]

/-- With the first argument 1 and a place for the result, the evaluation never ends. This is right,
since `p(1, X)` never ends either. -/
theorem waitsFor_goes_on (depth : ℕ) :
    interrupted (evaluate .careful arithmetic waitsFor [] depth .only .p (k := 0)
      [some (.num 1), none]) = true := by
  match depth with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 2 =>
      exact interrupted_next (interrupted_next (interrupted_next
        (loop_goes_on .careful (P := waitsFor) rfl rfl
          (.const (.inr 1) : HeadPattern terms (Fin 0)) n .only) 1 1 _) 1 0 _) 0 0 _

/-- **An argument that is bound is no place for a result.** `p(1, a)` fails at once. Who reads the
second argument as a place evaluates for ever. -/
theorem bound_output :
    shows (termStore (σ := terms) id arithmetic) (fixed waitsFor)
        (ask 0 (call .p [.num 1, .atom "a"])) 3 = ([], true, none) ∧
      (∀ depth, interrupted (evaluate .careful arithmetic waitsFor [] depth .only .p (k := 0)
        [some (.num 1), none]) = true) ∧
      ∀ parts : Fin 0 → Term terms,
        ¬ ReadAs (termValues (σ := terms) (name := id) Function.injective_id arithmetic)
          (Subst.id terms, 0) [.const (.inr 1), .const (.inl "a")] parts
          [some (ofTree (.num 1)), none] := by
  rw [← kernelStore_is]
  refine ⟨by decide +kernel, waitsFor_goes_on, fun parts read => ?_⟩
  obtain ⟨-, xs, shape, -⟩ :=
    (readAs_iff_firstOrder read.good read.knownArgs read.knownParts).mp read
  cases xs with
  | nil => cases shape
  | cons x xs => cases (List.cons.inj shape).1

/-- `p(a, b) :- !.  p(c, c).` -/
def shares : Clauses := [clause .p 0 [.atom "a", .atom "b"] .cut, clause .p 0 [.atom "c", .atom "c"]]

/-- **One variable is not two places.** `p(Z, Z)` answers `Z = c`. Who reads it as two places finds
the only answer `a`, `b`, and cannot bind it. -/
theorem one_variable_twice :
    shows (termStore (σ := terms) id arithmetic) (fixed shares) (ask 1 (call .p [.slot 0, .slot 0]))
        10 = ([[.atom "c"]], true, none) ∧
      finding (evaluate .careful arithmetic shares [] 10 .only .p (k := 0) [none, none]) =
        some (some [.atom "a", .atom "b"]) ∧
      (unifyAll (termStore (σ := terms) id arithmetic) [.var 0, .var 0]
        [.const (.inl "a"), .const (.inl "b")] (Subst.id terms, 1)).isNone = true ∧
      ∀ parts : Fin 0 → Term terms,
        ¬ ReadAs (termValues (σ := terms) (name := id) Function.injective_id arithmetic)
          (Subst.id terms, 1) [.var 0, .var 0] parts [none, none] := by
  rw [← kernelStore_is]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun parts read => ?_⟩
  obtain ⟨-, xs, shape, distinct, -⟩ :=
    (readAs_iff_firstOrder read.good read.knownArgs read.knownParts).mp read
  match xs, shape with
  | [x, y], shape =>
      obtain ⟨first, later⟩ := List.cons.inj shape
      obtain rfl : (0 : ℕ) = x := Term.var.inj (σ := terms) first
      obtain rfl : (0 : ℕ) = y := Term.var.inj (σ := terms) (List.cons.inj later).1
      simp at distinct

/-- `p(Y, [Y]) :- !.  p(_, c).` -/
def nests : Clauses :=
  [clause .p 1 [.slot 0, cons (.slot 0) nil] .cut, clause .p 1 [.slot 0, .atom "c"]]

/-- **A variable that occurs in an input is no place.** `p([Z], Z)` answers `Z = c`, since `Z` cannot
be `[[Z]]`. Who takes `Z` for a place finds `[[Z]]`, and cannot bind it. -/
theorem place_in_an_input :
    shows (termStore (σ := terms) id arithmetic) (fixed nests)
        (ask 1 (call .p [cons (.slot 0) nil, .slot 0])) 10 = ([[.atom "c"]], true, none) ∧
      finding (evaluate .careful arithmetic nests [] 10 .only .p (k := 1)
        [some (cons (.slot 0) nil), none]) =
          some (some [cons (.slot 0) nil, cons (cons (.slot 0) nil) nil]) ∧
      (unifyAll (termStore (σ := terms) id arithmetic) [.var 0]
        [instantiate (fun _ => .var 0) (ofTree (k := 1) (cons (cons (.slot 0) nil) nil))]
          (Subst.id terms, 1)).isNone = true := by
  rw [← kernelStore_is]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A store in which a goal waits for the variable `X₀`, as after `freeze(X₀, X₀ \== b)`: a
unification that makes it `b` fails. -/
def waitingStore : StoreAlgebra (Term terms) (Subst terms × ℕ) Op :=
  { kernelStore with
    unify := fun p a store => (kernelStore.unify p a store).filter fun store' =>
      decide (tree (store'.1.applyTerm (.var 0)) ≠ .atom "b") }

/-- **A variable for which a goal waits is no place.** With this goal `p(1, X₀)` fails at once, for
the head wakes it. The evaluation knows nothing of the goal, and never ends. -/
theorem goal_that_waits :
    shows waitingStore (fixed waitsFor) (ask 1 (call .p [.num 1, .slot 0])) 3 = ([], true, none) ∧
      ∀ depth, interrupted (evaluate .careful arithmetic waitsFor [] depth .only .p (k := 0)
        [some (.num 1), none]) = true :=
  ⟨by decide +kernel, waitsFor_goes_on⟩

/-! ## What else an evaluator needs -/

/-- A primitive that sees names: `add(V)` is the number of the variable `V`. -/
def naming : TermGoals terms Op Err where
  value op ts :=
    match op, ts with
    | .add, [.var x] => some (.const (.inr (x : ℕ)))
    | _, _ => none
  holds _ _ := none
  primRaises _ _ := none
  testRaises _ _ := none

/-- The stores of terms with this primitive. -/
def namingStore : StoreAlgebra (Term terms) (Subst terms × ℕ) Op :=
  { kernelStore with prim := fun op args store => naming.value op (args.map store.1.applyTerm) }

/-- `p(_).  r(N) :- N is add(V).` -/
def names : Clauses :=
  [clause .p 1 [.slot 0], clause .r 2 [.slot 0] (.atom (.op (.prim .add [.slot 1] (.slot 0))))]

/-- **Who sees the names of variables sees whether a call was evaluated.** `p(1)` has one answer and
binds nothing, and the evaluator finds this. After the call `r(N)` answers 3, and without it 2,
because the call has made a variable. -/
theorem names_are_seen :
    finding (evaluate .careful naming names [] 10 .only .p (k := 0) [some (.num 1)]) =
        some (some [.num 1]) ∧
      shows namingStore (termWorld names naming (unknown names []))
        (ask 1 (call .p [.num 1] ,, call .r [.slot 0])) 10 = ([[.num 3]], true, none) ∧
      shows namingStore (termWorld names naming (unknown names []))
        (ask 1 (call .r [.slot 0])) 10 = ([[.num 2]], true, none) ∧ ¬ naming.Blind := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun blind => ?_⟩
  have same := blind.value .add [.var 0] Nat.succ Nat.succ_injective.injOn
  have numbers : (some (.const (.inr 1)) : Option (Term terms)) = some (.const (.inr 0)) := same
  cases numbers

/-- `p(i, i).`, for the first `N` numbers. -/
def facts (N : ℕ) : Clauses :=
  (List.range N).map fun i : ℕ => clause .p 0 [.num (i : ℤ), .num (i : ℤ)]

/-- A clause of `facts`. -/
def factOf (i : ℕ) : Piece := ⟨0, [.const (.inr (i : ℤ)), .const (.inr (i : ℤ))], .nil⟩

theorem rulesOf_facts (N : ℕ) : rulesOf (facts N) .p = (List.range N).map factOf := by
  have all : (facts N).filter (fun rule => rule.1 == Name.p) = facts N :=
    List.filter_eq_self.mpr fun c member => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
      rfl
  rw [rulesOf, all, facts, List.map_map]
  rfl

theorem numbers_differ {i j : ℕ} (other : j ≠ i) :
    ¬ (Sum.inr (j : ℤ) : String ⊕ ℤ) = .inr (i : ℤ) :=
  fun same => other (Int.ofNat_inj.mp (Sum.inr.inj same))

/-- To see that none of some facts matches takes a unit for each of them. -/
theorem refute_facts (P : Clauses) (index : ClauseIndex (headTemplates terms) Name Op 0) (c : Bool)
    (d : Demand) (l : List ℕ) (others : ∀ i ∈ l, i ≠ 0) (j : ℕ) :
    (evaluator (termInsight arithmetic (unknown P []) 0) .careful index (l.length + 1 + j)).clauses c
      d (l.map factOf) [some (.const (.inr ((0 : ℕ) : ℤ))), none] =
        .found (l.length + 1) 0 (false, none) := by
  induction l with
  | nil =>
      rw [show ([] : List ℕ).length + 1 + j = j + 1 by simp [Nat.add_comm]]
      rfl
  | cons i l ih =>
      have later := ih fun i member => others i (List.mem_cons_of_mem _ member)
      have misses : (termInsight arithmetic (unknown P []) 0).enter
          [some (.const (.inr ((0 : ℕ) : ℤ))), none] (factOf i).params (fun _ => none) =
            some none := by
        simp only [Insight.enter, termInsight, factOf, matchWith,
          ite_eq_right (numbers_differ (others i (List.mem_cons_self ..)))]
      rw [show (i :: l).length + 1 + j = (l.length + 1 + j) + 1 by simp; omega, List.map_cons]
      change evaluateClauses (termInsight arithmetic (unknown P []) 0) .careful
        (evaluator (termInsight arithmetic (unknown P []) 0) .careful index (l.length + 1 + j)) c d
          (factOf i :: l.map factOf) _ = _
      simp only [evaluateClauses, misses, later]
      rfl

/-- **A table costs more than any pace**, if all of its facts are looked at. `p(0, X)` has one
answer in a table of `N + 1` facts. To know that it is the only one takes more than `N` units, and
saves one step of the search. -/
theorem table_costs (N : ℕ) : ∃ m > N, ∃ waits,
    (evaluator (termInsight arithmetic (unknown (facts (N + 1)) []) 0) .careful
      (allOf (facts (N + 1))) (N + 3)).clauses true .only (rulesOf (facts (N + 1)) .p)
        [some (.const (.inr ((0 : ℕ) : ℤ))), none] =
      .found m 0
        (waits, some [.const (.inr ((0 : ℕ) : ℤ)), .const (.inr ((0 : ℕ) : ℤ))]) := by
  refine ⟨1 + 1 + (N + 1), by omega, !(((List.range N).map Nat.succ).map factOf).isEmpty, ?_⟩
  rw [rulesOf_facts, List.range_succ_eq_map, List.map_cons]
  have refuted := refute_facts (facts (N + 1)) (allOf (facts (N + 1))) false .only
    ((List.range N).map Nat.succ) (fun i member => by
      obtain ⟨i', -, rfl⟩ := List.mem_map.mp member
      exact Nat.succ_ne_zero i') 1
  rw [List.length_map, List.length_range] at refuted
  change (Report.refute (1 + 1) 0 _ ((evaluator _ .careful _ (N + 2)).clauses false .only
    (((List.range N).map Nat.succ).map factOf) _)) = _
  rw [show N + 2 = N + 1 + 1 by omega, refuted]
  rfl

/-- `p(i, X)` may match the fact with `i` only. -/
theorem matching_facts (P : Clauses) (i j : ℕ) :
    (termInsight arithmetic (unknown P []) 0).mayMatch [some (.const (.inr (i : ℤ))), none]
      (factOf j) = decide (j = i) := by
  unfold Insight.mayMatch
  by_cases same : j = i
  · subst same
    simp only [Insight.enter, termInsight, factOf, matchWith, ite_true, decide_true]
  · simp only [Insight.enter, termInsight, factOf, matchWith, ite_eq_right (numbers_differ same),
      decide_eq_false same]

theorem only_one {N i : ℕ} (there : i < N) :
    (List.range N).filter (fun j => decide (j = i)) = [i] := by
  induction N with
  | zero => omega
  | succ N ih =>
      rw [List.range_succ, List.filter_append]
      by_cases last : i = N
      · subst last
        have none_ : (List.range i).filter (fun j => decide (j = i)) = [] :=
          List.filter_eq_nil_iff.mpr fun j member => by
            have := List.mem_range.mp member
            simp only [decide_eq_true_eq]
            omega
        rw [none_, List.nil_append]
        simp only [List.filter_cons, decide_true, ite_true, List.filter_nil]
      · rw [ih (by omega), List.filter_cons_of_neg (by simpa using Ne.symm last), List.filter_nil,
          List.append_nil]

/-- **With an index a table of any length costs three units**: one for the fact that may match, one
for its body, and one to see that there is no other. The index leaves out only facts that the call
does not match, and the bound is 3, however many facts there are. A search that looks at the facts in
the same way leaves nothing waiting, so the mark is not set. -/
theorem table_with_index {N i : ℕ} (there : i < N) :
    ∃ index : CallIndex (headTemplates terms) (Subst terms × ℕ) Name Op,
      index.Right (termValues (σ := terms) (name := id) Function.injective_id arithmetic)
          (fixed (facts N)) 3 ∧
        (index [] 0).now .p [some (.const (.inr (i : ℤ))), none] = some [factOf i] ∧
        (evaluator (termInsight arithmetic (unknown (facts N) []) 0) .careful (index [] 0)
          3).clauses true .only [factOf i] [some (.const (.inr (i : ℤ))), none] =
          .found 3 0 (false, some [.const (.inr (i : ℤ)), .const (.inr (i : ℤ))]) := by
  refine ⟨matchingClauses (fixed (facts N)) 3 fun _ => termInsight arithmetic
    (unknown (facts N) []), index_for_terms arithmetic_blind, ?_, ?_⟩
  · have kept : (rulesOf (facts N) .p).filter
        ((termInsight arithmetic (unknown (facts N) []) 0).mayMatch
          [some (.const (.inr (i : ℤ))), none]) = [factOf i] := by
      rw [rulesOf_facts, List.filter_map,
        show ((termInsight arithmetic (unknown (facts N) []) 0).mayMatch
          [some (.const (.inr (i : ℤ))), none] ∘ factOf) = fun j => decide (j = i) from
            funext fun j => matching_facts (facts N) i j, only_one there]
      rfl
    change (if rulesCost ((rulesOf (facts N) .p).filter _) ≤ 3 then
      some ((rulesOf (facts N) .p).filter _) else none) = _
    rw [kept]
    rfl
  · have enters : (termInsight arithmetic (unknown (facts N) []) 0).enter
        [some (.const (.inr (i : ℤ))), none] (factOf i).params (fun _ => none) =
          some (some fun _ => none) := by
      simp only [Insight.enter, termInsight, factOf, matchWith, ite_true]
    change evaluateClauses _ .careful _ true .only [factOf i] _ = _
    simp only [evaluateClauses, enters]
    rfl

/-! ## Who looks at what waits -/

/-- `p(1).  p(2) :- fail.` -/
def dead : Clauses := [clause .p 0 [.num 1], clause .p 0 [.num 2] .fail]

abbrev State := PrologState (Term terms) (Subst terms × ℕ) Name Op Err

/-- What the first branch calls next, and whether anything else waits. -/
def outlook (x : State) : Option Name × Bool :=
  (match x.pending with
    | (_, .inr ⟨.atom (.call rel _) :: _, _⟩) :: _ => some rel
    | _ => none, x.waitsIn Search.Commitment.addresses [])

/-- Every call is tried, and nothing has to be copied. -/
def everyCall : Policy State := ⟨fun _ => true, fun _ => 20, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- The state in which the search goes on if the first goal of a query is evaluated: the call is
read, the evaluator runs, and what it has found is bound. -/
def evaluated (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P : Clauses)
    (q : Query (Term terms) (Subst terms × ℕ) (Text (headTemplates terms) Name Op)) :
    Option State :=
  ((tryNext S (fun _ => termInsight arithmetic (unknown P [])) (allClauses (fixed P) 100) 1
    (tryCalls everyCall) (prologStart q)).bind (·.result)).map Prod.fst

/-- **Whoever asks whether anything waits can see that a call was evaluated.** `p(X)` has the only
answer 1. When the search comes back from this call and is about to call `q(X)`, the second clause
still waits; after the evaluation nothing does. `call_cleanup(p(X), C)` runs `C` before `q(X)` in the
one case and after it in the other. With `once(p(X))` in place of `p(X)` nothing waits in the search
either, since the commitment has taken the alternative away. -/
theorem alternatives_are_seen :
    outlook (prologAt (termStore (σ := terms) id arithmetic) ⟨fixed dead,
        ask 1 (call .p [.slot 0] ,, call .q [.slot 0])⟩ 1) = (some .q, true) ∧
      (evaluated (termStore (σ := terms) id arithmetic) dead
        (ask 1 (call .p [.slot 0] ,, call .q [.slot 0]))).map outlook = some (some .q, false) ∧
      outlook (prologAt (termStore (σ := terms) id arithmetic) ⟨fixed dead,
        ask 1 (.once (call .p [.slot 0]) ,, call .q [.slot 0])⟩ 3) = (some .q, false) := by
  rw [← kernelStore_is]
  decide +kernel

/-! ## How much is saved -/

/-- The units of work and the steps of the search that a report counts. -/
def counts {α : Type} : Report α → ℕ × ℕ
  | .found m n _ | .declined m n | .interrupted m n => (m, n)

/-- `n` ones, and then 0. -/
def onesThenZero : ℕ → Tp 0
  | 0 => cons (.num 0) nil
  | n + 1 => cons (.num 1) (onesThenZero n)

/-- `n` ones. -/
def ones : ℕ → Tp 0
  | 0 => nil
  | n + 1 => cons (.num 1) (ones n)

/-- **A walk through a list saves as many steps as the list is long.** `member/2` as a condition, with
a list of 31 elements, the last of which is the one: the evaluator needs 122 units and gets through 30
steps; the call itself is one more. So it earns what it costs to copy the list
(`Machines.CreditSimulation.Examples.walks_never_refused`). -/
theorem member_walks : counts (evaluate .careful arithmetic members [] 100 .first .member (k := 0)
    [some (.num 0), some (onesThenZero 30)]) = (122, 30) := by decide +kernel

/-- `p([]) :- foo < 1.  p([_|T]) :- p(T).` -/
def stumbles : Clauses :=
  [clause .p 0 [nil] (less (.atom "foo") (.num 1)),
    clause .p 2 [cons (.slot 0) (.slot 1)] (call .p [.slot 1])]

/-- **What is given up at the bottom is lost.** The comparison raises an error, so the evaluation
declines there, after 30 steps. The search makes these steps then; and if it tries each of its calls
again, each is given up at the same place. -/
theorem lost_at_the_bottom :
    declines (evaluate .careful arithmetic stumbles [] 200 .only .p (k := 0) [some (ones 30)]) =
        true ∧
      counts (evaluate .careful arithmetic stumbles [] 200 .only .p (k := 0) [some (ones 30)]) =
        (91, 30) ∧
      counts (evaluate .careful arithmetic stumbles [] 200 .only .p (k := 0) [some (ones 29)]) =
        (88, 29) := by
  decide +kernel

/-! ## Every program and every query -/

section Every

open Mettapedia.Machines.CreditSimulation (Tariff GoesOnFor WithAccount)
open Mettapedia.Machines.CreditSimulation.Examples (careful)

instance : Inhabited (Term terms) := ⟨.var 0⟩

/-- One unit for a step of the search, one unit into the account for it, and as many for a step that
an evaluation gets through as it may need. -/
def tariff (rate bound : ℕ) : Tariff := ⟨1, 1, rate * (bound + 1) + 1, Nat.le_add_left 1 _⟩

/-- The variables of a query with `k` variables. -/
abbrev asked (k : ℕ) : List (Term terms) := (List.finRange k).map fun i => .var i.val

/-- The index that gives all clauses which a call may match, if they cost at most `bound`. -/
abbrev matching (P : Clauses) (bound : ℕ) :
    CallIndex (headTemplates terms) (Subst terms × ℕ) Name Op :=
  matchingClauses (fixed P) bound fun _ => termInsight arithmetic (unknown P [])

/-- What Prolog's search shows of a query. -/
abbrev searchOf (P : Clauses) (k : ℕ) :=
  searchSeen (termValues (name := id) Function.injective_id arithmetic) (asked k) (fixed P)

theorem knows_asked (k : ℕ) (body : G k) : ∀ t ∈ asked k,
    (termValues (name := id) Function.injective_id arithmetic).Knows (ask k body).store t := by
  intro t member
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
  exact knows_earlier (name := id) arithmetic i.isLt _

/-- **Nothing is left to be assumed**: every program over these terms, with arithmetic, may be asked
every query with evaluations or without, whatever the policies are and whatever they learn, whatever
bound there is for the clauses that are tried for one call, and however deep refutations inspect the
calls of which procedures. -/
theorem every_query (P : Clauses) (k : ℕ) (body : G k) {N : Type} (policies : N → Policy State)
    (learn : N → WithAccount State → WithAccount State → N) (n₀ : N) (rate bound b deep : ℕ)
    (named : Name → Bool) :
    GoesOnFor
      (programEvaluating (name := id) Function.injective_id arithmetic (unknown P []) (asked k) P
        (tariff rate (bound * inspectCost bound deep)) rate (fun _ => careful)
          (fun _ => (matching P bound).inspecting named deep) policies learn)
      (searchOf P k) (tariff rate (bound * inspectCost bound deep)).factor b
        (⟨prologStart (ask k body), 0, 0, b⟩, n₀) (prologStart (ask k body)) :=
  evaluated_program arithmetic_blind
    (fun _ => inspecting_for_terms arithmetic_blind le_rfl named) Nat.one_pos
    of_decide_eq_true (Nat.lt_succ_self _) (empty_good arithmetic k)
      (fun i => knows_earlier arithmetic i.isLt _) (knows_asked k body) n₀ b

/-- Every clause of a program is compiled, and the machine does all tests, primitives and
unifications itself. -/
def everything (P : Clauses) : Plan (headTemplates terms) (Subst terms × ℕ) Name Op where
  current _ rel := (unknown P [] rel).isNone
  clauses rel _ _ := rulesOf P rel
  able _ _ _ := true

theorem everything_right (P : Clauses) : (everything P).Right (headTemplates terms)
    (termStore (σ := terms) id arithmetic) (fixed P) where
  known _ _ current := Option.isNone_iff_eq_none.mp current
  clauses _ rel _ args τ := (enter_eq _ P rel args τ).symm

/-- As `tariff`, for the machine that may have to try all clauses of the program one after the
other. -/
def tariffByReference (rate bound most : ℕ) : Tariff :=
  ⟨1, 1, rate * (bound + 1) + 1 * (2 * (most + 2)) + 1, Nat.le_add_left 1 _⟩

/-- **The same with all clauses compiled**, in frames that are shared. -/
theorem every_query_compiled (P : Clauses) (k : ℕ) (body : G k) {N : Type}
    (policies : N → Policy (ReferenceState (headTemplates terms) (Subst terms × ℕ) Name Op Err))
    (learn : N → WithAccount (ReferenceState (headTemplates terms) (Subst terms × ℕ) Name Op Err) →
      WithAccount (ReferenceState (headTemplates terms) (Subst terms × ℕ) Name Op Err) → N)
    (n₀ : N) (rate bound b : ℕ) :
    GoesOnFor
      (programByReference (name := id) Function.injective_id arithmetic (unknown P []) (asked k) P
        (everything P) max (tariffByReference rate bound P.length) rate (fun _ => careful)
          (fun _ => matching P bound) policies learn)
      (searchOf P k)
      ((tariffByReference rate bound P.length).scaled (2 * (P.length + 2))).factor b
        (⟨startByReference (ask k body), 0, 0, b⟩, n₀) (prologStart (ask k body)) :=
  compiled_and_evaluated arithmetic_blind (everything_right P)
    (fun _ _ _ => (List.length_map ..).trans_le (List.length_filter_le ..))
      (fun _ => index_for_terms arithmetic_blind) (fun _ _ _ => Nat.le_max_left ..) Nat.one_pos
        of_decide_eq_true (Nat.lt_succ_self _) (empty_good arithmetic k)
          (fun i => knows_earlier arithmetic i.isLt _) (knows_asked k body) n₀ b

end Every

end ISOProlog.ClausesWithControl.FunctionControls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.FunctionControls.fib_inside
#print axioms ISOProlog.ClausesWithControl.FunctionControls.append_unknown
#print axioms ISOProlog.ClausesWithControl.FunctionControls.inside_in_the_search
#print axioms ISOProlog.ClausesWithControl.FunctionControls.both_get_it
#print axioms ISOProlog.ClausesWithControl.FunctionControls.not_two_values
#print axioms ISOProlog.ClausesWithControl.FunctionControls.unbound_in_the_search
#print axioms ISOProlog.ClausesWithControl.FunctionControls.later_clause_changes
#print axioms ISOProlog.ClausesWithControl.FunctionControls.q_is_not_fixed
#print axioms ISOProlog.ClausesWithControl.FunctionControls.items_inside
#print axioms ISOProlog.ClausesWithControl.FunctionControls.partly_known_argument
#print axioms ISOProlog.ClausesWithControl.FunctionControls.later_clause_never_ends
#print axioms ISOProlog.ClausesWithControl.FunctionControls.first_answer_too_early
#print axioms ISOProlog.ClausesWithControl.FunctionControls.flag_changes
#print axioms ISOProlog.ClausesWithControl.FunctionControls.bound_output
#print axioms ISOProlog.ClausesWithControl.FunctionControls.one_variable_twice
#print axioms ISOProlog.ClausesWithControl.FunctionControls.goal_that_waits
#print axioms ISOProlog.ClausesWithControl.FunctionControls.names_are_seen
#print axioms ISOProlog.ClausesWithControl.FunctionControls.table_costs
#print axioms ISOProlog.ClausesWithControl.FunctionControls.table_with_index
#print axioms ISOProlog.ClausesWithControl.FunctionControls.alternatives_are_seen
#print axioms ISOProlog.ClausesWithControl.FunctionControls.every_query
#print axioms ISOProlog.ClausesWithControl.FunctionControls.every_query_compiled

end Axioms
