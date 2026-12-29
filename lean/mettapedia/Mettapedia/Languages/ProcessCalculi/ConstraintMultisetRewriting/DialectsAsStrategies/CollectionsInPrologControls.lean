module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.AlternativesOfCallsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.JoinsOfFacts

/-!
# Controls for collections of answers

`findall/3` and `aggregate_all/3` over terms of first order, beside goals that write, goals with a
cleanup and goals that change the program (`AlternativesOfCallsControls`). A collection is a call like
any other: `r(count, X, G, R)` is `aggregate_all(count, G, R)`, and `G` is a term, which becomes a goal
when the collection is opened, as with `call/1`. For each example the kernel runs the search. Its
answers were compared with those of SWI-Prolog.

## Inside

* `every_kind`: the list, the number, the sum and the greatest of the answers to one goal. The variable
  of the goal is as unbound afterwards as before.
* `first_witness`: of two answers that are equally great the first is the witness.
* `nothing_found`: without answers the list is empty, the number and the sum are 0, and there is no
  greatest: the call fails.
* `one_within_another`: a collection for each answer of another one.
* `cut_stays_inside`: a cut among the goals of a collection cuts these, and nothing else.
* `copies_are_apart`: the variables of an answer are new ones, for each answer others; one that occurs
  twice in an answer occurs twice in its copy.
* **`cleanup_inside`**, `cleanup_by_itself`, `cleanup_around`: a cleanup inside the goal of a collection
  writes its note between the same answers as when the goal is asked by itself; and a cleanup around a
  collection finds that it has left nothing.

## Just outside

* `known_beforehand`: whoever knows the result may not stop when it can no longer be right: the goal is
  searched to its end, and writes what it writes.
* **`error_now`, `error_at_the_end`**: if an answer is no number, `aggregate_all(sum(X), G, S)` raises the
  error at this answer, and `findall(X, G, L), sum_list(L, S)` when all answers have been found. What
  the goal writes shows the difference.
* `all_of_them`: `forall(G, H)` stops at the first answer to `G` for which `H` fails. So it is no fold
  over all answers to `(G, \+ H)`, and what is written shows it.

## Every program and every query

* `gatherings_see`, `requests_written`: these collections see no more of terms than their values.
* **`collections_on_credit`**: nothing is left to be assumed. Any two programs and any query with
  collections, writing goals and cleanups may be run with evaluations or without.
* **`without_the_list`**: a collection that is opened to come to the sum of a list needs no list. That it
  may stand for `findall/3` and then `sum_list/2` is shown in `FunctionsOfListsInPrologControls`.
* `facts_known`, `facts_of_p_known`: in every program, the answers to calls of facts are known when a
  collection is opened. `folded_facts`: the collectors, run over them, give what the search gives.
* `joins_counted`, `joins_summed`: for all tables of closed terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.CollectionControls

open FunctionControls
open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies (Tm Tp Op)
open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (StoreAlgebra unifyAll instArgs)
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.DestinationPassing (agree_on_built)
open Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
open Mettapedia.GSLT.Dynamics.JoinAggregation (join)
open Mettapedia.Algebra.Collections (Collector)
open Mettapedia.Algebra.Collections.FoldsOverJoins (foldJoin)
open Mettapedia.Machines.CreditSimulation (Machine GoesOnFor WithAccount)
open Mettapedia.Machines.CreditSimulation.Examples (careful)
open Mettapedia.Logic.LP hiding Atom
open UnificationRenaming (rename)
open Search.Commitment hiding rename

/-! ## Copies of terms -/

/-- The variables of a tree from the left, each as often as it occurs. -/
def occurring : Tm → List ℕ
  | .var x => [x]
  | .atom _ => []
  | .num _ => []
  | .pair a b => occurring a ++ occurring b

/-- The tree with other names for its variables. -/
abbrev renumber (f : ℕ → ℕ) (u : Tm) : Tm := u.subst fun x => .var (f x)

/-- **A copy of a term**: its variables are numbered, each by the place where it occurs first. -/
def copyOf (t : Term terms) : Tm :=
  renumber (fun x => (occurring (tree t)).idxOf x) (tree t)

/-- The term of a tree, with `f x` in the place of the variable `x`. -/
def fill (f : ℕ → Term terms) : Tm → Term terms
  | .var x => f x
  | .atom s => .const (.inl s)
  | .num z => .const (.inr z)
  | .pair a b => .app () ![fill f a, fill f b]

/-- What a number in the copy of a term stands for. -/
def original (t : Term terms) (i : ℕ) : Term terms :=
  match (occurring (tree t))[i]? with
  | some x => .var x
  | none => .const (.inr 0)

/-! ## Terms as goals -/

/-- The elements of a list. -/
def elements : Tm → List Tm
  | .pair a b => a :: elements b
  | _ => []

/-- The procedure that an atom names. -/
def nameOf (s : String) : Option Name :=
  if s = "p" then some .p else if s = "q" then some .q else if s = "r" then some .r
  else if s = "loop" then some .loop else none

/-- **The goal that a term stands for**: `[p, X]` is the call `p(X)`, `[',', G|H]` is `(G, H)`,
`[<, X, Y]` is `X < Y`, and `!` is a cut. Anything else is no goal: in its place there is a comparison
that raises an error. -/
def goalOf : Tm → Goal (Atom Name Op Tm)
  | .pair (.atom s) (.pair g h) =>
      if s = "," then .conj (goalOf g) (goalOf h)
      else if s = "<" then .atom (.op (.test .lt (g :: elements h)))
      else match nameOf s with
        | some rel => .atom (.call rel (g :: elements h))
        | none => .atom (.op (.test .lt [.atom s, .atom s]))
  | u => if u = .atom "!" then .cut else .atom (.op (.test .lt [u, .atom "no goal"]))

/-- The goals of a term, with the scope at `s`, beside any other goals. -/
def goalsOf {O : Type → Type} {S : Type} (t : Term terms) (s : S) :
    List (EitherForm (Pending (Atom Name Op (Term terms))) O S) :=
  (((goalOf (copyOf t)).body.map (Atom.map (fill (original t)))).goals s).map .inl

theorem goalsOf_rename {O : Type → Type} [Scoped O] {S T : Type} (g : S → T) (t : Term terms)
    (s : S) : (goalsOf (O := O) t s).map (Search.Commitment.rename g) = goalsOf t (g s) := by
  unfold goalsOf
  rw [← Body.map_goals g s]
  generalize Body.goals s _ = l
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (List.cons _) ih

/-! ## What the answers come to -/

/-- **The kinds of collections.** `list` is `findall/3`; `count`, `sum`, `max` and `witness` are
`aggregate_all/3`, the last with `max(X, W)`. `summed` is `findall/3`, too, but whoever opens such a
collection says that only the sum of the list is wanted. -/
inductive Kind where
  | list | count | sum | max | witness | summed
  deriving DecidableEq, Repr

/-- The name of a kind, and whether the sum of the list is the result: `total` is `findall/3` and then
`sum_list/2`, as one collection. -/
def kindOf : Tm → Option (Kind × Bool)
  | .atom s =>
      if s = "list" then some (.list, false) else if s = "count" then some (.count, false)
      else if s = "sum" then some (.sum, false) else if s = "max" then some (.max, false)
      else if s = "witness" then some (.witness, false)
      else if s = "total" then some (.summed, true) else none
  | _ => none

/-- The number that an answer is, or an error. -/
def numberIn : Tm → Except Err ℤ
  | .num z => .ok z
  | .var _ => .error .unbound
  | _ => .error .notNumber

/-- The first part of a pair. -/
def firstOf : Tm → Tm
  | .pair a _ => a
  | u => u

/-- A list of copies, no two of which have a variable in common. The variables of a copy are smaller
than the number of places where one occurs. -/
def listOf : ℕ → List Tm → Tm
  | _, [] => .atom "[]"
  | n, u :: us => .pair (renumber (n + ·) u) (listOf (n + (occurring u).length) us)

/-- The sum of the answers. -/
abbrev summing : Collector Tm Tm Err :=
  (Collector.summed numberIn (fun a b => .ok (a + b)) 0).andThen fun z => .ok (some (.num z))

/-- What answers come to: a term, or all of them. -/
inductive Gathered where
  | term (w : Tm)
  | all (us : List Tm)
  deriving DecidableEq, Repr

/-- **What is done with the answers**, for each kind. -/
def Kind.collector : Kind → Collector Tm Gathered Err
  | .list => Collector.listed.andThen fun us => .ok (some (.all us))
  | .count => Collector.counted.andThen fun n => .ok (some (.term (.num n)))
  | .sum => summing.andThen fun w => .ok (some (.term w))
  | .max => (Collector.greatest numberIn fun a b => .ok (decide (a < b))).andThen fun best =>
      .ok (some (.term (.num best.1)))
  | .witness => (Collector.greatest (fun u => numberIn (firstOf u))
      fun a b => .ok (decide (a < b))).andThen fun best => .ok (some (.term best.2))
  | .summed => Collector.listed.andThen fun us => .ok (some (.all us))

/-- One more than the greatest variable. -/
def bound : Tm → ℕ
  | .var x => x + 1
  | .atom _ => 0
  | .num _ => 0
  | .pair a b => Nat.max (bound a) (bound b)

/-- A tree as a text with `k` slots. -/
def asText (k : ℕ) : Tm → Tp k
  | .var x => if inside : x < k then .slot ⟨x, inside⟩ else .atom "?"
  | .atom s => .atom s
  | .num z => .num z
  | .pair a b => .pair (asText k a) (asText k b)

/-- A fact whose only argument is the result. -/
def factOf (w : Tm) : Piece := ⟨bound w, [ofTree (asText (bound w) w)], .nil⟩

/-- **The result is put in its place** with new variables, as if the place were the argument of a call
that meets a fact. -/
def putIn (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (place : Term terms) (w : Tm)
    (τ : Subst terms × ℕ) : Option (Subst terms × ℕ) :=
  (enterOne S [place] τ (factOf w)).map (·.store)

/-- **What a collection is asked for**: `X`, `G` and `R` of `findall(X, G, R)`; and whether `R` is the sum
of the list, and not the list. -/
structure Request where
  kind : Kind
  value : Term terms
  goal : Term terms
  place : Term terms
  total : Bool

/-- **The call `r(K, X, G, R)` asks for a collection**, if `K` is the name of a kind. No program below has
clauses for `r/4`. -/
def requestOf (τ : Subst terms × ℕ) : Atom Name Op (Term terms) → Option Request
  | .call .r [k, x, g, place] =>
      (kindOf (copyOf (τ.1.applyTerm k))).map fun kind => ⟨kind.1, x, g, place, kind.2⟩
  | _ => none

/-- What is put in the place of the result. -/
def resultOf (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (q : Request) :
    Gathered → Subst terms × ℕ → Except Err (Option (Subst terms × ℕ))
  | .term w, τ => .ok (putIn S q.place w τ)
  | .all us, τ =>
      if q.total then putResult (fun w τ => .ok (putIn S q.place w τ)) (summing.result us) τ
      else .ok (putIn S q.place (listOf 0 us) τ)

/-- **Collections beside Prolog's goals** and any others. -/
def gatherings {O : Type → Type} [Scoped O]
    (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) :
    Gatherings (Pending (Atom Name Op (Term terms))) O Request Kind Tm Gathered (Subst terms × ℕ)
      Err where
  kind := Request.kind
  collector := Kind.collector
  value q τ := copyOf (τ.1.applyTerm q.value)
  body q τ _ s := goalsOf (τ.1.applyTerm q.goal) s
  result := resultOf S
  asks
    | _, .atom a, τ => requestOf τ a
    | _, _, _ => none
  body_rename _ _ _ _ f s := goalsOf_rename f _ s
  asks_rename _ a _ := by cases a <;> rfl

/-! ## Queries -/

/-- All goals together. -/
abbrev Collected : Type → Type :=
  EitherForm (Pending (Atom Name Op (Term terms))) (Collecting Request Extra)

/-- What is shown: notes that are written, answers, and what is shown of collections. -/
abbrev AllShown := Shown ⊕ Note Kind Tm

abbrev CollectedState := Progress ℕ AllShown (Agenda Collected (Subst terms × ℕ) Height) Err

section Texts

variable {k : ℕ}

/-- The term of the goal `rel(ts)`. -/
def goal (rel : String) (ts : List (Tp k)) : Tp k := .pair (.atom rel) (ts.foldr .pair nil)

/-- The term of the goal `(g, h)`. -/
def also (g h : Tp k) : Tp k := .pair (.atom ",") (.pair g h)

/-- `r(kind, x, g, r)`, a goal of a clause or of a query. -/
def collect (kind : String) (x g r : Tp k) : G k := call .r [.atom kind, x, g, r]

/-- The same as a term, within another goal. -/
def collection (kind : String) (x g r : Tp k) : Tp k := goal "r" [.atom kind, x, g, r]

end Texts

/-- A query with `k` variables. -/
def question (k : ℕ) (g : G k) : Agenda Collected (Subst terms × ℕ) Unit :=
  ⟨(((g.body.map (Atom.map ofTree)).map
    (instAtom (headTemplates terms) fun i => .var i.val)).goals ()).map .inl, (Subst.id terms, k)⟩

/-- The state of the search after `n` steps. -/
def running (P : Clauses) (n : ℕ) (x : CollectedState) : CollectedState :=
  (askingStep heights ((extras.collecting (gatherings kernelStore)).questions.agenda _)
    (prologCollecting kernelStore (changing P P) extras .inr (gatherings kernelStore)).rules)^[n] x

/-- **What is seen of a query after `n` steps**: what is written, and for each answer the values of the
variables of the query; whether the search has ended; and its error. -/
def seenOf (P : Clauses) (n k : ℕ) (g : G k) : List (String ⊕ List Tm) × Bool × Option Err :=
  let x := running P n (fromBottom (question k g))
  ((plainly x.found).map (Sum.map id fun s => (List.range k).map fun v =>
    tree (s.1.applyTerm (.var v))), x.pending.isEmpty, x.raised)

/-! ## Programs inside -/

/-- `p(2).  p(3).  p(1).  q(2, a).  q(3, b).  q(3, c).` -/
def facts : Clauses :=
  [clause .p 0 [.num 2], clause .p 0 [.num 3], clause .p 0 [.num 1],
    clause .q 0 [.num 2, .atom "a"], clause .q 0 [.num 3, .atom "b"],
    clause .q 0 [.num 3, .atom "c"]]

/-- `r(kind, X, p(X), R)`: `X` stays unbound, and `R` is the result. -/
theorem every_kind :
    (["list", "count", "sum", "max", "total"].map fun kind =>
      seenOf facts 30 2 (collect kind (.slot 0) (goal "p" [.slot 0]) (.slot 1))) =
      [.pair (.num 2) (.pair (.num 3) (.pair (.num 1) (.atom "[]"))), .num 3, .num 6, .num 3,
        .num 6].map fun w => ([.inr [.var 0, w]], true, none) := by
  decide +kernel

/-- `aggregate_all(max(X, W), q(X, W), R)`: `R` is `max(3, b)`, here a pair. -/
theorem first_witness :
    seenOf facts 30 3 (collect "witness" (cons (.slot 0) (.slot 1))
      (goal "q" [.slot 0, .slot 1]) (.slot 2)) =
        ([.inr [.var 0, .var 1, .pair (.num 3) (.atom "b")]], true, none) := by
  decide +kernel

/-- `r(kind, X, (p(X), X < 0), R)`. -/
theorem nothing_found :
    (["list", "count", "sum", "max", "witness"].map fun kind =>
      (seenOf facts 40 2 (collect kind (.slot 0)
        (also (goal "p" [.slot 0]) (goal "<" [.slot 0, .num 0])) (.slot 1))).1) =
      [[.inr [.var 0, .atom "[]"]], [.inr [.var 0, .num 0]], [.inr [.var 0, .num 0]], [], []] := by
  decide +kernel

/-- `findall(N, (p(X), aggregate_all(count, q(X, Y), N)), L)`: `L = [1, 2, 0]`. -/
theorem one_within_another :
    (seenOf facts 80 4 (collect "list" (.slot 0) (also (goal "p" [.slot 1])
      (collection "count" (.num 0) (goal "q" [.slot 1, .slot 2]) (.slot 0))) (.slot 3))) =
        ([.inr [.var 0, .var 1, .var 2,
          .pair (.num 1) (.pair (.num 2) (.pair (.num 0) (.atom "[]")))]], true, none) := by
  decide +kernel

/-- `p(X), findall(Y, (p(Y), !), L)`: three answers, and in each `L = [2]`. -/
theorem cut_stays_inside :
    seenOf facts 60 3 (.conj (call .p [.slot 0]) (collect "list" (.slot 1)
      (also (goal "p" [.slot 1]) (.atom "!")) (.slot 2))) =
        ([2, 3, 1].map fun x => .inr [.num x, .var 1, .pair (.num 2) (.atom "[]")], true, none) := by
  decide +kernel

/-- `p(_).  p(a).` -/
def anything : Clauses := [clause .p 1 [.slot 0], clause .p 0 [.atom "a"]]

/-- `findall([X, Y|X], p(X), L)`: `L = [[A, B|A], [a, C|a]]`, and `X` and `Y` are none of these. -/
theorem copies_are_apart :
    (seenOf anything 30 3 (collect "list" (cons (.slot 0) (cons (.slot 1) (.slot 0)))
      (goal "p" [.slot 0]) (.slot 2))).1.map (Sum.map id fun vs => vs.map fun v =>
        renumber (fun x => (occurring (.pair (.var 0) (.pair (.var 1) (vs.getD 2 (.num 0))))).idxOf x)
          v) =
      [.inr [.var 0, .var 1, .pair (.pair (.var 2) (.pair (.var 3) (.var 2)))
        (.pair (.pair (.atom "a") (.pair (.var 5) (.atom "a"))) (.atom "[]"))]] := by
  decide +kernel

/-! ### Goals that ask, inside a collection and around it -/

/-- The goal and the note of `r(G, c)`. -/
def cleanupOf (τ : Subst terms × ℕ) :
    Atom Name Op (Term terms) → Option (Body (Atom Name Op (Term terms)) × String)
  | .call .r [g, .const (.inl note)] =>
      some ((goalOf (copyOf (τ.1.applyTerm g))).body.map
        (Atom.map (fill (original (τ.1.applyTerm g)))), note)
  | _ => none

/-- **The goals of `extras`, and cleanups that are called**: where a program has no procedure `r/2`, the call
`r(G, c)` is `call_cleanup(G, write(c))`. So a cleanup may stand wherever a call may, also inside the
goal of a collection. -/
def tidying : OtherGoals (Pending (Atom Name Op (Term terms))) Extra (Subst terms × ℕ) Shown Err :=
  { extras with
    stands := fun found S p e τ =>
      match p with
      | .atom a =>
          match cleanupOf τ a with
          | some c => .next ⟨[.inr (.cleanup c.1 c.2)], τ⟩
          | none => extras.stands found S (.atom a) e τ
      | p => extras.stands found S p e τ
    stands_rename := by
      intro found S T g p e τ
      cases p with
      | atom a =>
          change (match cleanupOf τ a with
            | some c => _
            | none => _) = Move.rename g (match cleanupOf τ a with
              | some c => _
              | none => _)
          cases cleanupOf τ a with
          | none => exact extras.stands_rename found g (.atom a) e τ
          | some c => rfl
      | _ => exact extras.stands_rename found g _ e τ }

/-- As `seenOf`, with these goals. -/
def seenTidying (P : Clauses) (n k : ℕ) (g : G k) : List (String ⊕ List Tm) × Bool × Option Err :=
  let x := (askingStep heights ((tidying.collecting (gatherings kernelStore)).questions.agenda _)
    (prologCollecting kernelStore (changing P P) tidying .inr (gatherings kernelStore)).rules)^[n]
      (fromBottom (question k g))
  ((plainly x.found).map (Sum.map id fun s => (List.range k).map fun v =>
    tree (s.1.applyTerm (.var v))), x.pending.isEmpty, x.raised)

/-- **`findall(X, (call_cleanup(p(X), write(c)), write(w)), L)`**. After the first two answers something
waits inside the cleanup. After the third one nothing does, and so `c` is written before `w`. That the
end of the collection waits outside, nobody inside sees. -/
theorem cleanup_inside :
    seenTidying facts 60 2 (collect "list" (.slot 0)
      (also (goal "r" [goal "p" [.slot 0], .atom "c"]) (goal "r" [.atom "w"])) (.slot 1)) =
        ([.inl "w", .inl "w", .inl "c", .inl "w",
          .inr [.var 0, .pair (.num 2) (.pair (.num 3) (.pair (.num 1) (.atom "[]")))]], true,
            none) := by
  decide +kernel

/-- The same goals asked by themselves write the same between their answers. -/
theorem cleanup_by_itself :
    seenTidying facts 60 1 (.conj (call .r [goal "p" [.slot 0], .atom "c"]) (call .r [.atom "w"])) =
      ([.inl "w", .inr [.num 2], .inl "w", .inr [.num 3], .inl "c", .inl "w", .inr [.num 1]], true,
        none) := by
  decide +kernel

/-- **`call_cleanup(findall(X, p(X), L), write(c)), write(w)`**: a collection leaves nothing waiting, so `c`
is written at once. -/
theorem cleanup_around :
    seenTidying facts 60 2 (.conj (call .r [collection "list" (.slot 0) (goal "p" [.slot 0]) (.slot 1),
      .atom "c"]) (call .r [.atom "w"])) =
        ([.inl "c", .inl "w",
          .inr [.var 0, .pair (.num 2) (.pair (.num 3) (.pair (.num 1) (.atom "[]")))]], true,
            none) := by
  decide +kernel

/-! ## Programs just outside -/

/-- `aggregate_all(count, (p(X), write(w)), 1)`: there are three answers. `w` is written for each of them,
and then the call fails. -/
theorem known_beforehand :
    seenOf facts 40 1 (collect "count" (.num 0) (also (goal "p" [.slot 0]) (goal "r" [.atom "w"]))
      (.num 1)) = ([.inl "w", .inl "w", .inl "w"], true, none) := by
  decide +kernel

/-- `p(2).  p(foo).  p(1).` -/
def odd : Clauses := [clause .p 0 [.num 2], clause .p 0 [.atom "foo"], clause .p 0 [.num 1]]

/-- `r(kind, X, (p(X), write(w)), R)`. -/
def writing (kind : String) : G 2 :=
  collect kind (.slot 0) (also (goal "p" [.slot 0]) (goal "r" [.atom "w"])) (.slot 1)

/-- **`aggregate_all/3` raises the error at the answer**: after the second one nothing is written. -/
theorem error_now :
    seenOf odd 40 2 (writing "sum") = ([.inl "w", .inl "w"], true, some .notNumber) ∧
      seenOf odd 40 2 (writing "max") = ([.inl "w", .inl "w"], true, some .notNumber) := by
  decide +kernel

/-- **`findall/3` and then `sum_list/2` raise it at the end**: the third answer is still found. And
nobody who only counts the answers or lists them finds an error. -/
theorem error_at_the_end :
    seenOf odd 40 2 (writing "total") =
        ([.inl "w", .inl "w", .inl "w"], true, some .notNumber) ∧
      seenOf odd 40 2 (writing "count") =
        ([.inl "w", .inl "w", .inl "w", .inr [.var 0, .num 3]], true, none) := by
  decide +kernel

/-- `forall((p(X), write(w)), X < 3)`, which is `\+ ((p(X), write(w)), \+ X < 3)`. -/
def forAll : G 1 :=
  .neg (.conj (.conj (call .p [.slot 0]) (call .r [.atom "w"])) (.neg (less (.slot 0) (.num 3))))

/-- `p(X), write(w), \+ X < 3`, counted: the comparison is `2 < X`, since a term stands here only for
calls, comparisons and cuts. -/
def noneOf : G 1 :=
  collect "count" (.num 0) (also (goal "p" [.slot 0]) (also (goal "r" [.atom "w"])
    (goal "<" [.num 2, .slot 0]))) (.num 0)

/-- **`forall/2` stops at the first answer that is wrong**, `p(3)`, and so `w` is written twice. If the
wrong answers are counted, all are found, and `w` is written three times. Both fail. -/
theorem all_of_them :
    seenOf facts 40 1 forAll = ([.inl "w", .inl "w"], true, none) ∧
      seenOf facts 40 1 noneOf = ([.inl "w", .inl "w", .inl "w"], true, none) := by
  decide +kernel

/-! ## Copies do not see names -/

theorem occurring_renumber (f : ℕ → ℕ) (u : Tm) :
    occurring (renumber f u) = (occurring u).map f := by
  induction u with
  | pair a b iha ihb =>
      change occurring (renumber f a) ++ occurring (renumber f b) = _
      rw [iha, ihb, occurring, List.map_append]
  | _ => rfl

theorem renumber_comp (f g : ℕ → ℕ) (u : Tm) :
    renumber g (renumber f u) = renumber (fun x => g (f x)) u := by
  induction u with
  | pair a b iha ihb => exact congrArg₂ Tm.pair iha ihb
  | _ => rfl

theorem renumber_congr {f g : ℕ → ℕ} {u : Tm} (same : ∀ x ∈ occurring u, f x = g x) :
    renumber f u = renumber g u := by
  induction u with
  | var x => exact congrArg Tm.var (same x (List.mem_singleton_self x))
  | pair a b iha ihb =>
      exact congrArg₂ Tm.pair (iha fun x member => same x (List.mem_append_left _ member))
        (ihb fun x member => same x (List.mem_append_right _ member))
  | _ => rfl

theorem tree_rename (names : ℕ → ℕ) (t : Term terms) :
    tree (rename names t) = renumber names (tree t) := by
  induction t with
  | var x => rfl
  | const c => cases c <;> rfl
  | app f ts ih => exact congrArg₂ Tm.pair (ih (0 : Fin 2)) (ih (1 : Fin 2))

theorem mem_occurring {t : Term terms} {x : ℕ} : x ∈ occurring (tree t) ↔ x ∈ t.freeVars := by
  induction t with
  | var y => exact List.mem_singleton.trans (Term.mem_freeVars_var (σ := terms)).symm
  | const c =>
      cases c <;> exact ⟨fun member => (List.not_mem_nil member).elim, fun member =>
        absurd member (Term.not_mem_freeVars_const (σ := terms))⟩
  | app f ts ih =>
      refine Iff.trans ?_ (Term.mem_freeVars_app (σ := terms)).symm
      refine List.mem_append.trans (Iff.trans ?_
        (Fin.exists_fin_two (p := fun i : Fin 2 => x ∈ (ts i).freeVars)).symm)
      exact or_congr (ih (0 : Fin 2)) (ih (1 : Fin 2))

/-- The first place of a name is the first place of its new name. -/
theorem idxOf_map {f : ℕ → ℕ} {l : List ℕ} {x : ℕ} (apart : ∀ y ∈ l, f y = f x → y = x) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
      rw [List.map_cons, List.idxOf_cons, List.idxOf_cons,
        ih fun z member => apart z (List.mem_cons_of_mem _ member)]
      by_cases same : y = x
      · subst same
        simp
      · have other : f y ≠ f x := fun equal => same (apart y (List.mem_cons_self ..) equal)
        simp [same, other]

/-- **A copy does not depend on the names of the variables.** -/
theorem copyOf_rename {names : ℕ → ℕ} {t : Term terms}
    (apart : Set.InjOn names {x | x ∈ t.freeVars}) : copyOf (rename names t) = copyOf t := by
  unfold copyOf
  rw [tree_rename, occurring_renumber, renumber_comp]
  exact renumber_congr fun x member => idxOf_map fun y inside equal =>
    apart (mem_occurring.mp inside) (mem_occurring.mp member) equal

theorem copies_blind (ps qs : List (Term terms)) (same : VariantMatching.VariantBatch ps qs) :
    ps.map copyOf = qs.map copyOf := by
  obtain ⟨names, apart, rfl⟩ := same
  rw [List.map_map]
  exact List.map_congr_left fun t member => (copyOf_rename fun x inX y inY equal =>
    apart ⟨t, member, inX⟩ ⟨t, member, inY⟩ equal).symm

/-- What is filled in is all that a filled tree mentions. -/
theorem mem_fill {f : ℕ → Term terms} {p : Tm} {x : ℕ} (occurs : x ∈ (fill f p).freeVars) :
    ∃ i, x ∈ (f i).freeVars := by
  induction p with
  | var i => exact ⟨i, occurs⟩
  | atom s => exact absurd occurs (Term.not_mem_freeVars_const (σ := terms))
  | num z => exact absurd occurs (Term.not_mem_freeVars_const (σ := terms))
  | pair a b iha ihb =>
      have either : x ∈ (fill f a).freeVars ∨ x ∈ (fill f b).freeVars :=
        (Fin.exists_fin_two (p := fun i : Fin 2 => x ∈ (![fill f a, fill f b] i).freeVars)).mp
          ((Term.mem_freeVars_app (σ := terms)).mp occurs)
      exact either.elim iha ihb

theorem applyTerm_fill (δ : Subst terms) (f : ℕ → Term terms) (p : Tm) :
    δ.applyTerm (fill f p) = fill (fun i => δ.applyTerm (f i)) p := by
  induction p with
  | pair a b iha ihb =>
      refine congrArg (Term.app (σ := terms) ()) (funext fun i => ?_)
      revert i
      exact Fin.forall_fin_two.mpr ⟨iha, ihb⟩
  | _ => rfl

/-- **A copy with its numbers filled in is the term again.** So the goal that is run is the one that was
given. -/
theorem fill_copyOf (t : Term terms) : fill (original t) (copyOf t) = t := by
  have whole : ∀ s : Term terms, (∀ x ∈ occurring (tree s), x ∈ occurring (tree t)) →
      fill (original t) (renumber (fun x => (occurring (tree t)).idxOf x) (tree s)) = s := by
    intro s
    induction s with
    | var x =>
        intro inside
        change original t ((occurring (tree t)).idxOf x) = _
        rw [original, List.getElem?_idxOf (inside x (List.mem_singleton_self x))]
    | const c =>
        intro _
        cases c <;> rfl
    | app f ts ih =>
        intro inside
        refine congrArg (Term.app (σ := terms) ()) (funext fun i => ?_)
        revert i
        exact Fin.forall_fin_two.mpr
          ⟨ih (0 : Fin 2) fun x member => inside x (List.mem_append_left _ member),
            ih (1 : Fin 2) fun x member => inside x (List.mem_append_right _ member)⟩
  exact whole t fun _ member => member

/-! ## Collections see only the values of terms -/

section Values

variable {τ τ' : Subst terms × ℕ} {pairs : Term terms → Term terms → Prop} {t t' : Term terms}

/-- In two stores that say the same, copies are the same. -/
theorem copy_same (same : values.SameValues τ τ' pairs) (paired : pairs t t') :
    copyOf (τ.1.applyTerm t) = copyOf (τ'.1.applyTerm t') :=
  (List.cons.inj (same.read_eq (read := List.map copyOf) copies_blind (.cons paired .nil))).1

/-- **And the stores say the same about all that is made of the variables of the term.** -/
theorem parts_same (same : values.SameValues τ τ' pairs) (paired : pairs t t') :
    values.SameValues τ τ' fun u u' => pairs u u' ∨ ∃ p : Tm,
      u = fill (original (τ.1.applyTerm t)) p ∧ u' = fill (original (τ'.1.applyTerm t')) p := by
  obtain ⟨names, -, renamed⟩ := same.variant (.cons paired .nil)
  have other : rename names (τ.1.applyTerm t) = τ'.1.applyTerm t' := (List.cons.inj renamed).1
  have place : ∀ i, original (τ'.1.applyTerm t') i =
      rename names (original (τ.1.applyTerm t) i) := by
    intro i
    rw [← other, original, original, tree_rename, occurring_renumber, List.getElem?_map]
    cases (occurring (tree (τ.1.applyTerm t)))[i]? <;> rfl
  have inside : ∀ (s : Term terms) (i x : ℕ), x ∈ (original s i).freeVars → x ∈ s.freeVars := by
    intro s i x occurs
    unfold original at occurs
    cases found : (occurring (tree s))[i]? with
    | none =>
        rw [found] at occurs
        exact absurd occurs (Term.not_mem_freeVars_const (σ := terms))
    | some y =>
        rw [found] at occurs
        obtain rfl : x = y := (Term.mem_freeVars_var (σ := terms)).mp occurs
        exact mem_occurring.mp (List.mem_of_getElem? found)
  have values_ : ∀ {δ δ' : Subst terms}, δ.Absorbs τ.1 → δ'.Absorbs τ'.1 →
      δ.applyTerm t = δ'.applyTerm t' → ∀ p : Tm,
        δ.applyTerm (fill (original (τ.1.applyTerm t)) p) =
          δ'.applyTerm (fill (original (τ'.1.applyTerm t')) p) := by
    intro δ δ' absorbs absorbs' equal p
    rw [applyTerm_fill, applyTerm_fill]
    refine congrArg (fill · p) (funext fun i => ?_)
    rw [place i]
    exact agree_on_built (args := [t]) (args' := [t']) absorbs absorbs' (congrArg (· :: []) equal)
      renamed fun x occurs => ⟨_, List.mem_singleton_self _, inside _ i x occurs⟩
  refine ⟨same.good, same.good', ?_, ?_, fun δ member => ?_, fun δ' member => ?_⟩
  · rintro u u' (before | ⟨p, rfl, rfl⟩)
    · exact same.known before
    · intro x occurs
      obtain ⟨i, here⟩ := mem_fill occurs
      have known : AvoidsSupply (σ := terms) id τ.2 t := same.known paired
      exact known.applyTerm id same.good.2 x (inside _ i x here)
  · rintro u u' (before | ⟨p, rfl, rfl⟩)
    · exact same.known' before
    · intro x occurs
      obtain ⟨i, here⟩ := mem_fill occurs
      have known : AvoidsSupply (σ := terms) id τ'.2 t' := same.known' paired
      exact known.applyTerm id same.good'.2 x (inside _ i x here)
  · obtain ⟨δ', there, agree⟩ := same.forth δ member
    refine ⟨δ', there, ?_⟩
    rintro u u' (before | ⟨p, rfl, rfl⟩)
    · exact agree before
    · exact values_ member there (agree paired) p
  · obtain ⟨δ, there, agree⟩ := same.back δ' member
    refine ⟨δ, there, ?_⟩
    rintro u u' (before | ⟨p, rfl, rfl⟩)
    · exact agree before
    · exact values_ there member (agree paired) p

/-- Two requests of related kinds, on paired terms. -/
structure Request.Same (Kinds : Kind → Kind → Prop) (pairs : Term terms → Term terms → Prop)
    (q q' : Request) : Prop where
  kind : Kinds q.kind q'.kind
  total : q.total = q'.total
  value : pairs q.value q'.value
  goal : pairs q.goal q'.goal
  place : pairs q.place q'.place

/-- The terms of a request. -/
def Request.terms (q : Request) : List (Term terms) := [q.value, q.goal, q.place]

theorem requests_written {Kinds : Kind → Kind → Prop} (kindly : ∀ t, Kinds t t) {q : Request} :
    Request.Same Kinds pairs q q ↔ ∀ t ∈ q.terms, pairs t t := by
  constructor
  · rintro ⟨-, -, value, goal, place⟩ t member
    simp only [Request.terms, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> assumption
  · intro all
    exact ⟨kindly _, rfl, all _ (by simp [Request.terms]), all _ (by simp [Request.terms]),
      all _ (by simp [Request.terms])⟩

/-- The same result is put into related stores, and they are related again. -/
theorem putIn_same {query : List (Term terms)} (stores : SameStores values query pairs τ τ')
    {place place' : Term terms} (same : pairs place place') (w : Tm) :
    SameOutcome (fun τ₁ τ₁' => ∃ pairs', pairs ≤ pairs' ∧ SameStores values query pairs' τ₁ τ₁')
      (.ok (putIn (termStore id arithmetic) place w τ) : Except Err (Option (Subst terms × ℕ)))
        (.ok (putIn (termStore id arithmetic) place' w τ')) := by
  have entered := enterOne_paired stores (.cons same .nil) (factOf w)
  unfold putIn
  generalize enterOne (termStore id arithmetic) [place] τ (factOf w) = one at entered ⊢
  generalize enterOne (termStore id arithmetic) [place'] τ' (factOf w) = other at entered ⊢
  cases entered with
  | none => exact .none
  | some both =>
      obtain ⟨pairs', more, stores', -⟩ := both
      exact .some ⟨pairs', more, stores'⟩

/-- **All that is assumed of collections is true of these**, for every query, and beside any other goals.
`Kinds` says which kinds are taken for one another; the same has to be done with the answers. -/
theorem gatherings_see {O : Type → Type} [Scoped O] (query : List (Term terms))
    (Same : (Term terms → Term terms → Prop) → ∀ T : Type, O T → O T → Prop)
    {Kinds : Kind → Kind → Prop} (alike : ∀ {t t' : Kind}, Kinds t t' → t.collector = t'.collector)
    (kindly : ∀ t, Kinds t t) :
    SeesNoMore (gatherings (termStore id arithmetic)) (SameStores values query)
      (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) Same (Request.Same Kinds) Kinds where
  later more _ _ same :=
    ⟨same.kind, same.total, more _ _ same.value, more _ _ same.goal, more _ _ same.place⟩
  kind same := same.kind
  collector := alike
  value stores same := copy_same stores.values same.value
  body := by
    intro pairs q q' τ τ' stores same
    refine ⟨_, fun _ _ => .inl, ⟨parts_same stores.values same.goal, fun t member =>
      .inl (stores.asked t member)⟩, fun S s => ?_⟩
    change List.Forall₂ _ (goalsOf (τ.1.applyTerm q.goal) s) (goalsOf (τ'.1.applyTerm q'.goal) s)
    unfold goalsOf
    rw [copy_same stores.values same.goal]
    have goals := Body.Forall₂.of_map (r := Atom.Forall₂ fun u u' => pairs u u' ∨ ∃ p : Tm,
        u = fill (original (τ.1.applyTerm q.goal)) p ∧
          u' = fill (original (τ'.1.applyTerm q'.goal)) p)
      (f := Atom.map (fill (original (τ.1.applyTerm q.goal))))
      (f' := Atom.map (fill (original (τ'.1.applyTerm q'.goal))))
      (Atom.Forall₂.of_map fun p => .inr ⟨p, rfl, rfl⟩)
        (goalOf (copyOf (τ'.1.applyTerm q'.goal))).body
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      ((goals.goals s).imp fun _ _ same => same))
  result := by
    rintro pairs q q' τ τ' (w | us) stores same
    · exact putIn_same stores same.place w
    · change SameOutcome _ (if q.total then _ else _) (if q'.total then _ else _)
      rw [← same.total]
      cases q.total with
      | false => exact putIn_same stores same.place _
      | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          rcases summing.result us with e | _ | w
          · exact .error e
          · exact .none
          · exact putIn_same stores same.place w
  asks := by
    intro pairs S a a' τ τ' stores same
    cases same with
    | @atom a a' same =>
        cases same with
        | op _ => exact .none
        | @call rel args args' same =>
            cases rel with
            | r =>
                rcases same with _ | ⟨kind, _ | ⟨value, _ | ⟨goal, _ | ⟨place, _ | _⟩⟩⟩⟩ <;>
                  try exact .none
                rename_i k k' x x' g g' p p'
                change Option.Rel _ ((kindOf (copyOf (τ.1.applyTerm k))).map _)
                  ((kindOf (copyOf (τ'.1.applyTerm k'))).map _)
                rw [copy_same stores.values kind]
                cases kindOf (copyOf (τ'.1.applyTerm k')) with
                | none => exact .none
                | some kind => exact .some ⟨kindly _, rfl, value, goal, place⟩
            | _ => exact .none
    | _ => exact .none

end Values

/-! ## Every program and every query -/

/-- What somebody sees of all that is shown: the notes that are written, of an answer the values of the
query, and the notes of the collections. -/
abbrev visibleAll (query : List (Term terms)) :
    AllShown → (String ⊕ Set (List values.Value)) ⊕ Note Kind Tm := Sum.map (visible query) id

/-- **Every call may be tried**, in the way that the policy says. -/
def tryEvery (policy : Policy CollectedState) (x : CollectedState) :
    Option (Trial (headTemplates terms)) :=
  match x with
  | ⟨_, (_, .inr ⟨.inl (.atom (.call _ args)) :: _, σ⟩) :: _, _⟩ =>
      if policy.use x then
        some ⟨_, fun i => .var ((partsOf (args.map σ.1.applyTerm)).get i),
          placesOf (args.map σ.1.applyTerm), policy.depth x, policy.before x, policy.after x,
          policy.claimed x⟩
      else none
  | _ => none

/-- What is in force depends on what has been shown besides the notes of collections. -/
abbrev inForce (P Q : Clauses) :
    Present (headTemplates terms) (Subst terms × ℕ) Name Op Err AllShown :=
  (changing P Q).besides Kind Tm

/-- **Every query begins in order.** -/
theorem question_in_order (k : ℕ) (g : G k) :
    BranchInOrder values (asked k) (termsCollecting Extra.terms Request.terms) (question k g) where
  good := empty_good arithmetic k
  asked := knows_asked k g
  knows := by
    intro a inside t member
    obtain ⟨p, there, rfl⟩ := List.mem_map.mp inside
    have known : ∀ i : Fin k, values.Knows (Subst.id terms, k) (.var i.val) := fun i =>
      knows_earlier (name := id) arithmetic i.isLt _
    have same : Body.Forall₂ (Atom.Forall₂ fun t t' => t = t' ∧ values.Knows (Subst.id terms, k) t)
        ((g.body.map (Atom.map ofTree)).map
          (instAtom (headTemplates terms) fun i => (.var i.val : Term terms)))
        ((g.body.map (Atom.map ofTree)).map
          (instAtom (headTemplates terms) fun i => (.var i.val : Term terms))) :=
      .of_map (Atom.Forall₂.of_map fun p => ⟨rfl, values.knows_inst p known⟩) _
    exact (Pending.forall₂_same.mp (List.forall₂_same.mp (same.goals ()) p there) t member).2

/-- **Nothing is left to be assumed.** Take any two programs `P` and `Q`, and any query that asks for
collections, writes notes, calls goals with a cleanup, and changes the program from `P` to `Q`. It may be
run on a stack with evaluations or without, also of calls inside collections, and of calls that open
some. The same notes and answers are shown in the same order and number, each collection gets the same
answers, the end is the same, and the search with evaluations is not slower than by the factor of the
tariff and by what the account holds in the beginning. `named`, `shared` and `deep` are as in
`extras_on_credit`. -/
theorem collections_on_credit (P Q : Clauses) {query : List (Term terms)}
    {b₀ : Agenda Collected (Subst terms × ℕ) Unit}
    (start : BranchInOrder values query (termsCollecting Extra.terms Request.terms) b₀) {N : Type}
    (policies : N → Policy CollectedState)
    (learn : N → WithAccount CollectedState → WithAccount CollectedState → N) (n₀ : N)
    (rate most b : ℕ) {named : Name → Bool}
    (shared : ∀ rel, named rel = true → rulesOf P rel = rulesOf Q rel) (deep : ℕ) :
    GoesOnFor
      (stackEvaluating (termStore id arithmetic) (inForce P Q)
        (extras.collecting (gatherings (termStore id arithmetic))) (fun τ => .inl (.inr τ))
          (visibleAll query) (tariff rate (most * inspectCost most deep)) (fun _ => careful)
            (fun n => tryOnStack (termStore id arithmetic)
              (fun found k => termInsight arithmetic (unknown ((inForce P Q).program found) []) k)
                (fun found => allNow P Q most named deep (plainly found)) rate
                  (tryEvery (policies n))) learn)
      ((onStack (termStore id arithmetic) (inForce P Q)
        (extras.collecting (gatherings (termStore id arithmetic))) fun τ => .inl (.inr τ)).watch
          (shownAs (visibleAll query)))
        (tariff rate (most * inspectCost most deep)).factor b
          (⟨fromBottom b₀, 0, 0, b⟩, n₀) (fromBottom b₀) := by
  refine evaluated_with_collections (extras_see_values P Q query)
    (gatherings_see query Extra.Same (Kinds := Eq) (congrArg _) fun _ => rfl)
    (fun _ _ same => same) (fun _ => rfl) extras_written (requests_written fun _ => rfl) extras_nest
      Nat.one_pos
      of_decide_eq_true (Nat.lt_succ_self _)
        (fun inOrder planned => tryOnStack_right (fun _ _ => termInsight_right arithmetic_blind)
          (fun _ _ => (Term.var 0 : Term terms)) (fun _ _ _ => ⟨rfl, rfl⟩)
            ((allNow_agrees P Q most shared deep).besides Kind Tm)
              (fun {found j rel args K σ rest raised t} inOrder chosen => ?_) inOrder planned)
                start n₀ b
  simp only [tryEvery] at chosen
  split at chosen
  · obtain rfl := Option.some.inj chosen
    have first := inOrder.inOrder j _ (List.mem_cons_self ..)
    exact placesOf_readAs first.good fun a member =>
      first.knows (.inl (.atom (.call rel args))) (List.mem_cons_self ..) a member
  · cases chosen

/-- What the sum of all answers comes to, if they are in a list, or if each is added when it comes. -/
theorem comes_late (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) {q : Request}
    (total : q.total = true) (us : List Tm) (τ : Subst terms × ℕ) :
    putResult (resultOf S q) ((summing.late.andThen fun w => .ok (some (.term w))).result us) τ =
      resultOf S q (.all us) τ := by
  have late : ∀ state : Except Err (Except Err ℤ), state = .ok (summing.after us) →
      putResult (resultOf S q)
        (state >>= (summing.late.andThen fun w => .ok (some (.term w))).finish) τ =
          resultOf S q (.all us) τ := by
    rintro _ rfl
    change _ = if q.total = true then
      putResult (fun w τ => .ok (putIn S q.place w τ)) (summing.after us >>= summing.finish) τ else _
    rw [ite_eq_left total]
    rcases summing.after us with e | z <;> rfl
  exact late _ (Collector.after_late summing us)

/-- **How a machine may serve the requests.** If a collection is opened as `summed`, it adds the numbers
as they come, and keeps an error until the end. So it can serve only requests that want no more than
the sum. For the other kinds it does what is defined. -/
def withoutLists {O : Type → Type} [Scoped O] {ω : Type}
    (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) :
    ((gatherings (O := O) S).collections ω).Service Gathered where
  serves q := q.kind = .summed → q.total = true
  collector
    | .summed => summing.late.andThen fun w => .ok (some (.term w))
    | kind => kind.collector
  result := resultOf S
  raises := by
    rintro ⟨_ | _ | _ | _ | _ | _, _, _, _, _⟩ - us
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change Collector.errorOf (summing.late.after us) =
        Collector.errorOf ((Collector.listed (ε := Err)).after us)
      rw [Collector.after_late, Collector.after_listed]
      rfl
  comes := by
    rintro ⟨_ | _ | _ | _ | _ | _, x, g, place, total⟩ served us τ
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change putResult (resultOf S _)
        ((summing.late.andThen fun w => .ok (some (.term w))).result us) τ =
          putResult (resultOf S _)
            ((Collector.listed.andThen fun us => .ok (some (.all us))).result us) τ
      rw [comes_late S (served rfl), Collector.result_listed_andThen]
      rfl

/-- Calls ask for a collection of the kind `summed` only if they want no more than the sum. -/
theorem calls_served {τ : Subst terms × ℕ} {a : Atom Name Op (Term terms)} {q : Request}
    (asked : requestOf τ a = some q) : q.kind = .summed → q.total = true := by
  have named : ∀ {u : Tm} {k : Kind × Bool}, kindOf u = some k → k.1 = .summed → k.2 = true := by
    intro u k is
    cases u with
    | atom s =>
        simp only [kindOf] at is
        split_ifs at is <;> cases is <;> intro same <;> first | rfl | cases same
    | _ => cases is
  unfold requestOf at asked
  split at asked
  · obtain ⟨k, is, rfl⟩ := Option.map_eq_some_iff.mp asked
    exact named is
  · cases asked

/-- **For a list and then its sum no list need be made**, and none of the answers for any kind of
collection but `findall/3`. The machine that keeps the states of these collectors goes on for the search
that knows all that has been shown, for every program and every query, and takes as many steps. The goals
may ask whether anything waits, as a cleanup does. -/
theorem without_the_list (P Q : Clauses) (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op)
    {k : ℕ} (g : G k) :
    GoesOnFor (digestedMachine addresses ((extras.collecting (gatherings S)).questions.agenda _)
        (serviceDigest (withoutLists (O := Extra) (ω := Shown) S))
        (keptRules extras (fun found => moment ((changing P Q).atomics S found)) Sum.inr Sum.inr
          (withoutLists S)))
      (((collectingLanguage extras (gatherings S)
        (fun found => moment ((changing P Q).atomics S found)) Sum.inr Sum.inr).search
          (extras.collecting (gatherings S)).questions).watch
            (serviceDigest (withoutLists (O := Extra) (ω := Shown) S)).sees) 1 0
              ((serviceDigest (withoutLists (O := Extra) (ω := Shown) S)).read
                (fromRoot (question k g))) (fromRoot (question k g)) := by
  refine collecting_running _ _ _ _ _ (fun {S₁ p τ q} asked => ?_) addresses (.start ?_)
  · cases p with
    | atom a => exact calls_served asked
    | _ => cases asked
  · refine (allAttached_rename (fun _ => []) (question k g)).mpr fun a member => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp member
    trivial

/-! ## Calls of facts -/

/-- **In every program, the answers to calls of facts are known when a collection is opened**: those of
the nested loop over the facts that are in force then. So `In.folds` may be used, and `In.raises_known`.
`calls` are what the goal of the collection stands for. -/
theorem facts_known (P Q : Clauses) {found : List AllShown} {q : Request} {σ : Subst terms × ℕ}
    {v : List ℕ} (calls : List (Name × List (Term terms)))
    (stands : goalsOf (O := Extra) (σ.1.applyTerm q.goal) v =
      calls.map fun c => .inl (.atom (.call c.1 c.2)))
    (only : ∀ c ∈ calls, rulesOf ((inForce P Q).program found) c.1 ≠ [] ∧
      ∀ rule ∈ rulesOf ((inForce P Q).program found) c.1, rule.body = .nil) :
    ((gatherings (termStore id arithmetic)).collections Shown).KnownAnswers
      (prologCollecting (termStore id arithmetic) (changing P Q) extras .inr
        (gatherings (termStore id arithmetic)))
          (extras.collecting (gatherings (termStore id arithmetic))).questions found q σ v
          (nested (termStore id arithmetic) ((inForce P Q).program found) calls σ) :=
  calls_known calls stands fun c member =>
    ⟨(known_iff _ _).mpr (only c member).1, (only c member).2, fun _ _ _ _ no => by cases no⟩

/-- The term `[p, t]`, which stands for the call `p(t)`. -/
def callOfP (t : Term terms) : Term terms :=
  .app () ![.const (.inl "p"), .app () ![t, .const (.inl "[]")]]

theorem goals_of_call {O : Type → Type} (t : Term terms) {S : Type} (s : S) :
    goalsOf (O := O) (callOfP t) s = [.inl (.atom (.call .p [t]))] := by
  have whole := fill_copyOf (callOfP t)
  obtain ⟨u, shape⟩ : ∃ u, copyOf (callOfP t) = .pair (.atom "p") (.pair u (.atom "[]")) := ⟨_, rfl⟩
  rw [shape] at whole
  have inner := congrFun (eq_of_heq (Term.app.inj whole).2) (1 : Fin 2)
  have filled : fill (original (callOfP t)) u = t :=
    congrFun (eq_of_heq (Term.app.inj inner).2) (0 : Fin 2)
  have goal_ : goalOf (.pair (.atom "p") (.pair u (.atom "[]"))) = .atom (.call .p [u]) := by
    simp [goalOf, nameOf, elements]
  unfold goalsOf
  rw [shape, goal_]
  change [(.inl (.atom (.call .p [fill (original (callOfP t)) u])) :
    EitherForm (Pending (Atom Name Op (Term terms))) O S)] = _
  rw [filled]
  rfl

/-- **So it is for every call of `p/1`, in every program in which it has nothing but facts**, whatever is
to be done with the answers. -/
theorem facts_of_p_known (P : Clauses) (some_ : rulesOf P .p ≠ [])
    (facts : ∀ rule ∈ rulesOf P .p, rule.body = .nil) {found : List AllShown} {kind : Kind}
    {x t place : Term terms} {total : Bool} {σ : Subst terms × ℕ} {v : List ℕ} :
    ((gatherings (termStore id arithmetic)).collections Shown).KnownAnswers
      (prologCollecting (termStore id arithmetic) (changing P P) extras .inr
        (gatherings (termStore id arithmetic)))
          (extras.collecting (gatherings (termStore id arithmetic))).questions found
            ⟨kind, x, callOfP t, place, total⟩ σ v
          (nested (termStore id arithmetic) P [(.p, [σ.1.applyTerm t])] σ) := by
  have same : (inForce P P).program found = P := by
    change (if _ then P else P) = P
    exact ite_self _
  have term : σ.1.applyTerm (callOfP t) = callOfP (σ.1.applyTerm t) := by
    refine congrArg (Term.app (σ := terms) ()) (funext fun i => ?_)
    revert i
    refine Fin.forall_fin_two.mpr ⟨rfl, congrArg (Term.app (σ := terms) ()) (funext fun i => ?_)⟩
    revert i
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have known := facts_known P P (found := found) (q := ⟨kind, x, callOfP t, place, total⟩) (σ := σ)
    (v := v) [(.p, [σ.1.applyTerm t])] (by rw [term]; exact goals_of_call _ v) (by
      rw [same]
      rintro c member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨some_, facts⟩)
  rwa [same] at known

/-- The result of a collector, if there is one and no error. -/
def comesOut : Except Err (Option Gathered) → Option Gathered
  | .ok w => w
  | .error _ => none

/-- `X` in the answers to `p(X)`, found by a loop over the facts. -/
def looked : List Tm :=
  (nested kernelStore facts [(.p, [.var 0])] (Subst.id terms, 2)).map fun τ =>
    copyOf (τ.1.applyTerm (.var 0))

/-- **The collectors, run over the facts, give what the search gives** (`every_kind`). -/
theorem folded_facts : looked = [.num 2, .num 3, .num 1] ∧
    comesOut (Kind.sum.collector.result looked) = some (.term (.num 6)) ∧
      comesOut (Kind.max.collector.result looked) = some (.term (.num 3)) := by
  decide +kernel

/-! ## Joins -/

section Joins

instance : DecidableEq values.Value := inferInstanceAs (DecidableEq (Term terms))

/-- Two tables, as a program: `R` are the facts of `p/2`, and `T` those of `q/2`. -/
def tables (R T : List (HeadPattern terms (Fin 0) × HeadPattern terms (Fin 0))) : Clauses :=
  (asFacts (L := headTemplates terms) R).map (fun fact => (Name.p, closedFact fact)) ++
    (asFacts (L := headTemplates terms) T).map fun fact => (Name.q, closedFact fact)

variable {R T : List (HeadPattern terms (Fin 0) × HeadPattern terms (Fin 0))}

theorem tables_p : IsTable (tables R T) .p (asFacts (L := headTemplates terms) R) := by
  unfold IsTable rulesOf tables
  rw [List.filter_append, List.map_append]
  have all : ((asFacts (L := headTemplates terms) R).map fun fact => (Name.p,
      (closedFact fact : Piece))).filter (fun rule => rule.1 == Name.p) =
        (asFacts (L := headTemplates terms) R).map fun fact => (Name.p, closedFact fact) :=
    List.filter_eq_self.mpr fun rule member => by
      obtain ⟨fact, -, rfl⟩ := List.mem_map.mp member
      rfl
  have none_ : ((asFacts (L := headTemplates terms) T).map fun fact => (Name.q,
      (closedFact fact : Piece))).filter (fun rule => rule.1 == Name.p) = [] :=
    List.filter_eq_nil_iff.mpr fun rule member => by
      obtain ⟨fact, -, rfl⟩ := List.mem_map.mp member
      exact Bool.false_ne_true
  rw [all, none_, List.map_map]
  exact List.append_nil _

theorem tables_q : IsTable (tables R T) .q (asFacts (L := headTemplates terms) T) := by
  unfold IsTable rulesOf tables
  rw [List.filter_append, List.map_append]
  have all : ((asFacts (L := headTemplates terms) T).map fun fact => (Name.q,
      (closedFact fact : Piece))).filter (fun rule => rule.1 == Name.q) =
        (asFacts (L := headTemplates terms) T).map fun fact => (Name.q, closedFact fact) :=
    List.filter_eq_self.mpr fun rule member => by
      obtain ⟨fact, -, rfl⟩ := List.mem_map.mp member
      rfl
  have none_ : ((asFacts (L := headTemplates terms) R).map fun fact => (Name.p,
      (closedFact fact : Piece))).filter (fun rule => rule.1 == Name.q) = [] :=
    List.filter_eq_nil_iff.mpr fun rule member => by
      obtain ⟨fact, -, rfl⟩ := List.mem_map.mp member
      exact Bool.false_ne_true
  rw [all, none_, List.map_map]
  rfl

/-- `p(X, Y), q(Y, Z)`, with the three variables as templates. -/
def joined : List (Name × List (HeadPattern terms (Fin 3))) :=
  [(.p, [.var 0, .var 1]), (.q, [.var 1, .var 2])]

/-- The three variables, in the store that has just made them. -/
def newOnes : Fin 3 → Term terms :=
  ((termStore (σ := terms) id arithmetic).fresh (Subst.id terms, 0) 3).1

/-- The answers to `p(X, Y), q(Y, Z)`. -/
abbrev joinedAnswers (R T : List (HeadPattern terms (Fin 0) × HeadPattern terms (Fin 0))) :
    List (Subst terms × ℕ) :=
  nested (termStore id arithmetic) (tables R T)
    (callsOf (L := headTemplates terms) newOnes joined)
      ((termStore (σ := terms) id arithmetic).fresh (Subst.id terms, 0) 3).2

/-- **For all tables of closed terms the answers to `p(X, Y), q(Y, Z)` are counted without going through
them.** -/
theorem joins_counted : (Collector.counted (ε := Err)).result (joinedAnswers R T) =
    .ok (some (foldJoin (pairsOf values R) (pairsOf values T) (fun _ => 0) fun _ => 1)) := by
  have counted := count_over_join (ε := Err) (reading := fun τ => τ) (V := values)
    (tables_p (R := R) (T := T)) (tables_q (R := R) (T := T)) (x := .var 0) (y := .var 1)
      (z := .var 2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (says_new (V := values) (empty_good arithmetic 0) 3)
  rwa [List.map_id'] at counted

/-- What a store says of the three variables. -/
def threeOf (τ : Subst terms × ℕ) : Term terms × Term terms × Term terms :=
  (τ.1.applyTerm (newOnes 0), τ.1.applyTerm (newOnes 1), τ.1.applyTerm (newOnes 2))

/-- **And the first column of `p/2` is summed over them**, if it has only numbers where there is a
partner. -/
theorem joins_summed {num : Term terms → Except Err ℤ} {value : Term terms → ℤ}
    (fine : ∀ t ∈ join (pairsOf values R) (pairsOf values T), num t.1 = .ok (value t.1)) :
    (Collector.summed (fun t => num t.1) (fun a b => .ok (a + b)) 0).result
        ((joinedAnswers R T).map threeOf) =
      .ok (some (foldJoin (pairsOf values R) (pairsOf values T) (fun r => value r.1) fun _ => 0)) := by
  refine sum_over_join (V := values) (valueOf := fun t => t) (tables_p (R := R) (T := T))
    (tables_q (R := R) (T := T)) (x := .var 0) (y := .var 1) (z := .var 2) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (says_new (V := values) (empty_good arithmetic 0) 3)
        (fun τ t told => ?_) (fun t member => ?_) fun _ _ => rfl
  · obtain ⟨-, first, second, third⟩ := told.sound τ.1 told.good.1
    exact Prod.ext first (Prod.ext second third)
  · rw [fine t member]
    exact congrArg Except.ok (add_zero _).symm

end Joins

end ISOProlog.ClausesWithControl.CollectionControls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.CollectionControls.every_kind
#print axioms ISOProlog.ClausesWithControl.CollectionControls.first_witness
#print axioms ISOProlog.ClausesWithControl.CollectionControls.nothing_found
#print axioms ISOProlog.ClausesWithControl.CollectionControls.one_within_another
#print axioms ISOProlog.ClausesWithControl.CollectionControls.cut_stays_inside
#print axioms ISOProlog.ClausesWithControl.CollectionControls.copies_are_apart
#print axioms ISOProlog.ClausesWithControl.CollectionControls.cleanup_inside
#print axioms ISOProlog.ClausesWithControl.CollectionControls.cleanup_by_itself
#print axioms ISOProlog.ClausesWithControl.CollectionControls.cleanup_around
#print axioms ISOProlog.ClausesWithControl.CollectionControls.known_beforehand
#print axioms ISOProlog.ClausesWithControl.CollectionControls.error_now
#print axioms ISOProlog.ClausesWithControl.CollectionControls.error_at_the_end
#print axioms ISOProlog.ClausesWithControl.CollectionControls.all_of_them
#print axioms ISOProlog.ClausesWithControl.CollectionControls.fill_copyOf
#print axioms ISOProlog.ClausesWithControl.CollectionControls.gatherings_see
#print axioms ISOProlog.ClausesWithControl.CollectionControls.question_in_order
#print axioms ISOProlog.ClausesWithControl.CollectionControls.collections_on_credit
#print axioms ISOProlog.ClausesWithControl.CollectionControls.without_the_list
#print axioms ISOProlog.ClausesWithControl.CollectionControls.facts_known
#print axioms ISOProlog.ClausesWithControl.CollectionControls.facts_of_p_known
#print axioms ISOProlog.ClausesWithControl.CollectionControls.folded_facts
#print axioms ISOProlog.ClausesWithControl.CollectionControls.joins_counted
#print axioms ISOProlog.ClausesWithControl.CollectionControls.joins_summed

end Axioms
