module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Executable
public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.Logic.LP.TermEquality

/-! # Reusing a checked tcalc successor enumeration

The selection read returns the ordered identifiers of all rules whose initial
pattern matches. Separate reads obtain their bodies and the answers to reached
relation calls. Empty answers and repeated identifiers remain observable. -/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Incremental

open NamesOnTheStep (Expr)
open Presentation.Schematic (Tm inst)
open Mettapedia.Machines.ReadOnlyQuery
open Executable (Schema Builtins Matches findAssignment)

inductive Key where
  | candidates (source : Expr)
  | declaration (id : Nat)
  | relation (name : Nat) (args : List Expr)
  deriving DecidableEq

instance conditionDecidableEq : DecidableEq (Condition Nat Tm)
  | ⟨v, name, args⟩, ⟨v', name', args'⟩ =>
    decidable_of_iff (v = v' ∧ name = name' ∧ args = args') (by simp only [Condition.mk.injEq])

instance schemaDecidableEq : DecidableEq Schema
  | ⟨left, cs, right⟩, ⟨left', cs', right'⟩ =>
    decidable_of_iff (left = left' ∧ cs = cs' ∧ right = right') (by simp only [Executable.Schema.mk.injEq])

inductive Reply where
  | ids (values : List Nat)
  | rule (value : Option Schema)
  | answers (values : List Expr)
  deriving DecidableEq

structure World where
  order : List Nat
  lookup : Nat → Option Schema
  builtins : Builtins

def applicable (rule : Schema) (source : Expr) := (findAssignment [(rule.left, source)]).isSome

def World.read (w : World) : Key → Reply
  | .candidates s => .ids (w.order.filter fun id => (w.lookup id).any (applicable · s))
  | .declaration id => .rule (w.lookup id)
  | .relation n args => .answers (w.builtins n args)

abbrev Query := Mettapedia.Machines.ReadOnlyQuery.Program Key Reply (List Expr)

def collect {α : Type} (f : α → Query) : List α → Query
  | [] => .pure []
  | x :: xs => bind (f x) (fun head => bind (collect f xs) (fun tail => .pure (head ++ tail)))

private theorem collect_answer {α : Type} (store : Key → Reply) (f : α → Query) (xs : List α) :
    (run store (collect f xs)).answer = xs.flatMap (fun x => (run store (f x)).answer) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect, run_bind, run, ih, List.flatMap_cons]

def returns (right : Tm) : List (Condition Nat Tm) → Matches → Query
  | [], matched => .pure (((findAssignment matched).map (fun a => inst a right)).toList)
  | c :: rest, matched =>
    match findAssignment matched with
    | none => .pure []
    | some a => .read (.relation c.name (c.arguments.map (inst a))) fun
      | .answers values => collect (fun v => returns right rest (matched ++ [(c.value, v)])) values
      | _ => .pure []

theorem returns_answer (w : World) (right : Tm) (cs : List (Condition Nat Tm)) (matched : Matches) :
    (run w.read (returns right cs matched)).answer = Executable.returns w.builtins right cs matched := by
  induction cs generalizing matched with
  | nil => rfl
  | cons c cs ih =>
    cases found : findAssignment matched <;>
      simp only [returns, Executable.returns, found, run, World.read, collect_answer, ih]

def readRule (s : Expr) (id : Nat) : Query := .read (.declaration id) fun
  | .rule (some r) => returns r.right r.conditions [(r.left, s)]
  | _ => .pure []

def query (s : Expr) : Query := .read (.candidates s) fun
  | .ids ids => collect (readRule s) ids
  | _ => .pure []

private theorem absent_successors (w : World) (r : Schema) (s : Expr)
    (miss : applicable r s = false) : r.successors w.builtins s = [] := by
  have none : findAssignment [(r.left, s)] = Option.none := Option.eq_none_of_isNone (Option.isSome_eq_false_iff.mp miss)
  rcases r with ⟨left, cs, right⟩
  cases cs <;> simp [Executable.Schema.successors, Executable.returns, none]

/-- Selection and traced relation reads preserve the full evaluator's result,
including its order and multiplicity. -/
theorem answer_from_scratch (w : World) (s : Expr) :
    (run w.read (query s)).answer = Executable.successors w.builtins (w.order.filterMap w.lookup) s := by
  simp only [query, run, World.read, collect_answer, Executable.successors]
  generalize w.order = ids
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    cases found : w.lookup id with
    | none => simpa [List.filter_cons, found] using ih
    | some rule =>
      cases hit : applicable rule s with
      | false => simpa [List.filter_cons, found, hit, absent_successors w rule s hit] using ih
      | true =>
        have head : (run w.read (readRule s id)).answer = rule.successors w.builtins s := by
          simp [readRule, run, World.read, found, returns_answer, Executable.Schema.successors]
        simp [found, hit, head, ih]

/-- For range-checked rules the cached enumeration has exactly the firings
of the original relational Transform semantics. -/
theorem mem_answer_iff (w : World) (s t : Expr)
    (ready : ∀ rule ∈ w.order.filterMap w.lookup, Executable.Ready rule.right [rule.left] rule.conditions) :
    t ∈ (run w.read (query s)).answer ↔ ∃ rule ∈ w.order.filterMap w.lookup,
      RelationStep w.builtins.relates rule.rule {s} {t} := by
  rw [answer_from_scratch, Executable.mem_program_successors _ _ ready]


structure Certificate (source : Expr) where
  observation : Observation Key Reply (List Expr)
  checked : ∃ w : World, run w.read (query source) = observation

def certify (w : World) (s : Expr) : Certificate s := ⟨run w.read (query s), w, rfl⟩

def reuse? {s : Expr} (cert : Certificate s) (w : World) : Option (List Expr) :=
  if checkReads w.read cert.observation.reads then some cert.observation.answer else none

/-- A validated stored answer agrees with a from-scratch enumeration in the new world. -/
theorem reuse_sound {s : Expr} (cert : Certificate s) (w : World) {answer : List Expr}
    (hit : reuse? cert w = some answer) :
    answer = Executable.successors w.builtins (w.order.filterMap w.lookup) s := by
  rcases cert with ⟨observed, old, rfl⟩
  simp only [reuse?] at hit
  split at hit
  next ok =>
    cases hit
    have same := run_eq_of_agrees old.read w.read (query s) ((checkReads_iff ..).mp ok)
    rw [← same, answer_from_scratch]
  next => contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Incremental
