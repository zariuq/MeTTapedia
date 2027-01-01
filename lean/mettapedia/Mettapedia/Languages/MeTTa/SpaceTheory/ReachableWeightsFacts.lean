module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights

/-!
# Literal weighted facts in the selected rows

A closed lookup compares the full left side and returns the right side
as data. A supplied function interprets a ground weight and a predicate
discharges an optional admission test. Pattern matching, evaluating a
right side, and recursive lookup require more general row readers.

The two spellings are interchangeable for this reading. In either
spelling every occurrence selected by the head costs a visit, before
the remaining arguments and admission test have been checked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights.Facts

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open WeightedAnswerAlgebra (Ans)
open ProfiledRuleReads (RuleForms)
open Reachable (Bucket)

inductive Form where
  | weighted
  | guarded

def write (call value grade : Atom) : Form → Option Atom → Atom
  | .weighted, none => .expression [.symbol "=w", call, value, grade]
  | .guarded, none => .expression [.symbol "=", call, value, .expression [.symbol "where", grade]]
  | .weighted, some test =>
      .expression [.symbol "=w", call, value, grade, .expression [.symbol "admit", test]]
  | .guarded, some test =>
      .expression [.symbol "=", call, value, .expression [.symbol "where", grade,
        .expression [.symbol "admit", test]]]

def read? (target : Atom) (allows : Atom → Bool) : Atom → Option (Atom × Atom)
  | .expression [.symbol "=w", lhs, value, grade]
  | .expression [.symbol "=", lhs, value, .expression [.symbol "where", grade]] =>
      if lhs = target then some (value, grade) else none
  | .expression [.symbol "=w", lhs, value, grade, .expression [.symbol "admit", test]]
  | .expression [.symbol "=", lhs, value, .expression [.symbol "where", grade,
      .expression [.symbol "admit", test]]] =>
      if lhs = target ∧ allows test = true then some (value, grade) else none
  | _ => none

theorem read_write (target lhs value grade : Atom) (form : Form) (test : Option Atom)
    (allows : Atom → Bool) :
    read? target allows (write lhs value grade form test) =
      if lhs = target ∧ test.all allows = true then some (value, grade) else none := by
  cases form <;> cases test <;> simp [read?, write]

theorem selected (profile : RuleForms) (name : String) (args : List Atom) (value grade : Atom)
    (form : Form) (test : Option Atom) :
    (Bucket.weights profile name).accepts
      (write (.expression (.symbol name :: args)) value grade form test) = true := by
  cases form <;> cases test <;>
    simp [write, Bucket.accepts, Reachable.graded, Reachable.weightedHead,
      ProfiledRuleReads.headMatches]

variable {K : Type*} [Semiring K]

noncomputable def bindings (target : Atom) (allows : Atom → Bool) (row : Atom) :
    Ans K (Atom × Atom) :=
  match read? target allows row with
  | some pair => Ans.pure pair
  | none => 0

noncomputable def lookup (profile : RuleForms) (name : String) (args : List Atom)
    (allows : Atom → Bool) (decode : Atom → K) (P : List Atom) : Ans K Atom :=
  atBucket (.weights profile name) P (bindings (.expression (.symbol name :: args)) allows)
    (fun pair => decode pair.2) (fun pair => Ans.pure pair.1)

theorem one (profile : RuleForms) (name : String) (args supplied : List Atom)
    (allows : Atom → Bool) (decode : Atom → K) (value grade : Atom) (form : Form)
    (test : Option Atom) :
    lookup profile name args allows decode
      [write (.expression (.symbol name :: supplied)) value grade form test] =
      if supplied = args ∧ test.all allows = true then Finsupp.single value (decode grade) else 0 := by
  unfold lookup atBucket
  rw [List.filter_cons_of_pos (selected ..), List.filter_nil, answers_cons, answers_nil,
    add_zero, GradedWhere.gmatch_pure]
  simp only [bindings, read_write, Atom.expression.injEq, List.cons.injEq, true_and]
  by_cases hit : supplied = args ∧ test.all allows = true <;>
    simp [hit, Ans.pure, Ans.single_bind, Finsupp.smul_single]

theorem append (profile : RuleForms) (name : String) (args supplied : List Atom)
    (allows : Atom → Bool) (decode : Atom → K) (value grade : Atom) (form : Form)
    (test : Option Atom) (P : List Atom) :
    lookup profile name args allows decode
      (P ++ [write (.expression (.symbol name :: supplied)) value grade form test]) =
      lookup profile name args allows decode P +
        if supplied = args ∧ test.all allows = true then Finsupp.single value (decode grade) else 0 := by
  exact (add_bucket ..).trans (congrArg (_ + ·) (one ..))

/-- A matching occurrence whose grade vanishes is still a new posting. -/
theorem zero_still_costs (profile : RuleForms) (name : String) (args : List Atom)
    (allows : Atom → Bool) (decode : Atom → K) (value grade : Atom) (form : Form)
    (P : List Atom) (zero : decode grade = 0) :
    let A := [write (.expression (.symbol name :: args)) value grade form none]
    let key := Bucket.weights profile name
    lookup profile name args allows decode (P ++ A) = lookup profile name args allows decode P ∧
      ((P ++ A).filter key.accepts).length = (P.filter key.accepts).length + 1 := by
  intro A key
  constructor
  · dsimp [A]
    rw [append]
    simp [zero]
  · simp [A, key, List.filter_append, selected]

/-- Admission is tested after head selection. Failure at this point
does not justify skipping the selected row when estimating work. -/
theorem denied_still_costs (profile : RuleForms) (name : String) (args : List Atom)
    (allows : Atom → Bool) (decode : Atom → K) (value grade test : Atom) (form : Form)
    (P : List Atom) (denied : allows test = false) :
    let A := [write (.expression (.symbol name :: args)) value grade form (some test)]
    let key := Bucket.weights profile name
    lookup profile name args allows decode (P ++ A) = lookup profile name args allows decode P ∧
      ((P ++ A).filter key.accepts).length = (P.filter key.accepts).length + 1 := by
  intro A key
  constructor
  · dsimp [A]
    rw [append]
    simp [denied]
  · simp [A, key, List.filter_append, selected]

/-- A different fixed symbolic head is irrelevant even when both use
the same spelling of a weighted equation. -/
theorem other_head (profile : RuleForms) (name other : String) (args supplied : List Atom)
    (allows : Atom → Bool) (decode : Atom → K) (value grade : Atom) (form : Form)
    (test : Option Atom) (P : List Atom) (different : other ≠ name) :
    let A := [write (.expression (.symbol other :: supplied)) value grade form test]
    let key := Bucket.weights profile name
    lookup profile name args allows decode (P ++ A) = lookup profile name args allows decode P ∧
      ((P ++ A).filter key.accepts).length = (P.filter key.accepts).length := by
  intro A key
  refine (same_answer_and_visits_iff ..).mpr ?_
  cases form <;> cases test <;>
    simp [Reachable.Outside, A, write, Bucket.accepts, Reachable.graded,
      Reachable.weightedHead, ProfiledRuleReads.headMatches, different]

section Controls

def count : Atom → Nat
  | .grounded (.int (.ofNat n)) => n
  | _ => 0

def coin (n : Nat) : Atom :=
  write (.expression [.symbol "coin"]) (.symbol "heads") (.grounded (.int n)) .weighted none

noncomputable def coins (profile : RuleForms) (P : List Atom) : Ans Nat Atom :=
  lookup profile "coin" [] (fun _ => true) count P

theorem single_coin (profile : RuleForms) (n : Nat) :
    coins profile [coin n] = Finsupp.single (.symbol "heads") n := by
  unfold coins coin
  rw [one]
  simp [count]

theorem duplicate_coin (profile : RuleForms) :
    let first := coins profile [coin 2]
    let both := coins profile [coin 2, coin 2]
    first.support = both.support ∧ first (.symbol "heads") = 2 ∧ both (.symbol "heads") = 4 := by
  have two : coins profile [coin 2, coin 2] =
      coins profile [coin 2] + coins profile [coin 2] :=
    add_bucket (.weights profile "coin") [coin 2] [coin 2] _ _ _
  rw [two, single_coin, ← Finsupp.single_add]
  simp

/-- Without cancellation of addition, a nonzero delta may leave the
whole answer unchanged. -/
theorem idempotent_copy (profile : RuleForms) :
    let read := lookup profile "coin" [] (fun _ => true)
      (fun a => WeightedAnswerAlgebra.supportOfCount (count a))
    read [coin 2] ≠ 0 ∧ read [coin 2, coin 2] = read [coin 2] := by
  intro read
  have two : read [coin 2, coin 2] = read [coin 2] + read [coin 2] :=
    add_bucket (.weights profile "coin") [coin 2] [coin 2] _ _ _
  constructor
  · dsimp [read, coin]
    rw [one]
    change Finsupp.single (.symbol "heads" : Atom) (WeightedAnswerAlgebra.supportOfCount 2) ≠ 0
    intro zero
    exact (by decide : WeightedAnswerAlgebra.supportOfCount 2 ≠ 0)
      (Finsupp.single_eq_zero.mp zero)
  · rw [two]
    exact Finsupp.ext fun _ => WeightedAnswerAlgebra.Presence.add_self _

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights.Facts
