module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableAnswers

/-!
# Counts and presence after a pure continuation

A call can have many proofs of the same ground reply. The count consumer runs the pure
remainder once for that reply and multiplies by its multiplicity. Presence only needs a
derivable reply whose remainder succeeds. Neither computation supplies a first answer or an
ordered stream, and neither grants permission to publish a match.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableConsumption

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open AnswerTable

variable {n : Nat} {V Out : Type}

def countThrough (keys : List (Fin n)) (row : Fin n → V) (table : Vector Nat n)
    (consume : V → List Out) : Nat :=
  (keys.map fun key => table[key.val]'key.isLt * (consume (row key)).length).sum

private theorem replicated_length (point : V) (copies : Nat) (consume : V → List Out) :
    ((List.replicate copies point).flatMap consume).length = copies * (consume point).length := by
  induction copies with
  | zero => simp
  | succ copies ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem materialize_length_through (keys : List (Fin n)) (row : Fin n → V) (table : Vector Nat n)
    (consume : V → List Out) :
    ((TableAnswers.materialize keys row table).flatMap consume).length = countThrough keys row table consume := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    simp only [TableAnswers.materialize, countThrough, List.flatMap_cons, List.flatMap_append,
      List.length_append, List.map_cons, List.sum_cons]
    rw [replicated_length]
    exact congrArg (table[key.val]'key.isLt * (consume (row key)).length + ·) ih

/-- Quiescent counts can be consumed without constructing an occurrence for each proof. -/
def completedCount (keys : List (Fin n)) (row : Fin n → V) (consume : V → List Out) :
    SnapshotMachine.Outcome (Vector Nat n) → Option Nat
  | .quiescent table => some (countThrough keys row table consume)
  | .exhausted _ => none

theorem completedCount_eq (program : List (Clause n)) {fuel : Nat} {table : Vector Nat n}
    (done : countMachine program fuel = .quiescent table) (keys : List (Fin n)) (row : Fin n → V)
    (consume : V → List Out) {height : Nat} (after : fuel ≤ height) :
    completedCount keys row consume (countMachine program fuel) =
      some ((TableAnswers.expand program height keys row).flatMap consume).length := by
  have rows := TableAnswers.completedReply_eq program done keys row after
  simp only [TableAnswers.completedReply, done, Option.some.injEq] at rows
  simp only [done, completedCount, ← rows, materialize_length_through]

def presentThrough (keys : List (Fin n)) (row : Fin n → V) (table : Finset (Fin n))
    (test : V → Bool) : Bool := keys.any fun key => decide (key ∈ table) && test (row key)

/-- The set table runs to completion in the finite key space even when proof counts diverge. -/
def completedPresence (keys : List (Fin n)) (row : Fin n → V) (test : V → Bool) :
    SnapshotMachine.Outcome (Finset (Fin n)) → Option Bool
  | .quiescent table => some (presentThrough keys row table test)
  | .exhausted _ => none

theorem complete_presence_iff (program : List (Clause n)) (keys : List (Fin n)) (row : Fin n → V)
    (test : V → Bool) :
    completedPresence keys row test (presenceMachine program n) = some true ↔
      ∃ key ∈ keys, (∃ proof, Derives program key proof) ∧ test (row key) = true := by
  simp only [presence_machine_completes, completedPresence, Option.some.injEq, presentThrough, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, presence_complete]

theorem complete_absence_iff (program : List (Clause n)) (keys : List (Fin n)) (row : Fin n → V)
    (test : V → Bool) :
    completedPresence keys row test (presenceMachine program n) = some false ↔
      ¬ ∃ key ∈ keys, (∃ proof, Derives program key proof) ∧ test (row key) = true := by
  rw [← complete_presence_iff]
  simp only [presence_machine_completes, completedPresence, Option.some.injEq, Bool.not_eq_true]

variable {F T B : Type} [DecidableEq V]

/-- Continue the actual conditions evaluator with the candidate binding. A row rejected by the
call's pattern contributes no matches. The continuation itself does not publish anything. -/
def continueAt (M : Matcher T V B) (A : Answers F T V B) (store : Store V)
    (condition : Condition F T) (entered : PointedMatch V B) (rest : List (Goal F T)) : V → List (PointedMatch V B) :=
  fun point =>
    match answer M A condition entered point with
    | none => []
    | some extended => solve M A store rest extended

theorem solve_cons_eq (M : Matcher T V B) (A : Answers F T V B) (store : Store V)
    (condition : Condition F T) (entered : PointedMatch V B) (rest : List (Goal F T)) :
    solve M A store (.condition condition :: rest) entered =
      (A.list condition entered.base.bindings).flatMap (continueAt M A store condition entered rest) := by
  rw [solve]
  apply List.flatMap_congr
  intro point _
  cases reply : answer M A condition entered point <;> simp only [continueAt, reply]

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableConsumption
