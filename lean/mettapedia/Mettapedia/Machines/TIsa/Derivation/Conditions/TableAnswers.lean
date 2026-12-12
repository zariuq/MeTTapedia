module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Evaluator
public import Mettapedia.Machines.TIsa.Derivation.AnswerTableSchedule

/-!
# Completed answer tables as condition replies

The finite proof table counts derivations per answer key. An invocation selects its own answer
keys and interprets their values as condition rows. Only a quiescent count table can answer it;
exhaustion is a refusal to answer from the table and is not the answer `[]`.

Grouping proof replies by answer key can change discovery order. What is invariant for a pure
condition search under such reordering is its multiplicity, including in a binding-dependent
suffix. A first-answer scheduler needs a stronger law.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation)

section Permutation

variable {F T V B : Type} [DecidableEq V]

/-- Reordering each condition's replies preserves the occurrences of the whole solution list.
In particular the continuations still see the same bindings, not just the same row counts. -/
theorem solve_perm_replies (M : Matcher T V B) (table : Tabulation F T)
    (left right : Condition F T → B → List V)
    (replies : ∀ c θ, (left c θ).Perm (right c θ)) (s : Store V)
    (goals : List (Goal F T)) (m : PointedMatch V B) :
    (solve M ⟨table, left⟩ s goals m).Perm (solve M ⟨table, right⟩ s goals m) := by
  induction goals generalizing m with
  | nil => exact .refl _
  | cons goal rest ih =>
    cases goal with
    | premise role pattern =>
      simp only [solve]
      apply List.Perm.flatMap_left
      intro atom _
      cases attempt M role pattern m.base atom with
      | none => exact .refl _
      | some matched => exact ih ⟨matched, m.points⟩
    | condition c =>
      simp only [solve]
      apply (replies c m.base.bindings).flatMap
      intro point _
      have same : answer M ⟨table, right⟩ c m point = answer M ⟨table, left⟩ c m point := rfl
      rw [same]
      cases answer M ⟨table, left⟩ c m point with
      | none => exact .refl _
      | some matched => exact ih matched
    | determinate d =>
      simp only [solve]
      cases d.apply M s m.base with
      | none => exact .refl _
      | some matched => exact ih ⟨matched, m.points⟩

theorem firings_perm_replies (M : Matcher T V B) (table : Tabulation F T)
    (left right : Condition F T → B → List V) (replies : ∀ c θ, (left c θ).Perm (right c θ))
    (s : Store V) (rules : List (RuleWithCondition F T)) :
    (firings M ⟨table, left⟩ rules s).Perm (firings M ⟨table, right⟩ rules s) := by
  unfold firings
  apply List.Perm.flatMap_left
  intro rule _
  exact (solve_perm_replies M table left right replies s (goals rule) (PointedMatch.start M)).map _

end Permutation

namespace TableAnswers

open AnswerTable

variable {n : Nat} {V : Type}

/-- Select finite answer keys for the invocation, not for the entire table. Materialization is
needed only for a consumer of the actual occurrences. -/
def materialize (keys : List (Fin n)) (row : Fin n → V) (counts : Vector Nat n) : List V :=
  keys.flatMap fun key => List.replicate (counts[key.val]'key.isLt) (row key)

def expand (program : List (Clause n)) (height : Nat) (keys : List (Fin n)) (row : Fin n → V) : List V :=
  keys.flatMap fun key => (enumerate program height key).map (fun _ => row key)

theorem materialize_exact (program : List (Clause n)) (height : Nat) (keys : List (Fin n))
    (row : Fin n → V) : materialize keys row (counts program height) = expand program height keys row := by
  unfold materialize expand
  apply List.flatMap_congr
  intro key _
  rw [counts_exact]
  exact List.map_const.symm

/-- For a terminal count of compatible keys, add the counts rather than materializing rows. -/
def total (keys : List (Fin n)) (counts : Vector Nat n) : Nat :=
  (keys.map fun key => counts[key.val]'key.isLt).sum

theorem materialize_length (keys : List (Fin n)) (row : Fin n → V) (counts : Vector Nat n) :
    (materialize keys row counts).length = total keys counts := by
  simp [materialize, total, List.length_flatMap]

/-- A failed completion check is distinguishable from a completed empty answer. -/
def completedReply (program : List (Clause n)) (fuel : Nat) (keys : List (Fin n))
    (row : Fin n → V) : Option (List V) :=
  match countMachine program fuel with
  | .quiescent table => some (materialize keys row table)
  | .exhausted _ => none

theorem completedReply_eq (program : List (Clause n)) {fuel : Nat} {table : Vector Nat n}
    (done : countMachine program fuel = .quiescent table) (keys : List (Fin n)) (row : Fin n → V)
    {height : Nat} (after : fuel ≤ height) :
    completedReply program fuel keys row = some (expand program height keys row) := by
  have same := done
  rw [count_machine_exact] at same
  split at same
  · rename_i fixed
    obtain rfl := (SnapshotMachine.Outcome.quiescent.inj same).symm
    simp only [completedReply, done]
    rw [← counts_stay program fixed after, materialize_exact]
  · cases same

theorem finite_completedReply (program : List (Clause n))
    (finite : ∀ key, Finite (AnswerWitness program key)) :
    ∃ fuel, ∀ (keys : List (Fin n)) (row : Fin n → V),
      completedReply program fuel keys row = some (expand program fuel keys row) := by
  obtain ⟨fuel, done⟩ := finite_counts_reach_quiescence program finite
  exact ⟨fuel, fun keys row => completedReply_eq program done keys row le_rfl⟩

theorem infinite_declinesReply (program : List (Clause n)) (key : Fin n)
    (infinite : Infinite (AnswerWitness program key)) (fuel : Nat) (keys : List (Fin n)) (row : Fin n → V) :
    completedReply program fuel keys row = none := by
  rw [completedReply, infinite_counts_exhaust program key infinite]

variable {F T B : Type}

/-- Use a completed table only for the covered scoped calls. One snapshot of the table is
shared across the calls; on an exhausted snapshot use the original service unchanged. -/
def conditionService (source : Answers F T V B)
    (select : Condition F T → B → Option (List (Fin n))) (row : Fin n → V) :
    SnapshotMachine.Outcome (Vector Nat n) → Answers F T V B
  | .exhausted _ => source
  | .quiescent table => ⟨source.table, fun c θ =>
    match select c θ with
    | none => source.list c θ
    | some keys => materialize keys row table⟩

/-- A call selection must describe the source's proof expansion, up to permutation. This is a
condition on the chosen keys of a covered invocation, not on the outcome of the evaluator. -/
theorem service_perm [DecidableEq V] (M : Matcher T V B) (source : Answers F T V B)
    (select : Condition F T → B → Option (List (Fin n))) (row : Fin n → V)
    (program : List (Clause n)) (fuel : Nat) (s : Store V) (gs : List (Goal F T)) (m : PointedMatch V B)
    (correct : ∀ c θ keys, select c θ = some keys → (source.list c θ).Perm (expand program fuel keys row)) :
    (solve M source s gs m).Perm
      (solve M (conditionService source select row (countMachine program fuel)) s gs m) := by
  cases state : countMachine program fuel with
  | exhausted _ => simp [conditionService]
  | quiescent table =>
    dsimp only [conditionService]
    cases source with
    | mk stamps source =>
      apply solve_perm_replies
      intro c θ
      cases selected : select c θ with
      | none => exact .refl _
      | some keys =>
        have exactCounts := completedReply_eq program state keys row le_rfl
        simp only [completedReply, state, Option.some.injEq] at exactCounts
        simpa only [exactCounts] using correct c θ keys selected

end TableAnswers

end Mettapedia.Machines.TIsa.Derivation.Conditions
