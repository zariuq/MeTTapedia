module

public import Mettapedia.GSLT.Compilation.DemandRunner

/-!
# Exploring committed moves

Each layer publishes the previous states and their computed successors.
The clause fuel and the number of committed moves are independent. Every
finite path appears at a finite pair of bounds.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandReachability

open Mettapedia.GSLT.Compilation.DemandSaturation (AnswerSource)
open Mettapedia.GSLT.Compilation.DemandRunner
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)

def explore {R : Relations} (source : AnswerSource R) (program : List Clause) (moves : List ℕ)
    (fuel : ℕ) (start : Expr) : ℕ → List Expr
  | 0 => [start]
  | steps + 1 =>
      let seen := explore source program moves fuel start steps
      (seen ++ seen.flatMap (fun state => successors source program moves state fuel)).eraseDups

theorem explore_sound {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (fuel : ℕ) (start : Expr) :
    ∀ steps endpoint, endpoint ∈ explore source program moves fuel start steps →
      Relation.ReflTransGen (Moves R program moves) start endpoint := by
  intro steps
  induction steps with
  | zero =>
      intro endpoint found
      obtain rfl := List.mem_singleton.mp found
      exact .refl
  | succ steps ih =>
      intro endpoint found
      simp only [explore, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at found
      rcases found with prior | ⟨middle, seen, step⟩
      · exact ih endpoint prior
      · exact .tail (ih middle seen) (moves_sound source moded step)

theorem explore_eventual {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) {start endpoint : Expr}
    (reach : Relation.ReflTransGen (Moves R program moves) start endpoint) :
    ∃ steps fuel, ∀ later ≥ fuel, endpoint ∈ explore source program moves later start steps := by
  induction reach with
  | refl => exact ⟨0, 0, fun _ _ => List.mem_singleton_self _⟩
  | tail _ firing ih =>
      obtain ⟨steps, beforeFuel, reached⟩ := ih
      obtain ⟨edgeFuel, found⟩ := moves_eventually_listed source moded firing
      refine ⟨steps + 1, max beforeFuel edgeFuel, fun later le => ?_⟩
      simp only [explore, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact .inr ⟨_, reached later ((Nat.le_max_left _ _).trans le),
        found later ((Nat.le_max_right _ _).trans le)⟩

theorem explore_iff {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (start endpoint : Expr) :
    (∃ steps fuel, endpoint ∈ explore source program moves fuel start steps) ↔
      Relation.ReflTransGen (Moves R program moves) start endpoint :=
  ⟨fun ⟨steps, fuel, found⟩ => explore_sound source moded moves fuel start steps endpoint found,
    fun reach => by
      obtain ⟨steps, fuel, later⟩ := explore_eventual source moded moves reach
      exact ⟨steps, fuel, later fuel le_rfl⟩⟩

/-- Check that every reached state's move query completed, and every
reported successor is already in the explored graph. -/
def graphClosed {R : Relations} (source : AnswerSource R) (program : List Clause) (moves : List ℕ)
    (fuel : ℕ) (states : List Expr) : Bool :=
  states.all fun state => match runQuery source program moves state fuel with
    | .pending _ _ => false
    | .complete rows => (outputs moves state rows).all states.contains

private theorem start_mem {R : Relations} (source : AnswerSource R) (program : List Clause)
    (moves : List ℕ) (fuel : ℕ) (start : Expr) :
    ∀ steps, start ∈ explore source program moves fuel start steps
  | 0 => List.mem_singleton_self _
  | steps + 1 => by
      simp only [explore, List.mem_eraseDups, List.mem_append]
      exact .inl (start_mem source program moves fuel start steps)

/-- A closed exploration decides reachability, including a negative at
an endpoint absent from the completed graph. -/
theorem closed_explore_iff {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (fuel steps : ℕ) (start endpoint : Expr)
    (closed : graphClosed source program moves fuel (explore source program moves fuel start steps) = true) :
    endpoint ∈ explore source program moves fuel start steps ↔
      Relation.ReflTransGen (Moves R program moves) start endpoint := by
  refine ⟨explore_sound source moded moves fuel start steps endpoint, ?_⟩
  intro reachable
  induction reachable with
  | refl => exact start_mem source program moves fuel start steps
  | @tail before target _ step ih =>
      have state := List.all_eq_true.mp closed before ih
      cases returned : runQuery source program moves before fuel with
      | pending _ _ => simp [returned] at state
      | complete rows =>
          rw [returned] at state
          have mem : target ∈ outputs moves before rows := (completed_moves_iff source moded returned).mpr step
          exact List.contains_iff_mem.mp (List.all_eq_true.mp state target mem)

end Mettapedia.GSLT.Compilation.DemandReachability
