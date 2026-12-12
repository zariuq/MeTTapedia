module

public import Mettapedia.GSLT.Compilation.DemandReachability
public meta import Mettapedia.GSLT.Compilation.DemandReachability
public import Mettapedia.GSLT.Compilation.DemandRunner
public meta import Mettapedia.GSLT.Compilation.DemandRunner

/-!
# Demand runner controls

A cyclic demand graph saturates. An empty answer prefix keeps a run open,
and the later answer is reported. One input key with infinitely many
answers can never be reported as complete.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandRunnerControls

open Mettapedia.GSLT.Compilation.DemandSaturation
open Mettapedia.GSLT.Compilation.DemandCompletion
open Mettapedia.GSLT.Compilation.DemandRunner
open Mettapedia.GSLT.Compilation.DemandReachability (explore graphClosed)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (symTerm)
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm)
open RuleSyntax.ComputedConditions (Condition)
open RuleSyntax.ComputedConditions.Executable (Builtins)

def edge (start destination : Tm) : Condition ℕ Tm := ⟨destination, 20, [start]⟩

def cyclic : List Clause :=
  [⟨0, .var 0, .var 1, [.query (edge (.var 0) (.var 1))]⟩,
    ⟨0, .var 0, .var 2, [.query (edge (.var 0) (.var 1)), .ask 0 (.var 1) (.var 2)]⟩]

def edges : Builtins := fun _ args =>
  match args with
  | [.sym 1] => [.sym 2]
  | [.sym 2] => [.sym 3]
  | [.sym 3] => [.sym 4]
  | [.sym 4] => [.sym 2]
  | _ => []

#guard
  match runQuery (AnswerSource.finite edges) cyclic [0] (.sym 1) 40 with
  | .complete rows =>
      let values := outputs [0] (.sym 1) rows
      values.length == 3 && ([Expr.sym 2, Expr.sym 3, Expr.sym 4]).all values.contains
  | .pending _ _ => false

#guard
  let source := AnswerSource.finite edges
  let seen := explore source cyclic [0] 40 (.sym 1) 4
  graphClosed source cyclic [0] 40 seen && !(seen.contains (.sym 5))

def request : List Clause :=
  [⟨0, symTerm 1, .var 0, [.query (edge (symTerm 1) (.var 0))]⟩]

theorem request_moded : ∀ c ∈ request, Moded c := by
  intro c inside
  simp only [request, List.mem_singleton] at inside
  subst c
  exact moded_of_check (by decide_cbv)

def delayed : AnswerSource (fun _ _ value => value = .sym 11) where
  answers budget _ _ := if 3 ≤ budget then [.sym 11] else []
  exhausted budget _ _ := decide (3 ≤ budget)
  sound budget _ _ _ present := by
    split at present <;> simp_all
  complete _ _ value same := ⟨3, by simp [same]⟩
  monotone le := by
    intro name args value member
    split at member
    · rename_i old
      simpa [ite_eq_left (old.trans le)] using member
    · simp at member
  exhaustion_sound budget _ _ done value same := by
    simpa [same] using done
  exhaustion_monotone le := by
    simp only [decide_eq_true_eq]
    exact fun lower => lower.trans le

-- The first lookup has no answers at budget 2 and remains pending.
#guard
  match runQuery delayed request [0] (.sym 1) 3 with
  | .pending 3 rows => (outputs [0] (.sym 1) rows).isEmpty
  | _ => false

#guard
  match runQuery delayed request [0] (.sym 1) 10 with
  | .complete rows => outputs [0] (.sym 1) rows == [Expr.sym 11]
  | .pending _ _ => false

def naturals : AnswerSource (fun _ _ value => ∃ n, value = .sym n) where
  answers budget _ _ := (List.range (budget + 1)).map Expr.sym
  exhausted _ _ _ := false
  sound _ _ _ _ present := by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp present
    exact ⟨n, rfl⟩
  complete _ _ _ := by
    rintro ⟨n, rfl⟩
    exact ⟨n, List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_self _))⟩
  monotone le := by
    intro _ _ _ present
    obtain ⟨n, bounded, rfl⟩ := List.mem_map.mp present
    exact List.mem_map_of_mem (List.mem_range.mpr ((List.mem_range.mp bounded).trans_le (Nat.succ_le_succ le)))
  exhaustion_sound _ _ _ done := by cases done
  exhaustion_monotone := by intro _ _ _ _ _ done; cases done

theorem every_natural_is_an_answer (n : ℕ) :
    Moves (fun _ _ value => ∃ k, value = .sym k) request [0] (.sym 1) (.sym n) := by
  refine ⟨0, List.mem_singleton_self _, 1,
    ⟨0, symTerm 1, .var 0, [.query (edge (symTerm 1) (.var 0))]⟩,
    List.mem_singleton_self _, rfl, fun _ => .sym n, rfl, rfl, ?_⟩
  intro g inside
  rw [List.mem_singleton.mp inside]
  exact ⟨n, rfl⟩

/-- The finite set of demanded inputs is insufficient for completion.
This single query has infinitely many distinct encoded answers. -/
theorem infinite_answers_prevent_completion (fuel : ℕ) (rows : List Expr) :
    runQuery naturals request [0] (.sym 1) fuel ≠ .complete rows := by
  intro done
  have included : Set.range Expr.sym ⊆ (↑(outputs [0] (.sym 1) rows).toFinset : Set Expr) := by
    rintro value ⟨n, rfl⟩
    exact List.mem_toFinset.mpr ((completed_moves_iff naturals request_moded done).mpr
      (every_natural_is_an_answer n))
  exact (Set.infinite_range_of_injective (fun _ _ same => Expr.sym.inj same))
    ((outputs [0] (.sym 1) rows).toFinset.finite_toSet.subset included)

end Mettapedia.GSLT.Compilation.DemandRunnerControls
