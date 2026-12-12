module

public import Mettapedia.GSLT.Compilation.DemandRunnerControls
public import Mettapedia.GSLT.Core.FirstObservation

/-! # First observation of a target in a demand table

Fuel counts additional rounds. A hit at the initial table costs zero rounds.
An exhausted fuel allowance with no hit can be resumed with the ordinary
table evaluator. Whole-table completion is a separate observation.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.DemandTarget

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)
open DemandExecution DemandSaturation DemandCompletion DemandRunner Uniform.DemandTransformation

def boolReply (b : Bool) : Option Unit := if b then some () else none

private theorem boolReply_hit (b : Bool) : boolReply b = some () ↔ b = true := by cases b <;> decide
private theorem boolReply_miss (b : Bool) : boolReply b = none ↔ ¬ b = true := by cases b <;> decide

def firstObserved {R : Relations} (source : AnswerSource R) (rules : Rules) (observes : List Expr → Bool)
    (fuel start : Nat) (rows : List Expr) : Option Nat :=
  (FirstObservation.scan (fun n => round (source.answers n) rules) (fun r => boolReply (observes r))
    fuel start rows).map Prod.fst

theorem firstObserved_spec {R : Relations} (source : AnswerSource R) (rules : Rules)
    (seed : List Expr) (observes : List Expr → Bool) (fuel start hit : Nat) :
    firstObserved source rules observes fuel start (tableAt source rules seed start) = some hit ↔
      start ≤ hit ∧ hit ≤ start + fuel ∧ observes (tableAt source rules seed hit) = true ∧
        ∀ k, start ≤ k → k < hit → ¬ observes (tableAt source rules seed k) = true := by
  rw [firstObserved, FirstObservation.time_eq_some, FirstObservation.scan_some_iff _ _ (tableAt source rules seed) (fun _ => rfl)]
  simp only [boolReply_hit, boolReply_miss]

def firstHit {R : Relations} (source : AnswerSource R) (rules : Rules) (target : Expr) :=
  firstObserved source rules (fun rows => decide (target ∈ rows))

theorem firstHit_spec {R : Relations} (source : AnswerSource R) (rules : Rules)
    (seed : List Expr) (target : Expr) (fuel start hit : Nat) :
    firstHit source rules target fuel start (tableAt source rules seed start) = some hit ↔
      start ≤ hit ∧ hit ≤ start + fuel ∧ target ∈ tableAt source rules seed hit ∧
        ∀ k, start ≤ k → k < hit → target ∉ tableAt source rules seed k := by
  simpa only [firstHit, decide_eq_true_eq] using
    firstObserved_spec source rules seed (fun rows => decide (target ∈ rows)) fuel start hit

theorem hit_iff_reachable {R : Relations} (source : AnswerSource R) {rules : Rules}
    (ready : ExecutableReads rules) (seed : List Expr) (target : Expr) :
    (∃ fuel hit, firstHit source rules target fuel 0 seed.eraseDups = some hit) ↔
      target ∈ closure R rules seed := by
  constructor
  · rintro ⟨fuel, hit, found⟩
    exact tableAt_sound source ready seed hit target ((firstHit_spec source rules seed target fuel 0 hit).mp found).2.2.1
  · intro reachable
    classical
    have seen := tableAt_complete source ready seed reachable
    let hit := Nat.find seen
    refine ⟨hit, hit, (firstHit_spec source rules seed target hit 0 hit).mpr
      ⟨by omega, by omega, Nat.find_spec seen, ?_⟩⟩
    intro k _ smaller
    exact Nat.find_min seen smaller

/-- The runner's actual infinite-answer control has positive witnesses at
finite fuel although no fuel exhausts its table. -/
theorem hit_without_completion (n : Nat) :
    (∃ fuel hit, firstHit DemandRunnerControls.naturals (readRules DemandRunnerControls.request [0])
      (answer 0 (.sym 1) (.sym n)) fuel 0 [current (.sym 1)] = some hit) ∧
    (∀ fuel rows, runQuery DemandRunnerControls.naturals DemandRunnerControls.request [0] (.sym 1) fuel ≠ .complete rows) := by
  refine ⟨?_, DemandRunnerControls.infinite_answers_prevent_completion⟩
  obtain ⟨budget, fromHere⟩ := moves_eventually_listed DemandRunnerControls.naturals
    DemandRunnerControls.request_moded (DemandRunnerControls.every_natural_is_an_answer n)
  obtain ⟨r, member, listed⟩ := mem_outputs_iff.mp (fromHere budget le_rfl)
  obtain rfl := List.mem_singleton.mp member
  have ready := readRules_executable DemandRunnerControls.request_moded [0]
  exact (hit_iff_reachable DemandRunnerControls.naturals ready [current (.sym 1)] _).mpr
    (run_sound DemandRunnerControls.naturals ready [current (.sym 1)] budget listed)

end Mettapedia.GSLT.Compilation.DemandTarget
