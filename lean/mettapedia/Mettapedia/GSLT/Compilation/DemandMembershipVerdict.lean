module

public import Mettapedia.GSLT.Compilation.HaltDeclarations
public import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Early positive answers and certified negative answers

For membership in a monotone demand table, presence certifies success.
Completed enumeration certifies absence. Fuel exhaustion can leave an
inconclusive answer. The equations below relate this early-return evaluator
to the ordinary completion evaluator at the same fuel.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.DemandMembershipVerdict

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)
open DemandExecution DemandSaturation DemandCompletion
open PrefixVerdicts (Verdict)
open HaltDeclarations (hits hits_iff)

variable {R : Relations}

def readout (targets : List Expr) (state : RunResult) : Verdict :=
  if hits targets state.rows then .yes else
    match state with | .complete _ => .no | .pending .. => .pending

def askFrom (source : AnswerSource R) (rules : Rules) (targets : List Expr) :
    Nat → Nat → List Expr → Verdict
  | 0, _, rows => if hits targets rows then .yes else .pending
  | fuel+1, budget, rows =>
    if hits targets rows then .yes else
      let next := round (source.answers budget) rules rows
      if finished source rules budget rows next then .no else askFrom source rules targets fuel (budget+1) next

def ask (source : AnswerSource R) (rules : Rules) (seed targets : List Expr) (fuel : Nat) :=
  askFrom source rules targets fuel 0 seed.eraseDups

private theorem run_retains (source : AnswerSource R) (rules : Rules) (fuel budget : Nat) (rows : List Expr) :
    ∀ row ∈ rows, row ∈ (runFrom source rules fuel budget rows).rows := by
  induction fuel generalizing budget rows with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro row member
    rw [runFrom]
    split
    · exact member
    · exact ih _ _ row (mem_round_of_mem _ _ member)

theorem early_eq_completion_readout (source : AnswerSource R) (rules : Rules) (targets : List Expr)
    (fuel budget : Nat) (rows : List Expr) :
    askFrom source rules targets fuel budget rows = readout targets (runFrom source rules fuel budget rows) := by
  induction fuel generalizing budget rows with
  | zero => rfl
  | succ n ih =>
    by_cases present : hits targets rows = true
    · obtain ⟨r, declared, member⟩ := (hits_iff _ _).mp present
      have persists := (hits_iff targets _).mpr ⟨r,declared,run_retains source rules (n+1) budget rows r member⟩
      simp only [askFrom, present, ite_true, readout, persists]
    · by_cases done : finished source rules budget rows (round (source.answers budget) rules rows) = true
      · simp [askFrom, runFrom, present, done, readout, RunResult.rows]
      · simpa only [askFrom, runFrom, ite_eq_right present, ite_eq_right done] using
          ih (budget+1) (round (source.answers budget) rules rows)

theorem yes_iff (source : AnswerSource R) (rules : Rules) (seed targets : List Expr) (fuel : Nat) :
    ask source rules seed targets fuel = .yes ↔
      ∃ r ∈ targets, r ∈ (run source rules seed fuel).rows := by
  rw [ask, early_eq_completion_readout, ←run, ←hits_iff]
  cases state : run source rules seed fuel <;> simp only [readout] <;> split <;> simp_all

theorem no_iff (source : AnswerSource R) (rules : Rules) (seed targets : List Expr) (fuel : Nat) :
    ask source rules seed targets fuel = .no ↔
      ∃ rows, run source rules seed fuel = .complete rows ∧ ¬∃ r ∈ targets, r ∈ rows := by
  rw [ask, early_eq_completion_readout, ←run]
  cases state : run source rules seed fuel with
  | pending n rows => simp [readout,RunResult.rows]; split <;> decide
  | complete rows =>
    simp only [readout, RunResult.rows, RunResult.complete.injEq, exists_eq_left']
    by_cases hit : hits targets rows = true <;> simp_all [←hits_iff]

theorem eventual_yes (source : AnswerSource R) {rules : Rules} (ready : ExecutableReads rules)
    (seed targets : List Expr) :
    (∃ fuel, ask source rules seed targets fuel = .yes) ↔
      ∃ r ∈ targets, r ∈ closure R rules seed := by
  constructor
  · rintro ⟨fuel,found⟩
    obtain ⟨r,listed,inTable⟩ := (yes_iff _ _ _ _ _).mp found
    exact ⟨r,listed,run_sound source ready seed fuel inTable⟩
  · rintro ⟨r,listed,derived⟩
    obtain ⟨fuel,found⟩ := run_complete_in_limit source ready seed derived
    exact ⟨fuel,(yes_iff _ _ _ _ _).mpr ⟨r,listed,found⟩⟩

theorem no_sound (source : AnswerSource R) {rules : Rules} (ready : ExecutableReads rules)
    (seed targets : List Expr) {fuel} (negative : ask source rules seed targets fuel = .no) :
    ¬∃ r ∈ targets, r ∈ closure R rules seed := by
  obtain ⟨rows,finished,missing⟩ := (no_iff _ _ _ _ _).mp negative
  have exactTable := run_spec source ready seed fuel
  rw [finished] at exactTable
  rintro ⟨r,listed,derived⟩
  change (rows.toFinset : Set Expr) = _ at exactTable
  rw [←exactTable] at derived
  exact missing ⟨r,listed,by simpa using derived⟩

/-- Without a completed enumeration, absence can stay inconclusive even
though the query is false. -/
theorem infinite_table_never_says_no (targets : List Expr) (fuel : Nat) :
    ask DemandRunnerControls.naturals (DemandRunner.readRules DemandRunnerControls.request [0])
      [Uniform.DemandTransformation.current (.sym 1)] targets fuel ≠ .no := by
  intro negative
  obtain ⟨rows,done,_⟩ := (no_iff _ _ _ _ _).mp negative
  exact DemandRunnerControls.infinite_answers_prevent_completion fuel rows done

/-- The same early empty answer has different continuations: the delayed
provider can later supply 11; after its lookups are exhausted, 99 is excluded. -/
theorem delayed_answers :
    let rules := DemandRunner.readRules DemandRunnerControls.request [0]
    let seed := [Uniform.DemandTransformation.current (.sym 1)]
    let query := fun n => [Uniform.DemandTransformation.answer 0 (.sym 1) (.sym n)]
    ask DemandRunnerControls.delayed rules seed (query 11) 3 = .pending ∧
    ask DemandRunnerControls.delayed rules seed (query 11) 12 = .yes ∧
    ask DemandRunnerControls.delayed rules seed (query 99) 12 = .no := by decide_cbv

end Mettapedia.GSLT.Compilation.DemandMembershipVerdict
