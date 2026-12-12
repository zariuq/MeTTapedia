module

public import Mettapedia.GSLT.Compilation.DemandSaturation

/-!
# Detecting completion of a demand run

A round completes the table if it adds no rows and every relation lookup
made by the round is exhausted. Waiting on a lookup, even an empty one,
keeps the run open. A finite closure and eventual exhaustion of the
finitely many relevant lookups imply that some fuel bound completes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandCompletion

open Mettapedia.GSLT.Compilation.DemandExecution
open Mettapedia.GSLT.Compilation.DemandSaturation
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.OpenEnded
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic (Tm inst)
open RuleSyntax.ComputedConditions
open RuleSyntax.ComputedConditions.Executable

abbrev Lookup := ℕ × List Expr

/-- The calls made during evaluation of the conditions, including calls
with zero answers. Matching is the same as in the condition evaluator. -/
def lookups (builtins : Builtins) : List (Condition ℕ Tm) → Matches → List Lookup
  | [], _ => []
  | condition :: rest, matched =>
      match findAssignment matched with
      | none => []
      | some θ =>
          let args := condition.arguments.map (inst θ)
          (condition.name, args) :: (builtins condition.name args).flatMap fun value =>
            lookups builtins rest (matched ++ [(condition.value, value)])

def roundLookups (builtins : Builtins) (rules : Rules) (rows : List Expr) : List Lookup :=
  rules.flatMap fun rule =>
    (readMatches rows rule.rule.body.read).flatMap (lookups builtins rule.conditions)

private theorem all_conditions_of_exhausted {R : Relations} (source : AnswerSource R) (budget : ℕ)
    (θ : ℕ → Expr) (conditions : List (Condition ℕ Tm)) (matched : Matches)
    (mode : RuleWithCondition.WellModedAfter (matched.map Prod.fst) conditions)
    (satisfies : Satisfies matched θ)
    (holds : ∀ c ∈ conditions, R c.name (c.arguments.map (inst θ)) (inst θ c.value))
    (exhausted : ∀ lookup ∈ lookups (source.answers budget) conditions matched,
      source.exhausted budget lookup.1 lookup.2 = true) :
    ∀ c ∈ conditions, inst θ c.value ∈ source.answers budget c.name (c.arguments.map (inst θ)) := by
  induction conditions generalizing matched with
  | nil => simp
  | cons condition rest ih =>
      obtain ⟨first, found⟩ := findAssignment_complete satisfies
      have arguments : condition.arguments.map (inst first) = condition.arguments.map (inst θ) :=
        List.map_congr_left fun term member =>
          inst_eq_of_bound (findAssignment_sound found) satisfies (mode.1 term member)
      have completeCall := exhausted (condition.name, condition.arguments.map (inst first))
        (by simp [lookups, found])
      have returned : inst θ condition.value ∈
          source.answers budget condition.name (condition.arguments.map (inst first)) := by
        apply source.exhaustion_sound _ _ _ completeCall
        rw [arguments]
        exact holds condition List.mem_cons_self
      intro c member
      rcases List.mem_cons.mp member with rfl | later
      · rwa [arguments] at returned
      · apply ih (matched ++ [(condition.value, inst θ condition.value)]) ?_ ?_ ?_ ?_ c later
        · simpa using mode.2
        · intro pair belongs
          rcases List.mem_append.mp belongs with old | new
          · exact satisfies pair old
          · rw [List.mem_singleton.mp new]
        · exact fun g present => holds g (List.mem_cons_of_mem _ present)
        · intro lookup called
          apply exhausted lookup
          simp only [lookups, found, List.mem_cons, List.mem_flatMap]
          exact .inr ⟨inst θ condition.value, returned, called⟩

/-- The closure test uses the actual next table and checks exhaustion at
every lookup needed for this round. -/
def finished {R : Relations} (source : AnswerSource R) (rules : Rules) (budget : ℕ)
    (rows next : List Expr) : Bool :=
  next.all (fun row => rows.contains row) &&
    (roundLookups (source.answers budget) rules rows).all
      (fun lookup => source.exhausted budget lookup.1 lookup.2)

theorem finished_closed {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (budget : ℕ) (rows : List Expr)
    (done : finished source rules budget rows (round (source.answers budget) rules rows) = true) :
    SetStoreClosure.Closed (consequence (R := R) (rules := rules)) rows.toFinset := by
  simp only [finished, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at done
  intro firing enabled row made
  obtain ⟨rule, member, θ, holds⟩ := firing
  obtain ⟨reads, produce, conditions, rfl, ready⟩ := executable rule member
  have actualReads : ∀ p ∈ reads, inst θ p ∈ rows := by
    intro p present
    exact List.mem_toFinset.mp (enabled (List.mem_toFinset.mpr (List.mem_map_of_mem present)))
  let matched := reads.map fun p => (p, inst θ p)
  have chosen : matched ∈ readMatches rows reads := readMatches_complete actualReads
  have fits : Satisfies matched θ := by
    intro pair mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  have shape : matched.map Prod.fst = reads := by simp [matched, List.map_map, Function.comp_def]
  obtain ⟨template, supplied, _⟩ := List.mem_map.mp (List.mem_toFinset.mp made)
  have mode := (ready template supplied).1
  rw [← shape] at mode
  have exhaustive : ∀ lookup ∈ lookups (source.answers budget) conditions matched,
      source.exhausted budget lookup.1 lookup.2 = true := by
    intro lookup present
    apply done.2 lookup
    exact List.mem_flatMap.mpr ⟨readRule reads produce conditions, member,
      List.mem_flatMap.mpr ⟨matched, chosen, present⟩⟩
  let fires : Firing (source.answers budget).relates rules :=
    ⟨readRule reads produce conditions, member, θ,
      all_conditions_of_exhausted source budget θ conditions matched mode fits holds exhaustive⟩
  exact List.mem_toFinset.mpr (done.1 row ((mem_round_iff _ executable _ _).mpr
    (.inr ⟨fires, enabled, made⟩)))

inductive RunResult where
  | pending (budget : ℕ) (rows : List Expr)
  | complete (rows : List Expr)

def RunResult.rows : RunResult → List Expr
  | .pending _ rows | .complete rows => rows

/-- Short-circuit at the first completed round. A continuation retains the
table and the next oracle budget. -/
def runFrom {R : Relations} (source : AnswerSource R) (rules : Rules) :
    ℕ → ℕ → List Expr → RunResult
  | 0, budget, rows => .pending budget rows
  | fuel + 1, budget, rows =>
      let next := round (source.answers budget) rules rows
      if finished source rules budget rows next then .complete rows
      else runFrom source rules fuel (budget + 1) next

def run {R : Relations} (source : AnswerSource R) (rules : Rules) (seed : List Expr)
    (fuel : ℕ) : RunResult :=
  runFrom source rules fuel 0 seed.eraseDups

private theorem completed_table {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) (budget : ℕ)
    (done : finished source rules budget (tableAt source rules seed budget)
      (tableAt source rules seed (budget + 1)) = true) :
    ↑(tableAt source rules seed budget).toFinset = closure R rules seed := by
  apply Set.Subset.antisymm
  · intro row present
    exact tableAt_sound source executable seed budget row (List.mem_toFinset.mp present)
  · apply (ChaoticIteration.isLeast_target (fun firing : Firing R rules =>
      SetStoreClosure.action (consequence firing)) (seed.toFinset : Set Expr)).2
    refine ⟨?_, (SetStoreClosure.closed_action_iff _ _).mp (finished_closed source executable budget _ done)⟩
    intro row present
    exact List.mem_toFinset.mpr (tableAt_monotone source rules seed (Nat.zero_le _) row
      (List.mem_eraseDups.mpr (List.mem_toFinset.mp present)))

theorem runFrom_spec {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) (fuel budget : ℕ) :
    match runFrom source rules fuel budget (tableAt source rules seed budget) with
    | .pending later rows => later = budget + fuel ∧ rows = tableAt source rules seed later
    | .complete rows => ↑rows.toFinset = closure R rules seed := by
  induction fuel generalizing budget with
  | zero => simp [runFrom]
  | succ fuel ih =>
      by_cases done : finished source rules budget (tableAt source rules seed budget)
          (round (source.answers budget) rules (tableAt source rules seed budget)) = true
      · rw [runFrom, ite_eq_left done]
        exact completed_table source executable seed budget done
      · rw [runFrom, ite_eq_right done]
        simpa only [tableAt, Nat.add_assoc, Nat.add_comm 1 fuel] using ih (budget + 1)

theorem run_spec {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) (fuel : ℕ) :
    match run source rules seed fuel with
    | .pending budget rows => budget = fuel ∧ rows = tableAt source rules seed fuel
    | .complete rows => ↑rows.toFinset = closure R rules seed := by
  have spec := runFrom_spec source executable seed fuel 0
  simp only [run, tableAt, Nat.zero_add] at spec ⊢
  split at spec <;> simp_all

theorem run_sound {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) (fuel : ℕ) {row : Expr}
    (member : row ∈ (run source rules seed fuel).rows) : row ∈ closure R rules seed := by
  have spec := run_spec source executable seed fuel
  cases state : run source rules seed fuel with
  | pending budget rows =>
      rw [state] at spec member
      exact tableAt_sound source executable seed fuel row (spec.2 ▸ member)
  | complete rows =>
      rw [state] at spec member
      exact spec ▸ List.mem_toFinset.mpr member

theorem run_complete_in_limit {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) {row : Expr}
    (member : row ∈ closure R rules seed) : ∃ fuel, row ∈ (run source rules seed fuel).rows := by
  obtain ⟨fuel, present⟩ := tableAt_complete source executable seed member
  refine ⟨fuel, ?_⟩
  have spec := run_spec source executable seed fuel
  cases state : run source rules seed fuel with
  | pending budget rows =>
      rw [state] at spec
      exact spec.2.symm ▸ present
  | complete rows =>
      rw [state] at spec
      have present : row ∈ (↑rows.toFinset : Set Expr) := by rw [spec]; exact member
      exact List.mem_toFinset.mp present

def reachableLookups {R : Relations} (source : AnswerSource R) (rules : Rules) (seed : List Expr) :
    Set Lookup :=
  {lookup | ∃ budget, lookup ∈ roundLookups (source.answers budget) rules (tableAt source rules seed budget)}

private theorem completes_if_hit {R : Relations} (source : AnswerSource R) (rules : Rules)
    (seed : List Expr) {last : ℕ}
    (hit : finished source rules last (tableAt source rules seed last)
      (tableAt source rules seed (last + 1)) = true) (fuel budget : ℕ)
    (later : budget ≤ last) (enough : last < budget + fuel) :
    ∃ rows, runFrom source rules fuel budget (tableAt source rules seed budget) = .complete rows := by
  induction fuel generalizing budget with
  | zero => omega
  | succ fuel ih =>
      simp only [runFrom]
      split
      · exact ⟨_, rfl⟩
      · rename_i incomplete
        have unequal : budget ≠ last := fun same => incomplete (same ▸ hit)
        exact ih (budget + 1) (by omega) (by omega)

/-- Finite rows eventually all appear. Finite reachable lookups with an
exhaustion witness for each allow the resulting table to close. -/
theorem run_eventually_complete {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr)
    (finiteRows : (closure R rules seed).Finite)
    (finiteCalls : (reachableLookups source rules seed).Finite)
    (everyCall : ∀ lookup ∈ reachableLookups source rules seed,
      ∃ budget, source.exhausted budget lookup.1 lookup.2 = true) :
    ∃ fuel rows, run source rules seed fuel = .complete rows := by
  classical
  obtain ⟨rowAt, rows⟩ := exists_common_budget finiteRows.toFinset.toList
    (fun budget row => row ∈ tableAt source rules seed budget)
    (fun le present => tableAt_monotone source rules seed le _ present)
    (fun _ present => tableAt_complete source executable seed
      (finiteRows.mem_toFinset.mp (Finset.mem_toList.mp present)))
  obtain ⟨callAt, calls⟩ := exists_common_budget finiteCalls.toFinset.toList
    (fun budget lookup => source.exhausted budget lookup.1 lookup.2 = true)
    (fun le present => source.exhaustion_monotone le present)
    (fun _ present => everyCall _ (finiteCalls.mem_toFinset.mp (Finset.mem_toList.mp present)))
  let budget := max rowAt callAt
  have hit : finished source rules budget (tableAt source rules seed budget)
      (tableAt source rules seed (budget + 1)) = true := by
    simp only [finished, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro row present
      have inClosure := tableAt_sound source executable seed (budget + 1) row present
      exact tableAt_monotone source rules seed (Nat.le_max_left _ _) row
        (rows row (Finset.mem_toList.mpr (finiteRows.mem_toFinset.mpr inClosure)))
    · intro lookup present
      exact source.exhaustion_monotone (Nat.le_max_right _ _) (calls lookup
        (Finset.mem_toList.mpr (finiteCalls.mem_toFinset.mpr ⟨budget, present⟩)))
  exact ⟨budget + 1, completes_if_hit source rules seed hit (budget + 1) 0 (Nat.zero_le _) (by omega)⟩

end Mettapedia.GSLT.Compilation.DemandCompletion
