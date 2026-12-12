module

public import Mettapedia.GSLT.Compilation.DemandRunner

/-!
# Termination of emitted demand programs

Each emitted read rule makes at most one external lookup. A finite
reachable table therefore bounds all the calls that have to report
exhaustion, even when the external relation as a whole is infinite.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandTermination

open Mettapedia.GSLT.Compilation.DemandExecution
open Mettapedia.GSLT.Compilation.DemandSaturation
open Mettapedia.GSLT.Compilation.DemandCompletion
open Mettapedia.GSLT.Compilation.DemandRunner
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm)
open RuleSyntax.ComputedConditions
open RuleSyntax.ComputedConditions.Executable

private theorem readMatches_subset {small large : List Expr}
    (included : ∀ row ∈ small, row ∈ large) (reads : List Tm) :
    ∀ chosen ∈ readMatches small reads, chosen ∈ readMatches large reads := by
  induction reads with
  | nil => intro chosen present; exact present
  | cons first later ih =>
      intro chosen present
      simp only [readMatches, List.mem_flatMap, List.mem_filter, List.mem_map] at present ⊢
      obtain ⟨row, ⟨visible, matched⟩, tail, longer, rfl⟩ := present
      exact ⟨row, ⟨included row visible, matched⟩, tail, ih tail longer, rfl⟩

private theorem lookup_independent (first second : Builtins) (conditions : List (Condition ℕ Tm))
    (one : conditions.length ≤ 1) (matched : Matches) :
    lookups first conditions matched = lookups second conditions matched := by
  cases conditions with
  | nil => rfl
  | cons c rest =>
      cases rest with
      | nil =>
          simp only [lookups]
          have empty (values : List Expr) : values.flatMap (fun _ => ([] : List Lookup)) = [] :=
            List.flatMap_eq_nil_iff.mpr (by simp)
          cases findAssignment matched with
          | none => rfl
          | some _ => simp only [empty]
      | cons other later => simp at one

theorem one_lookup_per_rule {program : List Clause} {moves : List ℕ} {rule : RuleWithCondition ℕ Tm}
    (belongs : rule ∈ readRules program moves) : rule.conditions.length ≤ 1 := by
  rcases List.mem_append.mp belongs with seed | demanded
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp seed
    simp [seedRule, readRule]
  · obtain ⟨_, _, _, rfl | rfl | ⟨_, goal, _, inside⟩⟩ := mem_demandRules demanded
    · simp [entryRule, readRule]
    · simp [exitRule, readRule]
    · cases goal with
      | query c =>
          simp only [goalRules, List.mem_singleton] at inside
          subst rule
          simp [readRule]
      | ask relation input output =>
          simp only [goalRules, List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> simp [readRule]

theorem finite_lookups_of_finite_table {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (input : Expr)
    (finiteRows : (closure R (readRules program moves) [current input]).Finite) :
    (reachableLookups source (readRules program moves) [current input]).Finite := by
  classical
  let carrier := finiteRows.toFinset.toList
  let bound := (roundLookups (source.answers 0) (readRules program moves) carrier).toFinset
  refine bound.finite_toSet.subset ?_
  rintro lookup ⟨budget, invoked⟩
  simp only [roundLookups, List.mem_flatMap] at invoked
  obtain ⟨rule, member, chosen, matched, performed⟩ := invoked
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨rule, member, List.mem_flatMap.mpr ⟨chosen, ?_, ?_⟩⟩
  · apply readMatches_subset (small := tableAt source (readRules program moves) [current input] budget)
      (large := carrier) ?_ _ chosen matched
    intro row present
    exact Finset.mem_toList.mpr (finiteRows.mem_toFinset.mpr
      (tableAt_sound source (readRules_executable moded moves) [current input] budget row present))
  · rw [← lookup_independent (source.answers budget) (source.answers 0) rule.conditions
      (one_lookup_per_rule member) chosen]
    exact performed

/-- For an emitted program, finite reachable rows and eventual exhaustion
of each requested lookup suffice for the run to return a complete table. -/
theorem query_eventually_complete {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (input : Expr)
    (finiteRows : (closure R (readRules program moves) [current input]).Finite)
    (finishes : ∀ lookup ∈ reachableLookups source (readRules program moves) [current input],
      ∃ budget, source.exhausted budget lookup.1 lookup.2 = true) :
    ∃ fuel rows, runQuery source program moves input fuel = .complete rows :=
  run_eventually_complete source (readRules_executable moded moves) [current input] finiteRows
    (finite_lookups_of_finite_table source moded moves input finiteRows) finishes

/-- With finite complete builtins the finiteness of the reachable table
is exactly the termination criterion. -/
theorem query_complete_iff_finite (builtins : Builtins) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (input : Expr) :
    (∃ fuel rows, runQuery (AnswerSource.finite builtins) program moves input fuel = .complete rows) ↔
      (closure builtins.relates (readRules program moves) [current input]).Finite := by
  constructor
  · rintro ⟨fuel, rows, finished⟩
    have spec := run_spec (AnswerSource.finite builtins) (readRules_executable moded moves) [current input] fuel
    change run (AnswerSource.finite builtins) (readRules program moves) [current input] fuel =
      .complete rows at finished
    rw [finished] at spec
    rw [← spec]
    exact rows.toFinset.finite_toSet
  · intro finiteRows
    exact query_eventually_complete (AnswerSource.finite builtins) moded moves input finiteRows (fun _ _ => ⟨0, rfl⟩)

end Mettapedia.GSLT.Compilation.DemandTermination
