module

public import Mettapedia.GSLT.Compilation.DemandCompletion

/-!
# A reference runner for the emitted Transform program

At a current term, saturate the seed and demand rules of the emitted
program as a table. Each answer for a selected move relation is the
output of a commit. The soundness and completeness theorems concern the
compiler's `Moves` relation. The existing correspondence realizes every
computed move by actual firings of `runRules`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandRunner

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.DemandExecution
open Mettapedia.GSLT.Compilation.DemandSaturation
open Mettapedia.GSLT.Compilation.DemandCompletion
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.OpenEnded
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic (Tm inst)
open RuleSyntax.ComputedConditions
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (unknowns_appTerm unknowns_symTerm)

def readRules (program : List Clause) (moves : List ℕ) : Rules :=
  moves.map seedRule ++ demandRules program

theorem readRules_executable {program : List Clause} (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) :
    ExecutableReads (readRules program moves) := by
  intro rule inside
  rcases List.mem_append.mp inside with seed | demanded
  · obtain ⟨relation, _, rfl⟩ := List.mem_map.mp seed
    refine ⟨[currentRow (.var 0)], [demandRow relation (.var 0)], [], rfl, ?_⟩
    apply ready_of_restricted (by trivial)
    apply readRule_restricted_one
    simp [currentRow, demandRow]
  · exact demandRules_executable moded rule demanded

private theorem bag_run_in_closure {R : Relations} {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) {before after : Multiset Expr}
    (path : (bagSystem R rules).MultiStep before after)
    (initial : ∀ row ∈ before, row ∈ closure R rules seed) :
    ∀ row ∈ after, row ∈ closure R rules seed := by
  revert initial
  refine multiStep_rec (S := bagSystem R rules)
    (fun (start finish : Multiset Expr) => (∀ row ∈ start, row ∈ closure R rules seed) →
      ∀ row ∈ finish, row ∈ closure R rules seed)
    (fun _ init => init) ?_ path
  intro first _ _ step _ ih present
  obtain ⟨rule, belongs, fired⟩ := step
  obtain ⟨reads, produce, conditions, rfl, _⟩ := executable rule belongs
  obtain ⟨θ, available, holds, rfl⟩ := readRule_fired fired
  apply ih
  intro row inBag
  rcases Multiset.mem_add.mp inBag with new | old
  · let firing : Firing R rules := ⟨readRule reads produce conditions, belongs, θ, holds⟩
    apply SetStoreClosure.closure_closed consequence seed.toFinset firing
    constructor
    · intro needed member
      obtain ⟨p, uses, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
      exact present _ (available p uses)
    · exact List.mem_toFinset.mpr new
  · exact present row old

private theorem closure_sound {R : Relations} (program : List Clause) (moves : List ℕ) (input : Expr) :
    ∀ row ∈ closure R (readRules program moves) [current input], RowSound R program row := by
  let soundRows : Set Expr := {row | RowSound R program row}
  have included : closure R (readRules program moves) [current input] ⊆ soundRows := by
    apply (ChaoticIteration.isLeast_target (fun firing : Firing R (readRules program moves) =>
      SetStoreClosure.action (consequence firing)) ([current input].toFinset : Set Expr)).2
    constructor
    · intro row present
      obtain rfl := List.mem_singleton.mp (List.mem_toFinset.mp present)
      exact rowSound_current _
    · rintro ⟨rule, member, θ, held⟩ row ⟨enabled, produced⟩
      rcases List.mem_append.mp member with seed | demanded
      · obtain ⟨relation, _, rfl⟩ := List.mem_map.mp seed
        have rowIs : row = demand relation (θ 0) := by
          simpa [consequence, seedRule, readRule] using List.mem_toFinset.mp produced
        rw [rowIs]
        exact rowSound_demand _ _
      · obtain ⟨reads, produce, conditions, rfl⟩ := demandRules_read demanded
        let bag : Multiset Expr := reads.map (inst θ)
        have sound : ∀ value ∈ bag, RowSound R program value := fun value found =>
          enabled (List.mem_toFinset.mpr found)
        have fired := readRule_fires (R := R) (bag := bag) (read := reads) (produce := produce)
          (θ := θ) (fun p inside => List.mem_map_of_mem inside) held
        obtain ⟨adds, same, good⟩ := fired_sound demanded sound fired
        have sameAdds : adds = (produce.map (inst θ) : Multiset Expr) := add_right_cancel same.symm
        exact (good row (sameAdds ▸ List.mem_toFinset.mp produced)).1
  exact fun _ present => included present

private theorem answer_in_closure {R : Relations} {program : List Clause} {moves : List ℕ}
    (executable : ExecutableReads (readRules program moves))
    {input output : Expr} {relation : ℕ} (selected : relation ∈ moves)
    (derived : Derives R program relation input output) :
    answer relation input output ∈ closure R (readRules program moves) [current input] := by
  let seed := [current input]
  have seeded : demand relation input ∈ closure R (readRules program moves) seed := by
    let firing : Firing R (readRules program moves) :=
      ⟨seedRule relation, List.mem_append_left _ (List.mem_map.mpr ⟨relation, selected, rfl⟩),
        fun _ => input, by simp [seedRule, readRule]⟩
    apply SetStoreClosure.closure_closed consequence seed.toFinset firing
    refine ⟨?_, by simp [consequence, firing, seedRule, readRule]⟩
    intro read present
    apply SetStoreClosure.seed_subset_closure consequence seed.toFinset
    simpa [consequence, firing, seedRule, readRule, seed] using present
  obtain ⟨depth, derivation⟩ := derived
  obtain ⟨finished, path, present⟩ :=
    answers_reachable depth derivation (bag := {demand relation input}) (by simp)
  have steps := multiStep_mono (R := R) (larger := readRules program moves)
    (fun rule inside => List.mem_append_right _ inside) path
  exact bag_run_in_closure executable seed steps (by
    intro row member
    obtain rfl := Multiset.mem_singleton.mp member
    exact seeded) _ present

def answerOutput (moves : List ℕ) (input : Expr) : Expr → Option Expr
  | .app (.sym 9) (.app (.sym relation) (.app queried value)) =>
      if relation ∈ moves ∧ queried = input then some value else none
  | _ => none

theorem answerOutput_some_iff (moves : List ℕ) (input row output : Expr) :
    answerOutput moves input row = some output ↔
      ∃ relation ∈ moves, row = answer relation input output := by
  constructor
  · intro found
    unfold answerOutput at found
    split at found
    next relation queried value =>
      split at found
      next holds =>
        obtain ⟨selected, rfl⟩ := holds
        obtain rfl := Option.some.inj found
        exact ⟨relation, selected, rfl⟩
      next _ => cases found
    next => cases found
  · rintro ⟨relation, selected, rfl⟩
    simp [answerOutput, answer, selected]

def outputs (moves : List ℕ) (input : Expr) (rows : List Expr) : List Expr :=
  (rows.filterMap (answerOutput moves input)).eraseDups

theorem mem_outputs_iff {moves : List ℕ} {input output : Expr} {rows : List Expr} :
    output ∈ outputs moves input rows ↔ ∃ relation ∈ moves, answer relation input output ∈ rows := by
  simp only [outputs, List.mem_eraseDups, List.mem_filterMap, answerOutput_some_iff]
  constructor
  · rintro ⟨_, present, relation, selected, rfl⟩
    exact ⟨relation, selected, present⟩
  · rintro ⟨relation, selected, present⟩
    exact ⟨_, present, relation, selected, rfl⟩

def runQuery {R : Relations} (source : AnswerSource R) (program : List Clause)
    (moves : List ℕ) (input : Expr) (fuel : ℕ) : RunResult :=
  run source (readRules program moves) [current input] fuel

def successors {R : Relations} (source : AnswerSource R) (program : List Clause) (moves : List ℕ)
    (input : Expr) (fuel : ℕ) : List Expr :=
  outputs moves input (runQuery source program moves input fuel).rows

theorem moves_sound {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) {moves : List ℕ} {input output : Expr} {fuel : ℕ}
    (present : output ∈ successors source program moves input fuel) :
    Moves R program moves input output := by
  obtain ⟨relation, selected, present⟩ := mem_outputs_iff.mp present
  have inClosure := run_sound source (readRules_executable moded moves) [current input] fuel present
  exact ⟨relation, selected, (closure_sound program moves input _ inClosure).1 _ _ _ rfl⟩

theorem moves_eventually_listed {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) {moves : List ℕ} {input output : Expr}
    (moved : Moves R program moves input output) :
    ∃ budget, ∀ later ≥ budget, output ∈ successors source program moves input later := by
  let rules := readRules program moves
  let seed := [current input]
  have ready := readRules_executable moded moves
  obtain ⟨relation, selected, derived⟩ := moved
  have inClosure := answer_in_closure ready selected derived
  obtain ⟨budget, present⟩ := tableAt_complete source ready seed inClosure
  refine ⟨budget, fun later le => mem_outputs_iff.mpr ⟨relation, selected, ?_⟩⟩
  have spec := run_spec source ready seed later
  change answer relation input output ∈ (run source rules seed later).rows
  cases state : run source rules seed later with
  | pending _ _ =>
      rw [state] at spec
      exact spec.2.symm ▸ tableAt_monotone source rules seed le _ present
  | complete rows =>
      rw [state] at spec
      have member : answer relation input output ∈ (↑rows.toFinset : Set Expr) := by
        rw [spec]
        exact inClosure
      exact List.mem_toFinset.mp member

theorem moves_iff {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) (moves : List ℕ) (input output : Expr) :
    (∃ fuel, output ∈ successors source program moves input fuel) ↔ Moves R program moves input output :=
  ⟨fun ⟨_, found⟩ => moves_sound source moded found, fun moved => by
    obtain ⟨budget, fromHere⟩ := moves_eventually_listed source moded moved
    exact ⟨budget, fromHere budget le_rfl⟩⟩

theorem completed_moves_iff {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) {moves : List ℕ} {input output : Expr} {fuel : ℕ} {rows : List Expr}
    (done : runQuery source program moves input fuel = .complete rows) :
    output ∈ outputs moves input rows ↔ Moves R program moves input output := by
  constructor
  · intro found
    apply moves_sound source moded (fuel := fuel)
    simpa only [successors, done, RunResult.rows] using found
  · rintro ⟨relation, selected, derives⟩
    have spec := run_spec source (readRules_executable moded moves) [current input] fuel
    change run source (readRules program moves) [current input] fuel = .complete rows at done
    rw [done] at spec
    refine mem_outputs_iff.mpr ⟨relation, selected, List.mem_toFinset.mp ?_⟩
    have member : answer relation input output ∈ (↑rows.toFinset : Set Expr) := by
      rw [spec]
      exact answer_in_closure (readRules_executable moded moves) selected derives
    exact member

/-- An enumerated move is realized by firings of the actual emitted
program, including its commit, from any already related target bag. -/
theorem runRules_realize {R : Relations} (source : AnswerSource R) {program : List Clause}
    (moded : ∀ c ∈ program, Moded c) {moves : List ℕ} {input output : Expr} {fuel : ℕ}
    (present : output ∈ successors source program moves input fuel)
    {bag : Multiset Expr} (currentRow : AtRow R program input bag) :
    ∃ next : Multiset Expr, (bagSystem R (runRules program moves)).MultiStep bag next ∧
      AtRow R program output next :=
  forward currentRow (moves_sound source moded present)

end Mettapedia.GSLT.Compilation.DemandRunner
