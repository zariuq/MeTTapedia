module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows
public import Mettapedia.GSLT.Compilation.RootRewritesOnTheStep

/-!
# A computed condition on the machine: a positive example and a control

One rule with one computed condition, run on the machine on rows. `keepEven` takes a row `1 x`, asks
the condition `1 := 8(x)` (the parity function `8` gives `1` at an even symbol and `0` at an odd one),
and makes `3 x`. The answers compute the parity row at the bound argument (`parityAnswers`); they are
sound for the parity relation (`parity_sound`).

## Positive: the condition is computed and the step theory agrees

* `machine_runs_even`: the abstract machine, through its condition instruction, runs the store
  holding `1 4` to quiescence with `3 4`; `run_even` is the evaluator's run, as the derivation proves
  it must be.
* `even_fires` and `even_theory_step`: that firing is one firing of the machine, and one step of the
  Transform program of `keepEven` at the parity relation's graph, from every state that reads as the
  store's bag.

## Control: the condition read as always true

* `odd_no_firing`: at the store holding `1 3` the machine finds no firing: the parity row it computes
  is `8 3 0`, which the condition's call row `8 3 1` does not match.
* `odd_no_theory_step`: the Transform program has no step there either.
* `always_true_fires`: reading the condition as always true (`keepAll`, the rule without its
  condition) makes the machine fire at the store holding `1 3` and publish `3 3`, a step the Transform
  program does not take. The condition changes the report.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.Examples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState inst written mem_vars_app_cases mem_vars_tail
  not_mem_vars_const)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Relations relationGraph groundRow
  programSystem RelationStep rewritesBy_relations_iff readsBag_backward_determined
  makesDetermined_of_writes)
open RuleSyntax.Machines (ReadsBag row_of_singleton)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm symTerm)
open NamesOnTheStep (Expr)
open Rows (Bindings matcher semantics answers bagOf program Fragment exists_readsBag theory_step_of_fires
  positive)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-! ## The program -/

/-- The parity of a number: `1` when even, `0` when odd. -/
def parity (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0

/-- **The parity relation**: function `8` relates a symbol to the symbol of its parity. -/
def parityRelation : Relations := fun f arguments value =>
  f = 8 ∧ ∃ n, arguments = [.sym n] ∧ value = .sym (parity n)

/-- The unknown `x`. -/
def x : RTm := .var 0

/-- **The condition `1 := 8(x)`**: `x` is even. -/
def evenCondition : Condition ℕ RTm := ⟨symTerm 1, 8, [x]⟩

/-- **Take `1 x`, ask that `x` is even, make `3 x`.** -/
def keepEven : RuleWithCondition ℕ RTm :=
  ⟨⟨PUnit.unit, ⟨[appTerm (symTerm 1) x], [], [], [], [appTerm (symTerm 3) x]⟩, []⟩, [evenCondition]⟩

/-- **The condition read as always true**: the same rule without its condition. -/
def keepAll : RuleWithCondition ℕ RTm := ⟨keepEven.rule, []⟩

/-- **The answers**: at bindings that give the argument a symbol, the parity row of that symbol. -/
def parityAnswers : Condition ℕ RTm → Bindings → List Expr := fun c θ =>
  match c.name, c.arguments with
  | 8, [argument] =>
      match matcher.instantiate θ argument with
      | some (.sym n) => [groundRow 8 [.sym n] (.sym (parity n))]
      | _ => []
  | _, _ => []

/-- The parity row at the bound argument, as a partial function. -/
def parityPoint : Condition ℕ RTm → Bindings → Option Expr := fun c θ =>
  match c.name, c.arguments with
  | 8, [argument] =>
      match matcher.instantiate θ argument with
      | some (.sym n) => some (groundRow 8 [.sym n] (.sym (parity n)))
      | _ => none
  | _, _ => none

/-- **The parity answers are answers by a partial function**, so the parity condition is a
determinate goal (`condition_determinate`). -/
theorem parity_determinate : answers parityAnswers = Answers.ofFunction RuleSyntax.ComputedConditions.rows parityPoint := by
  unfold answers Answers.ofFunction
  congr 1
  funext c θ
  unfold parityAnswers parityPoint
  split
  · split <;> rfl
  · rfl

/-- **The answers offer only rows of the parity relation.** -/
theorem parity_sound : Sound semantics (answers parityAnswers) (relationGraph parityRelation) := by
  intro c θ point inside
  change point ∈ parityAnswers c θ at inside
  unfold parityAnswers at inside
  split at inside
  · split at inside
    · rename_i n _
      rw [List.mem_singleton] at inside
      subst inside
      exact ⟨8, [.sym n], .sym (parity n), ⟨rfl, n, rfl, rfl⟩, rfl⟩
    · cases inside
  · cases inside

theorem keepEven_restricted : keepEven.RangeRestrictedWith := by
  intro t member y mentions
  have made : t = appTerm (symTerm 3) x := by simpa [written, keepEven] using member
  subst made
  left
  refine ⟨appTerm (symTerm 1) x, by simp [keepEven], ?_⟩
  rcases mem_vars_app_cases mentions with inHead | inTail
  · exact absurd inHead not_mem_vars_const
  · exact mem_vars_tail inTail

theorem keepEven_fragment : Fragment [keepEven] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro ρ inside <;> rw [List.mem_singleton] at inside <;> subst inside
  · rfl
  · rfl
  · exact keepEven_restricted

/-! ## Positive: the condition is computed -/

/-- The store holding `1 4`. -/
def evenStore : Store Expr := ⟨[(0, .app (.sym 1) (.sym 4))], 1⟩

/-- The store holding `3 4`, as the machine publishes it. -/
def evenFinal : Store Expr := ⟨[(1, .app (.sym 3) (.sym 4))], 2⟩

/-- **The abstract machine runs the store holding `1 4` to quiescence with `3 4`**, asking the
condition through its condition instruction. -/
theorem machine_runs_even :
    (BoundedDeterministicRun.run (step matcher (answers parityAnswers) [keepEven]) 100 (.run 5 evenStore)).outcome? =
      some (.quiescent evenFinal) := by
  decide +kernel

/-- **The evaluator's run is the machine's.** -/
theorem run_even : run matcher (answers parityAnswers) [keepEven] 5 evenStore = .quiescent evenFinal :=
  (driver_sound matcher (answers parityAnswers) [keepEven] 5 100 evenStore _ machine_runs_even).symm

theorem even_firings :
    (firings matcher (answers parityAnswers) [keepEven] evenStore).map (fun f => publish evenStore f.2.base) =
      [evenFinal] := by
  decide +kernel

/-- **One firing of the machine** from the store holding `1 4` publishes `3 4`. -/
theorem even_fires : Fires matcher (answers parityAnswers) [keepEven] evenStore evenFinal := by
  have found : evenFinal ∈ (firings matcher (answers parityAnswers) [keepEven] evenStore).map
      (fun f => publish evenStore f.2.base) := by
    rw [even_firings]
    exact List.mem_singleton_self _
  obtain ⟨f, inside, same⟩ := List.mem_map.mp found
  exact (fires_iff _ _ _ _ _).mpr ⟨f, inside, same.symm⟩

/-- **That firing is one step of the Transform program** of `keepEven` at the parity relation's graph,
from every state that reads as the store's bag. -/
theorem even_theory_step {O : Type} [DecidableEq O] [Infinite O] {st : SState O}
    (reads : ReadsBag st (bagOf evenStore)) :
    ∃ st', (programSystem O (program parityRelation [keepEven])).Step st st' ∧ ReadsBag st' (bagOf evenFinal) :=
  theory_step_of_fires keepEven_fragment parity_sound ⟨by simp [evenStore], by simp [evenStore]⟩ reads even_fires

/-! ## Control: the condition read as always true -/

/-- The store holding `1 3`. -/
def oddStore : Store Expr := ⟨[(0, .app (.sym 1) (.sym 3))], 1⟩

/-- The store holding `3 3`. -/
def oddFinal : Store Expr := ⟨[(1, .app (.sym 3) (.sym 3))], 2⟩

/-- **With the condition computed, the machine finds no firing at `1 3`.** -/
theorem odd_no_firing : firings matcher (answers parityAnswers) [keepEven] oddStore = [] := by
  decide +kernel

/-- **The Transform program has no step at `1 3`**: the condition asks that `3` be even. -/
theorem odd_no_theory_step {O : Type} [DecidableEq O] {st st' : SState O}
    (reads : ReadsBag st (bagOf oddStore)) :
    ¬ (programSystem O (program parityRelation [keepEven])).Step st st' := by
  rintro ⟨g, admitted, rfl⟩
  obtain ⟨bag', rewrites, _⟩ := readsBag_backward_determined reads g admitted
    (makesDetermined_of_writes (positive keepEven_fragment g.rule g.member).2.2)
  obtain ⟨ρ, inside, θ, rest, split, _, _, asks, _⟩ :=
    rewritesBy_relations_iff.mp ⟨g.rule, g.member, rewrites⟩
  rw [Set.mem_ofPred_eq, List.mem_singleton] at inside
  subst inside
  obtain ⟨matched, -⟩ := row_of_singleton split
  have bound : θ 0 = .sym 3 := by
    change Expr.app (.sym 1) (θ 0) = .app (.sym 1) (.sym 3) at matched
    exact (Expr.app.inj matched).2
  obtain ⟨-, n, arguments, value⟩ := asks evenCondition (List.mem_singleton_self _)
  change [θ 0] = [Expr.sym n] at arguments
  rw [bound, List.cons.injEq, Expr.sym.injEq] at arguments
  obtain ⟨rfl, -⟩ := arguments
  change Expr.sym 1 = .sym (parity 3) at value
  exact absurd value (by decide)

/-- **Reading the condition as always true makes the machine fire at `1 3`**, publishing `3 3`. -/
theorem always_true_fires : Fires matcher (answers parityAnswers) [keepAll] oddStore oddFinal := by
  have computed : (firings matcher (answers parityAnswers) [keepAll] oddStore).map
      (fun f => publish oddStore f.2.base) = [oddFinal] := by
    decide +kernel
  have found : oddFinal ∈ (firings matcher (answers parityAnswers) [keepAll] oddStore).map
      (fun f => publish oddStore f.2.base) := by
    rw [computed]
    exact List.mem_singleton_self _
  obtain ⟨f, inside, same⟩ := List.mem_map.mp found
  exact (fires_iff _ _ _ _ _).mpr ⟨f, inside, same.symm⟩

/-- **The control**: the machine reading the condition as always true takes a step from `1 3` that the
Transform program of the rule with its condition does not take, while the machine with the condition
computed finds no firing there. -/
theorem always_true_changes_the_report {O : Type} [DecidableEq O] {st : SState O}
    (reads : ReadsBag st (bagOf oddStore)) :
    Fires matcher (answers parityAnswers) [keepAll] oddStore oddFinal ∧
      (∀ s', ¬ Fires matcher (answers parityAnswers) [keepEven] oddStore s') ∧
      ∀ st', ¬ (programSystem O (program parityRelation [keepEven])).Step st st' := by
  refine ⟨always_true_fires, ?_, fun st' => odd_no_theory_step reads⟩
  intro s' fired
  obtain ⟨f, inside, _⟩ := (fires_iff _ _ _ _ _).mp fired
  rw [odd_no_firing] at inside
  cases inside

/-- The control's states exist: some state reads as the bag of `1 3`. -/
theorem control_instance : ∃ st : SState ℕ, ReadsBag st (bagOf oddStore) :=
  exists_readsBag oddStore (by simp [Store.Distinct, oddStore])

end Mettapedia.Machines.TIsa.Derivation.Conditions.Examples
