module

public import Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleByValue
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleHeldRuns

/-!
# Comparison: the MeTTa surface realizes call-by-value and call-by-name on one workload

The abstract strategy model of `GSLT.Dynamics.EffectfulDemandAgreement` predicts what a client that
uses a bound computation twice observes under each strategy. For the bound computation `two`, which
chooses `1` or `2` and emits nothing, and the client that pairs its two uses:

* call-by-value (and call-by-need, since nothing is emitted before the first use) yields the pairs
  `(1, 1)` and `(2, 2)`;
* call-by-name yields all four pairs.

The MeTTa surface of the constraint-multiset-rewriting development runs the program
`(= (two) (superpose 1 2)) (= (dup $x) (pair $x $x)) !(dup (two))` to exactly these bags:

* by value at every position, the run ends with the call-by-value outcome
  (`byValue_realizes_callByValue`, from `ExampleByValue.byValue_example`);
* with `dup` holding its argument and held text running where a value is wanted, the run ends with
  the call-by-name outcome (`heldRuns_realizes_callByName`, from `ExampleHeldRuns.runs_example`).

This is an operational correspondence on one workload, not a general simulation between the
surface and the abstract model, and the strategy here is chosen by the reading and the declaration,
not by a program value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyRealization

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration

/-- The bound computation: choose `1` or `2`, emitting nothing. -/
def two : Comp Unit ℤ := [(1, []), (2, [])]

/-- The values a client using `two` twice observes under a strategy. -/
def observed (strategy : Strategy) : List (List ℤ) :=
  List.map Prod.fst (run Comp.pure [] two strategy 2)

theorem observed_eager : observed .eager = [[1, 1], [2, 2]] := by decide

theorem observed_lazy : observed .lazy = [[1, 1], [2, 2]] := by decide

theorem observed_resample : observed .resample = [[1, 1], [1, 2], [2, 1], [2, 2]] := by decide

/-- The answer the surface gives for a pair of values. -/
def pairAnswer : List ℤ → Set MClosed
  | [a, b] => {ctuple [csym "pair", cnum a, cnum b]}
  | _ => ∅

/-- **By value, the surface realizes call-by-value.** -/
theorem byValue_realizes_callByValue :
    ∃ C, Runs ExampleHeld.D (elaborate (ExampleHeld.reading false) ExampleByValue.surfaceV) ExampleHeld.supply
        (Config.initial (fun _ => 0)
          (elabQuery (ExampleHeld.reading false) ExampleByValue.surfaceV ExampleHeld.querySurface)) C ∧
      Config.Quiescent (D := ExampleHeld.D) (elaborate (ExampleHeld.reading false) ExampleByValue.surfaceV)
        ExampleHeld.supply C ∧
      Config.answers (D := ExampleHeld.D) C = ((observed .eager : List (List ℤ)) : Multiset (List ℤ)).map pairAnswer := by
  obtain ⟨C, runs, quiescent, answers⟩ := ExampleByValue.byValue_example
  refine ⟨C, runs, quiescent, ?_⟩
  rw [answers, observed_eager]
  have perm : ([[1, 1], [2, 2]] : List (List ℤ)).Perm [[2, 2], [1, 1]] := by decide
  rw [Multiset.coe_eq_coe.mpr perm]
  rfl

/-- **With held text running at each use, the surface realizes call-by-name.** -/
theorem heldRuns_realizes_callByName :
    ∃ C, Runs ExampleHeld.D (elaborate (ExampleHeld.reading true) ExampleHeld.surface) ExampleHeld.supply
        (Config.initial (fun _ => 0)
          (elabQuery (ExampleHeld.reading true) ExampleHeld.surface ExampleHeld.querySurface)) C ∧
      Config.Quiescent (D := ExampleHeld.D) (elaborate (ExampleHeld.reading true) ExampleHeld.surface)
        ExampleHeld.supply C ∧
      Config.answers (D := ExampleHeld.D) C = ((observed .resample : List (List ℤ)) : Multiset (List ℤ)).map pairAnswer := by
  obtain ⟨C, runs, quiescent, answers⟩ := ExampleHeldRuns.runs_example
  refine ⟨C, runs, quiescent, ?_⟩
  rw [answers, observed_resample]
  have perm : ([[1, 1], [1, 2], [2, 1], [2, 2]] : List (List ℤ)).Perm [[2, 1], [2, 2], [1, 1], [1, 2]] := by
    decide
  rw [Multiset.coe_eq_coe.mpr perm]
  rfl

/-- **The two readings differ exactly as the strategies do**: `two` is not thunkable, so the
abstract model separates call-by-value from call-by-name, and the surface's two bags differ in
size. -/
theorem readings_differ_as_strategies :
    observed .eager ≠ observed .resample ∧ (observed .eager).length = 2 ∧ (observed .resample).length = 4 := by
  decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyRealization
