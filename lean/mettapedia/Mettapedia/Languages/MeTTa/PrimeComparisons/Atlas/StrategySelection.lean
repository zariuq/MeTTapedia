module

public import Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.PolarizedNeedProviderWorkload

/-!
# Comparison: evaluating a shared computation, in a Prime candidate and in tMeTTa

Two executed tests choose how a bound computation that is used twice is
evaluated.

* **The call-by-need workload of the declaration-based Prime candidate**
  (`PolarizedNeedProviderWorkload`) selects a provider, announcing
  `selecting`, and calls it on two candidates, each call announcing the
  provider.  `letNeed` evaluates the selection once and shares it; applying
  the selection at each call re-evaluates it.  Every branch returns the same
  checked pair.
* **CeTTa's tMeTTa strategy test** declares an evaluation strategy for the head
  `App` in the space:
  - `(seq function)` substitutes the unevaluated argument and evaluates it at
    each use (call-by-name);
  - `(seq function argument)` evaluates it once before the call
    (call-by-value);
  - `delay` evaluates it once, at the first use (call-by-need).

  The argument chooses `red` or `blue`, or has no result.

Both are instances of the client of `EffectfulDemandAgreement`: call-by-name,
call-by-value and call-by-need for a nondeterministic computation with events,
that is, run-time choice against call-time choice (Hennessy and Ashcroft 1977;
Søndergaard and Sestoft 1990).  The Prime traces below are proved observations
of the call-by-need machine, and the tMeTTa lines are the test's expected
output.

* **Correlation.**  tMeTTa's test observes the correlation that call-time
  choice creates in values.  The Prime workload observes it only in events and
  multiplicities, because its value is the same in every branch
  (`prime_values_constant`).
* **Events.**  Sharing announces the selection once; call-by-name announces it
  at each use (`prime_shared_traces`, `prime_fresh_traces`).  tMeTTa's test
  emits no events.
* **What neither test observes**: when a call-by-need computation runs.  With
  no event before the first use, call-by-value and call-by-need agree once the
  value is used (`EffectfulDemandAgreement.eager_eq_lazy_of_used`).  tMeTTa's
  `delay` and call-by-value lines therefore coincide
  (`tmetta_delay_eq_function_argument`), and the Prime workload has no
  call-by-value program.
* **A client that chooses the strategy.**  A client that chooses between the
  two tMeTTa declarations once and keeps the choice for two calls shares the
  selection; one that chooses for each call re-evaluates it.  The multisets of
  outcomes differ, 20 outcomes against 36 (`selection_kept_or_renewed`).
* **No argument in either test is thunkable.**  Each has two results, none, or
  emits an event.  For such an argument some client tells the strategies
  apart, so neither test's strategy choice could be left to an optimizer
  (`no_free_selection`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased

/-! ## tMeTTa's strategy test -/

inductive Colour where
  | red
  | blue
  deriving DecidableEq, Repr

/-- `(choices)`: `red` or `blue`, silently. -/
def choices : Comp Empty Colour := [(.red, []), (.blue, [])]

/-- `(empty)`: no result. -/
def noResult : Comp Empty Colour := []

/-- `(App (lam (Pair (idx 0) (idx 0))) (choices))`: two uses. -/
def pairOf (s : Strategy) : Comp Empty (List Colour) := run Comp.pure [] choices s 2

/-- `(App (lam Ok) (empty))`: the body never uses its argument. -/
def ignoring (s : Strategy) : Comp Empty (List Colour) := run Comp.pure [] noResult s 0

/-- `(seq function)`: four pairs. -/
theorem tmetta_function :
    pairOf .resample =
      [([.red, .red], []), ([.red, .blue], []), ([.blue, .red], []), ([.blue, .blue], [])] := by
  decide

/-- `(seq function)`: the unused argument is never run, so `Ok` is returned. -/
theorem tmetta_function_ignores : ignoring .resample = [([], [])] := by decide

/-- `(seq function argument)`: the diagonal pairs. -/
theorem tmetta_function_argument : pairOf .eager = [([.red, .red], []), ([.blue, .blue], [])] := by
  decide

/-- `(seq function argument)`: the argument has no result, so neither has the call. -/
theorem tmetta_function_argument_fails : ignoring .eager = [] := by decide

/-- `delay`: the diagonal pairs, as with `(seq function argument)`. -/
theorem tmetta_delay_eq_function_argument : pairOf .lazy = pairOf .eager :=
  (eager_eq_lazy_of_used Comp.pure choices 1).symm

/-! ## The Prime candidate's provider workload -/

open PolarizedNeedProviderWorkload

/-- The provider selection: either provider, announcing `selecting`. -/
def selection : Comp Event Bool := [(false, [.selecting]), (true, [.selecting])]

/-- Calling a provider announces it. -/
def call (provider : Bool) : Comp Event Bool := [(provider, [.called provider])]

/-- `letNeed` gives the lazy-sharing traces. -/
theorem prime_shared_traces :
    List.map Prod.snd (observations scope 64 sharedWorkload) =
      List.map Prod.snd (run call [] selection .lazy 2) := by
  rw [shared_provider_correlates]
  decide

/-- Applying the selection at each call gives the resampling traces. -/
theorem prime_fresh_traces :
    List.map Prod.snd (observations scope 64 freshWorkload) =
      List.map Prod.snd (run call [] selection .resample 2) := by
  rw [fresh_provider_selects_independently]
  decide

/-- Every branch returns the same checked pair, so the providers are seen
only in effects and multiplicity. -/
theorem prime_values_constant :
    List.map Prod.fst (observations scope 64 sharedWorkload) = List.replicate 2 (some expectedPair) ∧
      List.map Prod.fst (observations scope 64 freshWorkload) =
        List.replicate 4 (some expectedPair) := by
  rw [shared_provider_correlates, fresh_provider_selects_independently]
  exact ⟨rfl, rfl⟩

/-! ## A strategy-selecting client -/

/-- A choice between the two declarations of tMeTTa's test. -/
def declarations : Comp Empty Strategy := [(.resample, []), (.eager, [])]

/-- Two calls of the pair client.  With `eager` or `lazy` the chosen
declaration is kept for both calls; with `resample` it is chosen for each. -/
def twoCalls (s : Strategy) : Comp Empty (List (List Colour)) := run pairOf [] declarations s 2

/-- **Keeping the selection or renewing it**: 4 · 4 + 2 · 2 = 20 outcomes
against (4 + 2) · (4 + 2) = 36. -/
theorem selection_kept_or_renewed :
    (twoCalls .eager).length = 20 ∧ (twoCalls .resample).length = 36 := by
  decide

/-- **No selection in either test is free**: for each argument, some client
tells two strategies apart. -/
theorem no_free_selection :
    (∀ a, choices ≠ Comp.pure a) ∧ (∀ a, noResult ≠ Comp.pure a) ∧ (∀ a, selection ≠ Comp.pure a) ∧
      (∀ a, declarations ≠ Comp.pure a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a <;> simp [choices, noResult, selection, declarations, Comp.pure]

/-- The provider selection, in particular, is separated by some client. -/
theorem selection_separated :
    ¬ ∀ (use : Bool → Comp Event Bool) (before : List Event) (n : Nat) (s s' : Strategy),
      ((run use before selection s n : Comp Event (List Bool)) : Multiset (List Bool × List Event)) =
        (run use before selection s' n : Comp Event (List Bool)) := by
  rw [strategies_agree_iff]
  exact fun ⟨a, same⟩ => no_free_selection.2.2.1 a same

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection
