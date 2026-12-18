module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyTyping

/-!
# Comparison: a Prime language definition and tMeTTa under one declared observation

One observation is declared for both: in every outcome, do the two uses of the
selected computation agree?  The Prime side reads the uses from the provider
calls in the call-by-need machine's event traces; tMeTTa's side reads them from
the values of its strategy test.

* **Prime.**  For every language definition that preserves the wire-data
  declarations, the shared (call-by-need) and the re-executed (call-by-name)
  provider selections are both typed under its rules
  (`StrategyTyping.strategyTyped`).  Under the observation, sharing agrees in
  every outcome and re-execution does not (`prime_at_observer`).
* **tMeTTa.**  Call-by-value `(seq function argument)` and call-by-need `delay`
  agree in every outcome; call-by-name `(seq function)` does not
  (`tmetta_at_observer`).
* **So under this observation** the shared Prime program behaves as tMeTTa's
  `(seq function argument)` and `delay`, and the re-executed one as
  `(seq function)` (`common_observation`).  Their traces still differ: the
  Prime workload announces its selection, and the strategy test emits nothing.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommonObservation

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedProviderWorkload
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection

/-- The uses in one outcome agree. -/
def uses_agree {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | first :: rest => rest.all (· == first)

/-- **The declared observer**: the uses agree in every outcome. -/
def agreeing {α : Type} [DecidableEq α] (outcomes : List (List α)) : Bool := outcomes.all uses_agree

/-- The providers called in a trace. -/
def called (trace : List Event) : List Bool :=
  trace.filterMap fun event =>
    match event with
    | .called provider => some provider
    | .selecting => none

/-- **Prime at the observer**: sharing agrees in every outcome; re-application
does not. -/
theorem prime_at_observer :
    agreeing ((observations scope 64 sharedWorkload).map fun outcome => called outcome.2) = true ∧
      agreeing ((observations scope 64 freshWorkload).map fun outcome => called outcome.2) = false := by
  rw [shared_provider_correlates, fresh_provider_selects_independently]
  decide

/-- **tMeTTa at the observer**: `(seq function argument)` and `delay` agree in
every outcome; `(seq function)` does not. -/
theorem tmetta_at_observer :
    agreeing (List.map Prod.fst (pairOf .eager)) = true ∧ agreeing (List.map Prod.fst (pairOf .lazy)) = true ∧
      agreeing (List.map Prod.fst (pairOf .resample)) = false := by
  decide

/-- **At this observer the language's programs and tMeTTa's declarations pair
up**: sharing with `(seq function argument)` and `delay`, re-application with
`(seq function)`.  Both Prime programs are typed under the rules of every
language that preserves declarations. -/
theorem common_observation (language : SharedJudgmentFragment.Assembly)
    (preserved : SharedJudgmentFragment.DeclarationsPreserved language) :
    StrategyTyping.StrategyTyped language ∧
      agreeing ((observations scope 64 sharedWorkload).map fun outcome => called outcome.2) =
        agreeing (List.map Prod.fst (pairOf .eager)) ∧
      agreeing ((observations scope 64 sharedWorkload).map fun outcome => called outcome.2) =
        agreeing (List.map Prod.fst (pairOf .lazy)) ∧
      agreeing ((observations scope 64 freshWorkload).map fun outcome => called outcome.2) =
        agreeing (List.map Prod.fst (pairOf .resample)) := by
  obtain ⟨sharedAgrees, freshDisagrees⟩ := prime_at_observer
  obtain ⟨eagerAgrees, lazyAgrees, resampleDisagrees⟩ := tmetta_at_observer
  exact ⟨StrategyTyping.strategyTyped language preserved, sharedAgrees.trans eagerAgrees.symm,
    sharedAgrees.trans lazyAgrees.symm, freshDisagrees.trans resampleDisagrees.symm⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommonObservation
