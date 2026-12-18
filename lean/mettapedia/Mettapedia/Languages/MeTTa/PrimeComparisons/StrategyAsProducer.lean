module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderBoxing

/-!
# Choosing how often to choose the demand policy

The same higher-order operator acts at two distinct types. At the inner
type a strategy decides how to obtain a provider. At the outer type it
decides how to obtain that strategy. Sharing the strategy does not share
the provider across the two invocations.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy Comp)

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.StrategyAsProducer

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeed Presentation.PolarizedNeedMachine
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies Strategies

variable {n v k : Nat}

def twoSessions (a b : Candidate) : Program n v k :=
  .valueLambda
    (.sequenceSigma (calls (.forceThunk (.variable 0)) a b)
      (calls (.forceThunk (.variable 0)) a b))

def sessions (outer : Program n v k) (a b : Candidate) : Program n v k :=
  usePolicy outer menu (twoSessions a b)

def pairOfPairs : Tower.Tm n := .sigma pairType pairType

def inner : CTy Tower.Head n := policy providerType (.returns (.native pairType))

variable (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n) (Ξ : Fin k → CTy Tower.Head n)

theorem pairs_formed : NativeFormation NativeWireData.rules Γ pairOfPairs := by
  obtain ⟨_, u, form⟩ := pair_type_formed Γ
  obtain ⟨_, v, more⟩ := pair_type_formed (.snoc Γ pairType)
  cases u with
  | sort l =>
    cases v with
    | sort r =>
      exact ⟨.sort (.max l r), .sort _, .sigmaForm form (.sort _) more (.sort _) (.sorts _ _)⟩

theorem inner_formed : ComputationFormation NativeWireData.rules Γ inner :=
  policy_formed (provider_type_formed Γ) (.returns (.native (pair_type_formed Γ)))

theorem twoSessions_typed (a b : Candidate) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (twoSessions a b)
      (client inner (.returns (.native pairOfPairs))) := by
  apply ComputationTyping.valueLambda (.thunk (inner_formed Γ))
    (.returns (.native (pairs_formed Γ)))
  apply ComputationTyping.sequenceSigma (pairs_formed Γ)
  · exact calls_typed _ _ _ (.forceThunk (.variable 0)) a b
  · exact calls_typed _ _ _ (.forceThunk (.variable 0)) a b

theorem sessions_typed {outer : Program n v k}
    (typed : ComputationTyping NativeWireData.rules signature Γ Δ Ξ outer
      (policy inner (.returns (.native pairOfPairs)))) (a b : Candidate) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (sessions outer a b)
      (.returns (.native pairOfPairs)) :=
  usePolicy_typed typed (menu_typed (provider_type_formed Γ) (.returns (.native (pair_type_formed Γ))))
    (twoSessions_typed Γ Δ Ξ a b)

theorem programs_typed (a b : Candidate) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (sessions byNeed a b)
      (.returns (.native pairOfPairs)) ∧
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (sessions byName a b)
      (.returns (.native pairOfPairs)) :=
  ⟨sessions_typed Γ Δ Ξ (byNeed_typed (inner_formed Γ)
    (.returns (.native (pairs_formed Γ)))) a b,
   sessions_typed Γ Δ Ξ (byName_typed (inner_formed Γ)
    (.returns (.native (pairs_formed Γ)))) a b⟩

def options : Comp Event Strategy := [(.lazy, []), (.resample, [])]

open Atlas.StrategySelection (call selection)

def predicted (outer : Strategy) : List (List Event) :=
  let twiceAt := fun mode =>
    Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement.run call [] selection mode 2
  List.map Prod.snd
    (Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement.run twiceAt [] options outer 2)

def traces (eval : Service) (src : Source) :=
  (run eval 104 [initial src]).map fun m => (isHalted m, effects m)

set_option maxHeartbeats 3200000 in
theorem kept (eval : Service) (a b : Candidate) :
    traces eval (sessions byNeed a b) = (predicted .lazy).map (fun h => (true, h)) := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 4400000 in
theorem renewed (eval : Service) (a b : Candidate) :
    traces eval (sessions byName a b) = (predicted .resample).map (fun h => (true, h)) := by
  run_tac ProviderDeclaration.byConversion

variable (eval : Service) (a b : Candidate)

theorem sizes :
    (traces eval (sessions byNeed a b)).length = 20 ∧
    (traces eval (sessions byName a b)).length = 36 := by
  rw [kept, renewed]
  decide

/-- Keeping the policy does not pin the identity across invocations. -/
theorem different_providers :
    (true, [.selecting, .called false, .called false, .selecting, .called true, .called true]) ∈
      traces eval (sessions byNeed a b) := by
  rw [kept]
  decide

/-- One selection in the first session and two in the next: this mixed
history requires choosing the policy again. -/
theorem mixed :
    let h := (true, ([.selecting, .called false, .called false, .selecting, .called false,
      .selecting, .called true] : List Event))
    h ∈ traces eval (sessions byName a b) ∧ h ∉ traces eval (sessions byNeed a b) := by
  dsimp only
  rw [kept, renewed]
  decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.StrategyAsProducer
