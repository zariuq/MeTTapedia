module

public import Mettapedia.Machines.BranchLocalNeed.LocalStepFrontier
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedStrategies
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderDeclaration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyTyping

/-!
# Passing the choice of sharing as a program

A caller computes a function taking a suspended provider selection and a
client. Sharing the policy, sharing the selected provider and sharing the
answer of a provider call are different operations.

Typing transfers to extensions of the wire declarations. Execution here is
the existing polarized Need machine with the MIL service, not an assertion
about the executor of every such extension.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderStrategies

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeed Presentation.PolarizedNeedMachine
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload

variable {n v k : Nat}

abbrev Program (n v k : Nat) := Computation Tower.Head Operation Event n v k

open Strategies

def twice (a : Tower.Tm n) (b : Tower.Tm (n + 1)) : Program n v k :=
  .valueLambda
    (.sequenceSigma (.nativeApply (.forceThunk (.variable 0)) a)
      (.nativeApply (.forceThunk (.variable 0)) b))

def calls (selector : Program n v k) (a b : Candidate) : Program n v k :=
  usePolicy selector selectProvider (twice (candidateTerm a) (candidateTerm b))

def experiment (a b : Candidate) : Program n v k := calls menu a b

variable (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n) (Ξ : Fin k → CTy Tower.Head n)

theorem twice_typed {a : Tower.Tm n} {b : Tower.Tm (n + 1)}
    (first : FormationSensitive.Typing NativeWireData.rules Γ a NativeWireData.dataType)
    (second : FormationSensitive.Typing NativeWireData.rules (.snoc Γ NativeWireData.dataType)
      b NativeWireData.dataType) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (twice a b)
      (client providerType (.returns (.native pairType))) := by
  apply ComputationTyping.valueLambda (.thunk (provider_type_formed Γ))
    (.returns (.native (pair_type_formed Γ)))
  apply ComputationTyping.sequenceSigma (pair_type_formed Γ)
  · exact .nativeApply (B := .returns (.native NativeWireData.dataType))
      (.forceThunk (.variable 0)) first
  · exact .nativeApply (B := .returns (.native NativeWireData.dataType))
      (.forceThunk (.variable 0)) second

theorem calls_typed {selector : Program n v k}
    (typed : ComputationTyping NativeWireData.rules signature Γ Δ Ξ selector
      (policy providerType (.returns (.native pairType)))) (a b : Candidate) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ
      (calls selector a b) (.returns (.native pairType)) :=
  usePolicy_typed typed (selectProvider_typed ..)
    (twice_typed _ _ _ (NativeWireData.encode_typing _ _) (NativeWireData.encode_typing _ _))

theorem experiment_typed (a b : Candidate) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ
      (experiment a b) (.returns (.native pairType)) :=
  calls_typed Γ Δ Ξ
    (menu_typed (provider_type_formed Γ) (.returns (.native (pair_type_formed Γ)))) a b

open Mettapedia.Languages.MeTTa.PrimeCandidates.SharedJudgmentFragment

theorem experiment_under_extension (language : Assembly)
    (preserved : DeclarationsPreserved language) (a b : Candidate) :
    ComputationTyping language.rules signature Γ Δ Ξ
      (experiment a b) (.returns (.native pairType)) :=
  ComputationTyping.transfer (Atlas.StrategyTyping.wire_requirements language preserved)
    (experiment_typed Γ Δ Ξ a b)

theorem no_domain_fault (s : Scope) (a b : Candidate) (fault : Fault Empty) (fuel : Nat) :
    .retryableFault (.domain fault) ∉
      NeedLocalSteps.answers (extension (primitive MILCheckedChain.learned.target s))
        fuel (initial (experiment a b)) := by
  intro observed
  obtain ⟨native, _⟩ := answers_domain_fault_native
    (primitive_sound MILCheckedChain.learned.target s .nil)
    (initial_typed (experiment_typed .nil Fin.elim0 Fin.elim0 a b)) observed
  exact native.elim

abbrev Service := Operation → Tower.Tm 0 → Tower.Tm 0
abbrev State := PolarizedNeedProviderWorkload.Machine

def api (eval : Service) : NeedExtension Tower.Head Operation Event Empty Empty 0 :=
  extension (fun op x => .value (eval op x))

def run (eval : Service) (fuel : Nat) (states : List State) :=
  NeedLocalSteps.runFrontier (api eval) fuel states

theorem run_add (eval : Service) (m n : Nat) (states : List State) :
    run eval (m + n) states = run eval n (run eval m states) :=
  NeedLocalSteps.runFrontier_add (api eval) m n states

def probe (m : State) := (nativeResult m, effects m)

def paths := ProviderDeclaration.histories .need ++ ProviderDeclaration.histories .name

def ask (eval : Service) (a : Tower.Tm 0) : Tower.Tm 0 :=
  eval .check (subst Fin.elim0 a)

def answer (earlier later : Service) (a : Tower.Tm 0) (b : Tower.Tm 1) : Tower.Tm 0 :=
  let x := ask earlier a
  .pair x (later .check (subst (Fin.cases x Fin.elim0) b))

def start (a : Tower.Tm 0) (b : Tower.Tm 1) :=
  [initial (usePolicy menu selectProvider (twice a b))]

set_option maxHeartbeats 600000 in
/-- The second argument is open in the first reply. The earlier and later
services are independent. Events and results are observed together. -/
theorem live_exact (earlier later : Service) (a : Tower.Tm 0) (b : Tower.Tm 1) :
    (run later 11 (run earlier 33 (start a b))).map probe =
      paths.map (fun h => (some (answer earlier later a b), h)) := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 600000 in
/-- The partial machines agree even when the two services disagree everywhere. -/
theorem before_read (old current : Service) (a : Tower.Tm 0) (b : Tower.Tm 1) :
    run old 24 (start a b) = run current 24 (start a b) := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 600000 in
/-- At this cut the only read was the first one. This is equality of
full states, not just of their emitted events. -/
theorem first_only (old : Service) (a : Tower.Tm 0) (b : Tower.Tm 1) :
    run old 33 (start a b) = run (fun _ _ => ask old a) 33 (start a b) := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 600000 in
theorem paused (s : Service) (a : Tower.Tm 0) (b : Tower.Tm 1) :
    (run s 33 (start a b)).map (fun m => (isHalted m, nativeResult m, effects m)) =
      [(false, none, [.selecting, .called false]),
       (false, none, [.selecting, .called true]),
       (false, none, [.selecting, .called false, .selecting]),
       (false, none, [.selecting, .called true, .selecting])] := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 600000 in
theorem final_clock (s t : Service) (a : Tower.Tm 0) (b : Tower.Tm 1) :
    (run t 11 (run s 33 (start a b))).map (fun m => (isHalted m, m.work.transitions)) =
      [(true,43), (true,43), (true,40), (true,40), (true,40), (true,40)] := by
  run_tac ProviderDeclaration.byConversion

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderStrategies
