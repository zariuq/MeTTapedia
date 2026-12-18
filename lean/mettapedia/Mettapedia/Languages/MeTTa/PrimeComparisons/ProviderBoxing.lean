module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderStrategies
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategySelection

/-!
# Where the choice is suspended

Both producers have the same type. One returns a promise to select a
provider. The other selects a provider and returns a promise to run that
one. The outer caller, the pair of requests and the client do not change.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderBoxing

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeed Presentation.PolarizedNeedMachine
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies Strategies

variable {n v k : Nat}

def strategy : Strategy → Program n v k
  | .eager => byValue
  | .lazy => byNeed
  | .resample => byName

inductive Boundary where
  | beforeChoice
  | afterChoice
  deriving DecidableEq, Repr

def boxed : Boundary → Program n v k
  | .beforeChoice => .returnValue (.thunk selectProvider)
  | .afterChoice => .emit .selecting (.choose (.returnValue (.thunk (provider false)))
      (.returnValue (.thunk (provider true))))

def pass (how : Strategy) (whereBoxed : Boundary) (consumer : Program n v k) : Program n v k :=
  usePolicy (strategy how) (boxed whereBoxed) (unboxClient consumer)

variable (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n) (Ξ : Fin k → CTy Tower.Head n)

theorem boxed_typed (b : Boundary) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (boxed b)
      (.returns (.thunk providerType)) := by
  cases b with
  | beforeChoice => exact .returnValue (.thunk (selectProvider_typed ..))
  | afterChoice =>
    exact .emit (.choose (.returnValue (.thunk (provider_typed ..)))
      (.returnValue (.thunk (provider_typed ..))))

theorem strategy_typed {C : CTy Tower.Head n}
    (how : Strategy) (c : ComputationFormation NativeWireData.rules Γ C) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (strategy how)
      (policy (.returns (.thunk providerType)) C) := by
  cases how with
  | eager => exact byValue_typed (.thunk (provider_type_formed Γ)) c
  | lazy => exact byNeed_typed (.returns (.thunk (provider_type_formed Γ))) c
  | resample => exact byName_typed (.returns (.thunk (provider_type_formed Γ))) c

theorem pass_typed {C : CTy Tower.Head n} {q : Program n v k}
    (how : Strategy) (b : Boundary) (c : ComputationFormation NativeWireData.rules Γ C)
    (typed : ComputationTyping NativeWireData.rules signature Γ Δ Ξ q (client providerType C)) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (pass how b q) C :=
  usePolicy_typed (strategy_typed Γ Δ Ξ how c) (boxed_typed Γ Δ Ξ b)
    (unboxClient_typed (provider_type_formed Γ) c typed)

theorem strict_raw_untyped :
    ¬ ComputationTyping NativeWireData.rules signature Γ Δ Ξ (strategy .eager)
      (policy providerType (.returns (.native pairType))) := by
  intro h
  obtain ⟨_, eq⟩ := (byValue_typed_iff (provider_type_formed Γ)
    (.returns (.native (pair_type_formed Γ)))).mp h
  cases eq

theorem strict_raw_fault (eval : Service) (a b : Candidate) :
    (run eval 64 [initial (calls byValue a b)]).map haltedOutcome =
      [some (.retryableFault (.domain .expectedReturnedValue)),
       some (.retryableFault (.domain .expectedReturnedValue))] := by
  run_tac ProviderDeclaration.byConversion

/-- A thunk of selection runs the choice afresh on each invocation,
even when the caller eagerly bound the thunk itself. -/
def effective (how : Strategy) : Boundary → Strategy
  | .beforeChoice => .resample
  | .afterChoice => how

open Atlas.StrategySelection (call selection)

/-- This interpreter of events belongs to the small list model. -/
def predictions (how : Strategy) (boundary : Boundary) (uses : ℕ) :=
  List.map Prod.snd (Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement.run call [] selection
    (effective how boundary) uses)

variable (how : Strategy) (boundary : Boundary) (eval : Service) (a : Tower.Tm 0) (b : Tower.Tm 1)

def observe (eval : Service) (program : Source) := (run eval 80 [initial program]).map probe

set_option maxHeartbeats 1500000 in
theorem two_uses :
    observe eval (pass how boundary (twice a b)) =
      (predictions how boundary 2).map (fun h => (some (answer eval eval a b), h)) := by
  cases how <;> cases boundary <;> run_tac ProviderDeclaration.byConversion

def ignoreProducer (x : Tower.Tm n) : Program n v k :=
  .valueLambda (.returnValue (.native x))

theorem ignore_typed {x : Tower.Tm n}
    (h : FormationSensitive.Typing NativeWireData.rules Γ x NativeWireData.dataType) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (ignoreProducer x)
      (client providerType (.returns (.native NativeWireData.dataType))) :=
  .valueLambda (.thunk (provider_type_formed Γ)) (.returns (.native (data_formed Γ)))
    (.returnValue (.native h))

set_option maxHeartbeats 600000 in
theorem zero_uses :
    observe eval (pass how boundary (ignoreProducer a)) =
      (predictions how boundary 0).map (fun h => (some (subst Fin.elim0 a), h)) := by
  cases how <;> cases boundary <;> run_tac ProviderDeclaration.byConversion

/-- Exactly three classes among six typed arrangements for these
two clients. This makes no claim about arbitrary clients or a clock. -/
theorem classify (other : Strategy) (cut : Boundary) :
    (observe eval (pass how boundary (ignoreProducer a)) =
        observe eval (pass other cut (ignoreProducer a)) ∧
     observe eval (pass how boundary (twice a b)) =
        observe eval (pass other cut (twice a b))) ↔
      effective how boundary = effective other cut := by
  rw [zero_uses, zero_uses, two_uses, two_uses]
  constructor
  · rintro ⟨unused, used⟩
    have cardinal := congrArg List.length unused
    have cardinal' := congrArg List.length used
    simp only [List.length_map] at cardinal cardinal'
    have separates : ∀ p q : Strategy,
        (predictions p .afterChoice 0).length = (predictions q .afterChoice 0).length →
        (predictions p .afterChoice 2).length = (predictions q .afterChoice 2).length → p = q := by
      intro p q
      cases p <;> cases q <;> decide
    exact separates _ _ cardinal cardinal'
  · intro eq
    simp only [predictions, eq, and_self]

def counts : Strategy → Boundary → ℕ × ℕ
  | .eager, .beforeChoice => (4,63)
  | .eager, .afterChoice => (2,58)
  | .lazy, .beforeChoice => (4,66)
  | .lazy, .afterChoice => (2,61)
  | .resample, .beforeChoice => (4,56)
  | .resample, .afterChoice => (4,58)

def clocks (how : Strategy) (boundary : Boundary) :=
  let (branches, ticks) := counts how boundary
  List.replicate branches (true, ticks)

def timed (eval : Service) (src : Source) :=
  (run eval 80 [initial src]).map fun m => (isHalted m, m.work.transitions)

set_option maxHeartbeats 1500000 in
/-- Each entry counts transitions of one final branch, including its
common prefix. Summing them would count shared prefix work repeatedly. -/
theorem timed_two :
    timed eval (pass how boundary (twice a b)) = clocks how boundary := by
  cases how <;> cases boundary <;> run_tac ProviderDeclaration.byConversion

/-- Two uses suffice for the transition observer to distinguish all six
arrangements, even when both result and effect words coincide. -/
theorem timed_iff (other : Strategy) (cut : Boundary) :
    timed eval (pass how boundary (twice a b)) =
      timed eval (pass other cut (twice a b)) ↔ how = other ∧ boundary = cut := by
  rw [timed_two, timed_two]
  cases how <;> cases boundary <;> cases other <;> cases cut <;> decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderBoxing
