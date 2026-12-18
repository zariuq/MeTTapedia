module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedTransfer
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.PolarizedNeedProviderWorkload
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentFragment

/-!
# Typing strategy programs under a language definition's own rules

The declaration-based Prime candidate represents one language definition as
a record (`SharedJudgmentFragment.Assembly`): a declaration signature, whose
rules present a dependent type theory, together with an implementation of its
primitives and its declared observations.  The provider workload of
`PolarizedNeedProviderWorkload` chooses between call-by-need sharing
(`letNeed`) and call-by-name re-execution of a nondeterministic selection.  It
is typed under the native wire-data rules.

* **Every language definition whose signature extends the wire-data
  declarations satisfies each primitive rule requirement of the wire-data
  rules** (`wire_requirements`).  Heads and universes agree, constant types
  are preserved, and every wire-data root step is inherited, unfolded or
  declared in the extension.
* **So both strategy programs are typed under that definition's rules**
  (`provider_programs_typed`, `strategyTyped`), by
  `PolarizedNeed.ComputationTyping.transfer`; so is a computation that emits
  events and chooses nondeterministically (`effectfulTyped`).  The choice of
  evaluation strategy is thus expressible in the definition's own typed
  language.

The observations that distinguish the two programs are proved on the need
machine with the inference checker's primitive
(`PolarizedNeedProviderWorkload.provider_sharing_changes_observation`).  The
definition's own execution component is not that machine.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyTyping

open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation Presentation.PolarizedNeed
open Presentation.FormationSensitive.Dependencies (Requirement)
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open SharedJudgmentFragment

/-- **Every language definition that preserves the wire-data declarations
satisfies each primitive requirement of the wire-data rules.** -/
theorem wire_requirements (language : Assembly) (preserved : DeclarationsPreserved language) :
    ∀ requirement : Requirement Tower.Head,
      requirement.Holds NativeWireData.rules → requirement.Holds language.rules := by
  obtain ⟨_, wireExtends, _, wireTypes⟩ := preserved
  intro requirement holds
  cases requirement with
  | headTyping h u => exact holds
  | isUniverse u => exact holds
  | join u v w => exact holds
  | cumulative u v => exact holds
  | headEq h k => exact holds
  | constantType name type => exact wireTypes name type holds
  | rootStep n left right =>
      change Declaration.RootStep Tower.rules NativeWireData.signature n left right at holds
      change Declaration.RootStep NativeIndexedFamilies.IntrinsicRelator.rules language.declarations n left right
      cases holds with
      | inherited step => exact .inherited (.inherited step)
      | delta unfolding => exact .delta (wireExtends.valueOf unfolding)
      | declared step => exact .declared (wireExtends.computation step)

/-- **Both provider programs are typed under the definition's own rules.** -/
theorem provider_programs_typed (language : Assembly) (preserved : DeclarationsPreserved language)
    (first second : Candidate) :
    ComputationTyping language.rules signature .nil Fin.elim0 Fin.elim0 (sharedProvider first second)
        (.returns (.native pairType)) ∧
      ComputationTyping language.rules signature .nil Fin.elim0 Fin.elim0 (freshProvider first second)
        (.returns (.native pairType)) :=
  ⟨ComputationTyping.transfer (wire_requirements language preserved) (sharedProvider_typed .nil first second),
    ComputationTyping.transfer (wire_requirements language preserved) (freshProvider_typed .nil first second)⟩

/-- The definition's rules type both the shared and the re-executed selection. -/
def StrategyTyped (language : Assembly) : Prop :=
  ∀ first second : Candidate,
    ComputationTyping language.rules signature .nil Fin.elim0 Fin.elim0 (sharedProvider first second)
        (.returns (.native pairType)) ∧
      ComputationTyping language.rules signature .nil Fin.elim0 Fin.elim0 (freshProvider first second)
        (.returns (.native pairType))

theorem strategyTyped (language : Assembly) (preserved : DeclarationsPreserved language) :
    StrategyTyped language :=
  provider_programs_typed language preserved

/-- A computation that emits events and chooses nondeterministically is typed
under the definition's rules: its typed language extends beyond the pure type
theory. -/
def EffectfulTyped (language : Assembly) : Prop :=
  ComputationTyping language.rules signature .nil Fin.elim0 Fin.elim0 selectProvider providerType

theorem effectfulTyped (language : Assembly) (preserved : DeclarationsPreserved language) :
    EffectfulTyped language :=
  ComputationTyping.transfer (wire_requirements language preserved)
    (selectProvider_typed .nil Fin.elim0 Fin.elim0)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyTyping
