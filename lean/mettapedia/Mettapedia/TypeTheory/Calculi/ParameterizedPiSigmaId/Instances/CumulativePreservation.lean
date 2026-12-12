module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveSignaturePreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeRegularity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Annotated.ContextualPreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseHeadTransport

/-! # Subject preservation for the root-empty cumulative profile -/

@[expose] public section

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace FormationSensitive

/-- The concrete semantic level equality preserves the concrete Tower head
typing. Successor levels are compared semantically, not assumed identical. -/
theorem towerHeadPreservation : HeadPreservation Tower.rules := by
  intro n Γ head next u typed equality
  obtain ⟨newType, nextTyping, sameType, _⟩ := LevelTower.HeadTyping.transport typed equality
  obtain ⟨_, oldUniverse, universeOfOldUniverse⟩ :=
    towerUniverseRegularity.universe_typed (towerUniverseRegularity.head_target typed)
  apply Typing.conv (.headType nextTyping) (.headType oldUniverse) universeOfOldUniverse
  apply Relation.EqvGen.rel
  exact Step.head sameType

theorem towerRootPreservation : RootPreservation Tower.rules := by
  intro n Γ source target type context typing impossible
  exact impossible.elim

/-- No preservation or conversion-boundary hypothesis remains for the
actual root-empty cumulative presentation. -/
theorem Judgment.steps_preserve_tower {Γ : Tower.Ctx n}
    {source target type : Tower.Tm n} (judgment : Judgment Tower.rules Γ source type)
    (steps : ConversionCoherence.StepStar Tower.rules source target) :
    Judgment Tower.rules Γ target type :=
  judgment.steps_preserve towerUniverseRegularity LevelTower.piConversionBoundary
    (EmptyRootConversion.sigmaConversionBoundary Tower.rules rfl LevelTower.headEq_symmetric)
    towerHeadPreservation towerRootPreservation steps


end FormationSensitive

namespace TypedEquality.Annotated

open UniverseLevel

/-- Head equality preserves annotated typing in any package with the
cumulative tower's head policy. Declarations and root computation are
independent parameters; semantic equality of levels gives cumulativity in
both directions without assuming the level expressions identical. -/
theorem CHeadPreserving.ofLevelTower {L : Type} [LevelOrder L]
    {R : Rules (LevelTower.Head L)}
    (containsTyping : ∀ {h u}, LevelTower.HeadTyping h u → R.headTyping h u)
    (containsCumulative : ∀ {u v}, LevelTower.Cumulative u v → R.cumulative u v)
    (typingWithin : ∀ {h u}, R.headTyping h u → LevelTower.HeadTyping h u)
    (headEqWithin : ∀ {h h'}, R.headEq h h' → LevelTower.HeadEq h h')
    (P : ChurchRules R) : CHeadPreserving P := by
  intro n Γ h h' A same typing
  obtain ⟨u, headTyping, le⟩ := typing.generation
  obtain ⟨newType, newTyping, _, raise⟩ :=
    LevelTower.HeadTyping.transport (typingWithin headTyping) (headEqWithin same)
  exact CTyped.subsume
    (CDerivable.cumul (.headType (containsTyping newTyping)) (containsCumulative raise)) le

end TypedEquality.Annotated

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
