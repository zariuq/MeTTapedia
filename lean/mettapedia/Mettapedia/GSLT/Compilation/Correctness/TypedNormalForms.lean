module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionReadback
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.Tower
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Conservativity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NormalForms

/-!
# Normal forms of the typed terms of a language

A language declares constants over the tower of universes, and no
computation for them. So each of its typed terms reduces to one in which no
abstraction is applied and no pair is projected, and this term has the same
type in the same context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConversionCoherence (StepStar)
open FormationSensitive (Judgment)
open TypedEquality.Normalization
open TypedEquality.StrongNormalization (betaNormal ReducesStar)

namespace NormalForms

variable (e : Entry)

/-- No declared constant computes. -/
def roles : Roles Tower.Head := fun _ => .rigid

theorem shape : RootShape (rules e) roles where
  spine := fun step => False.elim step
  deterministic := fun step => False.elim step

/-- The declarations add constants to the tower, and no universe. -/
def levels : LevelModel (rules e) Nat :=
  { TowerModel.levels (L := Nat) (fun _ => 0) with }

def setting : Setting Tower.Head Nat where
  R := rules e
  roles := roles
  E := declarative (rules e)
  levels := levels e
  shape := shape e
  constructors := .of_no_inductive fun _ _ role => by cases role

theorem laws : (setting e).E.Laws (setting e).R (setting e).roles :=
  declarative_laws roles (levels e)

theorem constants : SemanticConstants (setting e) :=
  SemanticConstants.of_rigid (laws e) fun _ => rfl

theorem facts : FormFacts (rules e) roles :=
  .ofSemantic (S := setting e) (laws e) (constants e)

theorem algebra : CumulativeAlgebra (rules e) :=
  { TowerModel.algebra (L := Nat) with }

theorem heads : HeadPreserving (rules e) :=
  TowerModel.heads_of_level_policy rfl rfl rfl

theorem roots : RootPreserving (rules e) := by
  intro _ _ _ _ _ _ step
  exact False.elim step

theorem algorithmicConstants : SemanticConstants (algorithmicSetting (setting e)) :=
  SemanticConstants.of_rigid
    (algorithmicSetting_laws (S := setting e) (laws e) (constants e) (roots e) (heads e)
      (algebra e))
    fun _ => rfl

theorem church : ConversionCoherence.ChurchRosser (rules e) :=
  EmptyRootConversion.churchRosser (rules e) rfl LevelTower.headEq_symmetric

/-- The algorithm finds each equality of typed terms. -/
theorem complete : AlgorithmicComplete (rules e) roles :=
  AlgorithmicComplete.ofSemantic (S := setting e) (laws e) (constants e) (roots e) (heads e)
    (algebra e) (algorithmicConstants e)

end NormalForms

/-- Each typed term reduces to a term of the same type in which no
abstraction is applied and no pair is projected. No universe is replaced by
an equal one. -/
theorem typed_reduces {e : Entry} {n : Nat} {Γ : Context n} {t A : Term n}
    (typed : Judgment (rules e) Γ t A) :
    ∃ v, ReducesStar Tower.rules t v ∧ betaNormal v ∧ Judgment (rules e) Γ v A := by
  have context := FormationSensitive.ContextFormation.toTyped (S := NormalForms.setting e)
    (NormalForms.facts e) (NormalForms.roots e) (NormalForms.heads e) (NormalForms.church e)
    typed.context
  have typing := FormationSensitive.Typing.toTyped (S := NormalForms.setting e)
    (NormalForms.facts e) (NormalForms.roots e) (NormalForms.heads e) (NormalForms.church e)
    typed.typing context
  obtain ⟨v,go,normal⟩ := TypedEquality.StrongNormalization.AlgorithmicComplete.normalizes rfl
    (NormalForms.complete e) context typing
  have steps : StepStar (rules e) t v := go.steps
  exact ⟨v,go,normal,OperatorSubstitution.preserves typed steps⟩

theorem typed_normal {e : Entry} {n : Nat} {Γ : Context n} {t A : Term n}
    (typed : Judgment (rules e) Γ t A) :
    ∃ v, StepStar Tower.rules t v ∧ betaNormal v ∧ Judgment (rules e) Γ v A := by
  obtain ⟨v,go,normal,formed⟩ := typed_reduces typed
  exact ⟨v,go.steps,normal,formed⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
