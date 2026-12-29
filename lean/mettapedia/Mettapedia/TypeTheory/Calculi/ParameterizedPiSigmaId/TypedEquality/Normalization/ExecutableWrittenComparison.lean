module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenChecking

/-!
# Comparing annotated terms under one written judgment

Check the context and common type once, without trusting the source
of either operand. Erasure is used for conversion only after both
annotated typing derivations have been reconstructed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality.Normalization.ExecutableWrittenChecking

open UniverseLevel (LevelOrder)

variable {H L : Type} [LevelOrder L] {n : Nat}

def Agreement (R : Rules H) (Γ : SourceContext H n) (x y T : ATm H n) : Prop :=
  Γ.Formed R ∧ (∃ u, R.isUniverse u ∧ ATyped R Γ.erase T (.head u)) ∧
    AEqual R Γ.erase x y T.erase

def comparison (S : Setting H L) [DecidableEq H] [DecidableRel S.R.headEq]
    [∀ h, Decidable (S.R.isUniverse h)] [DecidableRel S.R.cumulative]
    (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)
    (declared : DeclaredTypesFormed S.R) (choices : ExecutableChecking.HeadChoices S.R)
    (reduce : ExecutableReduction.Reducer S.R) (fuel : Nat)
    (Γ : SourceContext H n) (x y T : ATm H n) : Option (PLift (Agreement S.R Γ x y T)) := do
  let left ← sourceJudgment S facts roots heads algebra declared choices reduce fuel Γ x T
  have context := left.contextChecked.erase
  have expected : IsType S.R Γ.erase T.erase :=
    ⟨left.expectedUniverse, left.expectedIsUniverse, left.expectedChecked.erase⟩
  let right ← check S facts roots heads algebra declared choices reduce fuel Γ.erase
    context y T.erase expected
  let same ← ExecutableConversion.compare S.R reduce fuel Γ.erase x.erase y.erase T.erase
  return ⟨left.contextChecked,
    ⟨left.expectedUniverse, left.expectedIsUniverse, left.expectedChecked⟩,
    left.termChecked, right.down,
    Algorithm.sound (S := S) facts roots heads algebra same.down context
      left.termChecked.erase right.down.erase⟩

end TypedEquality.Normalization.ExecutableWrittenChecking
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
