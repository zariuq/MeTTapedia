module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveDependencies

/-!
# Typing in the polarized call-by-need calculus transfers along rule maps

Typing in the polarized (call-by-push-value-style) call-by-need calculus
consults its rule set only through universes, formation-sensitive typing,
conversion and operation formation.  Each of these is replayed from finitely
many primitive rule requirements (`FormationSensitive.Dependencies`).  So every
value and computation derivation transfers to any rule set that satisfies each
primitive requirement the source satisfies (`ComputationTyping.transfer`,
`ValueTyping.transfer`), together with native, value, computation and
operation formation and conversion.  Extending the signature with new
declarations is the main instance.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace PolarizedNeed

open ScopedComputation (OperationSignature OperationFormation)
open FormationSensitive.Dependencies (Requirement)

variable {Head Operation Effect : Type}

/-- Conversion transfers along preserved requirements. -/
theorem conv_transfer {source target : Rules Head}
    (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
    {n : Nat} {left right : Tm Head n}
    (conversion : Conv source.headEq left right source.computation) :
    Conv target.headEq left right target.computation := by
  obtain ⟨_, valid, replay⟩ := FormationSensitive.Dependencies.conversion_supported conversion
  exact replay target fun requirement member => preserves requirement (valid requirement member)

theorem NativeFormation.transfer {source target : Rules Head}
    (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
    {n : Nat} {Γ : Ctx Head n} {A : Tm Head n}
    (formed : NativeFormation source Γ A) : NativeFormation target Γ A := by
  obtain ⟨u, universeWitness, typed⟩ := formed
  exact ⟨u, preserves (.isUniverse u) universeWitness,
    FormationSensitive.Dependencies.typing_transfer preserves typed⟩

theorem OperationFormation.transfer {source target : Rules Head}
    (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
    {signature : OperationSignature Head Operation} {operation : Operation}
    (formed : OperationFormation source signature operation) :
    OperationFormation target signature operation := by
  obtain ⟨⟨u, inputUniverse, inputTyped⟩, ⟨w, outputUniverse, outputTyped⟩⟩ := formed
  exact ⟨⟨u, preserves (.isUniverse u) inputUniverse,
      FormationSensitive.Dependencies.typing_transfer preserves inputTyped⟩,
    ⟨w, preserves (.isUniverse w) outputUniverse,
      FormationSensitive.Dependencies.typing_transfer preserves outputTyped⟩⟩

mutual
  theorem ValueFormation.transfer {source target : Rules Head}
      (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
      {n : Nat} {Γ : Ctx Head n} {A : VTy Head n}
      (formed : ValueFormation source Γ A) : ValueFormation target Γ A := by
    match formed with
    | .native formed => exact .native (NativeFormation.transfer preserves formed)
    | .thunk formed => exact .thunk (ComputationFormation.transfer preserves formed)
    | .sigmaNative formedA formedB =>
        exact .sigmaNative (NativeFormation.transfer preserves formedA)
          (ValueFormation.transfer preserves formedB)
  termination_by structural formed

  theorem ComputationFormation.transfer {source target : Rules Head}
      (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
      {n : Nat} {Γ : Ctx Head n} {A : CTy Head n}
      (formed : ComputationFormation source Γ A) : ComputationFormation target Γ A := by
    match formed with
    | .returns formed => exact .returns (ValueFormation.transfer preserves formed)
    | .nativePi formedA formedB =>
        exact .nativePi (NativeFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB)
    | .arrow formedA formedB =>
        exact .arrow (ValueFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB)
  termination_by structural formed
end

mutual
  /-- **Value typing transfers along preserved requirements.** -/
  theorem ValueTyping.transfer {source target : Rules Head}
      (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
      {signature : OperationSignature Head Operation}
      {n v k : Nat} {Γ : Ctx Head n} {valueTypes : Fin v → VTy Head n} {needTypes : Fin k → CTy Head n}
      {value : Value Head Operation Effect n v k} {A : VTy Head n}
      (typed : ValueTyping source signature Γ valueTypes needTypes value A) :
      ValueTyping target signature Γ valueTypes needTypes value A := by
    match typed with
    | .native admitted =>
        exact .native (FormationSensitive.Dependencies.typing_transfer preserves admitted)
    | .variable index => exact .variable index
    | .thunk typed => exact .thunk (ComputationTyping.transfer preserves typed)
    | .packNative formedA formedB admitted typed =>
        exact .packNative (NativeFormation.transfer preserves formedA)
          (ValueFormation.transfer preserves formedB)
          (FormationSensitive.Dependencies.typing_transfer preserves admitted)
          (ValueTyping.transfer preserves typed)
    | .nativeConv typed formed conversion =>
        exact .nativeConv (ValueTyping.transfer preserves typed)
          (NativeFormation.transfer preserves formed) (conv_transfer preserves conversion)
  termination_by structural typed

  /-- **Computation typing transfers along preserved requirements.** -/
  theorem ComputationTyping.transfer {source target : Rules Head}
      (preserves : ∀ requirement : Requirement Head, requirement.Holds source → requirement.Holds target)
      {signature : OperationSignature Head Operation}
      {n v k : Nat} {Γ : Ctx Head n} {valueTypes : Fin v → VTy Head n} {needTypes : Fin k → CTy Head n}
      {code : Computation Head Operation Effect n v k} {A : CTy Head n}
      (typed : ComputationTyping source signature Γ valueTypes needTypes code A) :
      ComputationTyping target signature Γ valueTypes needTypes code A := by
    match typed with
    | .returnValue typed => exact .returnValue (ValueTyping.transfer preserves typed)
    | .bindNative formedA formedB first body =>
        exact .bindNative (NativeFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB)
          (ComputationTyping.transfer preserves first) (ComputationTyping.transfer preserves body)
    | .bindValue formedA formedB first body =>
        exact .bindValue (ValueFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB)
          (ComputationTyping.transfer preserves first) (ComputationTyping.transfer preserves body)
    | .sequenceSigma formed first body =>
        exact .sequenceSigma (NativeFormation.transfer preserves formed)
          (ComputationTyping.transfer preserves first) (ComputationTyping.transfer preserves body)
    | .nativeLambda formedA formedB body =>
        exact .nativeLambda (NativeFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB) (ComputationTyping.transfer preserves body)
    | .nativeApply function admitted =>
        exact .nativeApply (ComputationTyping.transfer preserves function)
          (FormationSensitive.Dependencies.typing_transfer preserves admitted)
    | .valueLambda formedA formedB body =>
        exact .valueLambda (ValueFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB) (ComputationTyping.transfer preserves body)
    | .valueApply function argument =>
        exact .valueApply (ComputationTyping.transfer preserves function)
          (ValueTyping.transfer preserves argument)
    | .forceThunk typed => exact .forceThunk (ValueTyping.transfer preserves typed)
    | .unpackNative formedA formedB formedC value body =>
        exact .unpackNative (NativeFormation.transfer preserves formedA)
          (ValueFormation.transfer preserves formedB) (ComputationFormation.transfer preserves formedC)
          (ValueTyping.transfer preserves value) (ComputationTyping.transfer preserves body)
    | .choose left right =>
        exact .choose (ComputationTyping.transfer preserves left)
          (ComputationTyping.transfer preserves right)
    | .call declared admitted =>
        exact .call (OperationFormation.transfer preserves declared)
          (FormationSensitive.Dependencies.typing_transfer preserves admitted)
    | .emit typed => exact .emit (ComputationTyping.transfer preserves typed)
    | .letNeed formedA formedB suspended body =>
        exact .letNeed (ComputationFormation.transfer preserves formedA)
          (ComputationFormation.transfer preserves formedB)
          (ComputationTyping.transfer preserves suspended) (ComputationTyping.transfer preserves body)
    | .forceNeed index => exact .forceNeed index
    | .nativeConv typed formed conversion =>
        exact .nativeConv (ComputationTyping.transfer preserves typed)
          (NativeFormation.transfer preserves formed) (conv_transfer preserves conversion)
  termination_by structural typed
end

end PolarizedNeed
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
