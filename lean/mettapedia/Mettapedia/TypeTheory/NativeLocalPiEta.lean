module

public import Mettapedia.TypeTheory.NativeLocalTypeOperations
public import Mettapedia.TypeTheory.ContextualPiEta

/-!
# Generic-variable eta for native local products

Weakening a function and applying it to the newest variable recovers its
complete evaluation section. The context-comprehension identity supplies
the dependent result transport; the native abstraction equivalence then
recovers the original function.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.NativeLocalPiEta

open CategoryTheory
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.GSLT.Core.ContextualLadder
open DisplayedPresheafTransport DisplayedPresheafComprehension DisplayedPresheafCwf
open ContextualLocalUniverses NativeLocalTypeFormers NativeLocalTypeOperations
open ContextualTypeOperations ContextualPiEta
open ContextualProductComparison (selfExtend)

universe u
variable {C : Type u} [Category.{u} C]
variable {X : Face.{u, u, u} C}

theorem genericSection_eq_inverse (A : NativeType X)
    (B : NativeType (totalSpace A.decoded)) (function : (pi A B).decoded.sections) :
    genericSection (products C) (products_formation_substitution C) function =
      (functionEquiv A B).symm function := by
  let model := localModel C
  let s : totalSpace A.decoded ⟶ X := model.wk A
  let extSub : totalSpace (A.reindex s).decoded ⟶ totalSpace A.decoded :=
    TypeOver.extensionSubstitution (C := model) s A
  let lifted : totalSpace (A.reindex s).decoded ⟶ totalSpace A.decoded := totalReindexMap s A.decoded
  have hLifted : extSub = lifted := local_extensionSubstitution s A
  let g : totalSpace A.decoded ⟶ totalSpace (A.reindex s).decoded := selfExtend model (model.vz A)
  let weakened := reindexFunction (products C) (products_formation_substitution C) s function
  let weakenedNative : (pi (A.reindex s) (B.reindex lifted)).decoded.sections :=
    cast (congrArg (fun arrow => ((pi (A.reindex s) (B.reindex arrow)).decoded.sections : Type u)) hLifted) weakened
  have hWeakened : HEq weakened weakenedNative := (cast_heq _ weakened).symm
  let body := (functionEquiv (A.reindex s) (B.reindex lifted)).symm weakenedNative
  have functionRelated := (reindexFunction_heq (products C)
    (products_formation_substitution C) s function).symm.trans hWeakened
  have bodyRelated := functionEquiv_inverse_substitution s A B function weakenedNative functionRelated
  have substituted := TypeOver.tmSub_heq (C := model) rfl bodyRelated g
  have hAppCodomain : HEq ((products C).app weakened (model.vz A))
      (app (A := A.reindex s) (B := B.reindex lifted) weakenedNative (model.vz A)) := by
    dsimp only [products]
    have h : ∀ {B₁ B₂ : NativeType (totalSpace (A.reindex s).decoded)} (hB : B₁ = B₂)
        {f₁ : (pi (A.reindex s) B₁).decoded.sections} {f₂ : (pi (A.reindex s) B₂).decoded.sections}
        (_ : HEq f₁ f₂), HEq (app f₁ (model.vz A)) (app f₂ (model.vz A)) := by
      intro _ _ hB _ _ hf; cases hB; cases hf; rfl
    exact h (congrArg B.reindex hLifted) hWeakened
  have hAppSub : HEq (app (A := A.reindex s) (B := B.reindex lifted) weakenedNative (model.vz A))
      (model.tmSub body g) := by
    have hSelf : g = sectionLift (A.reindex s).decoded (model.vz A) :=
      local_selfExtend (C := C) (A.reindex s) (model.vz A)
    have h1 := substituteTerm_heq (C := presheafCwf C) (type := B.reindex lifted) body (sectionLift (A.reindex s).decoded (model.vz A))
    have h2 : HEq (model.tmSub body (sectionLift (A.reindex s).decoded (model.vz A))) (model.tmSub body g) := by
      rw [hSelf]
    exact h1.symm.trans h2
  have actualApplication : HEq ((products C).app weakened (model.vz A))
      (model.tmSub body g) := hAppCodomain.trans hAppSub
  have composed := (TypeOver.tmSub_comp_heq (C := model)
    ((functionEquiv A B).symm function) lifted g).symm
  have identity : model.compS lifted g = model.idS (model.ext X A) := by
    rw [← hLifted]
    exact lifted_generic_identity (C := model) A
  rw [identity] at composed
  apply eq_of_heq
  exact (genericSection_heq (products C) (products_formation_substitution C) function).trans
    (actualApplication.trans (substituted.trans (composed.trans
      ((heq_of_eq (model.tmSub_id ((functionEquiv A B).symm function))).trans (cast_heq _ _)))))

theorem products_eta (C : Type u) [Category.{u} C] :
    PiEta (products C) (products_formation_substitution C) := by
  intro X A B function
  rw [genericSection_eq_inverse A B function]
  exact eta (A := A) (B := B) function

end Mettapedia.TypeTheory.NativeLocalPiEta
