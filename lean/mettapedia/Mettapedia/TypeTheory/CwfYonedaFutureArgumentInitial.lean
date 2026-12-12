module

public import Mettapedia.TypeTheory.CwfYonedaArgumentLift
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The generic future argument of an original dependent type

The actual substituted source comprehension is initial among all future
environments equipped with an argument. Its universal map is the unique
cartesian argument lift. Both the future route and the original argument
are retained; no restriction on which future maps may be tested is imposed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.CwfYoneda

open CategoryTheory Opposite
open Mettapedia.GSLT.Core.ContextualLadder

universe u w w'
variable (C : Cwf.{u, u, w, w'})

abbrev FutureArguments {Γ Δ : C.Ctx} (A : C.Ty Γ) (σ : C.Sub Δ Γ) :=
  StructuredArrow ((contextFace C Γ).elementsMk (op (context C Δ)) σ)
    (Functor.Elements.π (family C A))

def genericArgument {Γ Δ : C.Ctx} (A : C.Ty Γ) (σ : C.Sub Δ Γ) :
    FutureArguments C A σ :=
  StructuredArrow.mk
    (Y := (family C A).elementsMk
      ((contextFace C Γ).elementsMk (op (context C (C.ext Δ (C.tySub A σ))))
        (C.compS σ (C.wk (C.tySub A σ))))
      ⟨TypeOver.extensionSubstitution σ A,
        TypeOver.wk_extensionSubstitution σ A⟩)
    (Functor.Elements.homMk (F := contextFace C Γ)
      (show op (context C Δ) ⟶ op (context C (C.ext Δ (C.tySub A σ))) from
        (show context C (C.ext Δ (C.tySub A σ)) ⟶ context C Δ from
          C.wk (C.tySub A σ)).op) rfl)

def futureArgumentLift {Γ Δ : C.Ctx} (A : C.Ty Γ) (σ : C.Sub Δ Γ)
    (future : FutureArguments C A σ) :
    C.Sub future.right.obj.obj.unop.val (C.ext Δ (C.tySub A σ)) :=
  (liftArgument C A σ future.hom.hom.unop
    ⟨future.right.val.val, future.right.val.property.trans future.hom.map_val.symm⟩).val

theorem futureArgumentLift_projection {Γ Δ : C.Ctx}
    (A : C.Ty Γ) (σ : C.Sub Δ Γ) (future : FutureArguments C A σ) :
    C.compS (C.wk (C.tySub A σ)) (futureArgumentLift C A σ future) =
      future.hom.hom.unop :=
  liftArgument_projection C A σ _ _

theorem futureArgumentLift_original {Γ Δ : C.Ctx}
    (A : C.Ty Γ) (σ : C.Sub Δ Γ) (future : FutureArguments C A σ) :
    C.compS (TypeOver.extensionSubstitution σ A) (futureArgumentLift C A σ future) =
      future.right.val.val :=
  liftArgument_original C A σ _ _

def genericArgumentMap {Γ Δ : C.Ctx} (A : C.Ty Γ) (σ : C.Sub Δ Γ)
    (future : FutureArguments C A σ) : genericArgument C A σ ⟶ future :=
  StructuredArrow.homMk
    (Functor.Elements.homMk (F := family C A)
      (Functor.Elements.homMk (F := contextFace C Γ)
        (show op (context C (C.ext Δ (C.tySub A σ))) ⟶ future.right.obj.obj from
          (show context C future.right.obj.obj.unop.val ⟶
            context C (C.ext Δ (C.tySub A σ)) from futureArgumentLift C A σ future).op)
        (by
          change C.compS (C.compS σ (C.wk (C.tySub A σ)))
            (futureArgumentLift C A σ future) = future.right.obj.val
          rw [C.comp_assoc, futureArgumentLift_projection]
          exact future.hom.map_val))
      (by
        apply Subtype.ext
        exact futureArgumentLift_original C A σ future))
    (by
      apply Functor.Elements.hom_ext
      apply Quiver.Hom.unop_inj
      exact futureArgumentLift_projection C A σ future)

theorem genericArgumentMap_unique {Γ Δ : C.Ctx}
    (A : C.Ty Γ) (σ : C.Sub Δ Γ) (future : FutureArguments C A σ)
    (candidate : genericArgument C A σ ⟶ future) :
    candidate = genericArgumentMap C A σ future := by
  apply StructuredArrow.hom_ext
  apply Functor.Elements.hom_ext
  apply Functor.Elements.hom_ext
  apply Quiver.Hom.unop_inj
  apply liftArgument_unique C A σ future.hom.hom.unop
    ⟨future.right.val.val, future.right.val.property.trans future.hom.map_val.symm⟩
  · have triangle := congrArg (fun arrow => arrow.hom.unop) (StructuredArrow.w candidate)
    exact triangle
  · have original := congrArg Subtype.val candidate.right.map_val
    exact original

/-- Complete future arguments have the actual source generic argument as
an initial object, with its earned unique cartesian map. -/
def genericArgumentInitial {Γ Δ : C.Ctx} (A : C.Ty Γ) (σ : C.Sub Δ Γ) :
    Limits.IsInitial (genericArgument C A σ) :=
  Limits.IsInitial.ofUniqueHom (genericArgumentMap C A σ)
    (genericArgumentMap_unique C A σ)

end Mettapedia.TypeTheory.CwfYoneda
