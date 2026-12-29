module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCastContext
import all Lean.Level

/-!
# Two convertible minors before neutral transport

The two functions differ in a beta redex in the domain of
their returned product. The function argument is checked at
the old fibre. The result of transport takes an argument at
the new fibre.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)

namespace ProductObservation

open EqualityModel (base)
open EqualityRecursion (relation resultType minorType motiveType)
open Equality (one two)
namespace DependentCast

abbrev indexCtx := LocalDecl.cdecl carrier :: scope
abbrev condition := relation one (.bvar 7) (.bvar 6) (.bvar 0)
abbrev proofCtx := LocalDecl.cdecl condition :: indexCtx
abbrev target := Expr.forallE (.app (.bvar 4) (.bvar 1)) (.sort one)
abbrev motive := Expr.lam carrier (.lam condition target)

theorem condition_typed : D indexCtx condition condition (.sort .zero) :=
  EqualityRecursion.compare_indices (.refl base) (u := one) (A := .bvar 7) (a := .bvar 6)
    (b := .bvar 0) trivial (kind.weak SortObservation.equality_base.closed _)
    (left.weak SortObservation.equality_base.closed _) (.bvar .zeroC)

theorem target_typed : D proofCtx target target (.sort two) := by
  have item : D proofCtx (.app (.bvar 4) (.bvar 1)) (.app (.bvar 4) (.bvar 1)) (.sort one) :=
    .appDF (A := .bvar 8) (B := .sort one)
      (.bvar (.succ (.succ (.succ (.succ .zeroC))))) (.bvar (.succ .zeroC))
  exact .defeqDF (.sortDF (l := .imax one two) ⟨trivial,trivial⟩ trivial
      (VLevel.equiv_def.mpr fun _ => rfl))
    (.forallEDF item (.sortDF trivial trivial rfl))

theorem motive_typed : J motive motive (motiveType two one carrier x) :=
  .lamDF kind (.lamDF condition_typed target_typed)

theorem motive_at {i p : Expr} (idx : J i i carrier) (actual : J p p (witness i)) :
    J (resultType motive i p) (maps i) (.sort two) := by
  have partialApply := Revision.Derives.beta (.lamDF condition_typed target_typed) idx
  change J _ (.lam (witness (i.liftN 0)) (.forallE (.app (.bvar 3) i.lift) (.sort one)))
    (.forallE (witness (i.liftN 0)) (.sort two)) at partialApply
  rw [Expr.liftN_zero] at partialApply
  have opened := Revision.Derives.appDF partialApply actual
  have inner : D (.cdecl (witness i) :: scope) (.forallE (.app (.bvar 3) i.lift) (.sort one))
      (.forallE (.app (.bvar 3) i.lift) (.sort one)) (.sort two) := by
    have formed := (at_index idx).weak SortObservation.equality_base.closed (.cdecl (witness i))
    exact .defeqDF (.sortDF (l := .imax one two) ⟨trivial,trivial⟩ trivial
        (VLevel.equiv_def.mpr fun _ => rfl))
      (.forallEDF formed (.sortDF trivial trivial rfl))
  have reduced := opened.trans (.beta inner actual)
  change J _ (.forallE (.app first ((i.liftN 1).inst p)) (.sort one)) (.sort two) at reduced
  rwa [Expr.inst_lift_self] at reduced

abbrev sourceCtx := LocalDecl.cdecl (fiber x) :: scope
abbrev field := Expr.app (.app (.bvar 2) (.bvar 6)) (.bvar 0)
abbrev redex := Expr.app (.lam (fiber x).lift (.app (.app (.bvar 3) (.bvar 7)) (.bvar 0))) (.bvar 0)
abbrev minor (d : Expr) := Expr.lam (fiber x) (.forallE d field.lift)

theorem field_typed : D sourceCtx field field (.sort one) := by
  have q : D sourceCtx (.bvar 2) (.bvar 2)
      (.forallE (.bvar 7) (.forallE (.app (.bvar 4) (.bvar 0)) (.sort one))) :=
    .bvar (.succ (.succ .zeroC))
  have arg := left.weak SortObservation.equality_base.closed (.cdecl (fiber x))
  exact .appDF (.appDF q arg) (.bvar .zeroC)

theorem field_beta : D sourceCtx redex field (.sort one) := by
  have q : D (.cdecl (fiber x).lift :: sourceCtx) (.bvar 3) (.bvar 3)
      (.forallE (.bvar 8) (.forallE (.app (.bvar 5) (.bvar 0)) (.sort one))) :=
    .bvar (.succ (.succ (.succ .zeroC)))
  have arg := (left.weak SortObservation.equality_base.closed (.cdecl (fiber x))).weak
    SortObservation.equality_base.closed (.cdecl (fiber x).lift)
  exact .beta (.appDF (.appDF q arg) (.bvar .zeroC)) (.bvar .zeroC)

theorem minor_comparison : J (minor redex) (minor field) (maps x) :=
  .lamDF (at_index left) (.defeqDF (.sortDF (l := .imax one one) ⟨trivial,trivial⟩ trivial
    (VLevel.equiv_def.mpr fun _ => rfl))
    (.forallEDF field_beta (field_typed.weak SortObservation.equality_base.closed _)))

theorem minors : J (minor redex) (minor field) (minorType one carrier x motive) :=
  .defeqDF (motive_at left (EqualityRecursion.reflexivity (.refl base) trivial kind left)).symm
    minor_comparison

end DependentCast

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
