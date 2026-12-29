module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualitySort
import all Lean.Level

/-!
# An open transport whose result has a product type

The motive returns its index as a type. With an equality between
Type and the function space from Prop to Type in context, the
recursor transports Prop to a term of that function space.
The original minor has type Type. This example uses a hypothetical
proof in the context and asserts no closed equality between the types.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Controls (eqNew)

namespace EqualityRecursion

open Revision.HistoryControls (admitted)
open ProjectionUniverses (Stable)
open NaturalCases (one two product)
open Lean4Lean (VLevel)
open InertShapeInversion (InertCtx)

namespace Transport

variable {t : Theory} {U : Nat} {Γ : List LocalDecl} {b h : Expr}

abbrev three := VLevel.succ two
def carrier := Expr.sort two
def left := Expr.sort one
def right := product .zero
def value := Expr.sort .zero
def proofAt (x : Expr) := relation three carrier left x
def function := Expr.lam carrier (.lam (proofAt (.bvar 0)) (.bvar 1))
def moved (b h : Expr) := call two three carrier left function value b h
def context := [LocalDecl.cdecl (proofAt right)]
def term := moved right (.bvar 0)

theorem carrier_typed : Revision.Derives t U .safe Γ carrier carrier (.sort three) :=
  .sortDF trivial trivial rfl

theorem left_typed : Revision.Derives t U .safe Γ left left carrier :=
  .sortDF trivial trivial rfl

theorem right_typed : Revision.Derives t U .safe Γ right right carrier := by
  refine .defeqDF (u := .succ (.imax one two)) ?_ (.forallEDF
    (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
    (.sortDF (l := one) (l' := one) trivial trivial rfl))
  exact .sortDF ⟨trivial,trivial⟩ trivial (VLevel.equiv_def.mpr fun _ => rfl)

theorem value_typed : Revision.Derives t U .safe Γ value value left :=
  .sortDF trivial trivial rfl

variable (more : Grows (admitted eqNew) t)
include more

theorem hypothesis :
    Revision.Derives t U .safe (.cdecl carrier :: Γ) (proofAt (.bvar 0)) (proofAt (.bvar 0)) (.sort .zero) :=
  compare_indices more (u := three) trivial carrier_typed left_typed (.bvar .zeroC)

theorem function_typed :
    Revision.Derives t U .safe Γ function function (motiveType two three carrier left) :=
  .lamDF carrier_typed (.lamDF (hypothesis more) (.bvar (.succ .zeroC)))

theorem premise : Revision.Derives t U .safe Γ (proofAt right) (proofAt right) (.sort .zero) :=
  compare_indices more (u := three) trivial carrier_typed left_typed right_typed

theorem entered (U : Nat) : InertCtx t U context := .cdecl .nil (premise more)

variable (valid : t.Valid)
include valid

theorem result (index : Revision.Derives t U .safe Γ b b carrier)
    (proof : Revision.Derives t U .safe Γ h h (proofAt b)) :
    Revision.Derives t U .safe Γ (resultType function b h) b carrier := by
  have reduced : Revision.Derives t U .safe Γ (.app function b)
      (.lam (proofAt (b.liftN 0)) b.lift) (.forallE (proofAt (b.liftN 0)) carrier) :=
    .beta (.lamDF (hypothesis more) (.bvar (.succ .zeroC))) index
  rw [Expr.liftN_zero] at reduced
  have beta := Revision.Derives.beta (index.weak valid.hidden (.cdecl (proofAt b))) proof
  rw [Expr.inst_lift_self,Expr.inst_lift_self] at beta
  exact (Revision.Derives.appDF reduced proof).trans beta

theorem minor : Revision.Derives t U .safe Γ value value (minorType three carrier left function) :=
  .defeqDF (result more valid left_typed (reflexivity more trivial carrier_typed left_typed)).symm value_typed

variable (stable : Stable t)
include stable

theorem transport (index : Revision.Derives t U .safe Γ b b carrier)
    (proof : Revision.Derives t U .safe Γ h h (proofAt b)) :
    Revision.Derives t U .safe Γ (moved b h) (moved b h) b :=
  .defeqDF (result more valid index proof)
    (call_congr more valid stable (v := two) (u := three) trivial trivial carrier_typed left_typed (function_typed more)
      (minor more valid) index proof)

theorem typed (U : Nat) : Revision.Derives t U .safe context term term right :=
  transport more valid stable right_typed (.bvar .zeroC)

theorem loop (proof : Revision.Derives t U .safe Γ h h (proofAt left)) :
    Revision.Derives t U .safe Γ (moved left h) value left :=
  .defeqDF (result more valid left_typed proof)
    (at_loop more valid stable trivial trivial carrier_typed left_typed (function_typed more)
      (minor more valid) proof)

end Transport

end EqualityRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
