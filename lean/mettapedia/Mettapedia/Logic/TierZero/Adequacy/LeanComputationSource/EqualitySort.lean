module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityK
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InertHead

/-!
# A sort computed through a proof variable

The index type is Type, the point is Prop and the constant motive
returns Type. A proof of reflexive equality can be a fresh variable.
The same call with the reflexivity constructor gives a closed
separation from every inert target signature.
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
open _root_.Lean (Name)

namespace EqualityRecursion

open Revision.HistoryControls (admitted)
open ProjectionUniverses (Stable)
open NaturalCases (one two)
open Lean4Lean (VLevel recName)
open InertShapeInversion (PropStructTheory)
open InversionTransfer (SortMorphism ConservativeRetraction)

namespace SortCase

def point := Expr.sort .zero
def carrier := Expr.sort one
def proofAt (x : Expr) := relation two carrier point x
def function := Expr.lam carrier (.lam (proofAt (.bvar 0)) carrier)
def constructorProof := reflexive two carrier point
def expression (h : Expr) := call two two carrier point function point point h

variable {t target : Theory} {U : Nat} {Γ : List LocalDecl} {h : Expr} {τ : Expr → Expr}
    {n : Name} {ls : List VLevel}

theorem domain : Revision.Derives t U .safe Γ carrier carrier (.sort two) :=
  .sortDF trivial trivial rfl

theorem input : Revision.Derives t U .safe Γ point point carrier :=
  .sortDF trivial trivial rfl

variable (more : Grows (admitted eqNew) t)
include more

theorem constructor_typed : Revision.Derives t U .safe Γ constructorProof constructorProof (proofAt point) :=
  reflexivity more (u := two) trivial domain input

theorem hypothesis :
    Revision.Derives t U .safe (.cdecl carrier :: Γ) (proofAt (.bvar 0)) (proofAt (.bvar 0)) (.sort .zero) :=
  compare_indices more (u := two) trivial domain input (.bvar .zeroC)

theorem function_typed :
    Revision.Derives t U .safe Γ function function (motiveType two two carrier point) :=
  .lamDF domain (.lamDF (hypothesis more) domain)

theorem result (proof : Revision.Derives t U .safe Γ h h (proofAt point)) :
    Revision.Derives t U .safe Γ (resultType function point h) carrier (.sort two) := by
  have reduced : Revision.Derives t U .safe Γ (.app function point)
      (.lam (proofAt point) carrier) (.forallE (proofAt point) (.sort two)) :=
    .beta (.lamDF (hypothesis more) domain) input
  exact (Revision.Derives.appDF reduced proof).trans (.beta domain proof)

theorem minor : Revision.Derives t U .safe Γ point point (minorType two carrier point function) :=
  .defeqDF (result more (constructor_typed more)).symm input

variable (valid : t.Valid) (stable : Stable t)
include valid stable

theorem compute (proof : Revision.Derives t U .safe Γ h h (proofAt point)) :
    Revision.Derives t U .safe Γ (expression h) point carrier :=
  .defeqDF (result more proof) (at_loop more valid stable trivial trivial
    domain input (function_typed more) (minor more) proof)

theorem fresh (U : Nat) (Γ : List LocalDecl) :
    Revision.Derives t U .safe (.cdecl (proofAt point) :: Γ) (expression (.bvar 0)) point carrier :=
  compute more valid stable (.bvar .zeroC)

theorem closed (U : Nat) :
    Revision.Derives t U .safe [] (expression constructorProof) point carrier :=
  compute more valid stable (constructor_typed more)

theorem no_renaming (model : PropStructTheory target)
    (application : ∀ f x, τ (.app f x) = .app (τ f) (τ x))
    (renamed : τ (.const (recName eqName) [two,two]) = .const n ls) :
    ¬ SortMorphism t target U τ := by
  intro map
  have witness := closed more valid stable U
  unfold expression call point at witness
  obtain ⟨_,seen,above⟩ := InertHead.translated model map application witness
  rw [renamed] at seen
  exact above (InertShapeInversion.InertLE.const_le seen)

theorem no_identity (model : PropStructTheory target) :
    ¬ ConservativeRetraction t target U id :=
  fun ret => no_renaming more valid stable model (fun _ _ => rfl) rfl ret.forward

end SortCase

end EqualityRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
