module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFields
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications

/-!
# Conversion in schedules without record permissions

Such schedules may combine arbitrary indexed mutual families, the
quotient, the ordinary axioms whose dependencies are present, and
either policy for the natural family. The result holds in every
extension of the parameter telescope, including local definitions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (after)
open Files (Names Issued)
open Ordinary (params)
open FieldIndices (Scope)
open SelectedSpine (Host)
open UnseenValues (convert)
open ContextualAnswer (Selected)

variable {xs : List Command} (large : Bool) (good : ordered [] xs = true)
    (absent : Entry.standard .equivalence ∉ published xs)
include good absent

theorem projection_free : ProjectionFree.Inactive (finalTheory large xs) := by
  intro n _ _ _ _ _ _ _ _ _ _ _ allowed
  exact Bool.false_ne_true ((inactive large good absent n).1.symm.trans allowed)

theorem regular : TypeGeneration.Regular (finalTheory large xs) .safe :=
  .of_history (library large good).2.1 (projection_free large good absent)
    (.of_history rfl (library large good).2.1)

theorem no_field {U i : Nat} {n : Name} {Γ : List LocalDecl} {P : Name → Prop} {x y T : Expr}
    (ctx : ReadbackTerms.Entered .introduced U P (finalTheory large xs) .safe Γ) :
    ¬ Revision.Derives (finalTheory large xs) U .safe Γ (.proj n i x) y T :=
  (regular large good absent).no_projection ctx

theorem without_records {N : Type} [DecidableEq N] {f : Key → N}
    (M : Places N) (D : Index N) (one : Distinct f xs)
    {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {x y T : Expr}
    (path : OpenContributions.Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (typed : Revision.Derives (finalTheory large xs) U .safe Γ x y T) :
    MixedAnswers.Spelled env x y T (fun a b w => ∀ F : Host N,
      Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert a b w⟩) :=
  ReferenceConversion.selected (entries M D one good large U)
    (ProjectionLibrary.disabled (inactive large good absent)) typed path

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
