module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleWithoutRecords

/-!
# All reference conversions after a scheduled article

The source and reference record directories are read from the same
publications. This includes the equivalence record with its two
projections and structure eta. Every typed comparison in an introduced
context has a source spelling accepted by every host.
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
open MixedArticleAgreement (publications)
open ReadbackTerms (Entered)

variable {xs : List Command} (large : Bool) (good : ordered [] xs = true)
include good

theorem iff_installed (used : Entry.standard .equivalence ∈ published xs) :
    IffInstalled (finalTheory large xs).visible := by
  have observed : IffInstalled (finalTheory large xs).env := by
    apply StandardDirectory.iff_records (f := id)
    refine ⟨?_,by nofun⟩
    intro ci mem
    exact CanonicalSchedule.published_record Theory.init ((reference large).mpr good).1
      (posted large used) mem
  rw [Theory.visible,(library large good).2.1.valid.revision]
  exact ⟨Env.lookup_hideProofs observed.1,Env.lookup_hideProofs observed.2⟩

variable {N : Type} [DecidableEq N] {f : Key → N}
    (M : Places N) (D : Index N) (one : Distinct f xs)
include one

theorem library_data (U : Nat) :
    ProofFields.LibraryData M (after [] (article f large xs)) (finalTheory large xs) U
      ((directory f large xs D).book.scope M U) where
  entries := entries M D one good large U
  closed := (library large good).2.1.valid.hidden
  revision := (library large good).2.1.valid.revision
  definitions := by
    intro n ci v us hit _ value
    rw [no_value large good hit] at value
    cases value
  laws := by
    intro df active
    obtain ⟨⟨A,x,l⟩,B,y,r⟩ := TypedSpine.abstracted (library large good).2.1 active
    rw [l,r]
    exact ⟨⟨by nofun,by nofun⟩,⟨by nofun,by nofun⟩⟩
  records := by
    intro Ω env hs Γ path
    refine EquivalenceRecord.records (f := f) (large := large)
      (library large good).2.1.valid.revision (ordered_lines large one good) ?_ path
    intro n enabled
    obtain ⟨used,rfl⟩ := fields large good enabled
    exact ⟨rfl,iff_installed large good used,listed large D [] one good used⟩

theorem every {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop}
    (path : OpenContributions.Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (entered : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (proof : Revision.Derives (finalTheory large xs) U .safe Γ x y T) :
    MixedAnswers.Spelled env x y T (fun a b w => ∀ F : Host N,
      Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert a b w⟩) :=
  ProofFields.selected (library_data large good M D one U) path entered proof

theorem closed_questions {U : Nat} {x y T : Expr}
    (proof : Revision.Derives (finalTheory large xs) U .safe [] x y T) :
    MixedAnswers.Spelled ((directory f large xs D).book.scope M U) x y T
      (fun a b w => ∀ F : Host N, Selected F (Issued (after [] (article f large xs)))
        ⟨params U,Ordinary.context N U,convert a b w⟩) :=
  every large good M D one (P := NameCoverage.Active (finalTheory large xs))
    (.start (fun _ => rfl)) .initial proof

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
