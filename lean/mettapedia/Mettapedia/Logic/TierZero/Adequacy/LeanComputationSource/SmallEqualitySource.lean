module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualitySeparation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicEquality
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardScope

/-!
# The authored small equality and quotient article

The quotient rule asks for the equality family and reflexivity
constructor. Its two arguments for elimination policy and recursor
mode can be instantiated with those of the small declaration.
Both publications are checked in order. Interchanging them fails.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Controls (eqNew)

namespace SmallEquality

open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (noSorts)
open ThreeFamilies (Symbol M Base Host modeAt)
open MutualBranches (origin directory dictionary)
open QuotientAdmission (eqHeader eqFamily eqScheme)
open FamilyReading (Printed Format Questions)
open DeclaredFeatures (simpleAt)
open Execution (Checks)
open Articles (Policy)
open DeclarationOrder (Allows)

noncomputable section

def line : Files.Says Symbol := FamilyReading.line request (origin 1) flags eqHeader [eqFamily]

theorem scheme : line = eqScheme (modeAt .v438 0 flags) (simpleAt noSorts) :=
  QuotientAdmission.eqHeader_block_eq_scheme (modeAt .v438 0 flags) (simpleAt noSorts)

theorem encoded : ConstructorArticle.Input (FamilyControls.environment M directory)
    directory.names ThreeFamilies.reference eqDecl eqHeader [eqFamily] :=
  IndexControls.encoded _ (InstalledSignatures.faithful_universe_param0 ThreeFamilies.source.faithful) rfl

theorem written : Printed request (origin 1) flags line :=
  ⟨_,eqHeader,[eqFamily],PublicArticle.displayed (r := request) encoded trivial rfl,rfl⟩

theorem format : Format request flags [] := by
  refine ⟨⟨rfl,rfl,rfl,rfl,basis.fresh,basis.distinct,basis.reserved⟩,?_,encoded.stated,IndexControls.direct⟩
  exact .cons ⟨rfl,⟨by nofun,fun _ => by decide +kernel,by nofun,by nofun,by nofun⟩⟩ .nil

theorem tests : Questions (origin 1) request.d (RowPermissions.marker request) flags := by
  have large := (PublicArticle.at_family (R := origin 1) (r := eqNew)
    rfl ThreeFamilies.equalityFlags).mp (PublicEquality.typed _)
  refine ⟨large.telescope,large.levels,format.markers,?_⟩
  intro p member
  obtain ⟨_,row⟩ := large.constructors p member
  obtain rfl := List.mem_singleton.mp member
  cases row with
  | result typed => exact ⟨[],.result typed⟩

theorem source (C : GuardedPremises.Interpretation Base) (p : Policy) : Allows C p [] line := by
  obtain ⟨_,_,_,display,eq⟩ := written
  rw [eq]
  exact FamilyReading.issue display rfl Theory.init NameCoverage.initial format
    (PublicationOrder.vacant equality) dictionary.forward C tests

theorem scope (p : Policy) : LibraryRenaming.Scoped p [] line := by
  obtain ⟨_,_,_,display,eq⟩ := written
  rw [eq]
  exact PrintedNames.group_scope display
    (.printed (PrintedNames.initial M directory 1) (.initial _) trivial) tests p

theorem quotient_use (F : Host) (p : Policy) :
    Execution.Uses F p [(0,line)] (StandardQuestions.quotient .v438) := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation Base
  apply ProgramSelection.uses M C F
  rw [StandardQuestions.quotient,QuotientAdmission.declareQuotient_published_iff]
  refine ⟨modeAt .v438 1 flags,simpleAt noSorts,?_⟩
  apply (PublicLicence.opened M C [(0,line)] 0 [] (n := 1) (fun _ m => nomatch m) _).mpr
  exact ⟨line,List.mem_cons_self,by rw [scheme]; constructor⟩

def article (p : Policy) : OriginalArticle.Steps Symbol p :=
  [.publish 0 line,.publish 3 (StandardQuestions.quotient .v438)]

theorem selected (F : Host) (p : Policy) : Checks F p [] (article p) := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation Base
  exact .publish (by nofun) (scope p) (ProgramSelection.uses M C F (source C p)) (.same _)
    (.publish (by decide) (StandardDirectory.local_quotient p) (quotient_use F p) (.same _) .empty)

theorem reversed (F : Host) (p : Policy) :
    ¬ Checks F p [] [.publish 3 (StandardQuestions.quotient .v438),.publish 0 line] := by
  intro wrong
  cases wrong with
  | publish _ _ first _ _ =>
    obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation Base
    have read := (ProgramSelection.admission_iff M C F (old := []) List.nodup_nil).mp first
    obtain ⟨_,_,_,missing,_⟩ :=
      QuotientAdmission.declareQuotient_recovers_eq M C p 0 .v438 read
    cases missing

end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
