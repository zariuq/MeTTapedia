module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LibraryRenaming
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalPublication

/-!
# Independent families in an arbitrary surrounding library

The equality, bi-implication, nonemptiness and natural number
declarations require no earlier global name. Their closed source
schemes may be used at any external alphabet. The reference request
can move across other declarations exactly while all of its names
are vacant. Both elimination choices for the natural numbers are
retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)
open Revision.Controls (eqNew natSmall)
open Revision.HistoryControls (largeNat)
open Revision.Layout (Request)
open ThreeFamilies (Symbol Base)
open CanonicalGroupReplay (iffNew nonemptyNew)
open PolicyCorrespondence (specPolicyOf)
open LeanDeclarations.Revised (Admits family_iff)
open Articles (Policy)
open DeclarationOrder (Library Allows)
open Files (Names)
open PublicationOrder (Vacant)

namespace CanonicalFamilies

noncomputable section

inductive Group
  | equality
  | iff
  | existence
  | large
  | small

def Group.request : Group → Request
  | .equality => eqNew
  | .iff => iffNew
  | .existence => nonemptyNew
  | .large => largeNat
  | .small => natSmall

def Group.name : Group → _root_.Lean.Name
  | .equality => eqName
  | .iff => iffName
  | .existence => nonemptyName
  | .large | .small => natName

def Group.line : Group → Files.Says Symbol
  | .equality => ThreeFamilies.equality .v438
  | .iff => ThreeFamilies.equivalence .v438
  | .existence => ThreeFamilies.existence .v438
  | .large => NaturalPublication.line .large
  | .small => NaturalPublication.line .small

abbrev Group.event (g : Group) := Event.family g.request

theorem Group.source (g : Group) (C : GuardedPremises.Interpretation Base) (p : Policy) :
    Allows C p [] g.line := by
  cases g with
  | equality =>
    exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (StandardFormation.eq_checks .v438))
  | iff =>
    exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (StandardFormation.iff_checks .v438))
  | existence =>
    exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (StandardFormation.ne_checks .v438))
  | large =>
    rw [Group.line,← NaturalPublication.spelled]
    exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (NaturalPublication.checks .large))
  | small =>
    rw [Group.line,← NaturalPublication.spelled]
    exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (NaturalPublication.checks .small))

variable {N : Type} {t : Theory} {α : AxiomPolicy} {p : Policy} {old : Library N}

theorem Group.at_names (g : Group) (f : Symbol → N) (C : GuardedPremises.Interpretation (Names N)) :
    Allows C p old (NameTransport.move f g.line) := by
  obtain ⟨prior⟩ := exists_interpretation Base
  exact LibraryRenaming.standalone f prior C (g.source prior p)

set_option maxHeartbeats 1500000 in
theorem iff_formation :
    Revision.Core.checkFamily (specPolicyOf .sealed) Theory.empty [] 60 iffNew = true := by
  decide +kernel

theorem family_of_block {r : Request}
    (checked : Revision.Core.checkBlock (specPolicyOf .sealed) Theory.empty [] 60 r) :
    Revision.Core.checkFamily (specPolicyOf .sealed) Theory.empty [] 60 r :=
  (Bool.and_eq_true_iff.mp checked).1

theorem Group.formation (g : Group) :
    Revision.Core.checkFamily (specPolicyOf .sealed) Theory.empty [] 60 g.request := by
  cases g with
  | equality => exact family_of_block CanonicalGroupReplay.eq_checkBlock_sealed
  | iff => exact iff_formation
  | existence => exact family_of_block CanonicalGroupReplay.nonempty_empty_checkBlock_sealed
  | large => exact family_of_block (r := largeNat) Revision.HistoryControls.natural.1
  | small => exact family_of_block (r := natSmall) Revision.HistoryControls.natural.2

theorem Group.reference (g : Group) (α : AxiomPolicy) : Admits α .empty g.event := by
  have raw := Revision.Core.family_sound (eqL := []) (fun _ m => nomatch m) g.formation
  have formed := (CanonicalGroupReplay.sealed_le_any α).family raw
  exact family_iff.mpr ⟨formed,RecursorEquations.revised Theory.init formed⟩

theorem earlier (valid : t.Valid) (edition : t.earlierGuard = .semEqZero) : Grows .empty t := by
  refine ⟨valid.revision.symm,edition.symm,⟨?_,?_⟩,?_,?_⟩
  · intro _ _ hit; cases hit
  · intro hit; cases hit
  · intro _ _ hit; cases hit
  · intro _ _ hit; cases hit

theorem Group.vacant (g : Group) (valid : t.Valid) (edition : t.earlierGuard = .semEqZero) :
    Admits α t g.event ↔ Vacant t g.event :=
  PublicationOrder.reuse (earlier valid edition) valid (g.reference α)

theorem Group.agreement (g : Group) (f : Symbol → N)
    (C : GuardedPremises.Interpretation (Names N))
    (valid : t.Valid) (edition : t.earlierGuard = .semEqZero) :
    Allows C p old (NameTransport.move f g.line) ∧ Vacant t g.event ↔ Admits α t g.event :=
  (and_iff_right (g.at_names f C)).trans (g.vacant valid edition).symm

end
end CanonicalFamilies
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
