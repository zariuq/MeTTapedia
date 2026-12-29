module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchRepair

/-!
# Complete admission of the indexed branching groups

The unique source line is chosen by printing the raw syntax. Its
scope, local typing, formation, admissibility and every subsequent
publication are proved independently. The reference request uses
the calculated field levels. Its uncorrected counterpart can fail
even though the source line and the public theory are unchanged.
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
open Revision (Theory)
open ThreeFamilies (Symbol M Base external)
open FamilyControls (Directory)
open OrdinaryPrefix (active book)
open OrdinaryAgreement (Distinct)
open ScopedConstructors (Width)
open FamilyReading (Printed)
open PublicationOrder (Vacant)
open LeanDeclarations.Revised (Admits)
open Articles (Policy)
open DeclarationOrder (Allows Library)
open Files (Names)

namespace MutualBranches

noncomputable section

def directory : Directory Symbol := ⟨external,fun c => (external c,0),0,1⟩

abbrev origin := book M directory ThreeFamilies.reference [] .empty

theorem labels : Distinct directory (active directory ThreeFamilies.reference) := by
  refine OrdinaryPrefix.distinct _ _ ?_
  intro c d left right fields
  exact left.symm.trans ((congrArg ThreeFamilies.reference (congrArg Prod.fst fields)).trans right)

theorem start : Width (origin 1).root 0 := by
  intro i
  exact iff_of_false (by nofun) (Nat.not_lt_zero _)

theorem dictionary : MixedReadback.Correspondence (origin 1) :=
  .ordinary (OrdinaryPrefix.initial.exactBook labels _)

def statement (g : Graph) : Files.Says Symbol := (unique (origin 1) start g canonical).exists.choose

theorem spelled (g : Graph) (levels : Levels) :
    Printed (request g levels) (origin 1) options (statement g) := by
  have observed : Printed (request g canonical) (origin 1) options (statement g) :=
    (unique (origin 1) start g canonical).exists.choose_spec
  obtain ⟨S,raw,_⟩ := unique (origin 1) start g levels
  exact same_line origin raw observed ▸ raw

theorem reference (g : Graph) (α : AxiomPolicy) :
    Admits α .empty (.family (request g canonical)) := by
  apply FamilyReading.as_supplied rfl (format g canonical) (spelled g canonical) dictionary
    (.of_history (α := .standard) .empty rfl (FinalGroup.stable []))
    ⟨fun _ _ => rfl,by nofun⟩ ?_ (.inferred 1 (all_indices g canonical .empty)) (recorded g .empty) α
  intro _
  change FamilyDomains.InhabitedSort .empty .safe 1 parameters.reverse (group g canonical).resultLevel
  rw [result_level]
  exact FamilyDomains.successor param0_wf

theorem source (g : Graph) (C : GuardedPremises.Interpretation Base) (p : Policy) :
    Allows C p [] (statement g) := by
  have written := spelled g canonical
  obtain ⟨_,_,_,display,eq⟩ := written
  rw [eq]
  apply (FamilyReading.admission display dictionary rfl Theory.init NameCoverage.initial
    (format g canonical) ⟨fun _ _ => rfl,by nofun⟩ C).mpr
  exact (FamilyReading.assigned_iff rfl (format g canonical)).mpr ⟨_,recorded g .empty⟩

theorem closed (g : Graph) (p : Policy) : LibraryRenaming.Scoped p [] (statement g) := by
  obtain ⟨_,_,_,display,eq⟩ := spelled g canonical
  rw [eq]
  exact PrintedNames.group_scope display (.printed (PrintedNames.initial M directory 1) (.initial _) trivial)
    ((FamilyReading.assigned_iff rfl (format g canonical)).mpr ⟨_,recorded g .empty⟩) p

variable {N : Type} {t : Theory} {α : AxiomPolicy} {p : Policy} {old : Library N}

theorem at_names (g : Graph) (f : Symbol → N) (C : GuardedPremises.Interpretation (Names N)) :
    Allows C p old (NameTransport.move f (statement g)) := by
  obtain ⟨initial⟩ := exists_interpretation Base
  exact LibraryRenaming.standalone f initial C (source g initial p)

theorem in_scope [DecidableEq N] (g : Graph) (f : Symbol → N) (past : List N) (p : Policy) :
    LibraryRenaming.Scoped p past (NameTransport.move f (statement g)) :=
  LibraryRenaming.scope (closed g p) (by nofun)

theorem vacant (g : Graph) (valid : t.Valid) (edition : t.earlierGuard = .semEqZero) :
    Admits α t (.family (request g canonical)) ↔ Vacant t (.family (request g canonical)) :=
  PublicationOrder.reuse (CanonicalFamilies.earlier valid edition) valid (reference g α)

theorem corrected_admission (g : Graph) (levels : Levels) (valid : t.Valid)
    (edition : t.earlierGuard = .semEqZero) :
    Admits α t (.family (request g canonical)) ↔ Vacant t (.family (request g levels)) := by
  have same := (CollectedFamilies.Restores.fields calculated (request g levels)).free t
  rw [corrected] at same
  exact (vacant g valid edition).trans same.symm

theorem raw_difference (g : Graph) (α : AxiomPolicy) :
    Printed (request g (fun _ _ => .param 1)) (origin 1) options (statement g) ∧
    ¬ Admits α .empty (.family (request g (fun _ _ => .param 1))) ∧
    Admits α .empty (.family (request g canonical)) :=
  ⟨spelled _ _,unbound_level _ _,reference _ _⟩

end
end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
