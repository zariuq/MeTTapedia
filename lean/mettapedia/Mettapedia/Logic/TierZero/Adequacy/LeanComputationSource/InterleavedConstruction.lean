module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedLibrary

/-!
# Issuing an ordinary declaration or a public question

For a declared type, its proof or value supplies the comparison
used by the corresponding source rule. A public family uses the
reference telescope and its constructor tests. Both constructions
work in the actual earlier library, without readback assumptions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open SelectedSpine (Host)
open Files (Names)
open DeclarationOrder (Library)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed PolicyFor)
open LeanDeclarations.Revised (Admits)
open Execution (Checks)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory} {i : N}
    {S : Files.Says N} {ci : ConstInfo} {F : Host N}

open LibraryRenaming (Scoped)
open Revision.Layout (Request)
open FamilyReading (Assigned Format)

namespace State

variable (site : State M D f large all xs old t)
include site

theorem single_forward (raw : Printed (Active t) (D.book.scope M U) ci S)
    (policy : PolicyFor .standard .open ci) (accepted : Revision.Single .standard t ci) (F : Host N) :
    Scoped .open (old.map Prod.fst) S ∧ Execution.Uses F .open old S := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (Names N)
  have read := MixedFormation.accepts_forward (site.forward U) C rfl
    site.continued.history.valid raw policy accepted
  have terms := (site.supported U).single site.continued.generation raw accepted
  exact ⟨PrintedNames.in_scope (fun _ m => terms m) _,ProgramSelection.uses M C F read⟩

theorem publish_forward (binding : Binding M D (Active t) i S ci)
    (policy : PolicyFor .standard .open ci) (accepted : Admits .standard t (.constant ci))
    (F : Host N) : Checks F .open old [.publish i S] := by
  obtain ⟨free,_,single⟩ := LeanDeclarations.Revised.constant_iff.mp accepted
  have place : Direct (directory f large xs D) i ci.name := by
    rw [site.prepared.fixed _ site.cut]
    exact binding.toDirect
  obtain ⟨_,raw⟩ := binding.line
  obtain ⟨inside,issued⟩ := site.single_forward raw policy single F
  exact .publish (site.continued.fresh place free) inside issued (.same _) .empty

theorem public_forward {r : Request} {a : Features} {flags : List Features}
    (written : FamilyReading.Printed r (snapshot M D old t r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant t (.family r)) (held : ∃ pick, Assigned t r.d a pick)
    (F : Host N) :
    Scoped .open (old.map Prod.fst) S ∧ Execution.Uses F .open old S := by
  let R := snapshot M D old t r.d.uvars
  have prior := site.continued
  obtain ⟨_,_,_,display,rfl⟩ := written
  have q := (FamilyReading.assigned_iff (R := R) rfl fmt).mpr held
  have scope := PrintedNames.group_scope display
    (.generated (site.supported r.d.uvars) prior.generation (P := Active t) .initial) q .open
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (Names N)
  have yes := FamilyReading.issue (p := .open) display rfl prior.history.valid
    (NameCoverage.safe prior.history rfl) fmt free (site.forward _) C q
  exact ⟨scope,ProgramSelection.uses M C F yes⟩

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
