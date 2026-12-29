module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicBlocks
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldReprinting

/-!
# Recursor types and equations after a public submission

The consequences are taken at the actual source line that passed
selection. The recovered group has precisely that line and gives
the same library. Its reference computations are typed, and the
source table supplies unique recursor answers and direct equation
comparisons at all permitted motive levels.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)
open FieldUniverses (Assignment)
open FamilyRecords (annotateRequest)
open FamilyDomains (InhabitedSort)
open CoreReadback (Book)
open Files (Names)
open Ordinary (params)
open MixedReadback (Correspondence)
open InductiveFiles (Family body)
open FormationSpine (Header)
open RowPermissions (marker)
open PublicationOrder (Vacant)
open LeanDeclarations.Revised (Admits)
open SelectedSpine (Host)
open PublicPage (Page)

namespace FamilyReading

noncomputable section

abbrev stage (t : Theory) (r : Request) := t.append (Block.typeInfos r.d r.isUnsafe)

variable {N : Type} {r : Request} {R : Book N r.d.uvars}
    {D : ReadbackScope.Reader N r.d.uvars R.names} {S : Files.Says N}
    {a : Features} {flags : List Features} {α : AxiomPolicy} {p : Articles.Policy}
    {j : N} {F : Host N}

variable (written : Printed r R a S) (book : Correspondence R D) (safe : R.safety = .safe)
    (fresh : j ∉ R.old.map Prod.fst) (used : Execution.Uses F p R.old S)
include written book safe fresh used

omit book safe in
theorem page_forward (source : MixedReadback.Forward R) (ordered : (R.old.map Prod.fst).Nodup)
    (valid : R.theory.Valid) (outside : DisplayBlock.External (Revision.PublishedNames.names r.d) r.d)
    (secure : r.isUnsafe = false) (flagsAt : r.explicit = some (a::flags))
    (issued : Admits α R.theory (.family r)) :
    ∃ page : Page R.places (stage R.theory r) .v438 r,
      page.src = R.root ∧ page.line = S ∧ page.flags = a ∧
        PublicExtension.Consequences page j R.old := by
  obtain ⟨_,h,ms,display,rfl⟩ := written
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have yes := (ProgramSelection.admission_iff R.places C F ordered).mp used
  have family := (LeanDeclarations.Revised.family_iff.mp issued).1
  have input := NestedOwners.revised family valid
  have positive : r.d.types ≠ [] := by
    intro none
    apply MotivePolicy.nonempty family.shape
    rw [Revision.CanonicalRecursion.display,none,List.map_nil]
  have first := List.getElem?_eq_getElem (List.length_pos_iff.mpr positive)
  have selected : RowPermissions.choices r 0 = some a := by
    simp [RowPermissions.choices,flagsAt]
  let answer : Page R.places (stage R.theory r) .v438 r :=
    ⟨input,outside,R.root,source.entries.levels,body h ms,display.general source.root input.header.scope,
      _,first,a,selected⟩
  exact ⟨answer,rfl,rfl,rfl,PublicExtension.checked answer j R.old C secure ordered fresh yes⟩

theorem page (valid : R.theory.Valid) (names : NameCoverage.Bound R.theory)
    (secure : r.isUnsafe = false) (flagsAt : r.explicit = some (a::flags))
    (issued : Admits α R.theory (.family r)) :
    ∃ page : Page R.places (stage R.theory r) .v438 r,
      page.src = R.root ∧ page.line = S ∧ page.flags = a ∧
        PublicExtension.Consequences page j R.old := by
  obtain ⟨_,h,ms,display,rfl⟩ := written
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have yes := (ProgramSelection.admission_iff R.places C F book.ordered).mp used
  have q := ((display.allows book valid.hidden a (RecursorAdmission.marking r.d) C p).mp yes).1
  have family := (LeanDeclarations.Revised.family_iff.mp issued).1
  have outside : DisplayBlock.External (Revision.PublishedNames.names r.d) r.d := by
    rw [Revision.PublishedNames.records family.shape]
    apply q.external safe valid names
    intro n member
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp member
    exact family.fresh c hit
  exact page_forward ⟨_,h,ms,display,rfl⟩ fresh used book.forward book.ordered valid outside
    secure flagsAt issued

theorem consequences (prior : Prefix R.theory) (fmt : Format r a flags)
    (vacant : Vacant R.theory (.family r))
    (seed : 1 < r.d.norig → InhabitedSort R.theory .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (index : Indexing R.theory r.d) (α : AxiomPolicy) :
    ∃ pick : Assignment, Admits α R.theory (.family (annotateRequest pick r)) ∧
      (∀ df ∈ (annotateRequest pick r).computations,
        Theory.RuleTyped (Revision.signature R.theory (annotateRequest pick r)) df) ∧
      ∃ page : Page R.places (stage R.theory (annotateRequest pick r)) .v438 (annotateRequest pick r),
        page.src = R.root ∧ page.line = S ∧ page.flags = a ∧
          PublicExtension.Consequences page j R.old := by
  obtain ⟨pick,held⟩ := (labelled safe fmt written book vacant prior.valid prior.names F).mp used
  have yes := as_assigned safe fmt written book prior vacant seed index held α
  have same := written.relabel pick fmt.records.marked
  exact ⟨pick,yes,(LeanDeclarations.Revised.family_iff.mp yes).2,
    page same book safe fresh used prior.valid prior.names fmt.records.safe fmt.records.marked yes⟩

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
