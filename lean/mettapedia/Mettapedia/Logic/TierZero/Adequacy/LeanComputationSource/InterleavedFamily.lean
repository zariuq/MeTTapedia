module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedCompleteness
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLocalReconstruction

/-!
# Public family signatures after interleaved declarations

An assigned block can be presented without assuming any
inversion property. Recovering a full reference declaration adds
a separate test on its indices. Empty index lists need neither
product inversion nor a witness for the common universe.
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
open _root_.Lean (Name)
open SelectedSpine (Host)
open Files (Names)
open DeclarationOrder (Library)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)
open Execution (Checks)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N} {n : Name}
    {F : Host N}

open Revision.Layout (Request)
open PublicationOrder (Vacant)
open FamilyReading (Assigned Format LocalSeeds)
open FamilyRecords (annotateRequest)
open FieldUniverses (Assignment)
open PublicPage (Page)
open TypeGeneration (ShapeLaws SortsApart)
open ConstructorFormation (Unindexed)

variable {r : Request} {a : Features} {flags : List Features} {pick : Assignment} {j : N}

structure PublishedGroup (M : Places N) (D : Index N) (old : Library N) (t : Theory)
    (j : N) (S : Files.Says N) (r : Request) (a : Features) : Prop where
  admitted : Admits .standard t (.family r)
  typed : ∀ df ∈ r.computations, Theory.RuleTyped (Revision.signature t r) df
  page : ∃ page : Page M (FamilyReading.stage t r) .v438 r,
    page.src = D.book.scope M r.d.uvars ∧ page.line = S ∧ page.flags = a ∧
      PublicExtension.Consequences page j old

namespace State

variable (site : State M D f large all xs old t)
    (written : FamilyReading.Printed r (snapshot M D old t r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant t (.family r)) (name : D.refer j = r.d.typeName 0)
include site written fmt free name

theorem unused_label : j ∉ old.map Prod.fst := by
  obtain ⟨_,_,_,display,_⟩ := written
  intro used
  have known := site.continued.active used
  rw [site.prepared.fixed _ site.cut,name] at known
  obtain ⟨_,hit⟩ := recorded site.continued.history.valid known
  rw [FinalGroup.first_free fmt display.plain free] at hit
  cases hit

theorem public_line (held : ∃ pick, Assigned t r.d a pick) (F : Host N) :
    Checks F .open old [.publish j S] := by
  obtain ⟨scope,selected⟩ := site.public_forward written fmt free held F
  exact .publish (site.unused_label written fmt free name) scope selected (.same _) .empty

theorem public_page (held : Assigned t r.d a pick)
    (step : Admits .standard t (.family (annotateRequest pick r))) :
    ∃ page : Page M (FamilyReading.stage t (annotateRequest pick r)) .v438 (annotateRequest pick r),
      page.src = D.book.scope M r.d.uvars ∧ page.line = S ∧ page.flags = a ∧
        PublicExtension.Consequences page j old := by
  let R := snapshot M D old t r.d.uvars
  have prior := site.continued
  have q := (FamilyReading.assigned_iff (R := R) rfl fmt).mpr ⟨pick,held⟩
  have family := (LeanDeclarations.Revised.family_iff.mp step).1
  have outside : DisplayBlock.External (Revision.PublishedNames.names (annotateRequest pick r).d)
      (annotateRequest pick r).d := by
    rw [Revision.PublishedNames.records family.shape]
    apply FamilyReading.relabel_external (d := r.d) _ pick
    apply q.external rfl prior.history.valid (NameCoverage.safe prior.history rfl)
    intro n member
    obtain ⟨_,used,rfl⟩ := List.mem_map.mp member
    exact family.fresh _ used
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  have use := (site.public_forward written fmt free ⟨pick,held⟩ F).2
  exact FamilyReading.page_forward (written.relabel pick fmt.records.marked)
    (site.unused_label written fmt free name) use (site.forward _) prior.unique prior.history.valid outside
    fmt.records.safe fmt.records.marked step

theorem public_group
    (indices : Unindexed r.d ∨ LocalSeeds r.d.uvars r.d.params.reverse r.d.types ∧
      ShapeLaws t r.d.uvars .safe (Active t) ∧ SortsApart t r.d.uvars)
    (held : Assigned t r.d a pick) :
    PublishedGroup M D old t j S (annotateRequest pick r) a := by
  have prior := site.continued
  have ready := FamilyReading.Prefix.of_history prior.history rfl prior.stable
  have width : ScopedConstructors.Width (D.book.scope M r.d.uvars) 0 := by
    intro i
    have empty : (D.book.scope M r.d.uvars).localAt i = none := rfl
    simp [empty]
  have step : Admits .standard t (.family (annotateRequest pick r)) := by
    rcases indices with simple | ⟨seeds,laws,apart⟩
    · exact FamilyReading.unindexed_admission rfl fmt written width ready free simple held .standard
    exact FamilyReading.local_admission rfl fmt written width ready free seeds
      prior.generation laws apart held .standard
  exact ⟨step,(LeanDeclarations.Revised.family_iff.mp step).2,site.public_page written fmt free name held step⟩

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
