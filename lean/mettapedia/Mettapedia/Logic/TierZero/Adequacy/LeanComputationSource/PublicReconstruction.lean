module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyFreshness
public import Mettapedia.Languages.Lean.Spec.FeatureShape

/-!
# From a public formation answer to the revised declaration

There is no typing premise for the proposed type formers or fields.
Their local comparisons come from the formation answer in the old
library. The field universes are recovered together. The public
records, recursor signatures and equations are those of the input.
For an indexed group the index arguments have separate obligations.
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
open Revision (Theory History)
open Revision.Layout (Request)
open Revision.Core (Event)
open FamilyBasis (Basis)
open FamilyAssignment (headers)
open FamilyDomains (InhabitedSort)
open ConstructorFormation (Pattern Indices Unindexed)
open FieldUniverses (Assignment group)
open FamilyRecords (annotateRequest)
open LeanDeclarations.Revised (Admits Builds Library)
open CoreReadback (Book)
open Files (Names Issued)
open Ordinary (From params context)
open MixedReadback (Correspondence)
open EquationPermission (policy)
open InductiveFiles (Family body)
open FormationSpine (Header)
open PublicationOrder (Vacant)
open Lean4Lean (VLevel)
open SelectedSpine (Host)

namespace FamilyReading

noncomputable section

/-- Conditions on the input record lists, binder order and feature
flags. Freshness with respect to the current library is separate. -/
structure Format (r : Request) (a : Features) (flags : List Features) : Prop where
  records : FamilyAdmission.Records .empty r a flags
  flagsAt : FeatureShape.Header r.d a r.d.types (a::flags)
  stated : PublicFormation.Stated r.d
  direct : ∀ p ∈ r.d.ctors, Pattern r.d p.2

variable {N : Type} {t : Theory} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {D : ReadbackScope.Reader N r.d.uvars R.names}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)} {α : AxiomPolicy} {lib : Library}

theorem Format.in_theory (fmt : Format r a flags) (openSlot : Vacant t (.family r)) :
    FamilyAdmission.Records t r a flags :=
  ⟨fmt.records.safe,fmt.records.marked,fmt.records.base,fmt.records.recs,
    openSlot.1,fmt.records.distinct,fmt.records.reserved⟩

theorem Format.first (fmt : Format r a flags) :
    ∃ ty, r.d.types[0]? = some ty ∧ FeatureShape.Shape r.d ty a := by
  have paired := fmt.flagsAt
  unfold FeatureShape.Header at paired
  generalize eq : r.d.types = ts at paired
  cases paired with
  | cons head _ =>
    exact ⟨_,rfl,head.2⟩

theorem Format.positive (fmt : Format r a flags) (plain : r.d.norig = r.d.ntypes) :
    0 < r.d.norig := by
  obtain ⟨_,entry,_⟩ := fmt.first
  rw [plain]
  exact (List.getElem?_eq_some_iff.mp entry).1

def HasIndices (t : Theory) (d : InductDecl) :=
  ∀ p ∈ d.ctors, Indices (headers t d) d p.1 p.2

theorem automatic (t : Theory) {d : InductDecl} (simple : Unindexed d) : HasIndices t d :=
  fun _ m => simple.row _ m

variable (display : Display R r.d (RowPermissions.marker r) h ms)
    (fmt : Format r a flags) (book : Correspondence R D) (safe : R.safety = .safe)
    (valid : R.theory.Valid) (prior : NameCoverage.Bound R.theory)
    (products : RevisionProducts.Signature R.theory .safe)
    (seed : 1 < r.d.norig → InhabitedSort R.theory .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (vacant : Vacant R.theory (.family r)) (indexed : HasIndices R.theory r.d)
include display fmt book safe valid prior products seed vacant

theorem prepare (q : Questions R r.d (RowPermissions.marker r) a) :
    Heading R.theory r.d ∧ Free r.d := by
  have info := fmt.in_theory vacant
  have head := q.heading safe rfl valid products (fmt.positive display.plain) display.plain
    fmt.stated seed info.public_fresh info.public_distinct
  have start : ScopedConstructors.Width R.root 0 := by intro i; simp [book.root]
  exact ⟨head,display.free start head prior safe q⟩

include indexed

omit display book safe valid prior products seed in
theorem at_assignment (head : Heading R.theory r.d) (pick : Assignment)
    (found : ∀ p ∈ r.d.ctors,
      ConstructorEvidence.Row (headers R.theory r.d) r.d p.1 p.2 (pick p.2) ∧
      Bounds a r.d (pick p.2)) (α : AxiomPolicy) :
    Basis α R.theory (annotateRequest pick r) := by
  obtain ⟨bound,typed⟩ := head.reconstruct pick found fmt.direct indexed
  have permission := FeatureShape.sufficient head.plain (typed (Revision.Available R.theory .safe)).1
    fmt.flagsAt (by
      intro c mem
      refine ⟨(bound c mem).1,?_⟩
      intro small u hit
      exact ((bound c mem).2 u hit).resolve_right (fun free =>
        Bool.false_ne_true (small.symm.trans free.2)))
  exact FamilyAdmission.basis (fmt.in_theory vacant) head.plain permission typed

omit display book valid prior products seed in
theorem reconstruct (head : Heading R.theory r.d) (clear : Free r.d)
    (q : Questions R r.d (RowPermissions.marker r) a) (α : AxiomPolicy) :
    ∃ pick : Assignment, Basis α R.theory (annotateRequest pick r) := by
  obtain ⟨_,_,shape⟩ := fmt.first
  obtain ⟨pick,found⟩ := FamilyReconstruction.select _ (q.rows safe rfl head shape.prop clear)
  exact ⟨pick,at_assignment fmt vacant indexed head pick found α⟩

theorem from_formation
    (answer : From (Issued R.old) ⟨params r.d.uvars,context N r.d.uvars,BlockFormation.formed
      (R.root.universeAt r.d.resultLevel) (policy .v438 a) (body h ms)⟩)
    (α : AxiomPolicy) :
    ∃ pick : Assignment, Admits α R.theory (.family (annotateRequest pick r)) := by
  have q := (display.formation book valid.hidden a).mp answer
  obtain ⟨head,clear⟩ := prepare display fmt book safe valid prior products seed vacant q
  obtain ⟨pick,inputs⟩ := reconstruct fmt safe vacant indexed head clear q α
  exact ⟨pick,(FamilyAdmission.admissible valid).mpr inputs⟩

def line (r : Request) (R : Book N r.d.uvars) (a : Features)
    (h : Header (Names N) (params r.d.uvars) Δ) (ms : List (Family (Names N) Δ)) :=
  LevelTransport.publish (InductiveAdmission.declaration
    (R.root.universeAt r.d.resultLevel) (policy .v438 a) (RecursorAdmission.marking r.d) (body h ms))

theorem selected (F : Host N) {p : Articles.Policy}
    (used : Execution.Uses F p R.old (line r R a h ms)) (α : AxiomPolicy) :
    ∃ pick : Assignment, Basis α R.theory (annotateRequest pick r) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have yes := (ProgramSelection.admission_iff R.places C F book.ordered).mp used
  have q := ((display.allows book valid.hidden a (RecursorAdmission.marking r.d) C p).mp yes).1
  obtain ⟨head,clear⟩ := prepare display fmt book safe valid prior products seed vacant q
  exact reconstruct fmt safe vacant indexed head clear q α

omit valid prior products in
theorem publish (installed : Builds α R.theory lib) (pinned : α.allowUnsafe = false)
    (stable : ProjectionUniverses.Stable R.theory) (F : Host N) {p : Articles.Policy}
    (used : Execution.Uses F p R.old (line r R a h ms)) :
    Builds α (Revision.addFamily R.theory r) (lib.publish R.theory (.family r)) := by
  have run := installed.exact_library.1
  have names := NameCoverage.safe run pinned
  have typed := TypeFormation.safe_projected run stable pinned
  obtain ⟨_,basis⟩ := selected display fmt book safe run.valid names typed.products seed vacant
    indexed F used α
  exact FamilyAdmission.extend installed basis

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
