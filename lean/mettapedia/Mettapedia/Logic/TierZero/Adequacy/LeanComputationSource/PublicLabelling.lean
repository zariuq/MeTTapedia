module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRendering

/-!
# Field labels in a public presentation

There is one simultaneous choice of levels for all successful
constructor comparisons. Every such choice, including the originally
supplied levels when those pass the comparisons, produces a revised
declaration. No particular inference procedure is required.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open Revision.Layout (Request)
open FamilyDomains (Uniform InhabitedSort)
open FieldUniverses (Assignment)
open FamilyRecords (annotateRequest)
open Lean4Lean (VLevel)
open CoreReadback (Book)
open Files (Names)
open RowPermissions (marker)
open MixedReadback (Correspondence)
open PublicationOrder (Vacant)
open LeanDeclarations.Revised (Admits)
open SelectedSpine (Host)

namespace FamilyReading

noncomputable section

structure Assigned (t : Theory) (d : InductDecl) (a : Features) (pick : Assignment) : Prop where
  telescope : (familyJ t .safe).TelWF d.uvars [] (binders d)
  levels : Uniform d.uvars d.resultLevel d.types
  constructors : ∀ p ∈ d.ctors, Row t d.uvars .safe d a p.1 p.2.ret 0 (binders d).reverse
    p.2.fields (pick p.2)

variable {t : Theory} {d : InductDecl} {U i j k : Nat} {xs ys Γ : List Expr} {a : Features}
    {us vs : List VLevel} {fs : List Spec.Field} {s : _root_.Lean.DefinitionSafety}

theorem Row.transfer (first : Row t U s d a i xs k Γ fs us)
    (second : Row t U s d a j ys k Γ fs vs) : Row t U s d a j ys k Γ fs us := by
  induction first generalizing vs with
  | result =>
    cases second with
    | result term => exact .result term
  | field wf typed bound _ ih =>
    cases second with
    | field _ _ _ tail => exact .field wf typed bound (ih tail)

variable {N : Type} {r : Request} {flags : List Features} {R : Book N r.d.uvars}
    {D : ReadbackScope.Reader N r.d.uvars R.names} {S : Files.Says N} {pick : Assignment}
    {p : Articles.Policy}

variable (safe : R.safety = .safe) (fmt : Format r a flags)
include safe fmt

theorem assigned_iff :
    Questions R r.d (marker r) a ↔ ∃ assign, Assigned R.theory r.d a assign := by
  constructor
  · intro q
    classical
    have rows := q.constructors
    unfold Bodies at rows
    have tel := q.telescope
    rw [safe] at rows tel
    have chooseRow (c : Spec.Constructor) :
        ∃ us, ∀ i, (i,c) ∈ r.d.ctors →
          Row R.theory r.d.uvars .safe r.d a i c.ret 0 (binders r.d).reverse c.fields us := by
      by_cases existsHere : ∃ i, (i,c) ∈ r.d.ctors
      · obtain ⟨i,present⟩ := existsHere
        obtain ⟨us,first⟩ := rows _ present
        refine ⟨us,fun j found => ?_⟩
        obtain ⟨_,second⟩ := rows _ found
        exact first.transfer second
      · exact ⟨[],fun i present => False.elim (existsHere ⟨i,present⟩)⟩
    exact ⟨fun c => (chooseRow c).choose,tel,q.levels,fun p present =>
      (chooseRow p.2).choose_spec p.1 present⟩
  · rintro ⟨assign,tel,levels,rows⟩
    refine ⟨?_,levels,fmt.markers,?_⟩
    · rwa [safe]
    · unfold Bodies
      rw [safe]
      exact fun _ m => ⟨_,rows _ m⟩

def supplied : Assignment := fun c => c.fields.map Spec.Field.level

omit safe fmt in
theorem unchanged (r : Request) : annotateRequest supplied r = r := by
  have same (c : Spec.Constructor) : FieldUniverses.annotate supplied c = c := by
    rw [FieldUniverses.annotate,supplied,FieldUniverses.recover]
  have types (ty : InductiveType) : FieldUniverses.member supplied ty = ty := by
    have equal : FieldUniverses.annotate supplied = id := funext same
    rw [FieldUniverses.member,equal,List.map_id]
  have equal : FieldUniverses.member supplied = id := funext types
  rw [annotateRequest,FieldUniverses.group,equal,List.map_id]

variable (written : Printed r R a S) (book : Correspondence R D)
    (prior : Prefix R.theory) (vacant : Vacant R.theory (.family r))
include written book prior vacant

omit prior in
theorem labelled (valid : R.theory.Valid) (names : NameCoverage.Bound R.theory) (F : Host N) :
    Execution.Uses F p R.old S ↔ ∃ assign, Assigned R.theory r.d a assign := by
  obtain ⟨_,_,_,display,rfl⟩ := written
  exact (selection display book safe valid names fmt vacant F).trans (assigned_iff safe fmt)

variable (seed : 1 < r.d.norig → InhabitedSort R.theory .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (index : Indexing R.theory r.d)
include seed index

theorem as_assigned (held : Assigned R.theory r.d a pick) (α : AxiomPolicy) :
    Admits α R.theory (.family (annotateRequest pick r)) := by
  obtain ⟨_,_,_,display,rfl⟩ := written
  have q := (assigned_iff safe fmt).mpr ⟨pick,held⟩
  obtain ⟨head,free⟩ := prepare display fmt book safe prior.valid prior.names prior.products seed vacant q
  have args := q.indices safe rfl head prior.spines free fmt.direct index
  obtain ⟨_,_,shape⟩ := fmt.first
  exact (FamilyAdmission.admissible prior.valid).mpr (at_assignment fmt vacant args head pick
    (fun p m => (held.constructors p m).reference m head shape.prop free) α)

theorem as_supplied (held : Assigned R.theory r.d a supplied) (α : AxiomPolicy) :
    Admits α R.theory (.family r) := by
  have admitted := as_assigned safe fmt written book prior vacant seed index held α
  rwa [unchanged] at admitted

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
