module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLabelling

/-!
# Changing the proposed field levels leaves the written group intact

Header names, address positions, argument holes and record flags stay
fixed. Elimination and recursion are computed from the same structural
data. Consequently an explicit presentation has the same source line
under every labeling of its fields.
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
open Revision.Layout (Request)
open FieldUniverses (Assignment group)
open FamilyRecords (annotateRequest)
open CoreReadback (Book)
open Files (Names)
open Ordinary (params)
open FormationSpine (Header)
open InductiveFiles (Family body)
open RowPermissions (marker)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

variable {N : Type} {U : Nat} {P : Name → Prop} {d : InductDecl}
    {r : Request} {a : Features} {flags : List Features} {R : Book N r.d.uvars}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)} {S : Files.Says N}

theorem relabel_fields (test : Spec.Field → Prop)
    (keep : ∀ f u, test {f with level := u} = test f)
    (given : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, test f) (pick : Assignment) :
    ∀ p ∈ (group pick d).ctors, ∀ f ∈ p.2.fields, test f := by
  intro p present
  obtain ⟨q,mem,rfl⟩ := FamilyEncoding.each pick p present
  have unchanged := FieldUniverses.observed test keep q.2.fields (pick q.2)
  intro f here
  have old : test f ∈ (FieldUniverses.put q.2.fields (pick q.2)).map test :=
    List.mem_map_of_mem here
  rw [unchanged] at old
  obtain ⟨_,atField,same⟩ := List.mem_map.mp old
  exact same ▸ given _ mem _ atField

theorem relabel_external {hidden : List Name} (outside : DisplayBlock.External hidden d)
    (pick : Assignment) : DisplayBlock.External hidden (group pick d) := by
  refine ⟨outside.parameters,?_,relabel_fields _ (fun _ _ => rfl) outside.field pick,?_⟩
  · intro ty member
    obtain ⟨old,prior,rfl⟩ := List.mem_map.mp member
    exact outside.indices old prior
  · intro p present
    obtain ⟨q,mem,rfl⟩ := FamilyEncoding.each pick p present
    exact outside.returns q mem

theorem Inputs.relabel (given : Inputs U P d) (pick : Assignment) : Inputs U P (group pick d) := by
  constructor
  · exact relabel_fields _ (fun _ _ => rfl) given.fields pick
  · intro p present
    obtain ⟨q,mem,rfl⟩ := FamilyEncoding.each pick p present
    exact given.indices q mem

theorem Display.relabel (display : Display R r.d (marker r) h ms) (pick : Assignment)
    (explicit : r.explicit = some flags) :
    Display R (group pick r.d) (marker (annotateRequest pick r)) h ms := by
  have markers : marker (annotateRequest pick r) = marker r := by
    funext j
    simp [marker,RowPermissions.choices,annotateRequest,explicit]
  refine ⟨(FieldUniverses.originals pick r.d).trans (display.plain.trans (FieldUniverses.arity pick r.d).symm),
    display.parameters,?_,display.constructors.relabel pick,?_,?_,?_⟩
  · intro ty mem
    obtain ⟨old,present,rfl⟩ := List.mem_map.mp mem
    exact display.formers old present
  · rw [FieldUniverses.level]; exact display.level
  · exact (FamilyEncoding.header pick R.root r.d).trans display.header
  · rw [markers]
    exact (FamilyEncoding.families pick _ _ _ r.d).trans display.members

theorem reprint (r : Request) (R : Book N r.d.uvars) (a : Features)
    (h : Header (Names N) (params r.d.uvars) Δ) (ms : List (Family (Names N) Δ))
    (pick : Assignment) :
    line (annotateRequest pick r) R a h ms = line r R a h ms := by
  have same : RecursorAdmission.marking (B := Names N) (Γ := params r.d.uvars) (group pick r.d) =
      RecursorAdmission.marking r.d := by
    rw [RecursorAdmission.marking,FieldUniverses.recursive]
    rfl
  change LevelTransport.publish (InductiveAdmission.declaration
    (R.root.universeAt (group pick r.d).resultLevel) (EquationPermission.policy .v438 a)
    (RecursorAdmission.marking (group pick r.d)) (body h ms)) = _
  rw [FieldUniverses.level,same]
  rfl

theorem Printed.relabel (printed : Printed r R a S) (pick : Assignment)
    (explicit : r.explicit = some flags) : Printed (annotateRequest pick r) R a S := by
  obtain ⟨_,h,ms,display,rfl⟩ := printed
  exact ⟨_,h,ms,display.relabel pick explicit,(reprint r R a h ms pick).symm⟩

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
