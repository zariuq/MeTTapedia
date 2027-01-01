module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRows
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyAdmission

/-!
# Reconstructing the declared group in a projection-capable library

The block uses the domains displayed by its telescopes. Product
formation is required only for the arguments of a higher-order
recursive field. In the temporary signature all transparent values
and active equations still come from the earlier library.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open Revision.ConstructorTelescopes (canonical)
open FamilyAssignment (headers)
open ConstructorEvidence (Fields)
open ConstructorFormation (Direct Pattern Indices)
open FieldUniverses (group Assignment)
open Lean4Lean (VLevel)

namespace FamilyReading

variable {t : Theory} {d : InductDecl} {k i : Nat} {Γ : List Expr}
    {fs : List Spec.Field} {us : List VLevel} {c : Spec.Constructor} {a : Features}

namespace Heading

variable (s : Heading t d)
include s

theorem fields (given : Fields (headers t d) d k Γ fs us)
    (position : Γ.length = d.nparams + k) (direct : Direct d k fs)
    (levels : fs.map Spec.Field.level = us) (indices : ConstructorFormation.Arguments (headers t d) d k Γ fs) :
    Block.FieldsWF (familyJ (headers t d) .safe) d Γ fs := by
  induction given with
  | empty => trivial
  | @next k Γ f fs u us wf typed bound clear _ ih =>
    obtain ⟨eqType,restType⟩ := List.cons.inj direct.1
    obtain ⟨eqDom,restDom⟩ := List.cons.inj direct.2
    obtain ⟨rfl,same⟩ := List.cons.inj levels
    rw [ConstructorFormation.Arguments] at indices
    refine ⟨⟨wf,by rw [eqType,eqDom]; exact typed,bound,?_⟩,?_⟩
    · have args := indices.1
      unfold ConstructorEvidence.External at clear
      unfold ConstructorFormation.FieldArgs at args
      cases kind : f.kind with
      | nonrecursive =>
        rw [kind] at clear
        rw [canonical,kind] at typed
        exact ⟨_,typed,clear⟩
      | recursive xs j is =>
        rw [kind] at clear args
        rw [canonical,kind] at typed
        have telescope := (RevisionProducts.telescope s.valid_headers.hidden s.products_at
          (terms := Γ) (ds := xs) (B := d.typeApp j (k + xs.length) is) typed).1
        rw [show Γ.length - d.nparams = k by omega]
        exact ⟨clear.1,telescope,args,clear.2.1,clear.2.2,by rw [eqType,canonical,kind]; exact typed⟩
    · have rest := indices.2
      rw [eqType] at rest ⊢
      exact ih (by simp only [List.length_cons]; omega) ⟨restType,restDom⟩ same rest

theorem constructor (row : ConstructorEvidence.Row (headers t d) d i c (c.fields.map Spec.Field.level))
    (shape : Pattern d c) (indices : Indices (headers t d) d i c) :
    Block.CtorWF (familyJ (headers t d) .safe) d i c := by
  refine ⟨s.fields row.fields (by rw [List.length_reverse,Nat.add_zero]; rfl) shape.direct rfl
    indices.inside,indices.result,row.clean,?_⟩
  have publicPos := row.position
  rw [← s.plain] at publicPos
  have outside := d.containerOf_of_lt_norig publicPos
  have parameters := ConstructorEvidence.transport (d := d) s.growth s.parameters
  rw [outside]
  constructor
  · rw [shape.parameters]
    exact ConstructorFormation.diagonal parameters
  · rw [Revision.ConstructorTelescopes.declared outside,shape.parameters,shape.direct.2]
    apply FamilyDomains.close parameters
    rw [List.append_nil]
    exact row.display

theorem reconstruct (pick : Assignment)
    (found : ∀ p ∈ d.ctors, ConstructorEvidence.Row (headers t d) d p.1 p.2 (pick p.2) ∧
      Bounds a d (pick p.2))
    (direct : ∀ p ∈ d.ctors, Pattern d p.2)
    (indexed : ∀ p ∈ d.ctors, Indices (headers t d) d p.1 p.2) :
    (∀ p ∈ d.ctors, (pick p.2).length = p.2.fields.length ∧ Bounds a d (pick p.2)) ∧
      FamilyAdmission.Formed t (group pick d) := by
  have next := s.annotate pick
  refine ⟨fun p m => ⟨(found p m).1.fields.size,(found p m).2⟩,fun prior => ?_⟩
  rw [Revision.Layout.Formation.ordinary _ next.plain]
  apply PublicFormation.ordinary next.plain next.positive next.literal next.declared
  · intro p mem _
    rw [FieldUniverses.constructors] at mem
    obtain ⟨q,there,rfl⟩ := List.mem_map.mp mem
    exact (FamilyReconstruction.pattern pick (direct q there)).uniform next.plain
      (FamilyReconstruction.row pick (found q there).1)
  intro p mem
  rw [FieldUniverses.constructors] at mem
  obtain ⟨q,there,rfl⟩ := List.mem_map.mp mem
  refine next.constructor ?_ (FamilyReconstruction.pattern pick (direct q there)) ?_
  · rw [FamilyReconstruction.same]
    exact FamilyReconstruction.row pick (found q there).1
  · rw [FamilyReconstruction.same]
    exact FamilyReconstruction.indexed pick (indexed q there)

end Heading
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
