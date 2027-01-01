module

public import Mettapedia.GSLT.Control.InterpretedSignatures
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaInstantiationObjects
public import Mettapedia.OSLF.MeTTaIL.ScopedStepPremise

/-!
# Canonical object patterns through operator templates

Typing permits explicit substitutions and named binder metadata.
An object-level interpretation must also preserve the canonical
locally nameless representation. It suffices to check the template
bodies once. The proof uses native simultaneous substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control.OperatorTemplates
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment substitute)

def object (p : Pattern) := isObjectPattern p && p.hasCanonicalBinderMetadata

def templates (f : Action) := f.all fun r => object r.image

variable {p : Pattern} {f : Action} {xs : List Pattern}

theorem object_app {name : String} : object (.apply name xs) ↔ ∀ x ∈ xs, object x := by
  simp only [object,isObjectPattern,Pattern.hasCanonicalBinderMetadata,Bool.and_eq_true,
    GeneralPremise.objectList_iff,Pattern.hasCanonicalBinderMetadataList_eq_true_iff,forall_and]

theorem object_coll {k : CollType} {tail : Option String} :
    object (.collection k xs tail) ↔ tail.isNone ∧ ∀ x ∈ xs, object x := by
  simp only [object,isObjectPattern,Pattern.hasCanonicalBinderMetadata,Bool.and_eq_true,
    GeneralPremise.objectList_iff,Pattern.hasCanonicalBinderMetadataList_eq_true_iff,
    forall_and,and_assoc]

theorem substitute_object {σ : Assignment} (body : object p)
    (values : ∀ i, object (σ i)) : object (substitute σ p) := by
  simp only [object,Bool.and_eq_true] at body values ⊢
  refine ⟨GeneralPremise.contextSubstitute_objects body.1 (fun i => (values i).1),?_⟩
  have erased := Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata (substitute σ p)
  have images : (fun i => (σ i).eraseBinderMetadata) = σ :=
    funext fun i => Pattern.eraseBinderMetadata_eq_self_of_canonical (values i).2
  rw [eraseBinderMetadata_substitute,images,Pattern.eraseBinderMetadata_eq_self_of_canonical body.2]
    at erased
  exact erased

theorem build_object (ok : templates f) (name : String) (values : ∀ x ∈ xs, object x) :
    object (build f name xs) := by
  rw [build]
  cases found : lookup f name xs.length with
  | none => exact object_app.mpr values
  | some a =>
    apply substitute_object (List.all_eq_true.mp ok a (List.mem_of_find?_eq_some found))
    intro i
    rw [slots]
    cases hit : xs[i]? with
    | none => rfl
    | some x => exact values x (List.mem_of_getElem? hit)

theorem term_object (ok : templates f) (h : object p) : object (term f p) := by
  induction p using Pattern.inductionOn with
  | hbvar i | hfvar i => rfl
  | happly name xs ih =>
    rw [term,args]
    apply build_object ok
    intro x inside
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp inside
    exact ih y mem (object_app.mp h y mem)
  | hlambda binder body ih =>
    cases binder with
    | none => simpa [object,term,isObjectPattern,Pattern.hasCanonicalBinderMetadata]
        using ih (by simpa [object,isObjectPattern,Pattern.hasCanonicalBinderMetadata] using h)
    | some _ => simp [object,Pattern.hasCanonicalBinderMetadata] at h
  | hmultiLambda k binders body ih =>
    cases binders with
    | nil => simpa [object,term,isObjectPattern,Pattern.hasCanonicalBinderMetadata]
        using ih (by simpa [object,isObjectPattern,Pattern.hasCanonicalBinderMetadata] using h)
    | cons _ _ => simp [object,Pattern.hasCanonicalBinderMetadata] at h
  | hsubst _ _ _ _ => simp [object,isObjectPattern] at h
  | hcollection k xs tail ih =>
    rw [term,args]
    obtain ⟨closed,values⟩ := object_coll.mp h
    refine object_coll.mpr ⟨closed,?_⟩
    intro x inside
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp inside
    exact ih y mem (values y mem)

theorem term_sorted {l k : Syntax.LanguageDef.Source} {F : FreeTypeContext} {Γ : List TypeExpr}
    {t : TypeExpr} (types : Typing.signature l k f) (ok : templates f)
    (h : OpenPatternWellSorted l F Γ t p) :
    OpenPatternWellSorted k F Γ t (term f p) := by
  have formed := Typing.typed types h.1
  obtain ⟨obj,canon⟩ := Bool.and_eq_true_iff.mp
    (term_object ok (p := p) (Bool.and_eq_true_iff.mpr ⟨h.2.2.1,h.2.1⟩))
  exact ⟨formed,canon,obj,formed.isWellScopedAt⟩

#print axioms term_sorted

end Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments
