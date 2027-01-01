module

public import Mettapedia.OSLF.NativeTypes.Generation.CurriedNativeAdequacy
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext

/-!
# Named finite contexts in the computed curried binding interpretation

Closing and reopening the actual finite declarations produces an independent
source comparison. Surviving bound indices and authored declaration origins
are unchanged. A distinct-name premise is used for the two-sided comparison;
the source receipt retains original display metadata outside alpha erasure.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Generation.CurriedBindingLanguage

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.ClosingRepresentation
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.NamedFreeContext
  (closeNames_openNames contextSorts ofList_lookup_of_mem openContext
    openContext_typed openNames_shape)
open Mettapedia.OSLF.Binding
open BindingSemanticAdmission
open BindingCarrierSemantics (FreeDeclarations freeContext closeFree openFree closeTypedObject)

variable {language : LanguageDef.Source}

theorem freeContext_lookup (declarations : FreeDeclarations)
    (distinct : (declarations.map Prod.fst).Nodup) {entry : String × String}
    (member : entry ∈ declarations) : freeContext declarations entry.1 = some (.base entry.2) := by
  rw [BindingCarrierSemantics.freeContext_eq_ofList]
  exact ofList_lookup_of_mem _
    (by simpa only [List.map_map, Function.comp_def] using distinct)
    (List.mem_map.mpr ⟨entry, member, rfl⟩)

theorem openFree_typed (declarations : FreeDeclarations) {free : FreeTypeContext}
    (lookup : ∀ entry ∈ declarations, free entry.1 = some (.base entry.2))
    {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : HasType language free (bound ++ declarations.map (fun entry => .base entry.2)) pattern type) :
    HasType language free bound (openFree bound.length declarations pattern) type := by
  let entries := declarations.map (fun entry => (entry.1, TypeExpr.base entry.2))
  have lookups : ∀ entry ∈ entries, free entry.1 = some entry.2 := by
    intro entry member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact lookup original present
  have opened := openContext_typed entries lookups (bound := bound)
    (pattern := pattern) (sort := type) (by
      simpa only [entries, contextSorts, List.map_map, Function.comp_def] using typed)
  simpa only [entries, openContext, openFree, List.map_map, Function.comp_def] using opened

abbrev NamedSource (language : LanguageDef.Source) (declarations : FreeDeclarations)
    (context : List String) (sort : String) :=
  BindingCarrierSemantics.FreeTypedObject language declarations context sort

noncomputable def encodeNamed (admitted : Admitted language)
    (labels : (language.terms.map (·.label)).Nodup) (declarations : FreeDeclarations)
    (context : List String) (sort : String) (source : NamedSource language declarations context sort) :
    Term (signature language) (context ++ declarations.map Prod.snd) sort :=
  (sourceEquiv admitted labels _ _).symm (closeTypedObject declarations context sort source)

theorem encodeNamed_readback (admitted : Admitted language)
    (labels : (language.terms.map (·.label)).Nodup) (declarations : FreeDeclarations)
    (context : List String) (sort : String) (source : NamedSource language declarations context sort) :
    openFree context.length declarations (toPattern (encodeNamed admitted labels declarations context sort source)) =
      source.val := by
  have printed := congrArg Subtype.val ((sourceEquiv admitted labels
    (context ++ declarations.map Prod.snd) sort).apply_symm_apply
      (closeTypedObject declarations context sort source))
  change toPattern (encodeNamed admitted labels declarations context sort source) =
    closeFree context.length declarations source.val at printed
  rw [printed]
  simpa only [Mettapedia.GSLT.Poly.BindingLanguage.typeContext, List.length_map] using
    BindingCarrierSemantics.openFree_closeFree declarations source.2.1 source.2.2.1

noncomputable def decodeNamed (declarations : FreeDeclarations)
    (distinct : (declarations.map Prod.fst).Nodup) (context : List String) (sort : String)
    (term : Term (signature language) (context ++ declarations.map Prod.snd) sort) :
    NamedSource language declarations context sort :=
  let shape := openNames_shape context.length (declarations.map Prod.fst) (toPattern term)
  ⟨openFree context.length declarations (toPattern term), by
      have original := (toPattern_typed term).recontextualizeFree
        (target := freeContext declarations)
        (fun _ present => by simp [FreeTypeContext.empty] at present)
      have typed : HasType language (freeContext declarations)
          (Mettapedia.GSLT.Poly.BindingLanguage.typeContext context ++
            declarations.map (fun entry => .base entry.2)) (toPattern term) (.base sort) := by
        simpa only [Mettapedia.GSLT.Poly.BindingLanguage.typeContext, List.map_append,
          List.map_map, Function.comp_def] using original
      simpa only [Mettapedia.GSLT.Poly.BindingLanguage.typeContext, List.length_map] using
        openFree_typed declarations (fun entry member => freeContext_lookup declarations distinct member) typed,
    shape.1.trans (toPattern_object term),
    shape.2.trans (toPattern_canonical term)⟩

theorem printed_no_free {context : List String} {sort : String}
    (term : Term (signature language) context sort) (name : String) : name ∉ freeVars (toPattern term) := by
  intro member
  have named : name ∈ (toPattern term).freeFvarNames := by
    rw [BindingCarrierSemantics.object_free_names _ (toPattern_object term)]
    exact member
  obtain ⟨type, lookup⟩ := (toPattern_typed term).freeType_of_mem_freeFvarNames_of_isObjectPattern
    (toPattern_object term) named
  simp [FreeTypeContext.empty] at lookup

theorem encodeNamed_decodeNamed (admitted : Admitted language)
    (labels : (language.terms.map (·.label)).Nodup) (declarations : FreeDeclarations)
    (distinct : (declarations.map Prod.fst).Nodup) (context : List String) (sort : String)
    (term : Term (signature language) (context ++ declarations.map Prod.snd) sort) :
    encodeNamed admitted labels declarations context sort
      (decodeNamed declarations distinct context sort term) = term := by
  apply toPattern_injective labels
  have printed := congrArg Subtype.val ((sourceEquiv admitted labels
    (context ++ declarations.map Prod.snd) sort).apply_symm_apply
      (closeTypedObject declarations context sort (decodeNamed declarations distinct context sort term)))
  exact printed.trans (closeNames_openNames context.length (declarations.map Prod.fst)
    (toPattern term) distinct fun name _ => printed_no_free term name)

/-- Every original finite distinct-name context is compared in both
directions, with exact named readback and no ambient closedness restriction. -/
noncomputable def namedSourceEquiv (admitted : Admitted language)
    (labels : (language.terms.map (·.label)).Nodup) (declarations : FreeDeclarations)
    (distinct : (declarations.map Prod.fst).Nodup) (context : List String) (sort : String) :
    Term (signature language) (context ++ declarations.map Prod.snd) sort ≃
      NamedSource language declarations context sort where
  toFun := decodeNamed declarations distinct context sort
  invFun := encodeNamed admitted labels declarations context sort
  left_inv := encodeNamed_decodeNamed admitted labels declarations distinct context sort
  right_inv source := Subtype.ext (encodeNamed_readback admitted labels declarations context sort source)

end Mettapedia.OSLF.NativeTypes.Generation.CurriedBindingLanguage
