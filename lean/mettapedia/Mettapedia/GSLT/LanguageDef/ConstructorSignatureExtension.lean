module

public import Mettapedia.GSLT.LanguageDef.CalculusLanguageExtension

/-!
# Constructor-signature extensions

This is the compositional validation law for an append-only extension that
adds fresh carrier sorts and fresh constructor rows to an inert language.
Validation of the already admitted prefix is transported monotonically along
the enlarged sort namespace; only the new finite delta is checked afresh.

The theorem is deliberately generic.  Large generated signatures should not
be flattened and re-evaluated whenever a small semantic carrier is appended.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef

open Mettapedia.OSLF.MeTTaIL.Syntax

namespace ConstructorSignatureExtension

def ofLists (types : List TypeDecl) (terms : List GrammarRule)
    (rename : Option String := none) :
    CalculusLanguageExtension :=
  { newTypes := types, newTerms := terms, rename := rename }

/-- A valid constructor stays valid when all its available type names are retained.
The category and parameter types are the only checks that read the signature. -/
theorem validateTerm_mono
    (source target : LanguageDef.Source) (term : GrammarRule)
    (clean : source.validateTerm term = [])
    (typesMonotone : ∀ name ∈ source.typeNames, name ∈ target.typeNames) :
    target.validateTerm term = [] := by
  simp only [LanguageDef.Source.validateTerm, List.append_eq_nil_iff] at clean ⊢
  refine ⟨⟨?_, ?_⟩, clean.2⟩
  · have sourceCategory : term.category ∈ source.typeNames := by
      by_contra missing
      simp [missing] at clean
    simp [typesMonotone term.category sourceCategory]
  · rw [List.flatMap_eq_nil_iff]
    intro parameter parameterMembership
    apply LanguageDef.Source.validateTypeExpr_eq_nil_of_baseNames
    intro name nameMembership
    apply typesMonotone name
    have sourceParameterClean :=
      (List.flatMap_eq_nil_iff.mp clean.1.2) parameter parameterMembership
    exact LanguageDef.Source.baseName_mem_of_validateTypeExpr_eq_nil
      source.typeNames s!"term {term.label}"
      (TermParam.typeExpr parameter) sourceParameterClean nameMembership

/-- Fresh sorts and constructors preserve validation without re-evaluating
the full accepted prefix.  Equations and rewrites are excluded because their
stability under signature growth requires separate operational hypotheses. -/
theorem apply_language_validate
    (base : CalculusLanguageDef)
    (types : List TypeDecl) (terms : List GrammarRule)
    (rename : Option String)
    (baseValid : base.toSource.validate = [])
    (baseEquations : base.equations = [])
    (baseRewrites : base.rewrites = [])
    (typeNamesNodup : (types.map (·.name)).Nodup)
    (typeNamesDisjoint :
      List.Disjoint base.toSource.typeNames (types.map (·.name)))
    (termLabelsNodup : (terms.map (·.label)).Nodup)
    (termLabelsDisjoint :
      List.Disjoint (base.terms.map (·.label)) (terms.map (·.label)))
    (termsValid : ∀ term ∈ terms,
      ((ofLists types terms rename).apply base).toSource.validateTerm term = []) :
    ((ofLists types terms rename).apply base).toSource.validate = [] := by
  let target := (ofLists types terms rename).apply base
  have targetTypeNames :
      target.toSource.typeNames =
        base.toSource.typeNames ++ types.map (·.name) := by
    simp [target, ofLists, LanguageDef.Source.typeNames]
  apply LanguageDef.Source.validate_eq_nil_of_rows
  · rw [targetTypeNames]
    exact List.Nodup.append
      (LanguageDef.Source.typeNames_nodup_of_validate_eq_nil
        base.toSource baseValid)
      typeNamesNodup typeNamesDisjoint
  · change ((base.terms ++ terms).map (·.label)).Nodup
    rw [List.map_append]
    exact List.Nodup.append
      (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil
        base.toSource baseValid)
      termLabelsNodup termLabelsDisjoint
  · simp [ofLists, baseEquations]
  · simp [ofLists, baseRewrites]
  · intro term membership
    change term ∈ base.terms ++ terms at membership
    rcases List.mem_append.mp membership with
        baseMembership | addedMembership
    · apply validateTerm_mono base.toSource target.toSource term
      · exact LanguageDef.Source.validateTerm_eq_nil_of_validate_eq_nil
          base.toSource baseValid term baseMembership
      · intro name nameMembership
        rw [targetTypeNames]
        exact List.mem_append_left _ nameMembership
    · exact termsValid term addedMembership
  · intro equation membership
    simp [ofLists, baseEquations] at membership
  · intro rewrite membership
    simp [ofLists, baseRewrites] at membership

/-! ## Positive and negative controls -/

namespace Canary

def oldType : TypeDecl := TypeDecl.plain "signature-extension:old"
def newType : TypeDecl := TypeDecl.plain "signature-extension:new"

def oldTerm : GrammarRule where
  label := "signature-extension:old-term"
  category := oldType.name
  params := []
  syntaxPattern := []

def newTerm : GrammarRule where
  label := "signature-extension:new-term"
  category := newType.name
  params := []
  syntaxPattern := []

def base : CalculusLanguageDef where
  name := "signature-extension"
  types := [oldType]
  terms := [oldTerm]
  equations := []
  rewrites := []

private theorem base_valid : base.toSource.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorOnly <;>
    simp [base, oldType, oldTerm, TypeDecl.plain, LanguageDef.Source.typeNames]

theorem fresh_signature_valid :
    ((ofLists [newType] [newTerm] none).apply base).toSource.validate = [] := by
  apply apply_language_validate base [newType] [newTerm] none base_valid <;>
    simp [base, oldType, newType, oldTerm, newTerm, ofLists,
      LanguageDef.Source.validateTerm, LanguageDef.Source.typeNames, TypeDecl.plain]

def duplicateType : TypeDecl :=
  TypeDecl.plain "signature-extension:old"

theorem duplicate_sort_invalid :
    ((ofLists [duplicateType] [] none).apply base).toSource.validate ≠ [] := by
  intro valid
  have nodup := LanguageDef.Source.typeNames_nodup_of_validate_eq_nil
    ((ofLists [duplicateType] [] none).apply base).toSource valid
  simp [ofLists, base, oldType, duplicateType, TypeDecl.plain,
    LanguageDef.Source.typeNames] at nodup

end Canary

#print axioms apply_language_validate
#print axioms Canary.fresh_signature_valid
#print axioms Canary.duplicate_sort_invalid

end ConstructorSignatureExtension

end Mettapedia.GSLT.LanguageDef
