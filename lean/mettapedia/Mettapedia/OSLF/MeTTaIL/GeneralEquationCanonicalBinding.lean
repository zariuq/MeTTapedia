module

public import Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonicalSyntax

/-!
# Binding admission after canonicalizing a template

Declaration sites and their local depths are independent of binder display
names. A binding declaration that was admitted against the authored template
therefore remains admitted when the template is given its canonical binder
spelling. It can reuse the original argument spines, including those inferred
from named binders before canonicalization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonicalTemplates

open Syntax RuleBinding

private theorem occurrence_reads_erase (pattern : Pattern) (path : List Nat) (depth : Nat) :
    occurrenceAt? pattern.eraseBinderMetadata path = occurrenceAt? pattern path ∧
      occurrenceDepthAt? pattern.eraseBinderMetadata path depth = occurrenceDepthAt? pattern path depth := by
  induction path generalizing pattern depth with
  | nil => cases pattern <;> exact ⟨rfl, rfl⟩
  | cons index path ih =>
      cases pattern with
      | bvar | fvar => exact ⟨rfl, rfl⟩
      | apply label arguments =>
          simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,
            occurrenceAt?, occurrenceDepthAt?, List.getElem?_map]
          cases arguments[index]? with
          | none => exact ⟨rfl, rfl⟩
          | some argument => exact ih argument depth
      | lambda _ body =>
          cases index with
          | zero => exact ⟨(ih body depth).1, (ih body (depth + 1)).2⟩
          | succ _ => exact ⟨rfl, rfl⟩
      | multiLambda arity _ body =>
          cases index with
          | zero => exact ⟨(ih body depth).1, (ih body (depth + arity)).2⟩
          | succ _ => exact ⟨rfl, rfl⟩
      | subst body value =>
          cases index with
          | zero => exact ⟨(ih body depth).1, (ih body (depth + 1)).2⟩
          | succ index =>
              cases index with
              | zero => exact ih value depth
              | succ _ => exact ⟨rfl, rfl⟩
      | collection kind elements rest =>
          simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,
            occurrenceAt?, occurrenceDepthAt?, List.length_map, List.getElem?_map]
          by_cases inside : index < elements.length
          · simp only [inside, ite_true]
            cases elements[index]? with
            | none => exact ⟨rfl, rfl⟩
            | some element => exact ih element depth
          · simp [inside]

private theorem quantifiedBody_normalize (n : Nat) (premise : Premise) :
    quantifiedBody? n (normalizePremise premise) =
      (quantifiedBody? n premise).map normalizePremise := by
  induction n generalizing premise with
  | zero => rfl
  | succ n ih => cases premise <;> simp [quantifiedBody?, normalizePremise, ih]

theorem sitePattern_normalizeRule (rule : RewriteRule) (site : RulePatternSite) :
    sitePattern? (normalizeRule rule) site =
      (sitePattern? rule site).map Pattern.eraseBinderMetadata := by
  cases site with
  | left | right => rfl
  | premise index quantifiers argument =>
      cases found : rule.premises[index]? with
      | none => simp [sitePattern?, normalizeRule, found]
      | some premise =>
          cases bodyRead : quantifiedBody? quantifiers premise with
          | none => simp [sitePattern?, normalizeRule, found, quantifiedBody_normalize, bodyRead]
          | some body =>
              cases body <;>
                simp [sitePattern?, normalizeRule, found, quantifiedBody_normalize, bodyRead,
                  normalizePremise] <;> split <;> (first | rfl | split <;> rfl)

theorem siteBinderDepth_normalizeRule (rule : RewriteRule) (site : RulePatternSite) :
    siteBinderDepth? (normalizeRule rule) site = siteBinderDepth? rule site := by
  cases site with
  | left | right => rfl
  | premise index quantifiers argument =>
      cases found : rule.premises[index]? with
      | none => simp [siteBinderDepth?, normalizeRule, found]
      | some premise =>
          cases bodyRead : quantifiedBody? quantifiers premise with
          | none => simp [siteBinderDepth?, normalizeRule, found, quantifiedBody_normalize, bodyRead]
          | some body => cases body <;>
              simp [siteBinderDepth?, normalizeRule, found, quantifiedBody_normalize, bodyRead, normalizePremise]

theorem occurrenceDeclared_normalizeRule (rule : RewriteRule) (occurrence : MetavariableOccurrence) :
    occurrenceDeclared (normalizeRule rule) occurrence = occurrenceDeclared rule occurrence := by
  simp only [occurrenceDeclared, sitePattern_normalizeRule]
  cases found : sitePattern? rule occurrence.site with
  | none => rfl
  | some pattern =>
      simp [(occurrence_reads_erase pattern occurrence.path 0).1]

theorem occurrenceDepthAtSite_normalizeRule (rule : RewriteRule) (site : RulePatternSite)
    (path : List Nat) :
    occurrenceDepthAtSite? (normalizeRule rule) site path = occurrenceDepthAtSite? rule site path := by
  simp only [occurrenceDepthAtSite?, sitePattern_normalizeRule, siteBinderDepth_normalizeRule]
  cases sitePattern? rule site with
  | none => rfl
  | some pattern =>
      cases siteBinderDepth? rule site with
      | none => rfl
      | some depth => exact (occurrence_reads_erase pattern path depth).2

theorem admittedFor_normalizeRule (rule : RewriteRule) (spec : RuleBindingSpec) :
    admittedFor (normalizeRule rule) spec = admittedFor rule spec := by
  have context : (normalizeRule rule).typeContext = rule.typeContext := rfl
  simp only [admittedFor, occurrenceDeclared_normalizeRule, occurrenceDepthAtSite_normalizeRule, context]

#print axioms admittedFor_normalizeRule

end Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonicalTemplates
