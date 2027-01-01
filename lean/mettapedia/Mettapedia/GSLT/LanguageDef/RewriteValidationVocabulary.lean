module

public import Mettapedia.GSLT.LanguageDef.RewriteValidationCertificateExtension

/-!
# Rewrite certificates from a local vocabulary

A caller can check a rule against a smaller declaration inventory. A proof
that the inventory belongs to the language and that its schema names are
fresh turns the local check into the existing structural certificate.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The declarations and name test used by one checked fragment. -/
structure Vocabulary where
  types : List String
  signatures : List (String × Nat)
  nameAllowed : String → Bool

namespace Vocabulary

def contextTypes (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  rewrite.typeContext.all fun entry =>
    entry.2.baseNames.all fun name => decide (name ∈ v.types)

def premiseTypes (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  (rewrite.premises.flatMap LanguageDef.Source.premiseStepTypeExprs).all fun type =>
    type.baseNames.all fun name => decide (name ∈ v.types)

def patternDeclared (v : Vocabulary) (pattern : Pattern) : Bool :=
  pattern.constructorRefs.all fun signature => decide (signature ∈ v.signatures)

def premisesDeclared (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  (rewrite.premises.flatMap LanguageDef.Source.premisePatterns).all v.patternDeclared

def fvarsAllowed (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  ((LanguageDef.Source.patternFvarNames [] rewrite.left ++
    LanguageDef.Source.patternFvarNames [] rewrite.right ++
    rewrite.premises.flatMap (LanguageDef.Source.premiseFvarNames [])).eraseDups).all v.nameAllowed

def bindersAllowed (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  ((LanguageDef.Source.patternBinderNames rewrite.left ++
    LanguageDef.Source.patternBinderNames rewrite.right ++
    (rewrite.premises.flatMap LanguageDef.Source.premisePatterns).flatMap LanguageDef.Source.patternBinderNames ++
    rewrite.premises.flatMap LanguageDef.Source.premiseForAllParams).eraseDups).all v.nameAllowed

def contextNamesAllowed (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  rewrite.typeContext.all fun entry => v.nameAllowed entry.1

def check (v : Vocabulary) (rewrite : RewriteRule) : Bool :=
  v.contextTypes rewrite &&
    (v.premiseTypes rewrite &&
    (v.patternDeclared rewrite.left &&
      (v.patternDeclared rewrite.right &&
        (v.premisesDeclared rewrite &&
          (allPatternsScopedCheck rewrite &&
            (v.fvarsAllowed rewrite &&
              (v.bindersAllowed rewrite &&
                (v.contextNamesAllowed rewrite && rightBoundCheck rewrite))))))))

theorem certificate_of_check (v : Vocabulary) {language : LanguageDef.Source} {rewrite : RewriteRule}
    (typesDeclared : ∀ name ∈ v.types, name ∈ language.typeNames)
    (signaturesDeclared : ∀ signature ∈ v.signatures, signature ∈ constructorSignatures language)
    (allowedFresh : ∀ name, v.nameAllowed name = true → name ∉ constructorLabels language)
    (checked : v.check rewrite = true) : Certificate language rewrite := by
  simp only [check, Bool.and_eq_true] at checked
  rcases checked with ⟨context, premiseTypes, left, right, premises, leftWellScoped,
    fvars, binders, names, rightBounded⟩
  simp only [contextTypes] at context
  simp only [Vocabulary.premiseTypes] at premiseTypes
  simp only [patternDeclared] at left right
  simp only [premisesDeclared] at premises
  simp only [fvarsAllowed] at fvars
  simp only [bindersAllowed] at binders
  simp only [contextNamesAllowed] at names
  refine ⟨?_, ?_, ?_, ?_, ?_, leftWellScoped, ?_, ?_, ?_, ?_⟩
  · intro entry entryMember name nameMember
    exact typesDeclared name (decide_eq_true_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp context entry entryMember) name nameMember))
  · intro type typeMember name nameMember
    exact typesDeclared name (decide_eq_true_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp premiseTypes type typeMember) name nameMember))
  · intro signature signatureMember
    exact signaturesDeclared signature (decide_eq_true_eq.mp (List.all_eq_true.mp left signature signatureMember))
  · intro signature signatureMember
    exact signaturesDeclared signature (decide_eq_true_eq.mp (List.all_eq_true.mp right signature signatureMember))
  · intro pattern patternMember signature signatureMember
    exact signaturesDeclared signature (decide_eq_true_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp premises pattern patternMember) signature signatureMember))
  · intro name member _
    exact allowedFresh name (List.all_eq_true.mp fvars name member)
  · intro name member
    exact allowedFresh name (List.all_eq_true.mp binders name member)
  · intro entry member _
    exact allowedFresh entry.1 (List.all_eq_true.mp names entry member)
  · intro name member
    exact decide_eq_true_eq.mp (List.all_eq_true.mp rightBounded name member)

theorem schemaNames_all_of_check (v : Vocabulary) {rewrite : RewriteRule}
    (checked : v.check rewrite = true) :
    (RewriteValidationCertificateExtension.schemaNames rewrite).all v.nameAllowed = true := by
  simp only [check, Bool.and_eq_true] at checked
  rcases checked with ⟨_, _, _, _, _, _, fvars, binders, names, _⟩
  exact RewriteValidationCertificateExtension.schemaNames_all_of_components
    rewrite v.nameAllowed fvars binders names

end Vocabulary

namespace Vocabulary.Controls

private def small : Vocabulary := ⟨["Atom"], [("lit", 0)], (· != "lit")⟩

private def literalRow : RewriteRule :=
  ⟨"literal", [], [], .apply "lit" [], .apply "lit" [], none⟩

example : small.check literalRow = true := by decide
example : small.check { literalRow with right := .apply "undeclared" [] } = false := by decide
example : small.check { literalRow with right := .apply "lit" [literalRow.left] } = false := by decide
example : small.check { literalRow with typeContext := [("lit", .base "Atom")] } = false := by decide

end Vocabulary.Controls
end Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
