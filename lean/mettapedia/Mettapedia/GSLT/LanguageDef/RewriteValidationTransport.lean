module

public import Mettapedia.GSLT.LanguageDef.RewriteValidationCertificateExtension
public import Mettapedia.GSLT.LanguageDef.RewriteValidationBatch

/-! Transport structural rewrite validation across signature extensions. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.RewriteValidationCertificateExtension

private theorem references_declared_of_validate
    (language : LanguageDef.Source) (role : String) (pattern : Pattern)
    (clean : LanguageDef.Source.validatePatternConstructors role language.terms pattern = []) :
    ∀ reference ∈ pattern.constructorRefs, reference ∈ constructorSignatures language := by
  intro reference member
  rcases reference with ⟨label, arity⟩
  unfold LanguageDef.Source.validatePatternConstructors at clean
  have noErrors := List.flatMap_eq_nil_iff.mp clean _ member
  dsimp only at noErrors
  split at noErrors
  · contradiction
  · rename_i declaration filtered
    have matchLabel : declaration ∈ language.terms.filter (·.label == label) := by
      rw [filtered]
      simp
    obtain ⟨declared, labelEqual⟩ := List.mem_filter.mp matchLabel
    have arityEqual : declaration.params.length = arity := by
      by_contra wrongArity
      simp [wrongArity] at noErrors
    exact List.mem_map.mpr ⟨declaration, declared,
      Prod.ext (beq_iff_eq.mp labelEqual) arityEqual⟩
  · contradiction

/-- Successful validation supplies each structural premise of a rewrite certificate. -/
theorem certificate_of_validate {language : LanguageDef.Source} {rewrite : RewriteRule}
    (clean : language.validateRewrite rewrite = []) : Certificate language rewrite := by
  simp only [LanguageDef.Source.validateRewrite, List.append_eq_nil_iff] at clean
  obtain ⟨⟨⟨⟨⟨contextTypes, premiseTypes⟩, leftConstructors⟩, rightConstructors⟩,
    premiseConstructors⟩, patterns⟩ := clean
  have checkedNames := patterns
  simp only [LanguageDef.Source.validateRulePatterns, List.append_eq_nil_iff] at checkedNames
  obtain ⟨⟨⟨⟨scoping, _⟩, binderNames⟩, _⟩, _⟩ := checkedNames
  refine {
    contextTypes := fun entry member => (LanguageDef.Source.validateTypeExpr_eq_nil_iff _ _ _).mp
      (List.flatMap_eq_nil_iff.mp contextTypes entry member)
    premiseTypes := fun type member => (LanguageDef.Source.validateTypeExpr_eq_nil_iff _ _ _).mp
      (List.flatMap_eq_nil_iff.mp premiseTypes type member)
    leftDeclared := references_declared_of_validate _ _ _ leftConstructors
    rightDeclared := references_declared_of_validate _ _ _ rightConstructors
    premisesDeclared := fun pattern member => references_declared_of_validate _ _ _
      (List.flatMap_eq_nil_iff.mp premiseConstructors pattern member)
    allPatternsScoped := ?_
    unboundAvoidConstructors := ?_
    bindersAvoidConstructors := ?_
    unusedAvoidConstructors := ?_
    rightBound := ?_
  }
  · split at scoping
    · assumption
    · contradiction
  · intro name member unbound collision
    exact unbound ((LanguageDef.Source.variable_iff_declared patterns collision).mp member)
  · intro name member collision
    have issue := List.flatMap_eq_nil_iff.mp binderNames name member
    change name ∈ language.terms.map (·.label) at collision
    simp only [List.contains_iff_mem, collision, ite_true, List.cons_ne_nil] at issue
  · intro entry member unused collision
    exact unused ((LanguageDef.Source.variable_iff_declared patterns collision).mpr
      (List.mem_map_of_mem (f := Prod.fst) member))
  · intro name member
    exact LanguageDef.Source.right_supplied patterns (List.mem_eraseDups.mp member)

/-- The structural certificate is exact on signatures with distinct labels. -/
theorem certificate_iff {language : LanguageDef.Source} {rewrite : RewriteRule}
    (unique : (language.terms.map GrammarRule.label).Nodup) :
    Certificate language rewrite ↔ language.validateRewrite rewrite = [] :=
  ⟨validateRewrite_eq_nil unique,certificate_of_validate⟩

/-- Inherited rules retain their validation when the appended constructor
declarations are fresh for the rule. -/
theorem validateRewrite_of_append_signature
    {source target : LanguageDef.Source} {rewrite : RewriteRule}
    {addedTypes : List TypeDecl} {addedTerms : List GrammarRule}
    (clean : source.validateRewrite rewrite = [])
    (typesAppend : target.types = source.types ++ addedTypes)
    (termsAppend : target.terms = source.terms ++ addedTerms)
    (fresh : ∀ name ∈ schemaNames rewrite, name ∉ addedTerms.map (·.label))
    (labelsNodup : (target.terms.map (·.label)).Nodup) :
    target.validateRewrite rewrite = [] := by
  let extension : ExtendsFor source target rewrite := {
    addedTypes := addedTypes.map (·.name)
    addedSignatures := addedTerms.map fun term => (term.label, term.params.length)
    addedLabels := addedTerms.map (·.label)
    typeNames := by simp only [LanguageDef.Source.typeNames, typesAppend, List.map_append]
    signatures := by simp only [constructorSignatures, termsAppend, List.map_append]
    labels := by simp only [constructorLabels, termsAppend, List.map_append]
    avoidsSchema := fresh }
  exact validateRewrite_eq_nil labelsNodup
    (RewriteValidationCertificateExtension.Certificate.extend
      (certificate_of_validate clean) extension)

private def source : LanguageDef.Source :=
  { LanguageDef.Source.empty "variables" with types := ["Atom"] }

private def introduced (name : String) : GrammarRule :=
  { label := name, category := "Atom", params := [], syntaxPattern := [] }

private def identity : RewriteRule :=
  ⟨"identity", [], [], .fvar "x", .fvar "x", none⟩

private def extended (name : String) : LanguageDef.Source :=
  { source with terms := source.terms ++ [introduced name] }

private theorem identity_valid : source.validateRewrite identity = [] :=
  validateRewrite_eq_nil_of_check (by simp [source, LanguageDef.Source.empty]) (by cbv)

example : (extended "fresh").validateRewrite identity = [] := by
  apply validateRewrite_of_append_signature (source := source)
    (addedTypes := []) (addedTerms := [introduced "fresh"]) identity_valid rfl rfl
  · intro name member
    have equal : name = "x" := by
      simpa [schemaNames, identity, LanguageDef.Source.patternFvarNames,
        LanguageDef.Source.patternBinderNames, Pattern.freeFvarNames] using member
    subst name
    decide
  · decide

example : (extended "x").validateRewrite identity ≠ [] := by
  intro clean
  have certificate := certificate_of_validate clean
  exact certificate.unboundAvoidConstructors "x" (by cbv; exact List.Mem.head _)
    (by simp [identity]) (by exact List.Mem.head _)

end Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
