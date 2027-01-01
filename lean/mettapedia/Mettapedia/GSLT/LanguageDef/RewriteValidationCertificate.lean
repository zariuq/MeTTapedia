module

public import Mettapedia.GSLT.LanguageDef.CostInteractionClosure

/-!
# Structural certificates for authored rewrite validation

`LanguageDef.Source.validateRewrite` is the semantic authority.  This module exposes
a proof-oriented certificate for the same checks: type references,
constructor signatures, scoping, use of shadowing declarations, and output binding.  The
certificate's soundness theorem concludes the actual validator result; it is
not a parallel acceptance criterion.

The executable Boolean front end is useful for large authored presentations
because each rewrite can be certified independently.  Unchanged rows can then
reuse their theorem without normalizing the whole language validator again.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate

open Mettapedia.OSLF.MeTTaIL.Syntax

def constructorSignatures (language : LanguageDef.Source) : List (String × Nat) :=
  language.terms.map fun declaration =>
    (declaration.label, declaration.params.length)

def constructorLabels (language : LanguageDef.Source) : List String :=
  language.terms.map (·.label)

theorem validatePatternConstructors_eq_nil_of_signatures
    (language : LanguageDef.Source)
    (labelsNodup : (language.terms.map (·.label)).Nodup)
    (context : String) (pattern : Pattern)
    (declared : ∀ reference ∈ pattern.constructorRefs,
      reference ∈ constructorSignatures language) :
    LanguageDef.Source.validatePatternConstructors context language.terms pattern =
      [] := by
  unfold LanguageDef.Source.validatePatternConstructors
  apply List.flatMap_eq_nil_iff.mpr
  intro reference referenceMembership
  have signatureMembership :
      reference ∈ language.terms.map (fun declaration =>
        (declaration.label, declaration.params.length)) := by
    simpa only [constructorSignatures] using
      declared reference referenceMembership
  obtain ⟨declaration, declarationMembership, declarationSignature⟩ :=
    List.mem_map.mp signatureMembership
  rcases reference with ⟨label, arity⟩
  have labelEquality : declaration.label = label :=
    congrArg Prod.fst declarationSignature
  have arityEquality : declaration.params.length = arity :=
    congrArg Prod.snd declarationSignature
  subst label
  dsimp only
  rw [LanguageDef.Source.filter_terms_by_label_eq_singleton language.terms
    declaration labelsNodup declarationMembership]
  simp [arityEquality]

structure Certificate (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Prop where
  contextTypes : ∀ entry ∈ rewrite.typeContext,
    ∀ name ∈ entry.2.baseNames, name ∈ language.typeNames
  premiseTypes : ∀ type ∈
      rewrite.premises.flatMap LanguageDef.Source.premiseStepTypeExprs,
    ∀ name ∈ type.baseNames, name ∈ language.typeNames
  leftDeclared : ∀ reference ∈ rewrite.left.constructorRefs,
    reference ∈ constructorSignatures language
  rightDeclared : ∀ reference ∈ rewrite.right.constructorRefs,
    reference ∈ constructorSignatures language
  premisesDeclared : ∀ pattern ∈
      rewrite.premises.flatMap LanguageDef.Source.premisePatterns,
    ∀ reference ∈ pattern.constructorRefs,
      reference ∈ constructorSignatures language
  allPatternsScoped :
    (rewrite.left.isWellScoped && rewrite.right.isWellScoped &&
      rewrite.premises.all LanguageDef.Source.premiseLocallyScoped) = true
  unboundAvoidConstructors : ∀ name ∈
      ((LanguageDef.Source.patternFvarNames [] rewrite.left ++
        LanguageDef.Source.patternFvarNames [] rewrite.right ++
        rewrite.premises.flatMap
          (LanguageDef.Source.premiseFvarNames [])).eraseDups),
    name ∉ rewrite.typeContext.map Prod.fst → name ∉ constructorLabels language
  bindersAvoidConstructors : ∀ name ∈
      ((LanguageDef.Source.patternBinderNames rewrite.left ++
        LanguageDef.Source.patternBinderNames rewrite.right ++
        (rewrite.premises.flatMap LanguageDef.Source.premisePatterns).flatMap
          LanguageDef.Source.patternBinderNames ++
        rewrite.premises.flatMap
          LanguageDef.Source.premiseForAllParams).eraseDups),
    name ∉ constructorLabels language
  unusedAvoidConstructors : ∀ entry ∈ rewrite.typeContext,
    entry.1 ∉ (LanguageDef.Source.patternFvarNames [] rewrite.left ++
      LanguageDef.Source.patternFvarNames [] rewrite.right ++
      rewrite.premises.flatMap (LanguageDef.Source.premiseFvarNames [])).eraseDups →
    entry.1 ∉ constructorLabels language
  rightBound : ∀ name ∈
      (LanguageDef.Source.patternFvarNames [] rewrite.right).eraseDups,
    name ∈ LanguageDef.Source.patternFvarNames [] rewrite.left ++
      rewrite.premises.flatMap
        (LanguageDef.Source.premiseProducedFvarNames [])

theorem Certificate.patternsClean
    {language : LanguageDef.Source} {rewrite : RewriteRule}
    (certificate : Certificate language rewrite) (context : String := s!"rewrite {rewrite.name}") :
    LanguageDef.Source.validateRulePatterns context
      (constructorLabels language) rewrite.typeContext rewrite.premises
      rewrite.left rewrite.right = [] := by
  unfold LanguageDef.Source.validateRulePatterns
  simp only [certificate.allPatternsScoped, ite_true,
    List.append_eq_nil_iff, true_and]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply List.flatMap_eq_nil_iff.mpr
    intro name membership
    by_cases localName : name ∈ rewrite.typeContext.map Prod.fst
    · simp [localName]
    · simp [certificate.unboundAvoidConstructors name membership localName]
  · apply List.flatMap_eq_nil_iff.mpr
    intro name membership
    simp [certificate.bindersAvoidConstructors name membership]
  · apply List.filterMap_eq_nil_iff.mpr
    intro entry membership
    by_cases used : entry.1 ∈ (LanguageDef.Source.patternFvarNames [] rewrite.left ++
        LanguageDef.Source.patternFvarNames [] rewrite.right ++
        rewrite.premises.flatMap (LanguageDef.Source.premiseFvarNames [])).eraseDups
    · rw [List.contains_iff_mem.mpr used]
      simp
    · simp [certificate.unusedAvoidConstructors entry membership used]
  · apply List.flatMap_eq_nil_iff.mpr
    intro name membership
    rw [List.contains_iff_mem.mpr (certificate.rightBound name membership)]
    rfl

theorem validateRewrite_eq_nil
    {language : LanguageDef.Source} {rewrite : RewriteRule}
    (labelsNodup : (language.terms.map (·.label)).Nodup)
    (certificate : Certificate language rewrite) :
    language.validateRewrite rewrite = [] := by
  unfold LanguageDef.Source.validateRewrite
  simp only [List.append_eq_nil_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · constructor
    · apply List.flatMap_eq_nil_iff.mpr
      intro entry entryMembership
      apply LanguageDef.Source.validateTypeExpr_eq_nil_of_baseNames
      exact certificate.contextTypes entry entryMembership
    · apply List.flatMap_eq_nil_iff.mpr
      intro type typeMembership
      apply LanguageDef.Source.validateTypeExpr_eq_nil_of_baseNames
      exact certificate.premiseTypes type typeMembership
  · exact validatePatternConstructors_eq_nil_of_signatures language
      labelsNodup _ rewrite.left certificate.leftDeclared
  · exact validatePatternConstructors_eq_nil_of_signatures language
      labelsNodup _ rewrite.right certificate.rightDeclared
  · apply List.flatMap_eq_nil_iff.mpr
    intro pattern patternMembership
    exact validatePatternConstructors_eq_nil_of_signatures language
      labelsNodup _ pattern
      (certificate.premisesDeclared pattern patternMembership)
  · change LanguageDef.Source.validateRulePatterns _
      (language.terms.map fun declaration => declaration.label) _ _ _ _ = []
    simpa only [constructorLabels] using certificate.patternsClean

def contextTypesCheck (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Bool :=
  rewrite.typeContext.all fun entry =>
    entry.2.baseNames.all fun name => decide (name ∈ language.typeNames)

def premiseTypesCheck (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Bool :=
  (rewrite.premises.flatMap LanguageDef.Source.premiseStepTypeExprs).all fun type =>
    type.baseNames.all fun name => decide (name ∈ language.typeNames)

def patternDeclaredCheck (language : LanguageDef.Source)
    (pattern : Pattern) : Bool :=
  pattern.constructorRefs.all fun reference =>
    decide (reference ∈ constructorSignatures language)

def premisesDeclaredCheck (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Bool :=
  (rewrite.premises.flatMap LanguageDef.Source.premisePatterns).all
    (patternDeclaredCheck language)

def allPatternsScopedCheck (rewrite : RewriteRule) : Bool :=
  rewrite.left.isWellScoped && rewrite.right.isWellScoped &&
    rewrite.premises.all LanguageDef.Source.premiseLocallyScoped

def fvarsAvoidConstructorsCheck (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Bool :=
  ((LanguageDef.Source.patternFvarNames [] rewrite.left ++
    LanguageDef.Source.patternFvarNames [] rewrite.right ++
    rewrite.premises.flatMap
      (LanguageDef.Source.premiseFvarNames [])).eraseDups).all fun name =>
    decide (name ∉ rewrite.typeContext.map Prod.fst → name ∉ constructorLabels language)

def bindersAvoidConstructorsCheck (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Bool :=
  ((LanguageDef.Source.patternBinderNames rewrite.left ++
    LanguageDef.Source.patternBinderNames rewrite.right ++
    (rewrite.premises.flatMap LanguageDef.Source.premisePatterns).flatMap
      LanguageDef.Source.patternBinderNames ++
    rewrite.premises.flatMap
      LanguageDef.Source.premiseForAllParams).eraseDups).all fun name =>
    decide (name ∉ constructorLabels language)

def contextAvoidsConstructorsCheck (language : LanguageDef.Source)
    (rewrite : RewriteRule) : Bool :=
  rewrite.typeContext.all fun entry =>
    decide (entry.1 ∉ (LanguageDef.Source.patternFvarNames [] rewrite.left ++
      LanguageDef.Source.patternFvarNames [] rewrite.right ++
      rewrite.premises.flatMap (LanguageDef.Source.premiseFvarNames [])).eraseDups →
      entry.1 ∉ constructorLabels language)

def rightBoundCheck (rewrite : RewriteRule) : Bool :=
  let supplied := LanguageDef.Source.patternFvarNames [] rewrite.left ++
    rewrite.premises.flatMap (LanguageDef.Source.premiseProducedFvarNames [])
  (LanguageDef.Source.patternFvarNames [] rewrite.right).eraseDups.all fun name =>
    decide (name ∈ supplied)

def check (language : LanguageDef.Source) (rewrite : RewriteRule) : Bool :=
  contextTypesCheck language rewrite &&
    (premiseTypesCheck language rewrite &&
      (patternDeclaredCheck language rewrite.left &&
      (patternDeclaredCheck language rewrite.right &&
        (premisesDeclaredCheck language rewrite &&
          (allPatternsScopedCheck rewrite &&
            (fvarsAvoidConstructorsCheck language rewrite &&
              (bindersAvoidConstructorsCheck language rewrite &&
                (contextAvoidsConstructorsCheck language rewrite &&
                  rightBoundCheck rewrite))))))))

/-- The executable check decides exactly the conditions of a certificate,
including the uses of declared variables that share a constructor name. -/
theorem check_iff {language : LanguageDef.Source} {rewrite : RewriteRule} :
    check language rewrite = true ↔ Certificate language rewrite := by
  simp only [check, contextTypesCheck, premiseTypesCheck, premisesDeclaredCheck,
    patternDeclaredCheck, fvarsAvoidConstructorsCheck, bindersAvoidConstructorsCheck,
    contextAvoidsConstructorsCheck, rightBoundCheck, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ctx, prem, l, r, ps, scope, vars, binders, used, supplied⟩
    exact ⟨ctx, prem, l, r, ps, scope, vars, binders, used, supplied⟩
  · rintro ⟨ctx, prem, l, r, ps, scope, vars, binders, used, supplied⟩
    exact ⟨ctx, prem, l, r, ps, scope, vars, binders, used, supplied⟩

/-- Validating a row reads just the names of the sorts and the arities
of the declared constructors. Other rules and equations are immaterial. -/
theorem check_congr {language other : LanguageDef.Source}
    (types : language.typeNames = other.typeNames)
    (signatures : constructorSignatures language = constructorSignatures other)
    (labels : constructorLabels language = constructorLabels other)
    (r : RewriteRule) : check language r = check other r := by
  have same : patternDeclaredCheck language = patternDeclaredCheck other := by
    funext p
    simp only [patternDeclaredCheck, signatures]
  simp only [check, contextTypesCheck, premiseTypesCheck, premisesDeclaredCheck,
    same, fvarsAvoidConstructorsCheck, bindersAvoidConstructorsCheck,
    contextAvoidsConstructorsCheck, types, labels]

theorem certificate_of_check
    {language : LanguageDef.Source} {rewrite : RewriteRule}
    (checked : check language rewrite = true) :
    Certificate language rewrite :=
  check_iff.mp checked

theorem validateRewrite_eq_nil_of_check
    {language : LanguageDef.Source} {rewrite : RewriteRule}
    (labelsNodup : (language.terms.map (·.label)).Nodup)
    (checked : check language rewrite = true) :
    language.validateRewrite rewrite = [] :=
  validateRewrite_eq_nil labelsNodup (certificate_of_check checked)

end Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
