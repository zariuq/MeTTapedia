module

public import Mettapedia.OSLF.NativeTypes.Instances.LetCase.Language

/-! # Validation of the sorted authored let/case presentation -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.StructuralDescent.AuthoredValidity

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.NativeTypes.Instances.LetCase

theorem letCase_valid : language.validate = [] := by
  simp [LanguageDef.Source.validate, language,
    LanguageDef.Source.validateRewrite, LanguageDef.Source.validateRulePatterns,
    LanguageDef.Source.duplicateErrors, LanguageDef.Source.duplicateErrorsAux,
    LanguageDef.Source.validateTypeExpr_eq_nil_iff,
    LanguageDef.Source.validatePatternConstructors, LanguageDef.Source.premisePatterns,
    LanguageDef.Source.premiseLocallyScoped, LanguageDef.Source.premiseStepTypeExprs,
    LanguageDef.Source.premiseFvarNames, LanguageDef.Source.premiseProducedFvarNames,
    LanguageDef.Source.premiseForAllParams, LanguageDef.Source.patternFvarNames,
    LanguageDef.Source.patternBinderNames, Pattern.constructorRefs,
    Pattern.constructorRefsList, Pattern.freeFvarNames,
    Pattern.isWellScoped, Pattern.isWellScopedAt,
    Pattern.isWellScopedListAt, LanguageDef.Source.typeNames,
    TypeExpr.baseNames, TermParam.bodyName, TermParam.binderNames,
    TermParam.typeExpr, letRule, caseRule, letInitialCongruence,
    letBodyCongruence, caseBodyCongruence,
    letTerm, returnValue, caseTerm, pair, value, computation]
  decide +kernel

#print axioms letCase_valid

end Mettapedia.OSLF.MeTTaIL.StructuralDescent.AuthoredValidity
