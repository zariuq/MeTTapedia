module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeDependencyClosure

/-! # Source dependency admission: complete public theorem audit -/


@[expose] public section

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.InertTypeDependencies,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeDependencyAdmission,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeDependencyClosure,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeNormalizationScope,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeScopeClosure,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeScopeMatcher]
