module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFoldIngressModel

/-! Source equation ingress checks for the collection fold. The outer
collapse/range/square composition remains a separate endpoint. -/

@[expose] public section

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFoldIngressModel,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFoldOpenParameters,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFoldParameterCapture,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFoldSourceFrontier,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFoldSourceInvocation,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOpenSyntaxBinding,
  Mettapedia.Languages.MeTTa.HE.ContextualAlias]
