module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldControls

/-! Principal checks for the source-level collection fold body. The full
collapse source ingress and native lowering are separate obligations. -/

@[expose] public section

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionAppendSource,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionClosedAppend,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldControls,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldEmission,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldFunction,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldModel,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldNativeEntry,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldReadback,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionFoldSourceLoop]
