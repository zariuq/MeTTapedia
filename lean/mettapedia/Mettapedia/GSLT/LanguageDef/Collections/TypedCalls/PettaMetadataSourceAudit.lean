import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaRecognizedSourceBoundary

/-! Kernel audit of row coordinates, actual private caller guards and the
checked source body/delivery boundary. -/

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaGroundSourceBoundary,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaPrivateGroundBoundary,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaRecognizedSourceBoundary,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaRowTypeCodec]
