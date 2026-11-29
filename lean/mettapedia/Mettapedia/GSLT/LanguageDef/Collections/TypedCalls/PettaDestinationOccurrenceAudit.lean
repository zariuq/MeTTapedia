import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Languages.MeTTa.PeTTa.DestinationRefinementControls
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceBinding

/-! Kernel audit of actual Destination and typed occurrence binding preservation. -/

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceBinding,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationProtectedSlots,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationRefinement,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationRefinementControls,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationScopeRefinement]
