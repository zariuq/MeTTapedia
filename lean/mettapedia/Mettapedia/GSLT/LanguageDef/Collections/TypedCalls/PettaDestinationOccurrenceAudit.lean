module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Languages.MeTTa.PeTTa.DestinationRefinementControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceBinding

/-! Kernel audit of actual Destination and typed occurrence binding preservation. -/


@[expose] public section

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceBinding,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationProtectedSlots,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationRefinement,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationRefinementControls,
  Mettapedia.Languages.MeTTa.PeTTa.DestinationScopeRefinement]
