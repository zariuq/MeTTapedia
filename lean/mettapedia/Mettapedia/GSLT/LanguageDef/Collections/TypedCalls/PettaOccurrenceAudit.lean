module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceSourceLink
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceOverlayControls

/-! Kernel audit of the typed occurrence overlay and its source publication link.
Executable whole-program controls remain `#guard` checks in the controls file;
they are deliberately not counted as proof theorems. -/


@[expose] public section

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceOverlay,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceOverlayControls,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaOccurrenceSourceLink]
