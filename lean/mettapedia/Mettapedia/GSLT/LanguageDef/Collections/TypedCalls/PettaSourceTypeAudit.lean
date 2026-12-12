module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaSourceTypeControls

/-! Audit of the live-world typed source services. Executed whole-program
`#guard` controls are separate from these kernel theorem checks. -/


@[expose] public section

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.OrderedTypeRelation,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaSourceTypeControls,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaSourceTypeRows,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaSourceTypeServices,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeEquationSolver]
