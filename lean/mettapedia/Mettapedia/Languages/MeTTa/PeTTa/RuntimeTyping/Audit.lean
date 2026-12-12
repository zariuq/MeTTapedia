module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Logic.ConstraintTypes.Audit
public import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.Controls
public import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CheckingPolicy
public import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CanonicalTypes
public import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.UnclassifiedWitnesses

/-! Kernel dependency audit of the call-protocol adapter and its controls. -/

@[expose] public section

#audit_standard_axioms [
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CanonicalTypes,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CheckingPolicy,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.Controls,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.UnclassifiedWitnesses]
