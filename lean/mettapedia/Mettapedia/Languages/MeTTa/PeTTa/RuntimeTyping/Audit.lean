import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Logic.ConstraintTypes.Audit
import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.Controls
import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CheckingPolicy
import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CanonicalTypes
import Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.UnclassifiedWitnesses

/-! Kernel dependency audit of the call-protocol adapter and its controls. -/

#audit_standard_axioms [
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CanonicalTypes,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.CheckingPolicy,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.Controls,
  Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.UnclassifiedWitnesses]
