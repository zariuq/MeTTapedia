import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Languages.MeTTa.PeTTa.StableGroundGuardControls

/-! Kernel audit of the actual ground-uninterpreted query and guard discharge. -/

#audit_standard_axioms [
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundGuardControls,
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundGuardDischarge,
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundTypeQueries,
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundTypeReturn]
