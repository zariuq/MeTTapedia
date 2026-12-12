module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Languages.MeTTa.PeTTa.StableGroundGuardControls

/-! Kernel audit of the actual ground-uninterpreted query and guard discharge. -/

@[expose] public section

#audit_standard_axioms [
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundGuardControls,
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundGuardDischarge,
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundTypeQueries,
  Mettapedia.Languages.MeTTa.PeTTa.StableGroundTypeReturn]
