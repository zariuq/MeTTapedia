import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaEffectiveConstantAdmission

/-! Kernel audit of computed row isolation, constant-instance residuals and
effective-query constant admission. -/

#audit_standard_axioms [
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaConstantRowResidual,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaContractRowIsolation,
  Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaEffectiveConstantAdmission]
