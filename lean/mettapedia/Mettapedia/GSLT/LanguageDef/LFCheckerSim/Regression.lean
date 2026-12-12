module

public import Mettapedia.GSLT.LanguageDef.LFCheckerEncoding.Verification
public import Mettapedia.Tools.KernelReflexivity

/-! Closed engine evaluations for the beta-discard regression. -/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.LFCheckerSim

open MeTTaIL
open Mettapedia.GSLT.LanguageDef.LFEnc Mettapedia.GSLT.LanguageDef.LFCheckerEncoding

def typeOnlyToksLF : List LF.Tok := [.type]

def betaDiscardUnknownTy : LF.Term :=
  .app (.lam (.srt .type) (.srt .kind)) (.con "unknown")

theorem regression_encTy_beta_discard_unknown :
    encTy betaDiscardUnknownTy = Srt kindS := by
  rfl

theorem regression_engine_accepts_beta_discard_unknown :
    eval pTC 1000
      (lfcheck (Mettapedia.GSLT.LanguageDef.LFEngineCorr.encToks typeOnlyToksLF)
        (encTy betaDiscardUnknownTy)) = checkOk := by
  rw [← evalChecker_eq]
  kernel_reflexivity

end Mettapedia.GSLT.LanguageDef.LFCheckerSim
