module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface

/-! # Static signature certificate for LeanToLeanExport -/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped ComputedViews

attribute [local cbv_eval] IndexedJoinCertificate.joinEntries_eq supplied_projection

set_option maxHeartbeats 14000000
set_option cbv.maxSteps 16000000
set_option maxRecDepth 16384

namespace LeanToLeanExportView

private def supplied : LanguageDef.Source := module_language_view% (suppliedSignature Source.library Source.module ["ln","Syntax"] [.apply ["le","Syntax"] [.apply ["prim","Prim"] []]])
private theorem supplied_known : suppliedSignature Source.library Source.module ["ln","Syntax"] [.apply ["le","Syntax"] [.apply ["prim","Prim"] []]] = some supplied := by
  decide_cbv

def included := (checkApplication Source.library Source.module ["ExportLeanSig"] ["ln","Syntax"] [] [.apply ["le","Syntax"] [.apply ["prim","Prim"] []]]).toOption
theorem checked : included = some true := by
  unfold included
  rw [check_with_supplied supplied_known]
  decide_cbv

end LeanToLeanExportView

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls
