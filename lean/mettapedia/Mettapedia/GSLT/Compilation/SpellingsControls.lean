import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.Compilation.ModuleTyping
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # The channel and datum of the authored output constructor -/
namespace Mettapedia.GSLT.Compilation.SpellingsControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

section
#module_file "../../../../../metta/gslt/module/controls/Spellings.module"
end

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
private def language : LanguageDef := module_language_view% Spellings.language.toOption

set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 4000000 in
set_option maxRecDepth 8192 in
private theorem loaded : Spellings.language.toOption = some language := by decide +kernel

/-- The output used by both Self and Comm has two Name arguments and
returns a process. A null process in a name position is rejected. -/
theorem spellings_channel :
    Spellings.language.toOption.map (fun language =>
      let check := LanguageDef.WellSorted.checkHasType language LanguageDef.WellSorted.FreeTypeContext.empty
        [.base "Name"]
      (check (.apply "Out" [.bvar 0,.bvar 0]) (.base "Proc"),
       check (.apply "Out" [.bvar 0,.apply "Nil" []]) (.base "Proc"))) = some (true,false) := by
  rw [loaded]
  decide_cbv

end Mettapedia.GSLT.Compilation.SpellingsControls
