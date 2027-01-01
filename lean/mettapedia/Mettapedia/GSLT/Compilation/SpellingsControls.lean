module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.Tools.KernelReflexivity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
/-! # The channel and datum of the authored output constructor -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.SpellingsControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

section
#module_file "../../../../../metta/gslt/module/controls/Spellings.module"
end

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
private def language : LanguageDef.Source := module_language_view% Spellings.language.toOption

private theorem loaded : Spellings.language.toOption = some language := by kernel_reflexivity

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
