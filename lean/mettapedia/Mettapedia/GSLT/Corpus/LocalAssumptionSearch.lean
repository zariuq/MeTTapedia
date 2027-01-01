module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Search under local assumptions: the certified view of `LocalAssumptionSearch.module`

`LocalAssumptionSearch.module` read from its module source once, its language quoted (`localSearch`) and certified
against the elaborated value (`localSearch_loaded`); elaboration infers no relation signatures for it
(`localSearch_signatures`); its binders carry no display names, so it is its own canonical presentation
(`localSearch_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/LocalAssumptionSearch.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `LocalAssumptionSearch.module`, read from its module source. -/
def localSearch : LanguageDef.Source := module_language_view% LocalAssumptionSearch.language.toOption

theorem localSearch_loaded : LocalAssumptionSearch.language.toOption = some localSearch := by decide +kernel

/-- Elaboration infers no relation signatures for `localSearch`. -/
theorem localSearch_signatures : LocalAssumptionSearch.relations.toOption = some [] := by decide +kernel

/-- **`localSearch` is its own canonical presentation**: its binders carry no display names. -/
theorem localSearch_canonical : localSearch.eraseBinderMetadata = localSearch := by decide_cbv

end Mettapedia.GSLT.Corpus
