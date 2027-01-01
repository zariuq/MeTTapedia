module

public import Mettapedia.GSLT.Corpus.TcalcEvents
public meta import Mettapedia.GSLT.Corpus.TcalcEvents

/-!
# A network service at the tcalc boundary: the certified view of `NetworkBackpressure.module`

`NetworkBackpressure.module` imports `tcalc.module` and adds receiver states and service firings. Read from its module
source once, its language quoted (`networkService`) and certified against the elaborated value
(`networkService_loaded`), with the relation signatures elaboration infers for its queries, those of tcalc
(`networkService_signatures`); its binders carry no display names, so it is its own canonical presentation
(`networkService_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

-- The module reader resolves imports by the source file's basename.
namespace tcalc
abbrev module := Tcalc.module
abbrev library := Tcalc.library
end tcalc

#module_file "../../../../../metta/gslt/module/NetworkBackpressure.module"

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `NetworkBackpressure.module`, read from its module source. -/
def networkService : LanguageDef.Source := module_language_view% NetworkBackpressure.language.toOption

theorem networkService_loaded : NetworkBackpressure.language.toOption = some networkService := by decide +kernel

theorem networkService_signatures : NetworkBackpressure.relations.toOption = some tcalcSignatures := by decide +kernel

/-- **`networkService` is its own canonical presentation**: its binders carry no display names. -/
theorem networkService_canonical : networkService.eraseBinderMetadata = networkService := by decide_cbv

end Mettapedia.GSLT.Corpus
