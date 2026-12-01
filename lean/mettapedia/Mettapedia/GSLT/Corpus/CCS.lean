import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# CCS with its structural congruence: the certified view of `CCS.module`

`CCS.module` read from its module source once, its language quoted (`ccs`) and certified against the elaborated value
(`ccs_loaded`), with the relation signatures elaboration infers for its queries (`ccsSignatures`, `ccs_signatures`); its
canonical presentation, binder display names erased (`ccsCanonical`, `ccs_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/CCS.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CCS.module`, read from its module source. -/
def ccs : LanguageDef := module_language_view% CCS.language.toOption

theorem ccs_loaded : CCS.language.toOption = some ccs := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ccs`. -/
def ccsSignatures : List LogicRelationDecl :=
  []

theorem ccs_signatures : CCS.relations.toOption = some ccsSignatures := by decide +kernel

/-- The canonical presentation of `ccs`, its binders' display names erased. -/
def ccsCanonical : LanguageDef := module_language_view% (some ccs.eraseBinderMetadata)

theorem ccs_canonical : ccs.eraseBinderMetadata = ccsCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
