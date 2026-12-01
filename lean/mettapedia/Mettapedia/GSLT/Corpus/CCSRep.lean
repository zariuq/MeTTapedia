import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# CCS with replication: the certified view of `CCSRep.module`

`CCSRep.module` read from its module source once, its language quoted (`ccsRep`) and certified against the elaborated
value (`ccsRep_loaded`), with the relation signatures elaboration infers for its queries (`ccsRepSignatures`,
`ccsRep_signatures`); its canonical presentation, binder display names erased (`ccsRepCanonical`, `ccsRep_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/CCSRep.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CCSRep.module`, read from its module source. -/
def ccsRep : LanguageDef := module_language_view% CCSRep.language.toOption

theorem ccsRep_loaded : CCSRep.language.toOption = some ccsRep := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ccsRep`. -/
def ccsRepSignatures : List LogicRelationDecl :=
  []

theorem ccsRep_signatures : CCSRep.relations.toOption = some ccsRepSignatures := by decide +kernel

/-- The canonical presentation of `ccsRep`, its binders' display names erased. -/
def ccsRepCanonical : LanguageDef := module_language_view% (some ccsRep.eraseBinderMetadata)

theorem ccsRep_canonical : ccsRep.eraseBinderMetadata = ccsRepCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
