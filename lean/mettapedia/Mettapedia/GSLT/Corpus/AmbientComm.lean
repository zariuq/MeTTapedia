import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Mobile ambients with restriction and communication: the certified view of `AmbientComm.module`

`AmbientComm.module` read from its module source once, its language quoted (`ambientComm`) and certified against the
elaborated value (`ambientComm_loaded`), with the relation signatures elaboration infers for its queries
(`ambientCommSignatures`, `ambientComm_signatures`); its canonical presentation, binder display names erased
(`ambientCommCanonical`, `ambientComm_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/AmbientComm.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `AmbientComm.module`, read from its module source. -/
def ambientComm : LanguageDef := module_language_view% MobileAmbientsComm.language.toOption

theorem ambientComm_loaded : MobileAmbientsComm.language.toOption = some ambientComm := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ambientComm`. -/
def ambientCommSignatures : List LogicRelationDecl :=
  []

theorem ambientComm_signatures : MobileAmbientsComm.relations.toOption = some ambientCommSignatures := by decide +kernel

/-- The canonical presentation of `ambientComm`, its binders' display names erased. -/
def ambientCommCanonical : LanguageDef := module_language_view% (some ambientComm.eraseBinderMetadata)

theorem ambientComm_canonical : ambientComm.eraseBinderMetadata = ambientCommCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
