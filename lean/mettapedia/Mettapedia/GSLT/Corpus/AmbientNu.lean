import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Mobile ambients with restriction: the certified view of `AmbientNu.module`

`AmbientNu.module` read from its module source once, its language quoted (`ambientNu`) and certified against the
elaborated value (`ambientNu_loaded`), with the relation signatures elaboration infers for its queries
(`ambientNuSignatures`, `ambientNu_signatures`); its canonical presentation, binder display names erased
(`ambientNuCanonical`, `ambientNu_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/AmbientNu.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `AmbientNu.module`, read from its module source. -/
def ambientNu : LanguageDef := module_language_view% MobileAmbientsNu.language.toOption

theorem ambientNu_loaded : MobileAmbientsNu.language.toOption = some ambientNu := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ambientNu`. -/
def ambientNuSignatures : List LogicRelationDecl :=
  []

theorem ambientNu_signatures : MobileAmbientsNu.relations.toOption = some ambientNuSignatures := by decide +kernel

/-- The canonical presentation of `ambientNu`, its binders' display names erased. -/
def ambientNuCanonical : LanguageDef := module_language_view% (some ambientNu.eraseBinderMetadata)

theorem ambientNu_canonical : ambientNu.eraseBinderMetadata = ambientNuCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
