import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The π-calculus with its structural congruence: the certified view of `Pi.module`

`Pi.module` read from its module source once, its language quoted (`pi`) and certified against the elaborated value
(`pi_loaded`), with the relation signatures elaboration infers for its queries (`piSignatures`, `pi_signatures`); its
canonical presentation, binder display names erased (`piCanonical`, `pi_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/Pi.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Pi.module`, read from its module source. -/
def pi : LanguageDef := module_language_view% PiCalc.language.toOption

theorem pi_loaded : PiCalc.language.toOption = some pi := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `pi`. -/
def piSignatures : List LogicRelationDecl :=
  []

theorem pi_signatures : PiCalc.relations.toOption = some piSignatures := by decide +kernel

/-- The canonical presentation of `pi`, its binders' display names erased. -/
def piCanonical : LanguageDef := module_language_view% (some pi.eraseBinderMetadata)

theorem pi_canonical : pi.eraseBinderMetadata = piCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
