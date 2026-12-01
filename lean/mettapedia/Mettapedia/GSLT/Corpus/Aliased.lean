import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# A presentation whose equation names one variable twice: the certified view of `Aliased.module`

`Aliased.module` read from its module source once, its language quoted (`aliased`) and certified against the elaborated
value (`aliased_loaded`), with the relation signatures elaboration infers for its queries (`aliasedSignatures`,
`aliased_signatures`); its binders carry no display names, so it is its own canonical presentation
(`aliased_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/Aliased.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Aliased.module`, read from its module source. -/
def aliased : LanguageDef := module_language_view% AliasedAsWritten.language.toOption

theorem aliased_loaded : AliasedAsWritten.language.toOption = some aliased := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `aliased`. -/
def aliasedSignatures : List LogicRelationDecl :=
  []

theorem aliased_signatures : AliasedAsWritten.relations.toOption = some aliasedSignatures := by decide +kernel

/-- **`aliased` is its own canonical presentation**: its binders carry no display names. -/
theorem aliased_canonical : aliased.eraseBinderMetadata = aliased := by decide_cbv

end Mettapedia.GSLT.Corpus
