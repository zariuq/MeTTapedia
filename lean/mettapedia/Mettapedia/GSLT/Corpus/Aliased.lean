module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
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
import all Mettapedia.GSLT.LanguageDef.CanonicalPresentation

/-!
# A presentation whose equation names one variable twice: the certified view of `Aliased.module`

`Aliased.module` read from its module source once, its language quoted (`aliased`) and certified against the elaborated
value (`aliased_loaded`), with the relation signatures elaboration infers for its queries (`aliasedSignatures`,
`aliased_signatures`); its binders carry no display names, so it is its own canonical presentation
(`aliased_canonical`).
-/


@[expose] public section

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
def aliased : LanguageDef.Source := module_language_view% AliasedAsWritten.language.toOption

theorem aliased_loaded : AliasedAsWritten.language.toOption = some aliased := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `aliased`. -/
def aliasedSignatures : List LogicRelationDecl :=
  []

theorem aliased_signatures : AliasedAsWritten.relations.toOption = some aliasedSignatures := by decide +kernel

/-- **`aliased` is its own canonical presentation**: its binders carry no display names. -/
theorem aliased_canonical : aliased.eraseBinderMetadata = aliased := by decide_cbv

end Mettapedia.GSLT.Corpus
