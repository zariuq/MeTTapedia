module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.HOLRData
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
import all Mettapedia.GSLT.Corpus.HOLRData

/-!
# The HOL prefix reader: the certified view of `HOLRPrefix.module`

`HOLRPrefix.module` read from its module source once, its language quoted (`holPrefix`) and certified against the
elaborated value (`holPrefix_loaded`), with the relation signatures elaboration infers for its queries
(`holPrefixSignatures`, `holPrefix_signatures`); its binders carry no display names, so it is its own canonical
presentation (`holPrefix_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRPrefix.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `HOLRPrefix.module`, read from its module source. -/
def holPrefix : LanguageDef.Source := module_language_view% HOLRPrefix.language.toOption

theorem holPrefix_loaded : HOLRPrefix.language.toOption = some holPrefix := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `holPrefix`. -/
def holPrefixSignatures : List LogicRelationDecl :=
  []

theorem holPrefix_signatures : HOLRPrefix.relations.toOption = some holPrefixSignatures := by decide +kernel

/-- **`holPrefix` is its own canonical presentation**: its binders carry no display names. -/
theorem holPrefix_canonical : holPrefix.eraseBinderMetadata = holPrefix := by decide_cbv

end Mettapedia.GSLT.Corpus
