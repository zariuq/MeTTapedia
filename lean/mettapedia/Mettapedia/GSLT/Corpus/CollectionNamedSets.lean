module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# A rule over sets of nodes written as set literals: the certified view of `CollectionNamedSets.module`

`CollectionNamedSets.module` read from its module source once, its language quoted (`namedSets`) and certified against
the elaborated value (`namedSets_loaded`), with the relation signatures elaboration infers for its queries
(`namedSetsSignatures`, `namedSets_signatures`); its binders carry no display names, so it is its own canonical
presentation (`namedSets_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/CollectionNamedSets.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CollectionNamedSets.module`, read from its module source. -/
def namedSets : LanguageDef.Source := module_language_view% CollectionNamedSets.language.toOption

theorem namedSets_loaded : CollectionNamedSets.language.toOption = some namedSets := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `namedSets`. -/
def namedSetsSignatures : List LogicRelationDecl :=
  []

theorem namedSets_signatures : CollectionNamedSets.relations.toOption = some namedSetsSignatures := by decide +kernel

/-- **`namedSets` is its own canonical presentation**: its binders carry no display names. -/
theorem namedSets_canonical : namedSets.eraseBinderMetadata = namedSets := by decide_cbv

end Mettapedia.GSLT.Corpus
