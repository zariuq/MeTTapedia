module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# A Petri net over a bag of places: the certified view of `CollectionPetri.module`

`CollectionPetri.module` read from its module source once, its language quoted (`petri`) and certified against the
elaborated value (`petri_loaded`), with the relation signatures elaboration infers for its queries (`petriSignatures`,
`petri_signatures`); its binders carry no display names, so it is its own canonical presentation (`petri_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/CollectionPetri.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CollectionPetri.module`, read from its module source. -/
def petri : LanguageDef.Source := module_language_view% CollectionPetri.language.toOption

theorem petri_loaded : CollectionPetri.language.toOption = some petri := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `petri`. -/
def petriSignatures : List LogicRelationDecl :=
  []

theorem petri_signatures : CollectionPetri.relations.toOption = some petriSignatures := by decide +kernel

/-- **`petri` is its own canonical presentation**: its binders carry no display names. -/
theorem petri_canonical : petri.eraseBinderMetadata = petri := by decide_cbv

end Mettapedia.GSLT.Corpus
