module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# A transition inside a nested bag, guarded by a query: the certified view of `CollectionNestedGuardedPetri.module`

`CollectionNestedGuardedPetri.module` read from its module source once, its language quoted (`guardedPetri`) and
certified against the elaborated value (`guardedPetri_loaded`), with the relation signatures elaboration infers for its
queries (`guardedPetriSignatures`, `guardedPetri_signatures`); its binders carry no display names, so it is its own
canonical presentation (`guardedPetri_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/CollectionNestedGuardedPetri.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CollectionNestedGuardedPetri.module`, read from its module source. -/
def guardedPetri : LanguageDef.Source := module_language_view% CollectionNestedGuardedPetri.language.toOption

theorem guardedPetri_loaded : CollectionNestedGuardedPetri.language.toOption = some guardedPetri := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `guardedPetri`. -/
def guardedPetriSignatures : List LogicRelationDecl :=
  [{ name := "permit", argTypes := [] }]

theorem guardedPetri_signatures :
    CollectionNestedGuardedPetri.relations.toOption = some guardedPetriSignatures := by decide +kernel

/-- **`guardedPetri` is its own canonical presentation**: its binders carry no display names. -/
theorem guardedPetri_canonical : guardedPetri.eraseBinderMetadata = guardedPetri := by decide_cbv

end Mettapedia.GSLT.Corpus
