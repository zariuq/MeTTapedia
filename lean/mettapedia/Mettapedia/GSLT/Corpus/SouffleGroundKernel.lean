module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The ground kernel of Soufflé: the certified view of `GroundKernel.module`

`GroundKernel.module` read from its module source once, its language quoted (`souffleGround`) and certified against the
elaborated value (`souffleGround_loaded`), with the relation signatures elaboration infers for its queries
(`souffleGroundSignatures`, `souffleGround_signatures`); its binders carry no display names, so it is its own canonical
presentation (`souffleGround_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/gold/SouffleDatalog/GroundKernel.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `GroundKernel.module`, read from its module source. -/
def souffleGround : LanguageDef.Source := module_language_view% GroundKernel.language.toOption

theorem souffleGround_loaded : GroundKernel.language.toOption = some souffleGround := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `souffleGround`. -/
def souffleGroundSignatures : List LogicRelationDecl :=
  []

theorem souffleGround_signatures : GroundKernel.relations.toOption = some souffleGroundSignatures := by decide +kernel

/-- **`souffleGround` is its own canonical presentation**: its binders carry no display names. -/
theorem souffleGround_canonical : souffleGround.eraseBinderMetadata = souffleGround := by decide_cbv

end Mettapedia.GSLT.Corpus
