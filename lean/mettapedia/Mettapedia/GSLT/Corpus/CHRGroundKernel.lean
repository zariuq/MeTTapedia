import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.CHRIR

/-!
# The ground kernel of constraint handling rules: the certified view of `CHRGroundKernel.module`

`CHRGroundKernel.module` read from its module source once, its language quoted (`chrGround`) and certified against the
elaborated value (`chrGround_loaded`), with the relation signatures elaboration infers for its queries
(`chrGroundSignatures`, `chrGround_signatures`); its binders carry no display names, so it is its own canonical
presentation (`chrGround_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/CHRGroundKernel.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CHRGroundKernel.module`, read from its module source. -/
def chrGround : LanguageDef := module_language_view% CHRGroundKernel.language.toOption

theorem chrGround_loaded : CHRGroundKernel.language.toOption = some chrGround := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `chrGround`. -/
def chrGroundSignatures : List LogicRelationDecl :=
  []

theorem chrGround_signatures : CHRGroundKernel.relations.toOption = some chrGroundSignatures := by decide +kernel

/-- **`chrGround` is its own canonical presentation**: its binders carry no display names. -/
theorem chrGround_canonical : chrGround.eraseBinderMetadata = chrGround := by decide_cbv

end Mettapedia.GSLT.Corpus
