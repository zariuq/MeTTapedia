module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.CHRIR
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
import all Mettapedia.GSLT.Corpus.CHRIR

/-!
# The ground kernel of constraint handling rules: the certified view of `CHRGroundKernel.module`

`CHRGroundKernel.module` read from its module source once, its language quoted (`chrGround`) and certified against the
elaborated value (`chrGround_loaded`), with the relation signatures elaboration infers for its queries
(`chrGroundSignatures`, `chrGround_signatures`); its binders carry no display names, so it is its own canonical
presentation (`chrGround_canonical`).
-/


@[expose] public section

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
def chrGround : LanguageDef.Source := module_language_view% CHRGroundKernel.language.toOption

theorem chrGround_loaded : CHRGroundKernel.language.toOption = some chrGround := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `chrGround`. -/
def chrGroundSignatures : List LogicRelationDecl :=
  []

theorem chrGround_signatures : CHRGroundKernel.relations.toOption = some chrGroundSignatures := by decide +kernel

/-- **`chrGround` is its own canonical presentation**: its binders carry no display names. -/
theorem chrGround_canonical : chrGround.eraseBinderMetadata = chrGround := by decide_cbv

end Mettapedia.GSLT.Corpus
