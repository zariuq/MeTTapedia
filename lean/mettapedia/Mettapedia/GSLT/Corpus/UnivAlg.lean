import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The view of `UnivAlg.module`

`UnivAlg.module` read from its module source once, and its language quoted (`univAlg`), with the relation signatures
elaboration infers for its queries (`univAlgSignatures`); its binders carry no display names, so it is its own canonical
presentation (`univAlg_canonical`).

The quote is not certified against the elaborated value: the elaboration of its theory tower does not reduce in the
kernel, and evaluating it by rewriting exceeds four million heartbeats, so `UnivAlg.language` is related to `univAlg` by
neither `decide +kernel` nor `decide_cbv`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/upstream-authoring-20261008/UnivAlg.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `UnivAlg.module`, quoted from its elaborated value. -/
def univAlg : LanguageDef := module_language_view% UnivAlg.language.toOption

/-- The relation signatures elaboration infers for the queries of `univAlg`. -/
def univAlgSignatures : List LogicRelationDecl :=
  []

/-- **`univAlg` is its own canonical presentation**: its binders carry no display names. -/
theorem univAlg_canonical : univAlg.eraseBinderMetadata = univAlg := by decide_cbv

end Mettapedia.GSLT.Corpus
