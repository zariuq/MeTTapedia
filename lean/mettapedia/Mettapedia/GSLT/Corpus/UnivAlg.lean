module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Init.Data.Repr

/-!
# The view of `UnivAlg.module`

`UnivAlg.module` read from its module source once, and its language quoted (`univAlg`), with the relation signatures
elaboration infers for its queries (`univAlgSignatures`); its binders carry no display names, so it is its own canonical
presentation (`univAlg_canonical`).

The kernel checks the quoted language and its inferred relation signatures by evaluating the elaboration equations.
-/


@[expose] public section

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
def univAlg : LanguageDef.Source := module_language_view% UnivAlg.language.toOption

/-- The relation signatures elaboration infers for the queries of `univAlg`. -/
def univAlgSignatures : List LogicRelationDecl :=
  []

/-- **`univAlg` is its own canonical presentation**: its binders carry no display names. -/
theorem univAlg_canonical : univAlg.eraseBinderMetadata = univAlg := by decide_cbv

section
open Mettapedia.GSLT.LanguageDef.ModuleSource
set_option cbv.maxSteps 8000000
set_option maxHeartbeats 8000000

private def univAlgRows : LanguageDef.Source :=
  module_language_view% ((withEntry UnivAlg.library UnivAlg.module CheckedViews.rows).toOption)

private theorem univAlgRows_read :
    (withEntry UnivAlg.library UnivAlg.module CheckedViews.rows).toOption = some univAlgRows := by decide +kernel

private theorem univAlgRows_sorted :
    CheckedViews.readOutput univAlgRows = some (univAlg,univAlgSignatures) := by decide_cbv

theorem univAlg_loaded : UnivAlg.language.toOption = some univAlg :=
  (CheckedViews.of_rows univAlgRows_read univAlgRows_sorted).1

theorem univAlg_signatures : UnivAlg.relations.toOption = some univAlgSignatures :=
  (CheckedViews.of_rows univAlgRows_read univAlgRows_sorted).2
end

end Mettapedia.GSLT.Corpus
