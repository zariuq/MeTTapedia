module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public import Mettapedia.GSLT.Corpus.UnivAlg
public meta import Mettapedia.GSLT.Corpus.UnivAlg
import all Init.Data.Repr

/-!
# The view of `Rholang.module`

`Rholang.module` read from its module source once, and its language quoted (`rholang`), with the relation signatures
elaboration infers for its queries (`rholangSignatures`); its canonical presentation, binder display names erased
(`rholangCanonical`, `rholang_canonical`).

The kernel checks the quoted language and its inferred relation signatures by evaluating the elaboration equations.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/upstream-authoring-20261008/Rholang.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Rholang.module`, quoted from its elaborated value. -/
def rholang : LanguageDef.Source := module_language_view% Rholang.language.toOption

/-- The relation signatures elaboration infers for the queries of `rholang`. -/
def rholangSignatures : List LogicRelationDecl :=
  []

/-- The canonical presentation of `rholang`, its binders' display names erased. -/
def rholangCanonical : LanguageDef.Source := module_language_view% (some rholang.eraseBinderMetadata)

theorem rholang_canonical : rholang.eraseBinderMetadata = rholangCanonical := by decide_cbv

section
open Mettapedia.GSLT.LanguageDef.ModuleSource
set_option cbv.maxSteps 8000000
set_option maxHeartbeats 8000000

private def rholangRows : LanguageDef.Source :=
  module_language_view% ((withEntry Rholang.library Rholang.module CheckedViews.rows).toOption)

private theorem rholangRows_read :
    (withEntry Rholang.library Rholang.module CheckedViews.rows).toOption = some rholangRows := by decide +kernel

private theorem rholangRows_sorted :
    CheckedViews.readOutput rholangRows = some (rholang,rholangSignatures) := by decide_cbv

theorem rholang_loaded : Rholang.language.toOption = some rholang :=
  (CheckedViews.of_rows rholangRows_read rholangRows_sorted).1

theorem rholang_signatures : Rholang.relations.toOption = some rholangSignatures :=
  (CheckedViews.of_rows rholangRows_read rholangRows_sorted).2
end

end Mettapedia.GSLT.Corpus
