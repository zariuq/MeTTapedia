import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.UnivAlg

/-!
# The view of `Rholang.module`

`Rholang.module` read from its module source once, and its language quoted (`rholang`), with the relation signatures
elaboration infers for its queries (`rholangSignatures`); its canonical presentation, binder display names erased
(`rholangCanonical`, `rholang_canonical`).

The quote is not certified against the elaborated value: the elaboration of its theory tower does not reduce in the
kernel, and evaluating it by rewriting exceeds four million heartbeats, so `Rholang.language` is related to `rholang` by
neither `decide +kernel` nor `decide_cbv`.
-/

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
def rholang : LanguageDef := module_language_view% Rholang.language.toOption

/-- The relation signatures elaboration infers for the queries of `rholang`. -/
def rholangSignatures : List LogicRelationDecl :=
  []

/-- The canonical presentation of `rholang`, its binders' display names erased. -/
def rholangCanonical : LanguageDef := module_language_view% (some rholang.eraseBinderMetadata)

theorem rholang_canonical : rholang.eraseBinderMetadata = rholangCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
