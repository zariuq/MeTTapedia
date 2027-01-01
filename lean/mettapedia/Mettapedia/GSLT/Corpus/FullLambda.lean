module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The λ-calculus with its congruences: the certified view of `FullLambda.module`

`FullLambda.module` read from its module source once, its language quoted (`fullLambda`) and certified against the
elaborated value (`fullLambda_loaded`), with the relation signatures elaboration infers for its queries
(`fullLambdaSignatures`, `fullLambda_signatures`); its binders carry no display names, so it is its own canonical
presentation (`fullLambda_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/FullLambda.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `FullLambda.module`, read from its module source. -/
def fullLambda : LanguageDef.Source := module_language_view% FullLambda.language.toOption

theorem fullLambda_loaded : FullLambda.language.toOption = some fullLambda := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `fullLambda`. -/
def fullLambdaSignatures : List LogicRelationDecl :=
  []

theorem fullLambda_signatures : FullLambda.relations.toOption = some fullLambdaSignatures := by decide +kernel

/-- **`fullLambda` is its own canonical presentation**: its binders carry no display names. -/
theorem fullLambda_canonical : fullLambda.eraseBinderMetadata = fullLambda := by decide_cbv

end Mettapedia.GSLT.Corpus
