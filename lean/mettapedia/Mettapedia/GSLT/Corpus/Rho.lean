module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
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

/-!
# The ρ-calculus with `QuoteDrop`: the certified view of `Rho.module`

`Rho.module` read from its module source once, its language quoted (`rho`) and certified against the elaborated value
(`rho_loaded`), with the relation signatures elaboration infers for its queries (`rhoSignatures`, `rho_signatures`); its
binders carry no display names, so it is its own canonical presentation (`rho_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/Rho.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Rho.module`, read from its module source. -/
def rho : LanguageDef.Source := module_language_view% RhoCalc.language.toOption

theorem rho_loaded : RhoCalc.language.toOption = some rho := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `rho`. -/
def rhoSignatures : List LogicRelationDecl :=
  []

theorem rho_signatures : RhoCalc.relations.toOption = some rhoSignatures := by decide +kernel

/-- **`rho` is its own canonical presentation**: its binders carry no display names. -/
theorem rho_canonical : rho.eraseBinderMetadata = rho := by decide_cbv

end Mettapedia.GSLT.Corpus
