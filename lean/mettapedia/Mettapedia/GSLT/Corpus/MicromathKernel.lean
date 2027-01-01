module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The kernel of Micromath: the certified view of `MicromathKernel.module`

`MicromathKernel.module` read from its module source once, its language quoted (`micromath`) and certified against the
elaborated value (`micromath_loaded`), with the relation signatures elaboration infers for its queries
(`micromathSignatures`, `micromath_signatures`); its binders carry no display names, so it is its own canonical
presentation (`micromath_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/MicromathKernel.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `MicromathKernel.module`, read from its module source. -/
def micromath : LanguageDef.Source := module_language_view% MicromathKernel.language.toOption

theorem micromath_loaded : MicromathKernel.language.toOption = some micromath := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `micromath`. -/
def micromathSignatures : List LogicRelationDecl :=
  [{ name := "collection-member", argTypes := [.collection .hashSet (.base "MmClaim"), .base "MmClaim"] },
   { name := "FreshSymbol", argTypes := [.base "MmWorld", .base "MmSymbol"] },
   { name := "InScope", argTypes := [.base "MmWorld", .base "MmSymbol"] }]

theorem micromath_signatures : MicromathKernel.relations.toOption = some micromathSignatures := by decide +kernel

/-- **`micromath` is its own canonical presentation**: its binders carry no display names. -/
theorem micromath_canonical : micromath.eraseBinderMetadata = micromath := by decide_cbv

end Mettapedia.GSLT.Corpus
