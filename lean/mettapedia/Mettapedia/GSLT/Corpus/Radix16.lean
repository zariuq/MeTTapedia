module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Radix-16 numerals: the certified view of `Radix16.module`

`Radix16.module` read from its module source once, its language quoted (`radix16`) and certified against the elaborated
value (`radix16_loaded`), with the relation signatures elaboration infers for its queries (`radix16Signatures`,
`radix16_signatures`); its binders carry no display names, so it is its own canonical presentation
(`radix16_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/Radix16.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Radix16.module`, read from its module source. -/
def radix16 : LanguageDef.Source := module_language_view% Radix16.language.toOption

theorem radix16_loaded : Radix16.language.toOption = some radix16 := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `radix16`. -/
def radix16Signatures : List LogicRelationDecl :=
  []

theorem radix16_signatures : Radix16.relations.toOption = some radix16Signatures := by decide +kernel

/-- **`radix16` is its own canonical presentation**: its binders carry no display names. -/
theorem radix16_canonical : radix16.eraseBinderMetadata = radix16 := by decide_cbv

end Mettapedia.GSLT.Corpus
