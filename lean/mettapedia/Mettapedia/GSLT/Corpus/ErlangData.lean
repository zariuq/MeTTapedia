module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.Radix16
public meta import Mettapedia.GSLT.Corpus.Radix16

/-!
# The data of Erlang: the certified view of `ErlangData.module`

`ErlangData.module` read from its module source once, its language quoted (`erlangData`) and certified against the
elaborated value (`erlangData_loaded`), with the relation signatures elaboration infers for its queries
(`erlangDataSignatures`, `erlangData_signatures`); its binders carry no display names, so it is its own canonical
presentation (`erlangData_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/ErlangData.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ErlangData.module`, read from its module source. -/
def erlangData : LanguageDef.Source := module_language_view% ErlangData.language.toOption

theorem erlangData_loaded : ErlangData.language.toOption = some erlangData := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `erlangData`. -/
def erlangDataSignatures : List LogicRelationDecl :=
  []

theorem erlangData_signatures : ErlangData.relations.toOption = some erlangDataSignatures := by decide +kernel

/-- **`erlangData` is its own canonical presentation**: its binders carry no display names. -/
theorem erlangData_canonical : erlangData.eraseBinderMetadata = erlangData := by decide_cbv

end Mettapedia.GSLT.Corpus
