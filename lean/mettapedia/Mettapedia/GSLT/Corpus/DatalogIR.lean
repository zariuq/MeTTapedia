module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The intermediate representation of Datalog: the certified view of `DatalogIR.module`

`DatalogIR.module` read from its module source once, its language quoted (`datalogIR`) and certified against the
elaborated value (`datalogIR_loaded`), with the relation signatures elaboration infers for its queries
(`datalogIRSignatures`, `datalogIR_signatures`); its binders carry no display names, so it is its own canonical
presentation (`datalogIR_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/DatalogIR.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `DatalogIR.module`, read from its module source. -/
def datalogIR : LanguageDef.Source := module_language_view% DatalogIR.language.toOption

theorem datalogIR_loaded : DatalogIR.language.toOption = some datalogIR := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `datalogIR`. -/
def datalogIRSignatures : List LogicRelationDecl :=
  []

theorem datalogIR_signatures : DatalogIR.relations.toOption = some datalogIRSignatures := by decide +kernel

/-- **`datalogIR` is its own canonical presentation**: its binders carry no display names. -/
theorem datalogIR_canonical : datalogIR.eraseBinderMetadata = datalogIR := by decide_cbv

end Mettapedia.GSLT.Corpus
