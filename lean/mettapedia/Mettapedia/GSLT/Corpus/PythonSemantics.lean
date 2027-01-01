module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The semantics of the Python fragment: the certified view of `Semantics.module`

`Semantics.module` read from its module source once, its language quoted (`pythonSemantics`) and certified against the
elaborated value (`pythonSemantics_loaded`), with the relation signatures elaboration infers for its queries
(`pythonSemanticsSignatures`, `pythonSemantics_signatures`); its binders carry no display names, so it is its own
canonical presentation (`pythonSemantics_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/gold/Python/Semantics.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Semantics.module`, read from its module source. -/
def pythonSemantics : LanguageDef.Source := module_language_view% PythonSemanticsGSLT.language.toOption

theorem pythonSemantics_loaded : PythonSemanticsGSLT.language.toOption = some pythonSemantics := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `pythonSemantics`. -/
def pythonSemanticsSignatures : List LogicRelationDecl :=
  []

theorem pythonSemantics_signatures :
    PythonSemanticsGSLT.relations.toOption = some pythonSemanticsSignatures := by decide +kernel

/-- **`pythonSemantics` is its own canonical presentation**: its binders carry no display names. -/
theorem pythonSemantics_canonical : pythonSemantics.eraseBinderMetadata = pythonSemantics := by decide_cbv

end Mettapedia.GSLT.Corpus
