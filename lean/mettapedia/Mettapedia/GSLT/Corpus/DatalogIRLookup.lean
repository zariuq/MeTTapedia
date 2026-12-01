import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.DatalogIR

/-!
# A lookup in the intermediate representation of Datalog: the certified view of `DatalogIRLookup.module`

`DatalogIRLookup.module` read from its module source once, its language quoted (`datalogLookup`) and certified against
the elaborated value (`datalogLookup_loaded`), with the relation signatures elaboration infers for its queries
(`datalogLookupSignatures`, `datalogLookup_signatures`); its binders carry no display names, so it is its own canonical
presentation (`datalogLookup_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/DatalogIRLookup.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `DatalogIRLookup.module`, read from its module source. -/
def datalogLookup : LanguageDef := module_language_view% DatalogIRLookup.language.toOption

theorem datalogLookup_loaded : DatalogIRLookup.language.toOption = some datalogLookup := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `datalogLookup`. -/
def datalogLookupSignatures : List LogicRelationDecl :=
  []

theorem datalogLookup_signatures :
    DatalogIRLookup.relations.toOption = some datalogLookupSignatures := by decide +kernel

/-- **`datalogLookup` is its own canonical presentation**: its binders carry no display names. -/
theorem datalogLookup_canonical : datalogLookup.eraseBinderMetadata = datalogLookup := by decide_cbv

end Mettapedia.GSLT.Corpus
