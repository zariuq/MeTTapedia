import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.DatalogIRLookup

/-!
# A join of the intermediate representation of Datalog: the certified view of `DatalogIRJoin.module`

`DatalogIRJoin.module` read from its module source once, its language quoted (`datalogJoin`) and certified against the
elaborated value (`datalogJoin_loaded`), with the relation signatures elaboration infers for its queries
(`datalogJoinSignatures`, `datalogJoin_signatures`); its binders carry no display names, so it is its own canonical
presentation (`datalogJoin_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/DatalogIRJoin.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `DatalogIRJoin.module`, read from its module source. -/
def datalogJoin : LanguageDef := module_language_view% DatalogIRJoin.language.toOption

theorem datalogJoin_loaded : DatalogIRJoin.language.toOption = some datalogJoin := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `datalogJoin`. -/
def datalogJoinSignatures : List LogicRelationDecl :=
  []

theorem datalogJoin_signatures : DatalogIRJoin.relations.toOption = some datalogJoinSignatures := by decide +kernel

/-- **`datalogJoin` is its own canonical presentation**: its binders carry no display names. -/
theorem datalogJoin_canonical : datalogJoin.eraseBinderMetadata = datalogJoin := by decide_cbv

end Mettapedia.GSLT.Corpus
