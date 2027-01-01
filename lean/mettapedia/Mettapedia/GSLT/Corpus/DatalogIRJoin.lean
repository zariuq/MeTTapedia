module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.DatalogIRLookup
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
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
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import all Mettapedia.GSLT.Corpus.DatalogIRLookup

/-!
# A join of the intermediate representation of Datalog: the certified view of `DatalogIRJoin.module`

`DatalogIRJoin.module` read from its module source once, its language quoted (`datalogJoin`) and certified against the
elaborated value (`datalogJoin_loaded`), with the relation signatures elaboration infers for its queries
(`datalogJoinSignatures`, `datalogJoin_signatures`); its binders carry no display names, so it is its own canonical
presentation (`datalogJoin_canonical`).
-/


@[expose] public section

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
def datalogJoin : LanguageDef.Source := module_language_view% DatalogIRJoin.language.toOption

theorem datalogJoin_loaded : DatalogIRJoin.language.toOption = some datalogJoin := by kernel_reflexivity

/-- The relation signatures elaboration infers for the queries of `datalogJoin`. -/
def datalogJoinSignatures : List LogicRelationDecl :=
  []

theorem datalogJoin_signatures : DatalogIRJoin.relations.toOption = some datalogJoinSignatures := by kernel_reflexivity

/-- **`datalogJoin` is its own canonical presentation**: its binders carry no display names. -/
theorem datalogJoin_canonical : datalogJoin.eraseBinderMetadata = datalogJoin := by decide_cbv

end Mettapedia.GSLT.Corpus
