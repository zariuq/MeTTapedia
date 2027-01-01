module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.DatalogIR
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
import all Mettapedia.GSLT.Corpus.DatalogIR

/-!
# A lookup in the intermediate representation of Datalog: the certified view of `DatalogIRLookup.module`

`DatalogIRLookup.module` read from its module source once, its language quoted (`datalogLookup`) and certified against
the elaborated value (`datalogLookup_loaded`), with the relation signatures elaboration infers for its queries
(`datalogLookupSignatures`, `datalogLookup_signatures`); its binders carry no display names, so it is its own canonical
presentation (`datalogLookup_canonical`).
-/


@[expose] public section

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
def datalogLookup : LanguageDef.Source := module_language_view% DatalogIRLookup.language.toOption

theorem datalogLookup_loaded : DatalogIRLookup.language.toOption = some datalogLookup := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `datalogLookup`. -/
def datalogLookupSignatures : List LogicRelationDecl :=
  []

theorem datalogLookup_signatures :
    DatalogIRLookup.relations.toOption = some datalogLookupSignatures := by decide +kernel

/-- **`datalogLookup` is its own canonical presentation**: its binders carry no display names. -/
theorem datalogLookup_canonical : datalogLookup.eraseBinderMetadata = datalogLookup := by decide_cbv

end Mettapedia.GSLT.Corpus
