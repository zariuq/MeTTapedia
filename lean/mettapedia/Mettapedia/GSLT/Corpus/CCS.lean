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
# CCS with its structural congruence: the certified view of `CCS.module`

`CCS.module` read from its module source once, its language quoted (`ccs`) and certified against the elaborated value
(`ccs_loaded`), with the relation signatures elaboration infers for its queries (`ccsSignatures`, `ccs_signatures`); its
canonical presentation, binder display names erased (`ccsCanonical`, `ccs_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/CCS.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CCS.module`, read from its module source. -/
def ccs : LanguageDef.Source := module_language_view% CCS.language.toOption

theorem ccs_loaded : CCS.language.toOption = some ccs := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ccs`. -/
def ccsSignatures : List LogicRelationDecl :=
  []

theorem ccs_signatures : CCS.relations.toOption = some ccsSignatures := by decide +kernel

/-- The canonical presentation of `ccs`, its binders' display names erased. -/
def ccsCanonical : LanguageDef.Source := module_language_view% (some ccs.eraseBinderMetadata)

theorem ccs_canonical : ccs.eraseBinderMetadata = ccsCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
