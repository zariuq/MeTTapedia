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
# CCS with recursion through a queried relation of process bodies: the certified view of `CCSRec.module`

`CCSRec.module` read from its module source once, its language quoted (`ccsRec`) and certified against the elaborated
value (`ccsRec_loaded`), with the relation signatures elaboration infers for its queries (`ccsRecSignatures`,
`ccsRec_signatures`); its canonical presentation, binder display names erased (`ccsRecCanonical`, `ccsRec_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/CCSRec.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CCSRec.module`, read from its module source. -/
def ccsRec : LanguageDef.Source := module_language_view% CCSRec.language.toOption

theorem ccsRec_loaded : CCSRec.language.toOption = some ccsRec := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ccsRec`. -/
def ccsRecSignatures : List LogicRelationDecl :=
  [{ name := "Body", argTypes := [.base "Const", .base "Args", .base "Proc"] }]

theorem ccsRec_signatures : CCSRec.relations.toOption = some ccsRecSignatures := by decide +kernel

/-- The canonical presentation of `ccsRec`, its binders' display names erased. -/
def ccsRecCanonical : LanguageDef.Source := module_language_view% (some ccsRec.eraseBinderMetadata)

theorem ccsRec_canonical : ccsRec.eraseBinderMetadata = ccsRecCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
