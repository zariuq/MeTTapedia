module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ErlangData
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
import all Mettapedia.GSLT.Corpus.ErlangData

/-!
# The Erlang mailbox machine: the certified view of `ErlangMailbox.module`

`ErlangMailbox.module` read from its module source once, its language quoted (`erlangMailbox`) and certified against the
elaborated value (`erlangMailbox_loaded`), with the relation signatures elaboration infers for its queries
(`erlangMailboxSignatures`, `erlangMailbox_signatures`); its binders carry no display names, so it is its own canonical
presentation (`erlangMailbox_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/ErlangMailbox.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ErlangMailbox.module`, read from its module source. -/
def erlangMailbox : LanguageDef.Source := module_language_view% ErlangMailbox.language.toOption

theorem erlangMailbox_loaded : ErlangMailbox.language.toOption = some erlangMailbox := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `erlangMailbox`. -/
def erlangMailboxSignatures : List LogicRelationDecl :=
  []

theorem erlangMailbox_signatures : ErlangMailbox.relations.toOption = some erlangMailboxSignatures := by decide +kernel

/-- **`erlangMailbox` is its own canonical presentation**: its binders carry no display names. -/
theorem erlangMailbox_canonical : erlangMailbox.eraseBinderMetadata = erlangMailbox := by decide_cbv

end Mettapedia.GSLT.Corpus
