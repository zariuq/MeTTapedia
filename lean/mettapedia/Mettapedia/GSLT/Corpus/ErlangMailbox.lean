import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.ErlangData

/-!
# The Erlang mailbox machine: the certified view of `ErlangMailbox.module`

`ErlangMailbox.module` read from its module source once, its language quoted (`erlangMailbox`) and certified against the
elaborated value (`erlangMailbox_loaded`), with the relation signatures elaboration infers for its queries
(`erlangMailboxSignatures`, `erlangMailbox_signatures`); its binders carry no display names, so it is its own canonical
presentation (`erlangMailbox_canonical`).
-/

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
def erlangMailbox : LanguageDef := module_language_view% ErlangMailbox.language.toOption

theorem erlangMailbox_loaded : ErlangMailbox.language.toOption = some erlangMailbox := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `erlangMailbox`. -/
def erlangMailboxSignatures : List LogicRelationDecl :=
  []

theorem erlangMailbox_signatures : ErlangMailbox.relations.toOption = some erlangMailboxSignatures := by decide +kernel

/-- **`erlangMailbox` is its own canonical presentation**: its binders carry no display names. -/
theorem erlangMailbox_canonical : erlangMailbox.eraseBinderMetadata = erlangMailbox := by decide_cbv

end Mettapedia.GSLT.Corpus
