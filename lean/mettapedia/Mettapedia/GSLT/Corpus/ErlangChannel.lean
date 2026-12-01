import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.ErlangMailbox

/-!
# The Erlang channel machine: the certified view of `ErlangChannel.module`

`ErlangChannel.module` read from its module source once, its language quoted (`erlangChannel`) and certified against the
elaborated value (`erlangChannel_loaded`), with the relation signatures elaboration infers for its queries
(`erlangChannelSignatures`, `erlangChannel_signatures`); its binders carry no display names, so it is its own canonical
presentation (`erlangChannel_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/ErlangChannel.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ErlangChannel.module`, read from its module source. -/
def erlangChannel : LanguageDef := module_language_view% ErlangChannel.language.toOption

theorem erlangChannel_loaded : ErlangChannel.language.toOption = some erlangChannel := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `erlangChannel`. -/
def erlangChannelSignatures : List LogicRelationDecl :=
  []

theorem erlangChannel_signatures : ErlangChannel.relations.toOption = some erlangChannelSignatures := by decide +kernel

/-- **`erlangChannel` is its own canonical presentation**: its binders carry no display names. -/
theorem erlangChannel_canonical : erlangChannel.eraseBinderMetadata = erlangChannel := by decide_cbv

end Mettapedia.GSLT.Corpus
