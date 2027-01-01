module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ErlangMailbox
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
import all Mettapedia.GSLT.Corpus.ErlangMailbox

/-!
# The Erlang channel machine: the certified view of `ErlangChannel.module`

`ErlangChannel.module` read from its module source once, its language quoted (`erlangChannel`) and certified against the
elaborated value (`erlangChannel_loaded`), with the relation signatures elaboration infers for its queries
(`erlangChannelSignatures`, `erlangChannel_signatures`); its binders carry no display names, so it is its own canonical
presentation (`erlangChannel_canonical`).
-/


@[expose] public section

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
def erlangChannel : LanguageDef.Source := module_language_view% ErlangChannel.language.toOption

theorem erlangChannel_loaded : ErlangChannel.language.toOption = some erlangChannel := by kernel_reflexivity

/-- The relation signatures elaboration infers for the queries of `erlangChannel`. -/
def erlangChannelSignatures : List LogicRelationDecl :=
  []

theorem erlangChannel_signatures : ErlangChannel.relations.toOption = some erlangChannelSignatures := by kernel_reflexivity

/-- **`erlangChannel` is its own canonical presentation**: its binders carry no display names. -/
theorem erlangChannel_canonical : erlangChannel.eraseBinderMetadata = erlangChannel := by decide_cbv

end Mettapedia.GSLT.Corpus
