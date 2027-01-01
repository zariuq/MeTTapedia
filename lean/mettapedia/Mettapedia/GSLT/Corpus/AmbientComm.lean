module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import all Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Mobile ambients with restriction and communication: the certified view of `AmbientComm.module`

`AmbientComm.module` read from its module source once, its language quoted (`ambientComm`) and certified against the
elaborated value (`ambientComm_loaded`), with the relation signatures elaboration infers for its queries
(`ambientCommSignatures`, `ambientComm_signatures`); its canonical presentation, binder display names erased
(`ambientCommCanonical`, `ambientComm_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/AmbientComm.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `AmbientComm.module`, read from its module source. -/
def ambientComm : LanguageDef.Source := module_language_view% MobileAmbientsComm.language.toOption

theorem ambientComm_loaded : MobileAmbientsComm.language.toOption = some ambientComm := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ambientComm`. -/
def ambientCommSignatures : List LogicRelationDecl :=
  []

theorem ambientComm_signatures : MobileAmbientsComm.relations.toOption = some ambientCommSignatures := by decide +kernel

/-- The canonical presentation of `ambientComm`, its binders' display names erased. -/
def ambientCommCanonical : LanguageDef.Source := module_language_view% (some ambientComm.eraseBinderMetadata)

theorem ambientComm_canonical : ambientComm.eraseBinderMetadata = ambientCommCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus

end
