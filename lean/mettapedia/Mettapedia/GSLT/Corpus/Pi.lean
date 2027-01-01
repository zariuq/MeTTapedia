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
# The π-calculus with its structural congruence: the certified view of `Pi.module`

`Pi.module` read from its module source once, its language quoted (`pi`) and certified against the elaborated value
(`pi_loaded`), with the relation signatures elaboration infers for its queries (`piSignatures`, `pi_signatures`); its
canonical presentation, binder display names erased (`piCanonical`, `pi_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/Pi.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `Pi.module`, read from its module source. -/
def pi : LanguageDef.Source := module_language_view% PiCalc.language.toOption

theorem pi_loaded : PiCalc.language.toOption = some pi := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `pi`. -/
def piSignatures : List LogicRelationDecl :=
  []

theorem pi_signatures : PiCalc.relations.toOption = some piSignatures := by decide +kernel

/-- The canonical presentation of `pi`, its binders' display names erased. -/
def piCanonical : LanguageDef.Source := module_language_view% (some pi.eraseBinderMetadata)

theorem pi_canonical : pi.eraseBinderMetadata = piCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus
