module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Languages.Datalog.Syntax
import all Mettapedia.Languages.Datalog.Syntax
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
/-! Source-independent Datalog program signatures. Symbols and identifiers
use declared string carriers; numbers, unsigned values and IEEE words use
integer carriers with their semantic width checks kept explicit. Qualified
names are vectors of identifiers. No source grammar is imported. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat

namespace DatalogAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../metta/gslt/module/DatalogIR.module"
#module_roundtrip DatalogIR
end DatalogAuthoring

namespace DatalogIR

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def language? : Option LanguageDef.Source := DatalogAuthoring.DatalogIR.language.toOption
def language : LanguageDef.Source := module_language_view% language?

theorem language_exact : language? = some language := by decide +kernel

theorem payload_sorts_declared : ∀ name ∈
    ["DlSymbol","DlInteger","DlUnsigned","DlFloat","DlIdentifier","DlQualifiedName"],
    name ∈ language.types := by decide +kernel

theorem no_source_constructors : language.terms.all
    (fun declaration => !declaration.label.startsWith "dl-src:" && !declaration.label.startsWith "dl-scalar:") = true := by
  decide +kernel

#guard language.types.length == 20
#guard language.terms.length == 33
#guard language.validate.isEmpty

#print axioms language_exact
#print axioms no_source_constructors

end DatalogIR
end Mettapedia.GSLT.LanguageDef.ModuleFormat
