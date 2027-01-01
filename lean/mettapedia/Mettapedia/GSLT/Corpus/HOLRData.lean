module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ByteRecords
public meta import Mettapedia.GSLT.Corpus.ByteRecords

/-!
# The data of the HOL reader

The data theory inherits the prefix, schema and byte-equality declarations over a shared record-reader interface.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRData.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def holRData : LanguageDef.Source := module_language_view% HOLRData.language.toOption

theorem holRData_loaded : HOLRData.language.toOption = some holRData := by decide +kernel

theorem holRData_signatures : HOLRData.relations.toOption = some [] := by decide +kernel

theorem holRData_static : holRData.equations = [] ∧ holRData.rewrites = [] := by decide +kernel

theorem holRData_canonical : holRData.eraseBinderMetadata = holRData := by decide_cbv

end Mettapedia.GSLT.Corpus
