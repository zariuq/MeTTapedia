import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.ByteValues
import Mettapedia.GSLT.Corpus.ByteArithmetic

/-!
# Byte records: the certified view of `ByteRecords.module`

`ByteRecords.module` read from its module source once, its language quoted (`byteRecords`) and certified against the
elaborated value (`byteRecords_loaded`), with the relation signatures elaboration infers for its queries
(`byteRecordsSignatures`, `byteRecords_signatures`); its binders carry no display names, so it is its own canonical
presentation (`byteRecords_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/bytes/ByteRecords.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ByteRecords.module`, read from its module source. -/
def byteRecords : LanguageDef := module_language_view% ByteRecords.language.toOption

theorem byteRecords_loaded : ByteRecords.language.toOption = some byteRecords := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `byteRecords`. -/
def byteRecordsSignatures : List LogicRelationDecl :=
  []

theorem byteRecords_signatures : ByteRecords.relations.toOption = some byteRecordsSignatures := by decide +kernel

/-- **`byteRecords` is its own canonical presentation**: its binders carry no display names. -/
theorem byteRecords_canonical : byteRecords.eraseBinderMetadata = byteRecords := by decide_cbv

end Mettapedia.GSLT.Corpus
