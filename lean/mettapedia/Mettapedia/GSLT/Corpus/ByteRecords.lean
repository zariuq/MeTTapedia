module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ByteValues
public meta import Mettapedia.GSLT.Corpus.ByteValues
public import Mettapedia.GSLT.Corpus.ByteArithmetic
public meta import Mettapedia.GSLT.Corpus.ByteArithmetic

/-!
# Byte records: the certified view of `ByteRecords.module`

`ByteRecords.module` read from its module source once, its language quoted (`byteRecords`) and certified against the
elaborated value (`byteRecords_loaded`), with the relation signatures elaboration infers for its queries
(`byteRecordsSignatures`, `byteRecords_signatures`); its binders carry no display names, so it is its own canonical
presentation (`byteRecords_canonical`).
-/


@[expose] public section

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
def byteRecords : LanguageDef.Source := module_language_view% ByteRecords.language.toOption

theorem byteRecords_loaded : ByteRecords.language.toOption = some byteRecords := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `byteRecords`. -/
def byteRecordsSignatures : List LogicRelationDecl :=
  []

theorem byteRecords_signatures : ByteRecords.relations.toOption = some byteRecordsSignatures := by decide +kernel

/-- **`byteRecords` is its own canonical presentation**: its binders carry no display names. -/
theorem byteRecords_canonical : byteRecords.eraseBinderMetadata = byteRecords := by decide_cbv

/-- The full data argument is a nominal instance of the reader and schema
interfaces. All ancestors come from one application to the scalar library. -/
theorem byteRecord_interfaces :
    (Mettapedia.GSLT.LanguageDef.ModuleSource.applyTheory ByteRecords.library ByteRecords.module ["Data"]
      [.apply ["scalars","Values"] []]).toOption.any (fun result =>
        ["ByteRecords.ReaderInterface","ByteRecords.Carrier","ByteRecords.SchemaData","ByteScalars.Values","ByteScalars.Carrier"].all
          (fun t => result.2.instanceOf.contains t)) = true := by decide +kernel

end Mettapedia.GSLT.Corpus
