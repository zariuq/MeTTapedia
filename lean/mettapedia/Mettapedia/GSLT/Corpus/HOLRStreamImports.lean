module

public import Mettapedia.GSLT.Corpus.HOLRPrefix
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews

/-! # The assembled HOL byte-stream reader

The seven components use the pinned prefix, kernel identifier, schema and
byte-equality declarations from the same HOL data instance. The module
loader retains each direct import's actual library.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRSchema.module"
#module_file "../../../../../metta/gslt/module/readers/hol/HOLREquality.module"
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRHeader.module"
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRRecords.module"
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRTrailer.module"
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRFinal.module"
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRStream.module"
end

end Mettapedia.GSLT.Corpus
