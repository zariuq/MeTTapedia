module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Byte scalars: the certified view of `ByteScalars.module`

`ByteScalars.module` read from its module source once, its language quoted (`byteScalars`) and certified against the
elaborated value (`byteScalars_loaded`), with the relation signatures elaboration infers for its queries
(`byteScalarsSignatures`, `byteScalars_signatures`); its binders carry no display names, so it is its own canonical
presentation (`byteScalars_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/bytes/ByteScalars.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ByteScalars.module`, read from its module source. -/
def byteScalars : LanguageDef.Source := module_language_view% ByteScalars.language.toOption

theorem byteScalars_loaded : ByteScalars.language.toOption = some byteScalars := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `byteScalars`. -/
def byteScalarsSignatures : List LogicRelationDecl :=
  []

theorem byteScalars_signatures : ByteScalars.relations.toOption = some byteScalarsSignatures := by decide +kernel

/-- **`byteScalars` is its own canonical presentation**: its binders carry no display names. -/
theorem byteScalars_canonical : byteScalars.eraseBinderMetadata = byteScalars := by decide_cbv

end Mettapedia.GSLT.Corpus
