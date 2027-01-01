module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ByteScalars
public meta import Mettapedia.GSLT.Corpus.ByteScalars

/-!
# Byte values: the certified view of `ByteValues.module`

`ByteValues.module` read from its module source once, its language quoted (`byteValues`) and certified against the
elaborated value (`byteValues_loaded`), with the relation signatures elaboration infers for its queries
(`byteValuesSignatures`, `byteValues_signatures`); its binders carry no display names, so it is its own canonical
presentation (`byteValues_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/bytes/ByteValues.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ByteValues.module`, read from its module source. -/
def byteValues : LanguageDef.Source := module_language_view% ByteValues.language.toOption

theorem byteValues_loaded : ByteValues.language.toOption = some byteValues := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `byteValues`. -/
def byteValuesSignatures : List LogicRelationDecl :=
  []

theorem byteValues_signatures : ByteValues.relations.toOption = some byteValuesSignatures := by decide +kernel

/-- **`byteValues` is its own canonical presentation**: its binders carry no display names. -/
theorem byteValues_canonical : byteValues.eraseBinderMetadata = byteValues := by decide_cbv

end Mettapedia.GSLT.Corpus
