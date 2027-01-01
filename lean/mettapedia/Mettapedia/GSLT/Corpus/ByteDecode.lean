module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ByteScalars
public meta import Mettapedia.GSLT.Corpus.ByteScalars

/-!
# Byte decoding: the certified view of `ByteDecode.module`

`ByteDecode.module` read from its module source once, its language quoted (`byteDecode`) and certified against the
elaborated value (`byteDecode_loaded`), with the relation signatures elaboration infers for its queries
(`byteDecodeSignatures`, `byteDecode_signatures`); its binders carry no display names, so it is its own canonical
presentation (`byteDecode_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/bytes/ByteDecode.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ByteDecode.module`, read from its module source. -/
def byteDecode : LanguageDef.Source := module_language_view% ByteDecode.language.toOption

theorem byteDecode_loaded : ByteDecode.language.toOption = some byteDecode := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `byteDecode`. -/
def byteDecodeSignatures : List LogicRelationDecl :=
  []

theorem byteDecode_signatures : ByteDecode.relations.toOption = some byteDecodeSignatures := by decide +kernel

/-- **`byteDecode` is its own canonical presentation**: its binders carry no display names. -/
theorem byteDecode_canonical : byteDecode.eraseBinderMetadata = byteDecode := by decide_cbv

end Mettapedia.GSLT.Corpus
