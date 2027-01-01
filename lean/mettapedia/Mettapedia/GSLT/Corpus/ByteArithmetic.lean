module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.ByteDecode
public meta import Mettapedia.GSLT.Corpus.ByteDecode

/-!
# Byte arithmetic: the certified view of `ByteArithmetic.module`

`ByteArithmetic.module` read from its module source once, its language quoted (`byteArithmetic`) and certified against
the elaborated value (`byteArithmetic_loaded`), with the relation signatures elaboration infers for its queries
(`byteArithmeticSignatures`, `byteArithmetic_signatures`); its binders carry no display names, so it is its own
canonical presentation (`byteArithmetic_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/bytes/ByteArithmetic.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `ByteArithmetic.module`, read from its module source. -/
def byteArithmetic : LanguageDef.Source := module_language_view% ByteArithmetic.language.toOption

theorem byteArithmetic_loaded : ByteArithmetic.language.toOption = some byteArithmetic := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `byteArithmetic`. -/
def byteArithmeticSignatures : List LogicRelationDecl :=
  []

theorem byteArithmetic_signatures :
    ByteArithmetic.relations.toOption = some byteArithmeticSignatures := by decide +kernel

/-- **`byteArithmetic` is its own canonical presentation**: its binders carry no display names. -/
theorem byteArithmetic_canonical : byteArithmetic.eraseBinderMetadata = byteArithmetic := by decide_cbv

end Mettapedia.GSLT.Corpus
