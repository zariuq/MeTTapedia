module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The intermediate representation of constraint handling rules: the certified view of `CHRIR.module`

`CHRIR.module` read from its module source once, its language quoted (`chrIR`) and certified against the elaborated
value (`chrIR_loaded`), with the relation signatures elaboration infers for its queries (`chrIRSignatures`,
`chrIR_signatures`); its binders carry no display names, so it is its own canonical presentation (`chrIR_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/CHRIR.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CHRIR.module`, read from its module source. -/
def chrIR : LanguageDef.Source := module_language_view% CHRIR.language.toOption

theorem chrIR_loaded : CHRIR.language.toOption = some chrIR := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `chrIR`. -/
def chrIRSignatures : List LogicRelationDecl :=
  []

theorem chrIR_signatures : CHRIR.relations.toOption = some chrIRSignatures := by decide +kernel

/-- **`chrIR` is its own canonical presentation**: its binders carry no display names. -/
theorem chrIR_canonical : chrIR.eraseBinderMetadata = chrIR := by decide_cbv

end Mettapedia.GSLT.Corpus
