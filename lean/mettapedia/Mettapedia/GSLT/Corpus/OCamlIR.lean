module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.Radix16
public meta import Mettapedia.GSLT.Corpus.Radix16

/-!
# The intermediate representation of OCaml: the certified view of `OCamlIR.module`

`OCamlIR.module` read from its module source once, its language quoted (`ocamlIR`) and certified against the elaborated
value (`ocamlIR_loaded`), with the relation signatures elaboration infers for its queries (`ocamlIRSignatures`,
`ocamlIR_signatures`); its binders carry no display names, so it is its own canonical presentation
(`ocamlIR_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/OCamlIR.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `OCamlIR.module`, read from its module source. -/
def ocamlIR : LanguageDef.Source := module_language_view% OCamlIR.language.toOption

theorem ocamlIR_loaded : OCamlIR.language.toOption = some ocamlIR := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ocamlIR`. -/
def ocamlIRSignatures : List LogicRelationDecl :=
  []

theorem ocamlIR_signatures : OCamlIR.relations.toOption = some ocamlIRSignatures := by decide +kernel

/-- **`ocamlIR` is its own canonical presentation**: its binders carry no display names. -/
theorem ocamlIR_canonical : ocamlIR.eraseBinderMetadata = ocamlIR := by decide_cbv

end Mettapedia.GSLT.Corpus
