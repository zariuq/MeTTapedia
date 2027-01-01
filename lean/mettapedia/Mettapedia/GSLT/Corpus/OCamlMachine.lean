module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Corpus.OCamlIR
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import all Mettapedia.GSLT.Corpus.OCamlIR

/-!
# The OCaml machine with its primitive and pattern-failure queries: the certified view of `OCamlMachine.module`

`OCamlMachine.module` read from its module source once, its language quoted (`ocamlMachine`) and certified against the
elaborated value (`ocamlMachine_loaded`), with the relation signatures elaboration infers for its queries
(`ocamlMachineSignatures`, `ocamlMachine_signatures`); its binders carry no display names, so it is its own canonical
presentation (`ocamlMachine_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/OCamlMachine.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `OCamlMachine.module`, read from its module source. -/
def ocamlMachine : LanguageDef.Source := module_language_view% OCamlMachine.language.toOption

theorem ocamlMachine_loaded : OCamlMachine.language.toOption = some ocamlMachine := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `ocamlMachine`. -/
def ocamlMachineSignatures : List LogicRelationDecl :=
  [{ name := "ml-primitive", argTypes := [.base "MlPrimitive", .base "MlValues", .base "MlPrimitiveResult"] },
    { name := "ml-pattern-failure", argTypes := [.base "MlPattern", .base "MlValue"] }]

theorem ocamlMachine_signatures : OCamlMachine.relations.toOption = some ocamlMachineSignatures := by decide +kernel

/-- **`ocamlMachine` is its own canonical presentation**: its binders carry no display names. -/
theorem ocamlMachine_canonical : ocamlMachine.eraseBinderMetadata = ocamlMachine := by decide_cbv

end Mettapedia.GSLT.Corpus
