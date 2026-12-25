module

public import Mettapedia.GSLT.Compilation.SelectedModuleProgram
public meta import Mettapedia.GSLT.Compilation.SelectedModuleProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! # Selecting authored theories in libraries with no default entry

Qualification evaluates the explicitly selected compiler results on three
library files. The parameterized composition requires two arguments.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.LibraryEntryControls
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module Path)

namespace Regex
#module_tree "../../../artifacts/oslf-languages/RegexCore.module" as Input
end Regex

namespace Search
#module_tree "../../../../../metta/gslt/module/MegalodonAbySearch.module" as Input
end Search

namespace Composition
#module_tree "../../../../../metta/gslt/module/MeTTaToMegalodon.module" as Input
end Composition

private def count (library : ModuleProgram.Library) (m : Module) (path : Path) (type : TypeExpr) : Option Nat := do
  let e ← (ModuleProgram.read library (ModuleProgram.selectEntry m path [])).toOption
  let out ← (ModuleProgram.compileTheoryAt library m path [] type (e.language.terms.map (·.label))).toOption
  return out.clauses.length

#guard (count Regex.Input.library Regex.Input.module ["RegexDerivatives"] (.base "Regex")).any (· > 0)
#guard (count Search.Input.library Search.Input.module ["AbySearch"] (.base "Tm")).any (· > 0)

/-- Selecting the combinator without its arguments reports its actual arity. -/
theorem partial_application :
    (match ModuleProgram.compileTheoryAt Composition.Input.library Composition.Input.module
        ["ComposeOver"] [] (.base "Tm") [] with
      | .error (.source (.arity _ 2 0)) => true
      | _ => false) = true := by decide_cbv

end Mettapedia.GSLT.Compilation.LibraryEntryControls
