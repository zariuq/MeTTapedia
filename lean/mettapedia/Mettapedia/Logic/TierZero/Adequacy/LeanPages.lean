module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings
public import Mettapedia.Tools.KernelReflexivity

/-!
# Lean's pages, read as typed declarations

`LeanLogic.module` presents the logic of Lean: `Lean()` with eleven inferences, and `Extended()` with `let`, literals
and projections. `LeanStructures.module` adds what two structures contribute. Here these files are read as the pages of
the other systems are, as typed declarations, so what is proved for every definition applies to them.

For each of the three theories, `signature` is what the kernel computes from the file, `language_eq` says that this is
what the loader reads, and `judgment_names` and `inference_names` say what it contains. `inferences_read` says that
every inference has a reading with sorts.

`LeanPages.Agreement` proves that `Lean()`, as it is read here, derives exactly Lean's typed equality, with the facts of
an environment of closed terms. The checker that is computed from `Lean()` accepts a proof exactly then
(`LeanPages.Developments`). `LeanLogicSource` and `LeanExtendedLogicSource` read the same files in another way, as
judgments over a given model of terms, and prove the agreement for `Lean()` and `Extended()`, with the inferences that
an environment adds. So for `Lean()` the two ways of reading derive the same (`LeanPages.Core.readings_agree`). For
`Extended()` and `LeanWithStructures()`, as they are read here, none of this is proved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#joined_theory "../../../../../../metta/gslt/module/LeanLogic.module" Lean
#joined_theory "../../../../../../metta/gslt/module/LeanLogic.module" Extended
#joined_theory "../../../../../../metta/gslt/module/LeanStructures.module" LeanWithStructures
end

/-- The names of the inferences of a definition, in their order. -/
def names {H : Sorts} (d : ParametricDecode.Declarations H) : List String := d.rules.map (·.body.label)

/-- The names of its judgments. -/
def forms {H : Sorts} (d : ParametricDecode.Declarations H) : List String := d.judgments.map (·.body.form.label)

/-! ## The core -/

namespace Lean

/-- What the kernel reads from the file for `Lean()`. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] Lean.module).toOption.get (by decide +kernel)).declarations

/-- The numbers of parameters of its sort formers. None has parameters. -/
abbrev H : Sorts := ParametricDecode.heads page.families

/-- Its operations, judgments and inferences. -/
def signature : ParametricDecode.Declarations H := page.signature

theorem page_read : ParametricDeclarations.readNamed [] Lean.module = .ok ⟨["Lean"], page⟩ := by kernel_reflexivity

/-- **What the loader reads for `Lean()`.** -/
theorem language_eq : Lean.language = .ok ⟨page.families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

theorem judgment_names : forms signature = ["eq", "lookup", "level"] := by kernel_reflexivity

theorem inference_names : names signature =
    ["Var", "Symm", "Trans", "SortEq", "App", "Lam", "Pi", "Conv", "Beta", "Eta", "ProofIrrel"] := by kernel_reflexivity

/-- **Every inference has a reading with sorts.** -/
theorem inferences_read : (FamilyFormation.readings signature).toOption.map List.length = some 11 := by
  kernel_reflexivity

end Lean

/-! ## With `let`, literals and projections -/

namespace Extended

/-- What the kernel reads from the file for `Extended()`. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] Extended.module).toOption.get (by decide +kernel)).declarations

/-- The numbers of parameters of its sort formers. None has parameters. -/
abbrev H : Sorts := ParametricDecode.heads page.families

/-- Its operations, judgments and inferences. -/
def signature : ParametricDecode.Declarations H := page.signature

theorem page_read : ParametricDeclarations.readNamed [] Extended.module = .ok ⟨["Extended"], page⟩ := by
  kernel_reflexivity

/-- **What the loader reads for `Extended()`.** -/
theorem language_eq : Extended.language = .ok ⟨page.families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

theorem judgment_names : forms signature = ["eq", "lookup", "level", "vlookup"] := by kernel_reflexivity

theorem inference_names : names signature =
    ["Var", "Symm", "Trans", "SortEq", "App", "Lam", "Pi", "Conv", "Beta", "Eta", "ProofIrrel", "VarZeta", "Let",
      "Zeta"] := by kernel_reflexivity

/-- **Every inference has a reading with sorts.** -/
theorem inferences_read : (FamilyFormation.readings signature).toOption.map List.length = some 14 := by
  kernel_reflexivity

end Extended

/-! ## With two structures -/

namespace LeanWithStructures

/-- What the kernel reads from the two files for `LeanWithStructures()`. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] LeanWithStructures.module).toOption.get (by decide +kernel)).declarations

/-- The numbers of parameters of its sort formers. None has parameters. -/
abbrev H : Sorts := ParametricDecode.heads page.families

/-- Its operations, judgments and inferences. -/
def signature : ParametricDecode.Declarations H := page.signature

theorem page_read :
    ParametricDeclarations.readNamed [] LeanWithStructures.module = .ok ⟨["LeanWithStructures"], page⟩ := by
  kernel_reflexivity

/-- **What the loader reads for `LeanWithStructures()`.** -/
theorem language_eq : LeanWithStructures.language = .ok ⟨page.families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

theorem judgment_names : forms signature = ["eq", "lookup", "level", "vlookup"] := by kernel_reflexivity

theorem inference_names : names signature =
    ["Var", "Symm", "Trans", "SortEq", "App", "Lam", "Pi", "Conv", "Beta", "Eta", "ProofIrrel", "VarZeta", "Let",
      "Zeta", "AndLeft", "AndLeftIntro", "AndEta", "SigmaSnd"] := by kernel_reflexivity

/-- **Every inference has a reading with sorts.** -/
theorem inferences_read : (FamilyFormation.readings signature).toOption.map List.length = some 18 := by
  kernel_reflexivity

end LeanWithStructures

end Mettapedia.Logic.TierZero.Adequacy.LeanPages
