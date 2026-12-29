module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages
import all Init.Data.Repr

/-!
# All of Lean 4.38 on one page

`Lean438()` in `LeanLiterals.module` is the last theory of a chain. The files of the chain say together which
declarations Lean 4.38 admits, and which judgments follow from them:

* `LeanLogic.module`: typed equality, with `let`;
* `LeanLevelEquality.module`: when two universe levels are equal;
* `LeanConstants.module`: constants with universe parameters, theorems and axioms;
* `LeanInductive.module`: inductive types, also mutual and nested ones, their recursors with the equations, structures
  with projections and eta;
* `LeanRevisions.module`: inferred and recorded permissions;
* `LeanQuotients.module`: quotients;
* `LeanLiterals.module`: numbers and texts, and the arithmetic that the kernel computes.

What a file gives besides the terms of its declarations is not on the page: the names of recursors, numbers and flags.
One judgment of the page has no inference and comes from outside: `issued`, what the declarations say that were
admitted before.

Here the chain is read as one definition. The declarations of all files are put together once, and the result is stored
(`Lean438.block`); `block_right` says that it is what the files contain. What is read from it is stored, too
(`Lean438.page`), so that a theorem about the page does not read it again; `page_right` says that it is what is read.
Together they say that the page is what the loader reads (`language_eq`).

`WholePageTests` proves that the general theorems about definitions apply to this one.
-/

@[expose] public section

set_option autoImplicit false
-- The page is one term, and its largest inferences are deep.
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#joined_theory "../../../../../../../metta/gslt/module/LeanLiterals.module" Lean438
end

#assembled_block Lean438

namespace Lean438

/-- **The stored block is what the files contain.** -/
theorem block_right : ParametricDeclarations.assembledBlock [] Lean438.module = .ok Lean438.block := by
  kernel_reflexivity

/-- The sort formers of `Lean438()`. -/
def families : List ParametricDecode.Family := read_page% Lean438.block

/-- The numbers of their parameters. None has parameters. -/
abbrev H : Sorts := ParametricDecode.heads families

/-- The operations, judgments and inferences of `Lean438()`. -/
def signature : ParametricDecode.Declarations H := read_page% Lean438.block

/-- The page `Lean438()`. -/
def page : ParametricDecode.Context := ⟨families, signature⟩

/-- **The stored page is what is read from the block.** -/
theorem page_right : ParametricDeclarations.extendR ⟨[], {}⟩ Lean438.block = .ok page := by kernel_reflexivity

/-- **And it is what the loader reads for `Lean438()`.** -/
theorem language_eq : Lean438.language = .ok page := ParametricDeclarations.language_of_block block_right page_right

theorem number_of_inferences : signature.rules.length = 305 := by kernel_reflexivity

end Lean438

end Mettapedia.Logic.TierZero.Adequacy.LeanPages
