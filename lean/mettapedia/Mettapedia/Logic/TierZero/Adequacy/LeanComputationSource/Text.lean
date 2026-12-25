module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
import all Init.Data.Repr

/-!
# The text of Lean's kernel page with its meanings

`LeanFiles.module` and the texts that it imports are the logic of Lean (`logicText`): the judgments about terms and
universe levels, the declarations that are admitted, literals with their arithmetic, and the steps of a file.
`LeanComputation.module` extends it by a computing kernel: arithmetic with digits, universe levels, types, conversion,
programs that run, and the forms of terms. `LeanMeanings.module` imports the kernel and says what its further judgments
mean. The last two are read as one text here, and its inferences are written out in numbers (`codes`). They stand in
this order.

* The inferences of the logic.
* The inferences of the kernel, from the place `firstOwn` on.
* What the further judgments mean, from the place `firstFact` on: the inferences by which each of them holds, and facts
  about them. The names of the facts begin with `Fact` or `Lemma`. They are no inferences of the logic, and nothing in
  this file says that they hold.
-/

@[expose] public section

set_option autoImplicit false
-- The text is one term, and its largest inferences are deep.
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The text -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
-- The text has more than a thousand inferences. It is elaborated and compiled as one definition, and this takes more
-- steps than are allowed for definitions of a usual size.
set_option maxHeartbeats 8000000 in
#joined_theory "../../../../../../../metta/gslt/module/LeanMeanings.module" Meanings
set_option maxHeartbeats 400000 in
#joined_theory "../../../../../../../metta/gslt/module/LeanFiles.module" Files
end

#assembled_block Meanings
#assembled_block Files

/-- The sort formers. -/
def families : List ParametricDecode.Family := read_page% Meanings.block

abbrev K : Sorts := ParametricDecode.heads families

/-- The logic, the kernel, and what its judgments mean, in one text. -/
def text : Declarations K := read_page% Meanings.block

/-- The sort formers of the logic. -/
def logicFamilies : List ParametricDecode.Family := read_page% Files.block

abbrev H : Sorts := ParametricDecode.heads logicFamilies

/-- The logic. -/
def logicText : Declarations H := read_page% Files.block

theorem distinct : (families.map (·.head.name)).Nodup := by decide +kernel

/-- The places of the sort formers. -/
def formers : FormerPlaces K := .heads distinct

/-! ## Its parts -/

/-- The place of the first inference of the kernel. Those before it belong to the logic. -/
def firstOwn : Nat := evaluated% (text.rules.findIdx (·.body.label == "FollowingZero"))

/-- The place of the first inference after the kernel. It is a fact. -/
def firstFact : Nat := evaluated% (text.rules.findIdx (·.body.label == "FactParameter"))

/-- The number of the first claim. The claims come after the judgments. -/
def firstClaim : Nat := evaluated% text.judgments.length

theorem firstClaim_eq : text.judgments.length = firstClaim := by kernel_reflexivity

/-- The names of the inferences. -/
def names : List String := evaluated% (text.rules.map (·.body.label))

/-- The names of the operations. -/
def operationNames : List String := evaluated% (text.constructors.map (·.body.label))

/-- The names of the judgments. -/
def judgmentNames : List String := evaluated% (text.judgments.map (·.body.form.label))

/-! ## In numbers -/

/-- The inferences of the text in numbers, written out. -/
def codes : List InferenceCode := evaluated% ((found text).map (clauseOf formers))

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
