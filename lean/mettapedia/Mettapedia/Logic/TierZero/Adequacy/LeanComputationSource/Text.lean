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
`LeanComputation.module` extends it by a computing kernel. `LeanMeanings.module` imports the kernel and says what its
further judgments mean. `sourceText` is the unmodified reading. The certified text asks for two additional arithmetic
premises at `BoundPower` and `BoundShift`. These give the computed value and the additive difference, which need
not exist on an arbitrary open string of digits. All other inferences are unchanged. The inferences of the
certified text are written out in numbers (`codes`). They stand in this order.

* The inferences of the logic.
* The inferences of the kernel, from the place `firstOwn` on. They include observations of a supplied body
  at a specific typed argument when a conversion is in doubt.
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

/-- The logic, the kernel and its meanings, as written. -/
def sourceText : Declarations K := read_page% Meanings.block

namespace BoundEvidence

/-- The operations whose results may be too large to construct during comparison. -/
def operation : String → Option String
  | "BoundPower" => some "Pow"
  | "BoundShift" => some "ShiftLeft"
  | _ => none

/-- Expose the two existential arithmetic witnesses in the proof judgment.
The numerical rule is applied to `j` and `n`, and the bound is `m`. -/
def supply {S : Type} (r : ParametricDecode.Rule S) : ParametricDecode.Rule S :=
  match operation r.label, r.context.lookup "m" with
  | some op, some digits =>
    { r with
      context := r.context ++ [("result", digits), ("gap", digits)]
      hypotheses := r.hypotheses ++ [
        .call ⟨"gives", [.fvar op, .fvar "j", .fvar "n", .fvar "result"]⟩,
        .call ⟨"sum", [.fvar "m", .fvar "gap", .fvar "result"]⟩] }
  | _, _ => r

theorem preserves_goal {S : Type} (r : ParametricDecode.Rule S) : (supply r).goal = r.goal := by
  unfold supply
  split <;> rfl

theorem preserves_premises {S : Type} (r : ParametricDecode.Rule S) :
    r.hypotheses <+: (supply r).hypotheses := by
  unfold supply
  split
  · exact ⟨_, rfl⟩
  · exact List.prefix_refl _

theorem unchanged {S : Type} (r : ParametricDecode.Rule S) (other : operation r.label = none) :
    supply r = r := by simp [supply, other]

def onRule {H : Sorts} (s : Scheme H ParametricDecode.Rule) : Scheme H ParametricDecode.Rule :=
  { s with body := supply s.body }

end BoundEvidence

/-- The page on which every numerical bound comes with its arithmetic evidence. -/
def text : Declarations K := { sourceText with rules := sourceText.rules.map BoundEvidence.onRule }

theorem same_number_of_rules : text.rules.length = sourceText.rules.length :=
  List.length_map BoundEvidence.onRule

theorem witnessed_rules :
    (sourceText.rules.filterMap fun r => BoundEvidence.operation r.body.label) =
      ["Pow", "ShiftLeft"] := by decide +kernel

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
