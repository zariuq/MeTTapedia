module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
import all Init.Data.Repr

/-!
# What is claimed of the judgments of Dedukti's kernel

The judgments of the kernel are of two kinds.

* Most of them belong to the logic or have a definition, which says what they mean in the logic (`meanings_define`).
* The judgments `claimless` decide whether a rewrite rule may be taken. The logic has no judgment for that, so they have
  no definition, and nothing is claimed of their inferences.

`own_part` says that the judgments of the first kind never ask for one of the second kind. So what the page answers for
them, it answers without the inferences of which nothing is claimed. `counted` says how many inferences there are of
both kinds.

The inferences in numbers are written out, and the kernel of Lean checks in portions that they are those of the page.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open FamilyFormation (Reading readings)
open JudgmentsWithProofs (fits fitting)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The definitions -/

/-- The number of judgments of the logic. -/
def oldJudgments : Nat := evaluated% DeduktiLogicSource.signature.judgments.length

/-- The judgment of the logic has the level 0, and all others are defined by it. -/
def levels : List Nat := evaluated%
  ((List.range kernel.judgments.length).map fun i => if i < oldJudgments then 0 else 1)

/-- The definitions in numbers, written out. -/
def definitions : List InferenceCode := evaluated%
  ((found (withRules kernel meanings)).map (codeProved formers))

/-- A definition in numbers. The second part says that it determines its unknowns, and that it asks only for judgments
and equations. -/
def definitionCode (r : Reading (withRules kernel meanings)) : InferenceCode × Bool :=
  (codeProved formers r, settled r && fitting r)

/-- Whether the definitions of one portion are those that are written out. -/
def definitionPortion (k : Nat) : Bool :=
  codedFrom definitionCode (0 + k * 5) (((definitions.map (·, true)).drop (k * 5)).take 5)

kernel_checks definitionPortions : definitionPortion below 10

theorem definitions_read : (readings (withRules kernel meanings)).isOk = true ∧
    (found (withRules kernel meanings)).map definitionCode = definitions.map (·, true) :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 5 10 (by decide +kernel) definitionPortions)

theorem definitions_eq : (found (withRules kernel meanings)).map (codeProved formers) = definitions := by
  have first := congrArg (List.map Prod.fst) definitions_read.2
  rw [List.map_map, List.map_map] at first
  exact first.trans (List.map_id _)

theorem definitions_pass : ∀ r ∈ found (withRules kernel meanings), settled r = true ∧ fitting r = true := by
  intro r mem
  have there := List.mem_map_of_mem (f := definitionCode) mem
  rw [definitions_read.2] at there
  obtain ⟨_, _, same⟩ := List.mem_map.mp there
  exact Bool.and_eq_true_iff.mp (congrArg Prod.snd same).symm

theorem meanings_fit : fits (withRules kernel meanings) = true :=
  fits_of_found definitions_read.1 fun r mem => (definitions_pass r mem).2

/-- **The meanings are definitions**: each judgment has at most one, it determines all its unknowns, and it uses only
the logic. -/
theorem meanings_define : Introducing formers logic levels (found (withRules kernel meanings)) :=
  .of_tests definitions_read.1 definitions_eq (by decide +kernel) (by decide +kernel)
    (List.all_eq_true.mpr fun r mem => (definitions_pass r mem).1) (by kernel_reflexivity) (by kernel_reflexivity)

/-! ## Judgments of which nothing is claimed -/

/-- **The judgments that decide whether a rewrite rule may be taken.** They have no meaning in the logic. -/
def claimless : List String := ["injective", "definable", "variable", "bound", "place", "rigid", "loose", "pattern",
  "suits", "closes", "leaves", "splits", "parts", "known", "expands", "under", "last", "held", "keeps"]

/-- Whether a judgment has a definition. -/
def hasDefinition (i : Nat) : Bool := definitions.any fun c => (judgmentOf c.conclusion).any (Nat.beq i)

/-- The numbers of the judgments that neither belong to the logic nor have a definition. -/
def claimlessNumbers : List Nat := evaluated%
  ((List.range kernel.judgments.length).filter fun i => Nat.ble oldJudgments i && !hasDefinition i)

theorem claimlessNumbers_eq : ((List.range kernel.judgments.length).filter fun i =>
    Nat.ble oldJudgments i && !hasDefinition i) = claimlessNumbers := by kernel_reflexivity

/-- **All judgments but `claimless` belong to the logic or have a definition.** -/
theorem claimless_eq : claimlessNumbers.map (judgmentNames[·]?.getD "") = claimless := by kernel_reflexivity

/-- **Whether something is claimed of a judgment.** Its number is given. Equations have numbers, too, and claim that
their sides are equal. -/
def claimed (i : Nat) : Bool := !claimlessNumbers.any (Nat.beq i)

/-! ## The inferences -/

/-- The inferences of the page in numbers, written out. -/
def inferences : List InferenceCode := evaluated% ((found kernel).map (clauseOf formers))

/-- An inference of the page in numbers, and whether it asks only for judgments and equations. -/
def inferenceCode (r : Reading kernel) : InferenceCode × Bool := (clauseOf formers r, fitting r)

/-- Whether the inferences of one portion are those that are written out. -/
def inferencePortion (k : Nat) : Bool :=
  codedFrom inferenceCode (0 + k * 5) (((inferences.map (·, true)).drop (k * 5)).take 5)

kernel_checks inferencePortions : inferencePortion below 40

theorem inferences_read : (readings kernel).isOk = true ∧
    (found kernel).map inferenceCode = inferences.map (·, true) :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 5 40 (by decide +kernel) inferencePortions)

theorem inferences_eq : (found kernel).map (clauseOf formers) = inferences := by
  have first := congrArg (List.map Prod.fst) inferences_read.2
  rw [List.map_map, List.map_map] at first
  exact first.trans (List.map_id _)

theorem kernel_fits : fits kernel = true := by
  refine fits_of_found inferences_read.1 fun r mem => ?_
  have there := List.mem_map_of_mem (f := inferenceCode) mem
  rw [inferences_read.2] at there
  obtain ⟨_, _, same⟩ := List.mem_map.mp there
  exact (congrArg Prod.snd same).symm

/-- The places of the inferences that conclude something with a claim. -/
def places : List Nat := evaluated%
  ((List.range inferences.length).filter fun i => (inferences[i]?).any (·.concludes claimed))

/-- **The judgments with a claim need only the inferences at `places`**: each inference that concludes such a judgment
stands there, and it asks for no judgment without a claim. -/
theorem own_part : ClosedPart formers kernel claimed places :=
  .of_tests kernel_fits inferences_eq (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)

/-- The numbers of all inferences, of those that conclude something with a claim, and of the others. -/
theorem counted : inferences.length = 149 ∧ places.length = 93 ∧
    (inferences.filter fun c => !c.concludes claimed).length = 56 := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
