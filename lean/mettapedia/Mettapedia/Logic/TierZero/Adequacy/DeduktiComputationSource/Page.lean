module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Page
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Page
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# Dedukti's kernel page

`DeduktiComputation.module` extends the logic of Dedukti by a computing kernel: judgments that compute with rewrite
rules and with sums, judgments that find the type of an expression, judgments that decide whether a rewrite rule may be
taken, and the inferences of all of them. `DeduktiMeanings.module` says what these judgments mean, as definitions.

This file reads both texts. The page of the kernel begins with the declarations of the logic (`logic`).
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
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The two texts -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../../../metta/gslt/module/DeduktiComputation.module" Kernel
#joined_theory "../../../../../../../metta/gslt/module/DeduktiMeanings.module" Meanings
end

#assembled_block Kernel
#assembled_block Meanings

/-- The sort formers: those of the logic, and those by which the kernel counts and reads rewrite rules. -/
def families : List ParametricDecode.Family := read_page% Kernel.block

abbrev K : Sorts := ParametricDecode.heads families

/-- The kernel's page. -/
def kernel : Declarations K := read_page% Kernel.block

/-- What its judgments mean, as inferences. -/
def meanings : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Meanings.block : Declarations K).rules.drop kernel.rules.length

theorem kernel_eq : Kernel.language = .ok ⟨families, kernel⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Kernel.module = .ok Kernel.block) (by kernel_reflexivity)

theorem meanings_eq : Meanings.language = .ok ⟨families, withRules kernel (kernel.rules ++ meanings)⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Meanings.module = .ok Meanings.block) (by kernel_reflexivity)

/-! ## The logic in it -/

theorem families_begin : families = DeduktiLogicSource.families ++ families.drop 2 := by kernel_reflexivity

theorem distinct : (families.map (·.head.name)).Nodup := by decide +kernel

theorem extends_logic : Extends DeduktiLogicSource.H K :=
  ParametricImports.included (families_begin ▸ List.subset_append_left _ _) distinct

/-- **The kernel's page begins with the declarations of the logic.** -/
def logic : FamilyImports.Embedding extends_logic DeduktiLogicSource.signature kernel :=
  .beginning (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)

/-- The places of the sort formers. -/
def formers : FormerPlaces K := .heads distinct

/-! ## Names -/

/-- The names of the operations. -/
def operationNames : List String := evaluated% (kernel.constructors.map (·.body.label))

/-- The names of the judgments. -/
def judgmentNames : List String := evaluated% (kernel.judgments.map (·.body.form.label))

/-- The names of the inferences. -/
def inferenceNames : List String := evaluated% (kernel.rules.map (·.body.label))

/-- The names of the definitions. -/
def definitionNames : List String := evaluated% (meanings.map (·.body.label))

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
