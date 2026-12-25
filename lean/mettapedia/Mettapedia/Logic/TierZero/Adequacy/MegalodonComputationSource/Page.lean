module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Search
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Search
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Page
public meta import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Page
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# Megalodon's kernel page

`MegalodonComputation.module` extends the logic of Megalodon by a computing kernel: proofs as terms, judgments that
compute, and their inferences. `MegalodonMeanings.module` says what every further judgment means, as definitions.

`kernel_sound`: the page is a kernel for the logic. The definitions define the further judgments, and each inference of
the page has a derivation from its premises, by the inferences of the logic, the laws of equality and the definitions.
The table, the inferences in numbers and the derivations are written out, and the kernel of Lean checks that they are
right.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open FamilyFormation (readings)
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The two texts -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../../../metta/gslt/module/MegalodonComputation.module" Kernel
#joined_theory "../../../../../../../metta/gslt/module/MegalodonMeanings.module" Meanings
end

#assembled_block Kernel
#assembled_block Meanings

/-- The sort formers: those of the logic, `Height` and `Proof`. -/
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

theorem families_begin : families = MegalodonLogicSource.families ++ families.drop 3 := by kernel_reflexivity

theorem distinct : (families.map (·.head.name)).Nodup := by decide +kernel

theorem extends_logic : Extends MegalodonLogicSource.H K :=
  ParametricImports.included (families_begin ▸ List.subset_append_left _ _) distinct

/-- **The kernel's page begins with the declarations of the logic.** -/
def logic : FamilyImports.Embedding extends_logic MegalodonLogicSource.signature kernel :=
  .beginning (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)

/-- The places of the sort formers. -/
def formers : FormerPlaces K := .heads distinct

/-! ## Derivations -/

/-- The judgment `theorem` belongs to the logic, all others are defined by it and by equations. -/
def levels : List Nat := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- What the search is told: the places of the inferences for equality, the eliminations `ProofApp` and `TermApp`, and
`Conversion`. -/
def guide : Search.Guide where
  relation := kernel.judgments.length
  refl := 7
  symm := 8
  trans := 9
  congruences := (List.range kernel.constructors.length).map fun i => (i, 10 + i)
  eliminations := [3, 5]
  conversions := [6]

/-- The inferences of the logic, the laws of equality and the definitions, written out. -/
def table : DefinitionCode := evaluated% (kernelTable formers logic meanings)

/-- The inferences of the kernel's page in numbers, written out. -/
def clauses : List InferenceCode := evaluated% ((found kernel).map (clauseOf formers))

/-- For every inference of the kernel's page a derivation. -/
def derivations : List CodedDerivations.Derivation :=
  evaluated% (clauses.map fun c => (derivation? table guide 6 40000 c).getD (.hypothesis 0))

theorem table_eq : kernelTable formers logic meanings = table := by kernel_reflexivity

theorem clauses_eq : (found kernel).map (clauseOf formers) = clauses := by kernel_reflexivity

theorem all_derived : allDerived table clauses derivations = true := by kernel_reflexivity

theorem kernel_accepted : (readings kernel).isOk = true := by kernel_reflexivity

theorem meanings_accepted : (readings (withRules kernel meanings)).isOk = true := by kernel_reflexivity

/-- **Every inference of Megalodon's kernel is derivable in its logic** from what the further judgments mean. -/
theorem kernel_sound : Kernel formers logic levels meanings table :=
  .of_tests formers logic (by kernel_reflexivity) table_eq kernel_accepted meanings_accepted
    (by decide +kernel) (by decide +kernel) (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)
    clauses_eq all_derived

end Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource
