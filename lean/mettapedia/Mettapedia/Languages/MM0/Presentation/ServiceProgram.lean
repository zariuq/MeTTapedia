module

public import Mettapedia.Languages.MM0.Presentation.SpecificationProgram
import all Mettapedia.Languages.MM0.Presentation.SpecificationProgram
public import Mettapedia.Languages.MM0.Presentation.CalculusProgramContract
import all Mettapedia.Languages.MM0.Presentation.CalculusProgramContract
public import Mettapedia.GSLT.LanguageDef.DeterministicEquations.ProgramInsertion
import all Mettapedia.GSLT.LanguageDef.DeterministicEquations.ProgramInsertion
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Init.WF
import all Init.WFTactics
import all Init.SizeOf
import all Init.Prelude
import all Init.Data.Nat.Basic
import all Mathlib.Data.Finset.Empty
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Finset.Sort
import all Mathlib.Data.Multiset.Sort
import all Init.Data.List.Sort.Basic
import all Mettapedia.GSLT.LanguageDef.DeterministicEquations.DataEquality
import all Mettapedia.GSLT.LanguageDef.DeterministicEquations.NaturalTableData
import all Mettapedia.GSLT.LanguageDef.DeterministicEquations.ProgramExtension
import all Mettapedia.Languages.MM0.Presentation.AdmissionData
import all Mettapedia.Languages.MM0.Presentation.DefinitionAdmissionCorrespondence
import all Mettapedia.Languages.MM0.Kernel.TheoryAdmission
import all Mettapedia.Languages.MM0.Kernel.SpecificationChecking
import all Mettapedia.Logic.HostingStyles.StoredPrograms.Sequential
import all Mettapedia.Languages.HOLLight.DefinitionAdapters
import all Init.Data.ByteArray.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Char.Basic
@[expose] public section

/-!
# One MM0 checking and admission program

Joining the existing components preserves their actual dispatch and every
source outcome, including failure and exhaustion. The admission additions do
not claim names called by certificate checking; the certificate additions do
not claim names called by admission. No guest computation is copied.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Presentation.Service

open Kernel
open ComputationalProof ComputationalDeclaration ComputationalDefinitionAdmission
open ComputationalFreeVariables ComputationalAdmission ComputationalSpecification
open ComputationalCalculus
open Mettapedia.GSLT.LanguageDef.DeterministicEquations

def admissionAdditions : Program :=
  declarationEquations ++ (naturalDifferenceEquations ++ freeVariablesEquations) ++
    bodyEquations ++ admissionEquations ++ specificationEquations

def program : Program := specificationProgram ++ calculusEquations

theorem specification_decomposition :
    specificationProgram = proofProgram ++ admissionAdditions := by
  simp [specificationProgram, admissionProgram, bodyProgram, bodyBase,
    declarationProgram, admissionAdditions, List.append_assoc]

theorem admission_disjoint :
    ∀ equation ∈ admissionAdditions, equation.head ∉ calculusProgram.calledHeads := by
  have checked : admissionAdditions.all
      (fun equation => !calculusProgram.calledHeads.contains equation.head) = true := by
    decide +kernel
  intro equation member
  have excluded := List.all_eq_true.mp checked equation member
  simpa using excluded

theorem calculus_disjoint :
    ∀ equation ∈ calculusEquations, equation.head ∉ specificationProgram.calledHeads := by
  have checked : calculusEquations.all
      (fun equation => !specificationProgram.calledHeads.contains equation.head) = true := by
    decide +kernel
  intro equation member
  have excluded := List.all_eq_true.mp checked equation member
  simpa using excluded

theorem calculus_outcomes (fuel : Nat) (head : String)
    (used : head ∈ calculusProgram.calledHeads) (arguments : List Term) :
    apply program dataEqualityHost fuel head arguments =
      apply calculusProgram dataEqualityHost fuel head arguments := by
  rw [program, specification_decomposition]
  exact apply_insert_eq proofProgram calculusEquations admissionAdditions dataEqualityHost
    admission_disjoint fuel head used arguments

theorem specification_outcomes (fuel : Nat) (head : String)
    (used : head ∈ specificationProgram.calledHeads) (arguments : List Term) :
    apply program dataEqualityHost fuel head arguments =
      apply specificationProgram dataEqualityHost fuel head arguments :=
  apply_append_eq specificationProgram calculusEquations dataEqualityHost calculus_disjoint
    fuel head used arguments

theorem calculus_returns (head : String) (used : head ∈ calculusProgram.calledHeads)
    (arguments : List Term) (result : Term) :
    Applies program dataEqualityHost head arguments result ↔
      Applies calculusProgram dataEqualityHost head arguments result := by
  unfold Applies
  simp only [calculus_outcomes _ _ used]

end Mettapedia.Languages.MM0.Presentation.Service

end
