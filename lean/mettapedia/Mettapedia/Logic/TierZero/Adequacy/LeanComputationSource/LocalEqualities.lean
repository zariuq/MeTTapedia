module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryFiles
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AvailablePart
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The local fragment of the full Lean presentation

Assume local types, values and universe variables, with no imported
declarations. A successful equality in the full language uses only
its term and universe fragment. This includes hypotheses made under
let, lambda and Pi binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace LocalEqualities

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (logicFormers)
open Ordinary (From)
open Files (Names Issued)
open UnseenValues (convert)

/-- The requested judgments and their dependencies in local contexts. -/
def liveList : List Nat := evaluated%
  (["eq","lookup","vlookup","level"].map judgmentNames.idxOf)

def gatedList : List Nat := evaluated%
  (["issued","says","same","instance","structure","earlierRecord","selectField",
     "representation","numerals","computes","takes"].map judgmentNames.idxOf)

def live (i : Nat) := liveList.contains i
def absent (i : Nat) := gatedList.contains i

/-- All the local term and level inferences, through LevelCases. -/
def places : List Nat := evaluated% (List.range (names.idxOf "Axiom"))

theorem length : places.length = 29 := by decide +kernel

def checkPortion (block : Nat) : Bool :=
  AvailablePart.portion logicFormers logicText live absent places 8 block

kernel_checks passed : checkPortion below 39

theorem selection :
    AvailablePart.Cut logicFormers logicText live absent places :=
  AvailablePart.Cut.of_portions fits_logic (by kernel_reflexivity) (by kernel_reflexivity)
    (by kernel_reflexivity) 8 39 (by decide) (by decide +kernel) passed

variable {N : Type} {Γ : List (Ty H Empty)} {hs : Facts Judged (Names N) Γ}
    {a b t : T (Names N) Γ expr}

def clear (hs : Facts Judged (Names N) Γ) :=
  ∀ j ∈ hs, absent (numberOf logicFormers j) = false

abbrev limited := withRules logicText (part logicText.rules places)

theorem no_lines :
    AvailablePart.Admissible logicFormers live absent (Lines (Issued (N := N) [])) := by
  intro ps q line
  cases line with
  | line _ source =>
    obtain ⟨_,nil,_⟩ := source
    cases nil

theorem equality (C : GuardedPremises.Interpretation (Names N)) (clean : clear hs) :
    From (Issued []) ⟨Γ,hs,convert a b t⟩ ↔
      DerivesWith (reconstructed limited) (Names N) C EqualityLaw ⟨Γ,hs,convert a b t⟩ := by
  have wanted : Concerns logicFormers live (⟨Γ,hs,convert a b t⟩ : Query Judged (Names N)) :=
    by change live 0 = true; rfl
  have choice := selection.answers_iff (C := C) no_lines
    (q := ⟨Γ,hs,convert a b t⟩) clean wanted
  have no : (EqualityLaw ⊔ fun ps q => Lines (Issued (N := N) []) ps q ∧
      Concerns logicFormers live q) = (EqualityLaw (js := logicText.judgments)) := by
    funext ps q
    apply propext
    refine ⟨?_,fun h => .inl h⟩
    rintro (h | ⟨line,_⟩)
    · exact h
    · cases line with
      | line _ source =>
        obtain ⟨_,nil,_⟩ := source
        cases nil
  refine (Ordinary.from_iff (A := Issued (N := N) []) C _).trans ?_
  exact choice.trans (iff_of_eq (congrArg (fun I =>
    DerivesWith (reconstructed limited) (Names N) C I ⟨Γ,hs,convert a b t⟩) no))

end LocalEqualities
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
