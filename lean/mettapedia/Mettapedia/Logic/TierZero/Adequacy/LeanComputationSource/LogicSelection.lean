module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryFiles
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ImportedSelection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A direct selection realizing each logical derivation

The larger Lean presentation contains the logic within it. Selecting
that portion provides an execution without using search-specific
observations. The converse allows any selection of the executable
presentation, including strategic optimizations.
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

namespace LogicSelection

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open Files (Names Issued)
open Ordinary (From)
open Articles (Policy admitted)
open GuardedPremises (Query Facts)
open ParametricSource (objects)

abbrev positions := List.range firstOwn

theorem before : ∀ i ∈ positions, i < firstFact :=
  fun _ h => (List.mem_range.mp h).trans_le (show firstOwn ≤ firstFact by decide +kernel)

theorem inside : ∀ i ∈ positions, i < text.rules.length :=
  fun _ h => (before _ h).trans_le Files.firstFact_inside

def fittingAt (i : Nat) := testedFrom text fitting (i * 8) 8

kernel_checks passed : fittingAt below 39

theorem within (r : Reading text) (rs : List (Scheme K ParametricDecode.Rule)) :
    fitting (Reading.within (k := text) (is := text.rules) rs r) = fitting r := by
  kernel_rfl

set_option maxHeartbeats 2600000 in
theorem compatible : fits (withRules text (part text.rules positions)) = true := by
  refine fits_of_found (accepted_part text_coded.1 inside) fun r mem => ?_
  rw [found_part text_coded.1 inside] at mem
  obtain ⟨r,there,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,present,found⟩ := List.mem_filterMap.mp there
  obtain ⟨bound,read⟩ := reading_found text_coded.1 found
  have within : i < 310 := List.mem_range.mp present
  obtain ⟨r',read',valid⟩ := testedAt_iff.mp
    (testedFrom_iff.mp (passed (i/8) (by omega)) ⟨i,bound⟩ (by simp only; omega) (by simp only; omega))
  obtain rfl := Except.ok.inj (read.symm.trans read')
  exact (LogicSelection.within _ _).trans valid

theorem included : ImportedSelection.Contains formers logic positions where
  source := fits_logic
  read := text_coded.1
  inside := inside
  target := compatible
  covers := by
    rw [logic_coded.2,text_coded.2]
    intro c hit
    obtain ⟨i,idx⟩ := List.getElem?_of_mem hit
    have low := (List.getElem?_eq_some_iff.mp idx).1
    rw [List.length_take] at low
    have lt := lt_of_lt_of_le low (Nat.min_le_left _ _)
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr lt,by rwa [List.getElem?_take_of_lt lt] at idx⟩

end LogicSelection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
