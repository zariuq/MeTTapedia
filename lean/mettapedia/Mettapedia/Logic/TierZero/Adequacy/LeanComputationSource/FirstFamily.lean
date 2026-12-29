module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdmissionClosure
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProgramSelection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The first new kind of declaration

In a library supplied entirely by ordinary declarations the next
admission either introduces a family or carries the complete reading
of an ordinary declaration. No syntactic classification of the input
is needed.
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

namespace FirstFamily

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open AdmissionCases (Explained)
open OrdinaryLine (IsFamily ValidLine Compatible opened)
open OrdinaryLibrary (Supplies)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open Articles (Policy publishing admitted)
open GuardedPremises (Query Facts)

variable {N : Type} (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    {D : ConstantTable.Table} {p : Policy} {old : Library N} {S : Files.Says N}

abbrev code (S : Files.Says N) := (coding numbers noParameters M).tree S

def policy (p : Policy) : Tree :=
  (coding numbers noParameters M).tree (p.term (F := Names N) (Γ := []))

theorem open_iff (p : Policy) : policy M p = OrdinaryLine.opened ↔ p = .open := by
  cases p <;> constructor <;> intro eq <;> first | rfl | cases eq

theorem supported (S : Files.Says N) : (code M S).supportedAt 0 = true :=
  SignatureIndexedABT.Term.supported_of_sorted _ _ _ (sorted_term (B := Names N) numbers noParameters M S)

theorem inspect (supply : Supplies M D old) (yes : Allows C p old S) :
    IsFamily (code M S) ∨ ValidLine D (policy M p) (code M S) := by
  have law : Explained D (codeSequent noParameters M numbers
      (allProved (rs := Judged) (B := Names N) ⟨[],[],admitted p.term S⟩)) := by
    refine yes (fun q => Explained D (codeSequent noParameters M numbers (allProved q))) ?_ ?_
    · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
        (((pageOf logicText).closed_logic (Names N) C _).mpr (AdmissionClosure.closed M D))
    rintro ps q (law | ⟨_,seen⟩) _
    · refine AdmissionClosure.outside (statedBy_code numbers noParameters M (plain q.conclusion)) ?_
      cases law <;> exact (by decide +kernel : AdmissionClosure.selected logicText.judgments.length = false)
    · exact AdmissionCases.ordinary (OrdinaryLibrary.line M supply seen)
        (i := 5) (by obtain ⟨_,_,rfl⟩ := seen; rfl) (by decide)
  exact law.classified 0 (fun _ h => nomatch h) (policy M p) (code M S) rfl

variable (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))

theorem selected (supply : Supplies M D old) (distinct : (old.map Prod.fst).Nodup)
    (uses : Execution.Uses F p old S) :
    IsFamily (code M S) ∨ ValidLine D (policy M p) (code M S) := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  exact inspect M I supply ((ProgramSelection.admission_iff M I F distinct).mp uses)

end FirstFamily
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
