module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryClosure
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Typed comparisons with imported ordinary declarations

The hypotheses of an open term refer to their actual binders. A
closed import can be used beneath all of them without adjustment.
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

namespace OrdinaryLibrary

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open Files (Names Issued)
open Ordinary (From Expression Level HasType)
open DeclarationOrder (Library)
open UnseenValues (convert forAll saying proved hidden defined assumed prop)
open LocalJudgments (Typed Context Comparison)
open LocalSyntax (Reads)
open LocalSoundness (tree)
open LevelAgreement (written)
open ConstantInformation (SupportedQuery)
open ConstantSchemes (EntryAt)
open Lean4Lean (VLevel)

variable {N : Type} (M : Places N) {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {a b t : T (Names N) Ω expr} {old : Library N} {D : ConstantTable.Table}

/-- Each issued scheme is supported by the very table used for terms.
There is no typing or validity assumption on the proof of the new line. -/
def Supplies (D : ConstantTable.Table) (lib : Library N) : Prop :=
  ∀ c S, (c,S) ∈ lib → EntryAt D (M.number c) ((coding numbers noParameters M).tree S)

theorem initial : Supplies M ConstantTable.start [] := fun _ _ mem => nomatch mem

theorem line (supply : Supplies M D old) {j : Files.Closed (Names N)} (seen : Issued old j) :
    SupportedQuery D (codeSequent noParameters M numbers
      (allProved (rs := Judged) (B := Names N) ⟨Ω,hs,everywhere Ω j⟩)) := by
  let Δ := Ω.map (codeTy numbers.formers noParameters.number)
  change SupportedQuery D ⟨Δ,written noParameters M hs,codeJudgment numbers noParameters M (everywhere Ω (plain j))⟩
  rw [code_everywhere]
  obtain ⟨⟨c,S⟩,mem,rfl⟩ := seen
  exact ⟨LocalJudgments.beyond (i := 5) rfl (by decide),fun _ _ _ =>
    .published (supply c S mem)⟩

theorem sound {j : J (Names N) Ω} (supply : Supplies M D old)
    (proof : From (Issued old) ⟨Ω,hs,j⟩) :
    SupportedQuery D (codeSequent noParameters M numbers
      (allProved (rs := Judged) (B := Names N) ⟨Ω,hs,j⟩)) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have derived := (Ordinary.from_iff C _).mp proof
  refine derived (fun q => SupportedQuery D (codeSequent noParameters M numbers (allProved q))) ?_ ?_
  · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
      (((pageOf logicText).closed_logic (Names N) C _).mpr (OrdinaryClosure.closed M D))
  rintro ps q (law | ⟨_,seen⟩) _
  · refine OrdinaryClosure.beyond (statedBy_code numbers noParameters M (plain q.conclusion)) ?_
    cases law <;> exact (by decide +kernel : OrdinaryClosure.required logicText.judgments.length = false)
  · exact line M supply seen

theorem comparison (supply : Supplies M D old)
    (proof : From (Issued old) ⟨Ω,hs,convert a b t⟩) {U : Nat} {Γ : List Spec.LocalDecl}
    (ctx : LocalJudgments.Context D U Γ (written noParameters M hs)) :
    Comparison D U Γ (tree M a) (tree M b) (tree M t) := by
  let Δ := Ω.map (codeTy numbers.formers noParameters.number)
  have ok : LocalJudgments.Sound D
      ⟨Δ,written noParameters M hs,LocalJudgments.equation (tree M a) (tree M b) (tree M t)⟩ :=
    (sound M supply proof).core
  exact ok.comparison ctx

variable (C : GuardedPremises.Interpretation (Names N))
    {U : Nat} {A v : Expression N U}

theorem type_of (supply : Supplies M D old) (h : HasType C old v A) :
    ∃ x T, Reads D U 0 (tree M v) x ∧ Reads D U 0 (tree M A) T ∧ Typed D U [] x x T := by
  have proof : From (Issued old) ⟨_,Ordinary.context N U,convert v v A⟩ :=
    (Ordinary.from_iff C _).mpr h
  exact (comparison M supply proof (LocalSoundness.parameters M U)).diagonal

theorem formation {l : Level N U} (supply : Supplies M D old) (h : HasType C old A (Ordinary.sort l)) :
    ∃ T u, Reads D U 0 (tree M A) T ∧ Typed D U [] T T (.sort u) := by
  obtain ⟨_,_,read,sort,typed⟩ := type_of M C supply h
  change Reads D U 0 (LocalSyntax.sort (LevelAgreement.tree noParameters M l)) _ at sort
  generalize eq : LevelAgreement.tree noParameters M l = level at sort
  cases sort with
  | sort good => exact ⟨_,_,read,typed⟩

theorem proposition (supply : Supplies M D old) (h : HasType C old A prop) :
    ∃ T, Reads D U 0 (tree M A) T ∧ Typed D U [] T T (.sort .zero) := by
  obtain ⟨x,_,read,sort,typed⟩ := type_of M C supply h
  rw [sort.unique (.sort (l := VLevel.zero) trivial)] at typed
  exact ⟨x,read,typed⟩

end OrdinaryLibrary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
