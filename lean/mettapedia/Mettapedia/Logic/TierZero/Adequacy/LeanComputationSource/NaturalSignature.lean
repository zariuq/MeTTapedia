module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalAddition
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PieceDeclaration
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A binary definition in the one-entry library

The signature and the implementation each use just the published inductive block. The two binders of the implementation refer to the first argument under the second one.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace NaturalSignature

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const saying defined headSays)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned)
open Spec Spec.Revision
open Spec.Revision.HistoryControls (admitted largeNat)
open NaturalPublication (line header family oneLevel mode)
open ThreeFamilies (Symbol M Base Host)
open Spec.NatLitArith (litE natE zeroE succE succC)
open Spec.CheckControls (motive succMinor tNat tZ tS)
open NaturalEquations (page release scope library theory zeroSlot succSlot)
open IndependentWitnesses (Piece)
open NaturalMembers (Proof aligned closed)
open OpenContributions (Extension)
open Elimination (inside)
open Lean4Lean (VLevel)

open Spec.NatLitArith (binTy)
open Spec.CheckControls (addVal)
open Spec.Revision.LiteralFunctions (apply₂ call)
open NaturalRecursion

open NaturalMembers (typeOf)
open AppliedFamily (field appAt)
open FieldIndices.Scope (lam)
open QuotientMembers (constructorOf)
open Articles (publishing)

noncomputable section

def statement := field typeOf (field (under typeOf) (under (under typeOf)))

abbrev app {Ω : List (Ty H Empty)} (x y : T Base Ω expr) := appAt noSorts x y

def constantMotive := lam typeOf (under typeOf)
def nextMethod := lam typeOf (lam (app (under constantMotive) (.var .zero))
  (app (under (under (const (constructorOf NaturalMembers.nat (following first))))) (.var .zero)))

def callStep := app (const (PublicAnswers.record page 0 one 0)) constantMotive

def value := lam typeOf (lam (under typeOf)
  (app (app (app (under (under callStep)) (.var (.succ .zero))) (under (under nextMethod)))
    (.var .zero)))

def lineAt := saying statement (defined value)

theorem recursor_at :
    scope.constantAt (Lean4Lean.recName natName) [one] = PublicAnswers.record page 0 one 0 :=
  RecursorScope.called page 0 one (i := 0) (by decide +kernel)

set_option smartUnfolding true in
theorem write_statement : scope.write (binTy natE) = some statement := by
  simp only [binTy,natE,Scope.write,Scope.push,NaturalMembers.layout.1]
  rfl

set_option smartUnfolding true in
theorem write_value : scope.write addVal = some value := by
  simp only [addVal,succMinor,motive,tNat,tS,Scope.write,Scope.push,NaturalMembers.layout.1,
    NaturalMembers.layout.2.2,recursor_at]
  rfl

/-- All names in the term come from the natural numbers entry.
In particular its future name is not mentioned by the value. -/
theorem ready (q : Articles.Policy) :
    (publishing Symbol q).Over (library.map Prod.fst) (s := (publishing Symbol q).entry) lineAt := by
  rw [NaturalEquations.same_library]
  intro c unused
  fin_cases c <;> first | exact (unused (by decide +kernel)).elim | rfl

abbrev rank : VLevel := .imax one (.imax one one)

theorem formation : Proof (binTy natE) (binTy natE) (.sort rank) := by
  have p := NaturalAddition.initial_scope
  refine OpenContributions.product p (levels p one (.imax one one)) (nat p) ?_
  intro _ _ inner
  exact OpenContributions.product inner (levels inner one one) (nat inner)
    (fun _ _ deeper => nat deeper)

theorem request (F : Host) :
    PieceDeclaration.Request (U := 0) M library theory scope (binTy natE) addVal rank :=
  ⟨fun _ => rfl,by decide +kernel,by decide +kernel,formation,
    NaturalAddition.signature F NaturalAddition.initial_scope⟩

end

end NaturalSignature
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
