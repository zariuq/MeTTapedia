module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationImport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalSession
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two equations released by the natural-number declaration

At each well-formed motive universe the same sealed source declaration yields the equations for zero and successor in the reference context. An absent universe and an exchanged constructor position are separate failures.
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

namespace NaturalEquations

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open UnseenValues (head convert)
open Files (Names Issued)
open Ordinary (From params context)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled)
open Spec Spec.Revision
open Spec.Revision.HistoryControls (admitted largeNat)
open NaturalPublication (Mode line header family)
open ThreeFamilies (Symbol M Base Host env)
open Spec.NatLitArith (litE natE)
open RecursorDeployment (Extension)
open ConstructorOrder (Slot)
open MotiveSpecialization (arguments)
open RecursorScope (issued)
open EquationRegistration (row)
open Lean4Lean (VLevel)

noncomputable section

theorem release :
    Extension .standard largeNat .v438 (FamilyControls.current largeNat) (admitted largeNat) := by
  have good := HistoryControls.natural.1
  simp only [HistoryControls.initial,Core.checkBlock,Bool.and_eq_true] at good
  exact .revised Theory.init (FamilyBasis.of_family (Core.family_sound (eqL := []) (fun _ m => nomatch m) good.1))

def page : PublicPage.Page M (FamilyControls.current largeNat) .v438 largeNat where
  input := RecursorDeployment.input release
  external := FamilyControls.nat_names
  src := env 0
  levels := rfl
  text := InductiveFiles.body header [family]
  written := by rfl
  first := natDecl.types[0]'(by decide)
  atFirst := rfl
  flags := {HistoryControls.plain with large := true}
  read := rfl

theorem header_eq : page.line = line .large := by
  exact (PropextAdmission.publish_zero_eq_self (N := Symbol) page.header).trans rfl

theorem canonical : DisplayedRecursor.Canonical natDecl := by
  apply DisplayedRecursor.criterion.mpr
  rfl

theorem used (F : Host) : Execution.Uses F .sealed [] page.line := by
  rw [header_eq]
  cases NaturalPublication.publishes .large F 0 with
  | publish _ _ asked _ _ => exact asked

abbrev scope := issued page 0
abbrev library := IssuedRecursor.update page 0 []
abbrev theory := admitted largeNat

theorem same_library : library = NaturalSession.library .large := by
  rw [library,IssuedRecursor.update,ite_eq_right (by decide),header_eq]
  rfl

def zeroSlot : Slot := ⟨0,0,⟨natZeroName,[],[],[]⟩⟩
def succSlot : Slot :=
  ⟨0,1,⟨natSuccName,[],[⟨natE,natE,.succ .zero,.recursive [] 0 []⟩],[]⟩⟩

theorem table : ConstructorOrder.table natDecl = [zeroSlot,succSlot] := by rfl

def enabled (i : Nat) (slot : Slot) (u : VLevel) :=
  MixedTransport.Enabled library theory 0 .safe scope [] (row largeNat page.policy i slot) [u]

theorem publish (F : Host) {u : VLevel} (wf : u.WF 0) :
    enabled 0 zeroSlot u ∧ enabled 1 succSlot u := by
  have admit {i : Nat} {s : Slot} (atSlot : (ConstructorOrder.table natDecl)[i]? = some s)
      (publicSlot : s.family = 0) : enabled i s u := by
    have publicMember : s.family < largeNat.d.norig := by rw [publicSlot]; decide +kernel
    exact EquationImport.original page 0 [] u F release (ContainerParameters.ordinary (by decide +kernel))
      canonical rfl (by simp) (by simp) (used F) wf atSlot rfl publicMember
  exact ⟨admit (by rw [table]; rfl) rfl,admit (by rw [table]; rfl) rfl⟩

theorem missing {i : Nat} {s : Slot} :
    ¬ MixedTransport.Enabled library theory 0 .safe scope [] (row largeNat page.policy i s) [] :=
  MixedTransport.Enabled.wrong_count (by intro eq; cases eq)

theorem successor_is_second :
    (ConstructorOrder.table natDecl)[0]? ≠ some succSlot := by
  rw [table]
  intro eq
  cases eq

end

end NaturalEquations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
