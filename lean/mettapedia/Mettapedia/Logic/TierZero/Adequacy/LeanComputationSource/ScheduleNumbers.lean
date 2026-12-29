module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleAssumptions

/-!
# Natural number literals in a scheduled dictionary

The two elimination policies expose exactly the same owner and
constructor slots to numeral syntax. No numeric operation needs
to be installed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open CanonicalSchedule (Item)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open NumeralHeader (named)
open MotiveReading (reindex)
open UnseenValues (head sameHead sameLevel atLevel headSays saying primitive)
open QuotientMembers (eqHead quotHead classHead liftHead indHead member constructorOf)
open ConstructorLookup (first)
open HeadLevels (spine)
open CodedDerivations
open JudgmentsWithProofs (exists_interpretation pageOf)

open ConstructorLookup (following)
open NaturalEquations (zeroSlot succSlot)

variable {N : Type} {a : N} {large : Bool} {D : Index N} {old : Library N}
    {f : Key → N} {i : Item} {U : Nat}
    {u v : VLevel} {xs ys : List VLevel} {ci : ConstInfo}
    {p : Recursors.Policy}

theorem numeral_layout (known : Registered D.book a natDecl p)
    (label : D.route.numbers = a) (M : Places N) (U : Nat) :
    NumeralHeader.Layout a (D.book.scope M U) := by
  have unique : (PublishedNames.names natDecl).Nodup := (Subject.standard .large).distinct
  have typeAt : BlockNames.find natName (PublishedNames.entries natDecl) = some (.member 0) :=
    (PublishedNames.member_iff unique).mpr ⟨by decide,rfl⟩
  have zeroAt : BlockNames.find natZeroName (PublishedNames.entries natDecl) = some (.ctor 0 0) :=
    (PublishedNames.constructor_iff unique).mpr ⟨by decide,zeroSlot.ctor,List.mem_cons_self,rfl⟩
  have succAt : BlockNames.find natSuccName (PublishedNames.entries natDecl) = some (.ctor 0 1) :=
    (PublishedNames.constructor_iff unique).mpr ⟨by decide,succSlot.ctor,.tail _ List.mem_cons_self,rfl⟩
  refine ⟨known.call typeAt M U [] .zero,known.call zeroAt M U [] .zero,known.call succAt M U [] .zero,?_⟩
  intro i
  rw [← label]
  rfl

theorem natural_header (M : Places N) (U : Nat) (ordered : (old.map Prod.fst).Nodup)
    (seen : Listed f D old large (.standard .natural)) (label : D.route.numbers = f (.inl .natural)) :
    NumericImport.Family old (D.book.scope M U) (context N U) (named (f (.inl .natural))) := by
  have book := seen.found.found (g := .standard (CanonicalSchedule.numbers large)) rfl
  cases large with
  | false =>
    have layout := numeral_layout (p := Recursors.declared Group.small.features) book label M U
    exact NumeralHeader.from_library M layout ordered (e := EquationPermission.small) seen.present
  | true =>
    have layout := numeral_layout (p := Recursors.declared Group.large.features) book label M U
    exact NumeralHeader.from_library M layout ordered (e := EquationPermission.large) seen.present

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
