module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RawTyping
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

/-!
# Public names of the independent groups and standard roles

Each item occupies one source address. The records reserved at that
address include its constructors and recursor, or all four quotient
constants. Changing the natural eliminator does not change this
list. Distinct items have disjoint public names.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open LeanDeclarations.Revised (records)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open StandardInstallation (propRecord soundRecord choiceRecord)
open CanonicalFamilies (Group)
open PublicationSlots (Slot Paired)
open RawPublications (Reserved)
open RawArticle (Submission)
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open DeclarationOrder (Library)

namespace CanonicalSchedule

noncomputable section

inductive Item
  | equality
  | equivalence
  | existence
  | quotient
  | propositions
  | classes
  | choice
  | natural
  deriving DecidableEq, Inhabited

def owner : Item → Name
  | .equality => eqName
  | .equivalence => iffName
  | .existence => nonemptyName
  | .quotient => quotName
  | .propositions => propextName
  | .classes => quotSoundName
  | .choice => choiceName
  | .natural => natName

def numbers (large : Bool) : Group := if large then .large else .small

def event (large : Bool) : Item → Event
  | .equality => Group.equality.event
  | .equivalence => Group.iff.event
  | .existence => Group.existence.event
  | .quotient => .quotient
  | .propositions => .constant propRecord
  | .classes => .constant soundRecord
  | .choice => .constant choiceRecord
  | .natural => (numbers large).event

def exports : Item → List Name
  | .equality => [eqName,eqReflName,Lean4Lean.recName eqName]
  | .equivalence => [iffName,iffIntroName,Lean4Lean.recName iffName]
  | .existence => [nonemptyName,nonemptyIntroName,Lean4Lean.recName nonemptyName]
  | .quotient => [quotName,quotMkName,quotLiftName,quotIndName]
  | .propositions => [propextName]
  | .classes => [quotSoundName]
  | .choice => [choiceName]
  | .natural => [natName,natZeroName,natSuccName,Lean4Lean.recName natName]

theorem exported (large : Bool) (t : Theory) (i : Item) :
    (records t (event large i)).map ConstInfo.name = exports i := by
  cases i <;> try rfl
  cases large <;> rfl

theorem included (i : Item) : owner i ∈ exports i := by cases i <;> exact List.mem_cons_self

def catalogue : List Item :=
  [.equality,.equivalence,.existence,.quotient,.propositions,.classes,.choice,.natural]

theorem listed (i : Item) : i ∈ catalogue := by cases i <;> decide

theorem unique_names : (catalogue.flatMap exports).Nodup :=
  nodup_of_namesNodupB (by decide +kernel)

theorem distinct (i : Item) : (exports i).Nodup :=
  (List.nodup_flatMap.mp unique_names).1 i (listed i)

theorem apart (i j : Item) (ne : i ≠ j) : List.Disjoint (exports i) (exports j) := by
  let _ : Std.Symm (fun a b => List.Disjoint (exports a) (exports b)) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have split : catalogue.Pairwise (fun a b => List.Disjoint (exports a) (exports b)) :=
    (List.nodup_flatMap.mp unique_names).2
  exact split.forall (listed i) (listed j) ne

variable {N : Type}

def alphabet (f : Item → N) : Symbol → N
  | 0 => f .equality
  | 1 => f .equivalence
  | 2 => f .existence
  | 3 => f .quotient
  | 4 => f .propositions
  | 5 => f .classes
  | 6 => f .choice

def original (large : Bool) : Item → Files.Says Symbol
  | .equality => Group.equality.line
  | .equivalence => Group.iff.line
  | .existence => Group.existence.line
  | .quotient => StandardQuestions.quotient .v438
  | .propositions => StandardQuestions.propext
  | .classes => StandardQuestions.sound (QuotientAgreement.answer .v438 QuotientAdmission.u0)
  | .choice => StandardQuestions.choose
  | .natural => (numbers large).line

def line (f : Item → N) (large : Bool) (i : Item) : Files.Says N :=
  NameTransport.move (alphabet f) (original large i)

def refer (f : Item → N) (i : N) : Name := owner (Function.invFun f i)

def slot (f : Item → N) (large : Bool) (i : Item) : Slot N :=
  ⟨f i,line f large i,owner i,event large i⟩

variable {f : Item → N} {t : Theory} {old : Library N} {M : Places N}

theorem submission (large : Bool) (i : Item) :
    Submission M (alphabet f) .standard old t .open (owner i) (line f large i) (event large i) := by
  cases i with
  | equality => exact .family .equality
  | equivalence => exact .family .iff
  | existence => exact .family .existence
  | quotient => exact .quotient
  | propositions => exact .role .propositions (.inl rfl)
  | classes => exact .role .classes (.inl rfl)
  | choice => exact .role .choice (.inl rfl)
  | natural =>
    cases large
    · exact .family .small
    · exact .family .large

theorem reserved (one : Function.Injective f) (large : Bool) (i : Item) :
    Reserved (alphabet f) t (f i) (line f large i) (event large i) := by
  have paired (j : Item) : Paired (slot f large j) t (f i) (line f large i) (event large i) := by
    by_cases same : i = j
    · subst j
      exact .inl ⟨rfl,rfl,rfl⟩
    refine .inr ⟨fun h => same (one h),?_⟩
    rw [exported]
    exact fun hit => apart i j same hit (included j)
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact paired .equality
  · exact paired .equivalence
  · exact paired .existence
  · exact paired .quotient

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
