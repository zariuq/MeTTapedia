module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleQuotientHeaders

/-!
# The public assumption signatures

All three roles are read in the final dictionary. The named
arguments of each assumption come from its own dependencies.
Soundness uses equality at the computed quotient sort.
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

open MixedAnswers (Imported)
open UnseenValues (expr assumed)
open HeadDirectory (Good)
open QuotientMembers (quotientScheme QuotientScope)
open StandardInstallation (propRecord soundRecord choiceRecord)
open StandardQuestions (propext sound choose)
open QuotientAgreement (answer)
open QuotientMembers (soundType)
open QuotientAdmission (u0)
open ChoiceAdmission (choiceType)
open PropextAdmission (propextType)
open UnseenValues (forLevels)

variable {N : Type} {a : N} {large : Bool} {D : Index N} {old : Library N}
    {f : Key → N} {i : Item} {U : Nat}
    {u v : VLevel} {xs ys : List VLevel} {ci : ConstInfo}

theorem assumed_pair (M : Places N) (seen : Listed f D old large (.standard i))
    (role : i ∈ ([.propositions,.classes,.choice] : List Item))
    (left : HeadDirectory.Good U xs) (right : HeadDirectory.Good U ys)
    (pair : List.Forall₂ (· ≈ ·) xs ys) :
    From (Issued old) ⟨params U,context N U,sameHead
      ((D.book.scope M U).constantAt (CanonicalSchedule.owner i) xs)
      ((D.book.scope M U).constantAt (CanonicalSchedule.owner i) ys)⟩ := by
  rw [seen.found.ordinary role,seen.found.ordinary role]
  exact seen.compare M left right pair

variable (M : Places N) (ordered : (old.map Prod.fst).Nodup)
include M ordered

theorem proposition_header (eq : Found D (f (.inl .equality)) large (.standard .equality))
    (iff : Found D (f (.inl .equivalence)) large (.standard .equivalence))
    (seen : Listed f D old large (.standard .propositions)) : Provides M D old propRecord := by
  intro U xs ys left right count pair
  obtain rfl := List.length_eq_zero_iff.mp count
  obtain rfl := List.length_eq_zero_iff.mp pair.length_eq.symm
  have scope : PropextAdmission.PropextScope (reindex (D.book.scope M U) [])
      (named (f (.inl .equivalence))) (atLevel (named (f (.inl .equality))) (Elimination.oneAt noSorts)) := by
    refine ⟨LevelFacts.zero M U,iff.equivalence M U,?_⟩
    rw [← one_level M U]
    exact eq.equality M U _
  have role : Item.propositions ∈ ([.propositions,.classes,.choice] : List Item) := by decide
  refine provided M ordered (n := CanonicalSchedule.owner .propositions) (v := assumed)
    (PropextAdmission.write_propextType scope) ?_ (assumed_pair M seen role left right pair)
  rw [seen.found.ordinary role]
  exact (HeadIntroductions.seen (facts := context N U) seen.present).2

theorem choice_header (nonempty : Found D (f (.inl .existence)) large (.standard .existence))
    (seen : Listed f D old large (.standard .choice)) : Provides M D old choiceRecord := by
  intro U xs ys left right count pair
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp count
  have scope : ChoiceAdmission.ChoiceScope (reindex (D.book.scope M U) [u])
      (atLevel (named (f (.inl .existence))) (LevelFacts.read M U u)) (LevelFacts.read M U u) :=
    ⟨rfl,nonempty.existence M U u⟩
  have role : Item.choice ∈ ([.propositions,.classes,.choice] : List Item) := by decide
  refine provided M ordered (n := CanonicalSchedule.owner .choice) (v := assumed)
    (ChoiceAdmission.write_choiceType scope) ?_ (assumed_pair M seen role left right pair)
  rw [seen.found.ordinary role]
  have line := (HeadIntroductions.seen (facts := context N U) seen.present).2
  have wf := left u List.mem_cons_self
  exact HeadInstantiation.sufficient (.step line (level M old wf wf rfl))

theorem sound_header (eq : Found D (f (.inl .equality)) large (.standard .equality))
    (quot : Found D (f (.inl .quotient)) large (.standard .quotient))
    (seen : Listed f D old large (.standard .classes)) : Provides M D old soundRecord := by
  intro U xs ys left right count pair
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp count
  have role : Item.classes ∈ ([.propositions,.classes,.choice] : List Item) := by decide
  refine provided M ordered (n := CanonicalSchedule.owner .classes) (v := assumed)
    (QuotientMembers.write_soundType (quotient_scope eq quot M U u []) (sound_level eq M U u)) ?_
    (assumed_pair M seen role left right pair)
  rw [seen.found.ordinary role]
  have line := (HeadIntroductions.seen (facts := context N U) seen.present).2
  have wf := left u List.mem_cons_self
  exact HeadInstantiation.sufficient (.step line (level M old wf wf rfl))

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
