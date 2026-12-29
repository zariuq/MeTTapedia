module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleVocabulary

/-!
# Opening a scheduled quotient

Its single declaration parameter is the universe of the quotient
domain. The lifting constant also accepts a target. The output sort
used for the quotient and the equality in soundness comes from the
same revision rule.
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

open QuotientAgreement (answer)
open QuotientMembers (quotientScheme QuotientScope)
open UnseenValues (forLevels zeroAt)
open QuotientAdmission (u0)

variable {N : Type} {a : N} {large : Bool} {D : Index N} {old : Library N}
    {f : Key → N} {i : Item} {U : Nat}
    {u v : VLevel} {xs ys : List VLevel} {ci : ConstInfo}
    {b : N}

theorem one_level (M : Places N) (U : Nat) :
    LevelFacts.read M U (.succ .zero) = Elimination.oneAt noSorts := by
  rw [LevelFacts.read,PageLevels.encode_at]
  rfl

theorem computed_level (M : Places N) (U : Nat) (u : VLevel) :
    LevelFacts.read M U (Revision.quotSort .v438 u) = answer .v438 (LevelFacts.read M U u) := by
  rw [LevelFacts.read,PageLevels.encode_at,
    PageLevels.encode_at M (LevelFacts.order U) u,QuotientAgreement.answer_encode]

theorem quotient_line (f : Key → N) (large : Bool) :
    line f large (.standard .quotient) =
      forLevels (quotientScheme (named (f (.inl .equality))) u0 .v438) := by
  rfl

theorem level (M : Places N) (old : Library N) (left : u.WF U) (right : v.WF U) (same : u ≈ v) :
    From (Issued old) ⟨params U,context N U,sameLevel (LevelFacts.read M U u) (LevelFacts.read M U v)⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (LevelFacts.levels M C old left right).mpr same

theorem Listed.quotient (seen : Listed f D old large (.standard .quotient))
    (M : Places N) (wf : u.WF U) :
    From (Issued old) ⟨params U,context N U,headSays
      (atLevel (named (f (.inl .quotient))) (LevelFacts.read M U u))
      (quotientScheme (named (f (.inl .equality))) (LevelFacts.read M U u) .v438)⟩ := by
  have line := seen.present
  rw [quotient_line] at line
  have opened := (HeadIntroductions.seen (facts := context N U) line).2
  exact HeadInstantiation.sufficient (.step opened (level M old wf wf rfl))

variable (eq : Found D a large (.standard .equality)) (quot : Found D b large (.standard .quotient))
include eq quot

theorem quotient_scope (M : Places N) (U : Nat) (u : VLevel) (ls : List VLevel) :
    QuotientScope (reindex (D.book.scope M U) (u::ls)) .v438
      (atLevel (named b) (LevelFacts.read M U u)) (named a) (LevelFacts.read M U u)
      (LevelFacts.read M U ((VLevel.param 1).inst (u::ls))) where
  zero := LevelFacts.zero M U
  param0 := rfl
  param1 := rfl
  quotSort := computed_level M U u
  quotConst := quot.quot M U u
  quotMkConst := quot.classOf M U u
  eqAtV := eq.equality M U _

omit quot in
theorem sound_level (M : Places N) (U : Nat) (u : VLevel) :
    (reindex (D.book.scope M U) [u]).constantAt eqName [Revision.quotSort .v438 (.param 0)] =
      eqHead (named a) (answer .v438 (LevelFacts.read M U u)) := by
  rw [← computed_level]
  exact eq.equality M U _

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
