module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientLaw

/-!
# Complete conversion entries after an ordered mixed schedule

Every signature, computation, and literal owner is reconstructed from
the same published article. The quotient law is derived using only
the two needed signatures. No conversion entry for that law is used
in its own construction.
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

open DeclarationOrder (after)
open MixedArticleAgreement (publications)
open StandardInstallation (propRecord soundRecord choiceRecord)
open MixedAnswers (Imported)

open PrimitiveEquation (Row)
open ConversionLibrary (Entries)

variable {xs : List Command} {large : Bool} {U : Nat}
    {N : Type} [DecidableEq N] {f : Key → N}

theorem posted_quotient (large : Bool) (used : Event.quotient ∈ publications (actions large xs)) :
    Entry.standard .quotient ∈ published xs := by
  rw [issued] at used
  obtain ⟨entry,member,eq⟩ := List.mem_map.mp used
  cases entry with
  | family => cases eq
  | standard i => cases i <;> cases eq; exact member

variable (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
include one good

theorem quotient_row {u v : VLevel} (large : Bool)
    (used : Event.quotient ∈ publications (actions large xs)) (left : u.WF U) (right : v.WF U) :
    Row (after [] (article f large xs)) ((directory f large xs D).book.scope M U)
      (context N U) quotEqn [u,v] := by
  have quot := posted_quotient large used
  have eq := required good quot (j := .equality) List.mem_cons_self
  have ordered := ordered_lines large one good
  have eqType := provides M D one good ordered eq
    (ci := .inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false)
    List.mem_cons_self
  have lifting := provides M D one good ordered quot (ci := .quotInfo quotLiftName 2 canonicalQuotLiftType .lift)
    (.tail _ (.tail _ List.mem_cons_self))
  have wf : HeadDirectory.Good U [u,v] := by simp [HeadDirectory.Good,left,right]
  have scope : HeadDirectory.Good U [v] := List.forall_mem_singleton.mpr right
  exact OpenEquation.primitive ordered (listed large D [] one good quot) left right
    (eqType scope scope rfl (forall₂_equiv_refl _)) (lifting wf wf rfl (forall₂_equiv_refl _))

theorem entries (large : Bool) (U : Nat) :
    Entries M (after [] (article f large xs)) (finalTheory large xs) U .safe
      ((directory f large xs D).book.scope M U) where
  levels := rfl
  signatures := fun _ _ _ _ => signature M D one good large
  bodies := by
    intro n ls ci v entry body
    rw [no_value large good entry.seen] at body
    cases body
  equations := by
    intro df ls active _ _ _ _ wf count
    rcases rows M D one good large active wf count with ⟨used,rfl⟩ | actual
    · obtain ⟨u,v,rfl⟩ := two_levels count
      exact quotient_row M D one good large used (wf u List.mem_cons_self)
        (wf v (.tail _ List.mem_cons_self))
    · exact actual
  numbers := fun visible => ⟨_,numerals M D one good large U visible⟩
  earlier := by
    intro before
    cases (library large good).2.1.valid.revision.symm.trans before

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
