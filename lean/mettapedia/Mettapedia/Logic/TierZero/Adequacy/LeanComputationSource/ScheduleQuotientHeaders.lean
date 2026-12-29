module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleQuotient

/-!
# All four quotient signatures in an arbitrary scheduled library

The lift takes the domain universe followed by the target. For a
name comparison both coordinates may vary by universe equivalence.
The declared equality head is read from the earlier publication.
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

variable {N : Type} {a : N} {large : Bool} {D : Index N} {old : Library N}
    {f : Key → N} {i : Item} {U : Nat}
    {u v : VLevel} {xs ys : List VLevel} {ci : ConstInfo}
    {b : N}

def Provides (M : Places N) (D : Index N) (old : Library N) (ci : ConstInfo) :=
  ∀ ⦃U xs ys⦄, HeadDirectory.Good U xs → HeadDirectory.Good U ys → xs.length = ci.uvars →
    List.Forall₂ (· ≈ ·) xs ys →
    Imported old (D.book.scope M U) (context N U) ci.name xs ys (ci.type.instL xs)

theorem Listed.compare {e : Entry} (seen : Listed f D old large e)
    (M : Places N) (left : HeadDirectory.Good U xs) (right : HeadDirectory.Good U ys)
    (pair : List.Forall₂ (· ≈ ·) xs ys) :
    From (Issued old) ⟨params U,context N U,sameHead (spine (LevelFacts.read M U) (f (key e)) xs)
      (spine (LevelFacts.read M U) (f (key e)) ys)⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (RecursorHeads.agree M C left right).mpr ⟨rfl,List.mem_map_of_mem seen.present,pair⟩

theorem two_levels (count : xs.length = 2) : ∃ u v, xs = [u,v] := by
  cases xs with
  | nil => cases count
  | cons u xs =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj count)
    exact ⟨u,v,rfl⟩

variable (M : Places N) (ordered : (old.map Prod.fst).Nodup)
include M ordered

theorem provided {n : Name} {A : Expr} {w : T (Names N) (params U) expr}
    {v : T (Names N) (params U) UnseenValues.value}
    (read : (reindex (D.book.scope M U) xs).write A = some w)
    (said : From (Issued old) ⟨params U,context N U,
      headSays ((D.book.scope M U).constantAt n xs) (saying w v)⟩)
    (same : From (Issued old) ⟨params U,context N U,
      sameHead ((D.book.scope M U).constantAt n xs) ((D.book.scope M U).constantAt n ys)⟩) :
    Imported old (D.book.scope M U) (context N U) n xs ys (A.instL xs) :=
  ⟨w,v,(MotiveReading.specialization _ _ _).symm.trans read,
    MixedAnswers.observe M ordered (fun _ m => m) said,MixedAnswers.observe M ordered (fun _ m => m) same⟩

theorem quotient_headers (eq : Found D (f (.inl .equality)) large (.standard .equality))
    (seen : Listed f D old large (.standard .quotient))
    (mem : ci ∈ Revision.quotientConstants .v438) :
    Provides M D old ci := by
  intro U xs ys left right count pair
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  simp only [Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp count
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp pair.length_eq.symm
    refine provided M ordered (n := quotName) (v := primitive)
      (QuotientMembers.write_quotientType (quotient_scope eq seen.found M U u [])) ?_ ?_
    · rw [seen.found.quot]
      exact QuotientMembers.quotientMember_from _ noParameters M (seen.quotient M (left u List.mem_cons_self))
    · rw [seen.found.quot,seen.found.quot]
      exact HeadIntroductions.member closed first (seen.compare M left right pair)
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp count
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp pair.length_eq.symm
    refine provided M ordered (n := quotMkName) (v := primitive)
      (QuotientMembers.write_quotMkType (quotient_scope eq seen.found M U u [])) ?_ ?_
    · rw [seen.found.classOf]
      exact QuotientMembers.classMember_from _ (seen.quotient M (left u List.mem_cons_self))
    · rw [seen.found.classOf,seen.found.classOf]
      exact HeadIntroductions.ctor closed first (HeadIntroductions.member closed first
        (seen.compare M left right pair))
  · obtain ⟨u,v,rfl⟩ := two_levels count
    obtain ⟨u',v',rfl⟩ := two_levels pair.length_eq.symm
    obtain ⟨uWF,rest⟩ := List.forall_mem_cons.mp left
    obtain ⟨uWF',rest'⟩ := List.forall_mem_cons.mp right
    have vWF := rest v List.mem_cons_self
    have vWF' := rest' v' List.mem_cons_self
    refine provided M ordered (n := quotLiftName) (v := primitive)
      (QuotientMembers.write_quotLiftType (quotient_scope eq seen.found M U u [v])) ?_ ?_
    · rw [seen.found.lift]
      exact QuotientMembers.liftMember_from _ (seen.quotient M uWF) (level M old vWF vWF rfl)
    · rw [seen.found.lift,seen.found.lift]
      cases pair with
      | cons h t =>
        cases t with
        | cons m _ =>
          have same := seen.compare M (xs := [u]) (ys := [u']) (List.forall_mem_singleton.mpr uWF)
            (List.forall_mem_singleton.mpr uWF') (.cons h .nil)
          exact RecursorHeads.congruence closed (HeadIntroductions.member closed first same)
            (level M old vWF vWF' m)
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp count
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp pair.length_eq.symm
    refine provided M ordered (n := quotIndName) (v := primitive)
      (QuotientMembers.write_quotIndType (quotient_scope eq seen.found M U u [])) ?_ ?_
    · rw [seen.found.induct]
      exact QuotientMembers.inductionMember_from _ (seen.quotient M (left u List.mem_cons_self))
    · rw [seen.found.induct,seen.found.induct]
      exact QuotientMembers.sameInduction_from _ (HeadIntroductions.member closed first
        (seen.compare M left right pair))

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
