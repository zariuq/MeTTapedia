module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleDependencies

/-!
# Resolving the standard names in a mixed directory

A declared assumption keeps its direct name. The quotient uses one
address for four public names and places the target of its lifting
operation after the domain universe.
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

variable {N : Type} {a : N} {large : Bool} {D : Index N} {old : Library N}
    {f : Key → N} {i : Item} {U : Nat}
    {u v : VLevel} {xs ys : List VLevel} {ci : ConstInfo}

theorem Found.ordinary (seen : Found D a large (.standard i))
    (role : i ∈ ([.propositions,.classes,.choice] : List Item))
    (M : Places N) (U : Nat) (xs : List VLevel) :
    (D.book.scope M U).constantAt (CanonicalSchedule.owner i) xs = spine (LevelFacts.read M U) a xs := by
  let c := CanonicalSchedule.owner i
  have explicit : (D.owners a).select c = none := by
    change (D.cards a).kind.select c = _
    rw [seen.publication]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at role
    rcases role with rfl | rfl | rfl <;> rfl
  have raw : D.route.raw c = a := seen.primary
  have there : D.route.locate c = a := seen.position c (included _)
  have address : D.book.address c = (a,.ordinary) := by
    change IssuedDirectory.address D.owners D.route c = _
    rw [IssuedDirectory.address,there,explicit,raw]
  change D.book.atName M U c xs = _
  rw [PublicDirectory.Book.atName,address,HeadDirectory.ordinary]
  rfl

theorem Found.equality (seen : Found D a large (.standard .equality))
    (M : Places N) (U : Nat) (u : VLevel) :
    (D.book.scope M U).constantAt eqName [u] = eqHead (named a) (LevelFacts.read M U u) :=
  (seen.found (g := .standard .equality) rfl).call (role := .member 0)
    (c := eqName) ((PublishedNames.member_iff (Subject.standard .equality).distinct).mpr ⟨by decide,rfl⟩) M U [u] .zero

theorem Found.equivalence (seen : Found D a large (.standard .equivalence))
    (M : Places N) (U : Nat) :
    (D.book.scope M U).constantAt iffName [] = member (named a) first :=
  (seen.found (g := .standard .iff) rfl).call (role := .member 0)
    (c := iffName) ((PublishedNames.member_iff (Subject.standard .iff).distinct).mpr ⟨by decide,rfl⟩) M U [] .zero

theorem Found.existence (seen : Found D a large (.standard .existence))
    (M : Places N) (U : Nat) (u : VLevel) :
    (D.book.scope M U).constantAt nonemptyName [u] =
      member (atLevel (named a) (LevelFacts.read M U u)) first :=
  (seen.found (g := .standard .existence) rfl).call (role := .member 0)
    (c := nonemptyName) ((PublishedNames.member_iff (Subject.standard .existence).distinct).mpr ⟨by decide,rfl⟩) M U [u] .zero

variable (seen : Found D a large (.standard .quotient))
include seen

theorem Found.quotient {c : Name} {s : HeadDirectory.Site}
    (used : c ∈ exports (.standard .quotient)) (hit : IssuedDirectory.quotRole c = some s)
    (M : Places N) (U : Nat) (xs : List VLevel) {h : T (Names N) (params U) head}
    (spelled : IssuedDirectory.atOwner .quotient M U a s xs = some h) :
    (D.book.scope M U).constantAt c xs = h := by
  have there := seen.position c used
  refine IssuedDirectory.read D.owners D.route (s := s) M U xs ?_ ?_
  · rw [there]
    change (D.cards a).kind.select c = _
    rw [seen.publication]
    exact hit
  · rw [there]
    change IssuedDirectory.atOwner (D.cards a).kind M U a s xs = _
    rw [seen.publication]
    exact spelled

theorem Found.quot (M : Places N) (U : Nat) (u : VLevel) :
    (D.book.scope M U).constantAt quotName [u] = quotHead (atLevel (named a) (LevelFacts.read M U u)) :=
  seen.quotient (s := .part (.member 0)) List.mem_cons_self (by simp [IssuedDirectory.quotRole]) M U [u] rfl

theorem Found.classOf (M : Places N) (U : Nat) (u : VLevel) :
    (D.book.scope M U).constantAt quotMkName [u] = classHead (atLevel (named a) (LevelFacts.read M U u)) :=
  seen.quotient (s := .part (.ctor 0 0)) (.tail _ List.mem_cons_self)
    (by simp [IssuedDirectory.quotRole,quotName,quotMkName]) M U [u] rfl

theorem Found.lift (M : Places N) (U : Nat) (u v : VLevel) :
    (D.book.scope M U).constantAt quotLiftName [u,v] =
      liftHead (atLevel (named a) (LevelFacts.read M U u)) (LevelFacts.read M U v) :=
  seen.quotient (s := .part (.recursor 0)) (.tail _ (.tail _ List.mem_cons_self))
    (by simp [IssuedDirectory.quotRole,quotName,quotMkName,quotLiftName])
    M U [u,v] (IssuedDirectory.lift ..)

theorem Found.induct (M : Places N) (U : Nat) (u : VLevel) :
    (D.book.scope M U).constantAt quotIndName [u] = indHead (atLevel (named a) (LevelFacts.read M U u)) :=
  seen.quotient (s := .quotientInduction) (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    (by simp [IssuedDirectory.quotRole,quotName,quotMkName,quotLiftName,quotIndName])
    M U [u] (IssuedDirectory.induction_head ..)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
