module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNumbers

/-!
# Every signature of a scheduled library

The directory is constructed from the input order. The proof
covers all eight standard topics and every finite mutual graph.
The signature theorem permits an earlier list of unrelated lines,
provided that addresses in the resulting library are unique.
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


variable {N : Type} [DecidableEq N] {f : Key → N} {large : Bool} {D : Index N} {old : Library N}
    {xs : List Command} {e : Entry} {g : Subject} {i : Item} {ci : ConstInfo}
    {U : Nat} {ls ms : List VLevel}

omit [DecidableEq N] in
theorem posted (large : Bool) (used : e ∈ published xs) :
    event large e ∈ publications (actions large xs) := by
  rw [issued]
  exact List.mem_map_of_mem used

theorem stationary (large : Bool) (e : Entry)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e)) :
    ci.hideProof = ci ∧ ci.deltaValue? = none := by
  cases family : subject large e with
  | some g =>
    rw [(described family id).1] at member
    have facts := TypeFormation.public_flags g.actual member
    exact ⟨facts.1,facts.2.2.2⟩
  | none =>
    cases e with
    | family => cases family
    | standard i =>
      cases i with
      | equality | equivalence | existence | natural => cases family
      | quotient =>
        change ci ∈ Revision.quotientConstants .v438 at member
        simp only [Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,List.mem_nil_iff,or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
      | propositions | classes | choice =>
        obtain rfl := List.mem_singleton.mp member
        exact ⟨rfl,rfl⟩

variable (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
    (unique : ((after old (article f large xs)).map Prod.fst).Nodup)
include one good unique

theorem at_family (used : e ∈ published xs) (family : subject large e = some g) :
    Receives M (directory f large xs D).book (after old (article f large xs))
      (finalTheory large xs) g.request := by
  have found := posted large used
  rw [(described family f).1] at found
  exact with_prefix M D one good large (ys := []) unique ((reference large).mpr good).1 found

theorem provides (used : e ∈ published xs)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e)) :
    Provides M (directory f large xs D) (after old (article f large xs)) ci := by
  cases family : subject large e with
  | some g =>
    rw [(described family f).1] at member
    have read := at_family M D one good unique used family
    exact fun _ _ _ l r arity pair =>
      (read.records member l r arity (pair.length_eq.symm.trans arity)).mpr pair
  | none =>
    have here := listed large D old one good used
    have dep {i : Item} (pub : Entry.standard i ∈ published xs) {j : Item}
        (need : j ∈ CanonicalSchedule.dependencies i) :=
      (listed large D old one good (required good pub need)).found
    cases e with
    | family => cases family
    | standard i =>
      cases i with
      | equality | equivalence | existence | natural => cases family
      | quotient =>
        exact quotient_headers M unique (dep used List.mem_cons_self) here member
      | propositions =>
        obtain rfl := List.mem_singleton.mp member
        exact proposition_header M unique (dep used List.mem_cons_self)
          (dep used (.tail _ List.mem_cons_self)) here
      | classes =>
        obtain rfl := List.mem_singleton.mp member
        exact sound_header M unique (dep used List.mem_cons_self)
          (dep used (.tail _ List.mem_cons_self)) here
      | choice =>
        obtain rfl := List.mem_singleton.mp member
        exact choice_header M unique (dep used List.mem_cons_self) here

omit one unique [DecidableEq N] in
theorem lookup_source {n : Name} (large : Bool) (hit : (finalTheory large xs).visible.lookup n = some ci) :
    ∃ e ∈ published xs, ci ∈ LeanDeclarations.Revised.records .empty (event large e) ∧ ci.name = n := by
  have valid := (library large good).2.1.valid
  rw [Theory.visible,valid.revision] at hit
  change ((finalTheory large xs).env.lookup n).map ConstInfo.hideProof = some ci at hit
  obtain ⟨c,read,rfl⟩ := Option.map_eq_some_iff.mp hit
  rcases (NameCoverage.lookup Theory.init ((reference large).mpr good).1).mp read with ⟨given,eq⟩ | missing
  · rw [issued] at given
    obtain ⟨entry,atEntry,member⟩ := List.mem_flatMap.mp given
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp atEntry
    rw [(stationary large e member).1]
    exact ⟨e,used,member,eq⟩
  · cases missing

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
