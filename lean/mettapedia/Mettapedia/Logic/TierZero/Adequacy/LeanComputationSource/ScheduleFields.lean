module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleConversion

/-!
# Locating the record projection permissions of a mixed schedule

Only the equivalence record publishes a projection or a structure
eta permission. Both bits are read from the installed feature
directory. This remains true under arbitrary interleavings of
the mutually recursive families.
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

open MixedArticleAgreement (publications)

variable {n : Name} {flags : Features} {g : Subject} {large : Bool} {e : Entry}
    {xs : List Command} {t : Theory}

theorem Subject.common (g : Subject) :
    ∀ a ∈ g.request.explicit.getD [], a = g.features := by
  cases g with
  | standard g => cases g <;> exact List.forall_mem_singleton.mpr rfl
  | branches g =>
    intro a h
    exact (List.mem_replicate.mp h).2

theorem point (seen : subject large e = some g) (hit : g.request.lookup n = some flags)
    (allowed : flags.projections = true ∨ flags.eta = true) :
    e = .standard .equivalence ∧ n = iffName := by
  obtain ⟨⟨ty,a⟩,atType,rfl⟩ := Option.map_eq_some_iff.mp hit
  have exactName := List.find?_some atType
  have name : ty.name = n := nameEqB_iff.mp exactName
  obtain ⟨inside,issued⟩ := List.of_mem_zip (List.mem_of_find?_eq_some atType)
  have same := g.common a issued
  change a.projections = true ∨ a.eta = true at allowed
  rw [same] at allowed
  cases e with
  | family => cases seen; cases allowed <;> contradiction
  | standard i =>
    cases i <;> cases seen
    · cases allowed <;> contradiction
    · obtain rfl := List.mem_singleton.mp inside
      exact ⟨rfl,name.symm⟩
    · cases allowed <;> contradiction
    · cases large <;> cases allowed <;> contradiction

theorem lookup_feature (large : Bool) (e : Entry)
    (hit : ((event large e).commit t).index n = some flags)
    (allowed : flags.projections = true ∨ flags.eta = true) :
    t.index n = some flags ∨ e = .standard .equivalence ∧ n = iffName := by
  cases seen : subject large e with
  | some g =>
    rw [(described seen id).1] at hit
    change g.request.extend t.index n = some flags at hit
    rw [Request.extend] at hit
    cases index : g.request.lookup n with
    | none => rw [index] at hit; exact .inl hit
    | some a =>
      rw [index] at hit
      cases hit
      exact .inr (point seen index allowed)
  | none =>
    cases e with
    | family => cases seen
    | standard i => cases i <;> cases seen <;> exact .inl hit

theorem index_feature (large : Bool) (xs : List Command)
    (hit : (result t (publications (actions large xs))).index n = some flags)
    (allowed : flags.projections = true ∨ flags.eta = true) :
    t.index n = some flags ∨ Entry.standard .equivalence ∈ published xs ∧ n = iffName := by
  induction xs generalizing t with
  | nil => exact .inl hit
  | cons c _ ih =>
    cases c with
    | ask => exact ih hit
    | publish item =>
      rw [actions,publications,result,List.foldl_cons,Event.next_eq] at hit
      rcases ih (t := (event large item).commit t) hit with first | ⟨seen,rfl⟩
      · rcases lookup_feature large item first allowed with prior | ⟨rfl,rfl⟩
        · exact .inl prior
        · exact .inr ⟨List.mem_cons_self,rfl⟩
      · exact .inr ⟨.tail _ seen,rfl⟩

theorem fields (large : Bool) (good : ordered [] xs = true)
    (allowed : (finalTheory large xs).allow Features.projections n = true ∨
      (finalTheory large xs).allow Features.eta n = true) :
    Entry.standard .equivalence ∈ published xs ∧ n = iffName := by
  have rev := (library large good).2.1.valid.revision
  simp only [Theory.allow,rev,show (Revision.v438 == .v436) = false from rfl,
    Bool.false_or,Option.any_eq_true] at allowed
  rcases allowed with ⟨a,hit,grant⟩ | ⟨a,hit,grant⟩
  · exact (index_feature large xs hit (.inl grant)).resolve_left (by nofun)
  · exact (index_feature large xs hit (.inr grant)).resolve_left (by nofun)

theorem inactive (large : Bool) (good : ordered [] xs = true)
    (absent : Entry.standard .equivalence ∉ published xs) (n : Name) :
    (finalTheory large xs).allow Features.projections n = false ∧
      (finalTheory large xs).allow Features.eta n = false :=
  ⟨Bool.eq_false_iff.mpr (fun h => absent (fields large good (n := n) (.inl h)).1),
    Bool.eq_false_iff.mpr (fun h => absent (fields large good (n := n) (.inr h)).1)⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
