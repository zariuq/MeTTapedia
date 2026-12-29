module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedStep

/-!
# Two independent tests for the next scheduled command

On the source side the dependency test follows from actual scope.
The selected inference can reuse the previously scheduled lines.
On the reference side the same test follows from the signature.
The checked event transports because its entire set of public
names is vacant.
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
open SelectedSpine (Host)
open DeclarationOrder (Library)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)
open MixedArticleAgreement (publications questions)
open Execution (Checks)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {old : Library N} {t u : Theory} {i : N} {ci : ConstInfo}
    {e : Entry} {c : Command} {F : Host N}

variable {j : CanonicalSchedule.Item}

theorem ask_iff {role} :
    Verified t (actions large [.ask j role]) ↔ MixedArticleAgreement.Question .standard t (CanonicalSchedule.event large j) := by
  rw [Verified,actions,actions,publications,publications,questions,questions,List.forall_mem_cons]
  exact ⟨fun h => h.2.1,fun h => ⟨.empty,h,by nofun⟩⟩

theorem publish_iff :
    Verified t (actions large [.publish e]) ↔ Admits .standard t (event large e) := by
  refine ⟨fun h => ?_,fun h => ⟨.next h .empty,by nofun⟩⟩
  cases h.1 with | next first _ => exact first

theorem reuse_question (more : Grows t u)
    (role : j ∈ ([.propositions,.classes,.choice] : List CanonicalSchedule.Item))
    (ok : MixedArticleAgreement.Question .standard t (CanonicalSchedule.event large j)) :
    MixedArticleAgreement.Question .standard u (CanonicalSchedule.event large j) := by
  have grow {item : ConstInfo} (yes : MixedArticleAgreement.Question .standard t (.constant item)) :
      MixedArticleAgreement.Question .standard u (.constant item) :=
    ⟨yes.1,DeclarationGrowth.single more yes.1 yes.2⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at role
  rcases role with rfl | rfl | rfl <;> exact grow ok

namespace State

variable (site : State M D f large all xs old t)
include site

theorem reference_step (cut : List.IsPrefix (xs ++ [c]) all) :
    Verified t (actions large [c]) ↔ ordered [] (xs ++ [c]) = true := by
  obtain ⟨stored,_,run⟩ := site.sorted
  cases c with
  | ask j role =>
    rw [ask_iff]
    refine ⟨fun ok => (next_order site.good _).mpr ?_,fun good =>
      reuse_question run.state.grows role (ask_iff.mp (accepted large good))⟩
    rw [ordered,ordered,Bool.and_true]
    exact site.standard.dependencies (i := j) (large := large) ok
  | publish entry =>
    rw [publish_iff]
    refine ⟨fun step => (next_order site.good _).mpr ?_,fun good =>
      (PublicationOrder.reuse run.state.grows run.state.history.valid
        (declares large good)).mpr (site.available cut good)⟩
    rw [ordered,ordered,Bool.and_true,Bool.and_eq_true]
    constructor
    · rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
      intro seen
      have k := right_keys cut (show key entry ∈ keys [.publish entry] from List.mem_cons_self)
      obtain ⟨_,hit⟩ := (site.agrees k).mpr seen
      have primary := BranchSchedule.included entry
      rw [← exported large t entry] at primary
      obtain ⟨ci,member,eq⟩ := List.mem_map.mp primary
      rw [← eq,step.names.1 ci member] at hit
      cases hit
    · cases entry with
      | family => rfl
      | standard i =>
        exact site.standard.dependencies (i := i) (large := large) (MixedArticleAgreement.question step)

theorem source_step (cut : List.IsPrefix (xs ++ [c]) all) (F : Host N) :
    Checks F .open old (article f large [c]) ↔ ordered [] (xs ++ [c]) = true := by
  have one : Distinct f [c] := fun _ h _ k =>
    site.prepared.assigned.distinct _ (right_keys cut h) _ (right_keys cut k)
  have visible := scope_at (old := old.map Prod.fst) (past := past xs) one
    (fun _ m => site.source (right_keys cut m)) large
  have scope := visible.trans (next_order site.good _).symm
  refine ⟨fun h => scope.mp (DeclarationOrder.scoped_steps h),?_⟩
  intro good
  have scheduled := (criterion M (site.prepared.prefix_labels cut).distinct large F).mpr good
  rw [article_append] at scheduled
  have later := ((split_checks M _ _).mp scheduled).2
  have inside := scope.mpr good
  cases c with
  | ask =>
    cases later with
    | require _ test _ =>
      exact .require inside.1 (test.reuse F (fun _ h => site.retains h)) .empty
  | publish =>
    cases later with
    | publish _ _ test _ _ =>
      exact .publish inside.1.1 inside.1.2 (test.reuse F (fun _ h => site.retains h)) (.same _) .empty

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
