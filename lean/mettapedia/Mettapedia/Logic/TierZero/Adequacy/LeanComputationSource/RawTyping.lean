module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RawQuestions

/-!
# An exact typing criterion for interleaved submissions

Publication adds the emitted records before the next question.
A test of an unpublished statement adds nothing. Once the source
and reference names have been checked, a mixed article in this
presentation has exactly the remaining term comparisons listed
by `pending`.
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
open Revision (Theory)
open Revision.Core (Event result)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open StandardDirectory (Directory)
open DeclarationOrder (Library)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open Execution (Checks)
open MixedArticleAgreement (Action publications questions Question)
open IndependentFamilies (Sequence)
open RawPublications (Fits)
open SelectedSpine (Host)
open UnseenValues (AlikeLists)
open LeanDeclarations.Revised (Admits Builds collect)

namespace RawArticle

noncomputable section

theorem pending_append (t : Theory) (xs ys : List Action) :
    pending t (xs ++ ys) = pending t xs ++ pending (result t (publications xs)) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons step xs ih =>
    cases step with
    | ask e =>
      rw [List.cons_append,pending,pending,publications,List.append_assoc,ih]
    | publish e =>
      rw [List.cons_append,pending,pending,publications,result,List.foldl_cons,Event.next_eq,
        List.append_assoc,ih]
      rfl

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {old short : Library N} {t : Theory} {p : Policy} {ss : Steps N p} {xs : List Action}

theorem File.reference (file : File M f refer α p old t ss xs)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (ordered : (old.map Prod.fst).Nodup) (pinned : α.allowedAxioms.isSome = true)
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss) (free : Fits t xs) :
    Sequence α t (publications xs) ∧ (∀ q ∈ questions t xs, Question α q.1 q.2) ↔
      ∀ q ∈ pending t xs, q.2.holds q.1 := by
  induction file with
  | empty => exact ⟨by simp [pending],fun _ => ⟨.empty,by simp [questions]⟩⟩
  | @ask prior base n line ss event rest item _ ih =>
    have split := List.forall_mem_cons.mp free.2
    have question := item.terms_iff addresses edition valid ordered pinned scope.1 split.1
    have later := ih addresses edition valid ordered scope.2 ⟨free.1,split.2⟩
    rw [publications,questions,List.forall_mem_cons,pending,List.forall_mem_append,List.forall_mem_map]
    change Sequence α base (publications rest) ∧ Question α base event ∧ _ ↔
      (∀ q ∈ terms event, q.holds base) ∧ _
    rw [and_left_comm,question,later]
  | @publish prior base j line ss event rest item same _ ih =>
    obtain ⟨vacant,distinct⟩ := free.1.first
    have question := item.terms_iff addresses edition valid ordered pinned scope.1.2 (.inr vacant)
    have next := addresses.advance (same.at_step scope.1.2) vacant distinct
    have policy : (event.commit base).earlierGuard = .semEqZero := by cases event <;> exact edition
    have later (yes : Admits α base event) := ih next policy (yes.step.preserves valid).2
      (List.nodup_cons.mpr ⟨scope.1.1,ordered⟩) scope.2 ⟨free.1.next,free.2⟩
    rw [publications,questions,pending,List.forall_mem_append,List.forall_mem_map]
    change Sequence α base (event :: publications rest) ∧ _ ↔
      (∀ q ∈ terms event, q.holds base) ∧ _
    rw [← question,MixedArticleAgreement.admitted vacant]
    constructor
    · rintro ⟨published,asked⟩
      cases published with
      | next yes tail => exact ⟨yes,(later yes).mp ⟨tail,asked⟩⟩
    · rintro ⟨yes,done⟩
      obtain ⟨tail,asked⟩ := (later yes).mpr done
      exact ⟨.next yes tail,asked⟩

theorem File.checks (file : File M f refer α p old t ss xs) (F : Host N)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (ordered : (old.map Prod.fst).Nodup) (same : AlikeLists old short)
    (pinned : α.allowedAxioms.isSome = true) (free : Fits t xs) :
    Checks F p short ss ↔
      (publishing N p).Scoped (old.map Prod.fst) ss ∧ ∀ q ∈ pending t xs, q.2.holds q.1 :=
  (and_iff_left free).symm.trans ((file.relative F addresses edition valid ordered same).trans
    (and_congr_right fun scope => file.reference addresses edition valid ordered pinned scope free))

theorem File.both (file : File M f refer α p [] .empty ss xs)
    (pinned : α.allowedAxioms.isSome = true) (free : Fits .empty xs)
    (scope : (publishing N p).Scoped [] ss)
    (inputs : ∀ q ∈ pending .empty xs, q.2.holds q.1) :
    (∀ F : Host N, Checks F p [] ss) ∧
    Builds α (result .empty (publications xs)) (collect .empty .empty (publications xs)) ∧
    ∀ q ∈ questions .empty xs, Question α q.1 q.2 := by
  obtain ⟨issued,asks⟩ :=
    (file.reference (StandardDirectory.initial f) rfl Theory.init .nil pinned scope free).mpr inputs
  refine ⟨fun F => ?_,issued.builds .empty,asks⟩
  exact (file.checks F (StandardDirectory.initial f) rfl Theory.init .nil .nil pinned free).mpr
    ⟨scope,inputs⟩

end
end RawArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
