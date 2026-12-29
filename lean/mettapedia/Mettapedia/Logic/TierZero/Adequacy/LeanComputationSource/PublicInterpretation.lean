module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicHistory

/-!
# Comparing a mixed article at its successive prefixes

The induction uses agreement at one entry to construct a reference
history for the next. If an entry fails, neither direction of the
comparison needs a valid later history. A question leaves the library
unchanged even when it asks about an entire mutual group.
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
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open DeclarationOrder (Library Ready tasks)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications questions)
open RawPublications (Fits)
open CollectedFamilies (Justified)
open ProjectionUniverses (checked)
open Files (Names)

namespace PublicArticle

noncomputable section

def Satisfied (qs : Tests) := ∀ q ∈ qs, q.2.holds q.1

def Outcome (α : AxiomPolicy) (t : Theory) (xs : List Action) :=
  Justified α t (publications xs) ∧ ∀ q ∈ questions t xs, Answer α q.1 q.2

theorem batch (t : Theory) (qs : List Test) (rs : Tests) :
    Satisfied (qs.map (t,·) ++ rs) ↔ (∀ q ∈ qs, q.holds t) ∧ Satisfied rs := by
  rw [Satisfied,List.forall_mem_append,List.forall_mem_map]
  rfl

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {old : Library N} {t : Theory} {p : Policy} {ss : Steps N p} {xs : List Action} {qs : Tests}

theorem File.read (file : File M f refer α p old t ss xs qs)
    (C : GuardedPremises.Interpretation (Names N)) (pinned : α.allowUnsafe = false)
    (prior : Base f α old t) (free : Fits t xs) (projections : checked t (publications xs) = true)
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss) :
    (Ready C p (tasks old ss) ↔ Satisfied qs) ∧ (Satisfied qs → Outcome α t xs) := by
  induction file with
  | empty =>
    refine ⟨iff_of_true (by intro _ bad; cases bad) (by intro _ bad; cases bad),fun _ => ?_⟩
    exact ⟨CollectedFamilies.certified .empty,by intro _ bad; cases bad⟩
  | @ask before base name line ss event rest tests later item _ ih =>
    obtain ⟨may,also⟩ := List.forall_mem_cons.mp free.2
    have first := item.read C refer prior.addresses (edition prior.history)
      (prior.prefix pinned) prior.ordered scope.1 may
    have more := ih prior ⟨free.1,also⟩ projections scope.2
    constructor
    · change Ready C p ((before,line)::tasks before ss) ↔ _
      rw [Ready,List.forall_mem_cons,batch]
      exact and_congr first.1 more.1
    · intro yes
      obtain ⟨head,tail⟩ := (batch ..).mp yes
      obtain ⟨issued,asked⟩ := more.2 tail
      exact ⟨issued,List.forall_mem_cons.mpr ⟨first.2 head,asked⟩⟩
  | @publish before base j line ss event rest tests later item reserved _ ih =>
    obtain ⟨vacant,distinct⟩ := free.1.first
    obtain ⟨test,tailTests⟩ := (projection_tests base event (publications rest)).mp projections
    have first := item.read C refer prior.addresses (edition prior.history)
      (prior.prefix pinned) prior.ordered scope.1.2 (.inr vacant)
    have more (ok : ∀ q ∈ tests, q.holds base) :
        (Ready C p (tasks ((j,line)::before) ss) ↔ Satisfied later) ∧
        (Satisfied later → Outcome α base (.publish event :: rest)) := by
      obtain ⟨_,same,step⟩ := (first.2 ok).publish vacant
      have next := prior.advance (reserved.at_step scope.1.2) scope.1.1 vacant distinct test same step
      have tail := ih next ⟨free.1.next,free.2⟩ tailTests scope.2
      refine ⟨tail.1,?_⟩
      intro yes
      obtain ⟨issued,asked⟩ := tail.2 yes
      exact ⟨prepend same step issued,asked⟩
    constructor
    · change Ready C p ((before,line)::tasks ((j,line)::before) ss) ↔ _
      rw [Ready,List.forall_mem_cons,batch]
      exact (and_congr first.1 Iff.rfl).trans (and_congr_right fun ok => (more ok).1)
    · intro yes
      obtain ⟨head,tail⟩ := (batch ..).mp yes
      exact (more head).2 tail

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
