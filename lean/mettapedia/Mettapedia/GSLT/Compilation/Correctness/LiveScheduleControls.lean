module

public import Mettapedia.GSLT.Compilation.Correctness.LiveScheduleReplay
public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramInd
public import Mettapedia.GSLT.Compilation.Correctness.OrderedPhaseComposite
public import Mettapedia.GSLT.Compilation.Correctness.DerivedExchangeBinder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuationControls

/-!
# Four commands in one store, and two choices under Box

The two installed programs share the same live book. The source
reads a converted reply twice. Its image has three commitments. A
non-reflexive comparison in the first command excludes every attempt
at depth zero. The initial frame is a contextual substitution frame.

A second example runs both proof labels of the same binder transition
in one store. Connecting the commands as two successive rewrites
would be invalid, even though each command is admitted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.LiveTrials

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation.Controls
  (X entry)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Native.Converted (a b client)
open Native.Copying.Converting (pair jobs one_run command)
open ConvertedJobs (old)
open ConvertedJobs renaming original → clientJob, before → number
open ConvertedPhases (provider finalStage merged left center right)

def work := jobs number clientJob merged
abbrev stages := pair client old.definition provider finalStage.definition
def accepts (n : ℕ) := Live.serves stages X entry.frame (1 : ℕ) work n

theorem stages_read : (work.map Live.Requirement.index) = [false,true,true,true] := by
  rfl

theorem called : work.map (fun r => r.proof) =
    [clientJob.proof.witness number,left.proof,center.proof,right.proof] := by
  change _ :: ((merged.erase.steps (clientJob.call number)).map (fun c => c.proof)) = _
  rw [ConvertedPhases.steps]
  rfl

theorem nontrivial : (b,a) ∈ clientJob.proof.ports.equalities := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem refused_zero : ¬ accepts 0 := by
  intro valid
  have every := (Live.serves_iff ..).mp valid
  have h := every _ (show (command false (clientJob.call number) clientJob.proof.ports :
    Live.Requirement Bool) ∈ work from List.mem_cons_self)
  have impossible := (TypedConversion.Recorded.trace_iff.mp h).2.2 (b,a) nontrivial
  exact (by decide : b ≠ a) impossible

def literal (i : Bool) : FilteredExecution.Stage :=
  {stages i with reading := .presentation}

theorem refused_literal (n : ℕ) :
    ¬ Live.serves literal X entry.frame (1 : ℕ) work n := by
  intro valid
  have every := (Live.serves_iff ..).mp valid
  have h := every _ (show (command false (clientJob.call number) clientJob.proof.ports :
    Live.Requirement Bool) ∈ work from List.mem_cons_self)
  have impossible := (TypedConversion.Recorded.trace_iff.mp h).2.2 (b,a) nontrivial
  exact (by decide : b ≠ a) impossible

theorem sufficiently_deep : ∃ n, 0 < n ∧ ∀ m ≥ n, accepts m := by
  obtain ⟨n,h⟩ := one_run X entry.frame (1 : ℕ) ConvertedPhases.accepted
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨n,Nat.pos_of_ne_zero ?_,h⟩
  intro zero
  subst n
  exact refused_zero (h 0 le_rfl)

theorem exact_replay :
    Live.serves stages X entry.frame (1 : ℕ) work 0 = False ∧
    ∃ n, ∀ m ≥ n, ∃ logs : List (Live.Packet stages),
      logs.map Live.observations = work ∧
      (∀ log ∈ logs, log.depth = m) ∧
      Live.execute stages X entry.frame (1 : ℕ) logs :=
  ⟨eq_false refused_zero,by
    obtain ⟨n,_,h⟩ := sufficiently_deep
    refine ⟨n,fun m le => ?_⟩
    obtain ⟨logs,order,levels,done⟩ := h m le
    refine ⟨logs,order,fun p hp => ?_,done⟩
    have d := (levels p hp).2
    have dep : Live.depthAt stages p.index m = m := by
      cases p.index <;> rfl
    exact d.trans dep⟩

namespace Box
open Exchange.Box (installed direct atPort before after different)

def pairOf (n : String) := [((),direct.val),((),(atPort n).val)]

theorem issued_together (n : String) :
    ∃ ps, ps.map Live.Packet.erase = pairOf n ∧
      Live.accepted (fun _ : Unit => installed) X entry.frame (1 : ℕ) ps := by
  rw [Live.submit]
  intro p h
  rcases List.mem_cons.mp h with e|l
  · subst p
    exact direct.property
  · rw [List.mem_singleton] at l
    subst p
    exact (atPort n).property

theorem disconnected (n : String) :
    ¬ Live.issued (fun _ : Unit => installed) X entry.frame (1 : ℕ)
      () before after [direct.val,(atPort n).val] := by
  intro works
  have same : before = after := works.2.1.2.1
  exact (by decide +kernel : before ≠ after) same

theorem scripts_differ (n : String) :
    Live.encode X entry.frame (1 : ℕ) ⟨installed⟩ (Exchange.unit (atPort n)) ≠
      Live.encode X entry.frame (1 : ℕ) ⟨installed⟩ (Exchange.unit direct) := by
  intro equal
  exact different n (Exchange.unit_injective ((Live.commands_injective ..) equal))

end Box
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.LiveTrials
