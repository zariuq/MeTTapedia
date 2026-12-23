module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyFamily

/-!
# One copied open derivation under arbitrary simultaneous substitution

The first two receiving hypotheses are distinct slots of one and
the same transported source child. The assigned ambient term is
lifted once under Box and copied unchanged. Their joint firing is
discharged by the original paths, including the single-step sibling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open Split.OpenJob (initial single step fast test leafPremise checkPremise apart answer params
  branch branch_panels job applyEarly applyLate record InputsAt data)
open Substitution (liftBVars liftBVars_zero)

open ContextSubstitution (Assignment)
open Native.Scoped (requests)
open Split.OpenJob (box wrapped fill assigned data_stable)
open Structural (Event)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

set_option maxHeartbeats 2100000 in
theorem compatible : applied.Respects receiver.definition Split.OpenJob.job := by
  unfold Native.Copying.Phase.Respects
  rw [Native.Scoped.same_book (show receiver.definition.rewrites = copiedTable.rewrites from rules)]
  decide +kernel

theorem stages (σ : Assignment) :
    Native.panels .rows Batch.target receiver.definition (applied.send (Split.OpenJob.job.specialize σ)) =
      some (applied.image.plan.site 3,applied.deliver 3 (Split.OpenJob.record .source (fill σ))) := by
  rw [(assigned σ).1]
  exact sent _

theorem open_three :
    ∃ slots : List (Assignment → Call),
      (∀ σ, slots.map (· σ) = [Split.OpenJob.single .early (applyEarly (fill σ)),
        Split.OpenJob.single .early (applyEarly (fill σ)),apart .early]) ∧
      Open Batch.target receiver.definition (requests slots)
        (fun σ => (output (applyEarly (fill σ))).claim) := by
  obtain ⟨slots,replay,proof⟩ := Native.Copying.Phase.opened id
    (fun σ => Split.OpenJob.record .source (fill σ)) compatible stages
  refine ⟨slots,fun σ => (replay σ).symm,?_⟩
  simp only [id_eq,fun σ => (assigned σ).1] at proof
  exact proof

theorem readback (σ : Assignment) :
    Native.Scoped.annotate receiver.definition (output (applyEarly (fill σ))) =
      some ((applied.assigned σ).act (applied.scope Split.OpenJob.job)) := by
  have eq := Native.Copying.Phase.reread compatible σ
  rw [(assigned σ).1] at eq
  exact eq

theorem safe {m : Nat} (σ : Context 1 m) :
    ((applied.assigned σ.val).act (applied.scope Split.OpenJob.job)).scoped m :=
  applied.scoped_application (Native.Scoped.prepare_iff.mp Split.OpenJob.prepared.1).2.1 σ

theorem domain (σ : Assignment) :
    Native.Copying.Interpretation.accepts .rows r Batch.source Split.entry.language
      Batch.target receiver.definition (wrapped.specialize σ) ↔ Split.OpenJob.Stable (σ 0) := by
  rw [Native.Copying.Interpretation.accepts_iff,(assigned σ).2]
  exact sent_box.trans (Split.OpenJob.stable_iff σ)

variable {m : Nat}

theorem discharged (δ : InputsAt m) (order : Nat → Bool) :
    let a := output (applyEarly (Split.OpenJob.data δ))
    ScopedContexts.fires .equational order (receiver.result Batch.target).program
      a.start a.proof a.finish := by
  have accepted := Native.Copying.discharge id
    (fun σ => Split.OpenJob.record .source (fill σ)) compatible stages
    (r := r) List.mem_cons_self δ.val.val (supplied (data_stable δ))
  simp only [id_eq,(assigned δ.val.val).1] at accepted
  exact accepted.2 order

theorem received_path (δ : InputsAt m) (order : Nat → Bool) (frames : Control.FrameSet) :
    let a := wrapped.specialize δ.val.val
    Event.program Split.earlier a.event ∧
    ContextualReduction.Trace
      (segment .equational order frames (receiver.result Batch.target).program)
      [Native.Route.observation (Batch.enclosed (output (applyEarly (Split.OpenJob.data δ)))),
       Native.Route.observation (box .late (applyLate (Split.OpenJob.data δ)))]
      (scope (r.term a.start)) (scope (r.term a.finish)) := by
  have outcome := Native.Copying.Interpretation.emitted (A := Split.earlier)
    receiver Batch.target order .equational frames (sent_box.mpr (data_stable δ))
  rw [(assigned δ.val.val).2]
  exact ⟨outcome.1,outcome.2.2⟩

#print axioms open_three
#print axioms readback
#print axioms safe
#print axioms domain
#print axioms discharged
#print axioms received_path

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies.OpenJob
