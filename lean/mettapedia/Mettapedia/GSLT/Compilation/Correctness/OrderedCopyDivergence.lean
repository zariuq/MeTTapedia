module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyDivergenceInstallation

/-!
# Two valid transports that cannot merge their recursive paths

The indexed provenance through all three modules is well defined.
Their ordered target proofs, coverage, typed receivers and top-level
commitments compose. Both copies individually discharge the same
source request. Joining the two paths into one would require a
transition from Mid to Pair that no commitment supplies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open Native.Copying.Interpretation (Sends)
open Split.OpenJob (table box_panels branch_panels)
open SplitCopies (copiedTable)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

theorem placements :
    twice.positions 3 4 = [0,0,1,2,3] ∧
    front.positions 9 5 = [0,2,3] ∧ last.positions 9 5 = [1,4] ∧
    (twice.comp front).positions 3 4 = [0,1,2] ∧
    (twice.comp last).positions 3 4 = [0,3] ∧
    first.steps Split.original = [middle] ∧ second.steps middle = [left,right] ∧
    middle = SplitCopies.copied true := by
  decide +kernel

abbrev image := SplitCopies.receiver.definition

theorem initial :
    Sends .rows first Batch.source Split.entry.language Batch.target image Split.original := by
  apply Native.Copying.Interpretation.accepts_iff.mp
  rw [Native.Copying.Interpretation.same_accepts .rows Batch.source
    (show Split.entry.language.rewrites = table.rewrites from Split.OpenJob.rules)
    (show image.rewrites = copiedTable.rewrites from SplitCopies.rules)]
  decide +kernel

theorem further :
    Sends .rows second Batch.target image Batch.target receiver.definition middle := by
  apply Native.Copying.Interpretation.accepts_iff.mp
  rw [Native.Copying.Interpretation.same_accepts .rows Batch.target
    (show image.rewrites = copiedTable.rewrites from SplitCopies.rules) recovered.1]
  decide +kernel

theorem next :
    ∀ c ∈ first.steps Split.original,
      Sends .rows second Batch.target image Batch.target receiver.definition c := by
  intro c mem
  rw [List.mem_singleton.mp (show c ∈ [middle] from mem)]
  exact further

def typed (c : Call) :=
  AuthoredFormation.Observed Batch.target Split.question.free [] (.base "T") (.base "T")
    c.start c.proof c.finish receiver.entry.installation (Batch.tickets receiver.entry c)

theorem whole :
    Split.p.observed ∧ SplitCopies.Observed middle ∧ typed left ∧ typed right ∧
    (Batch.tickets receiver.entry left).map (·.position) = [0,6,4,1] ∧
    (Batch.tickets receiver.entry right).map (·.position) = [0,10,4] := by
  refine ⟨Split.recorded_visits.1,?_,
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ recovered.2.1,
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ recovered.2.2,?_,?_⟩
  · rw [placements.2.2.2.2.2.2.2]
    exact (SplitCopies.typed true).1
  · rw [Batch.site_sequence];decide +kernel
  · rw [Batch.site_sequence];decide +kernel

abbrev merged := first.comp second

theorem covered :
    merged.Fits Split.original ∧
    Native.Copying.Interpretation.Covers .rows merged Batch.source Split.entry.language
      Split.original ∧
    ∀ d ∈ merged.phases, Native.Copying.Maps .rows d Batch.source Split.entry.language
      Batch.target receiver.definition Split.original :=
  ⟨(Native.Copying.Interpretation.path initial next).1,
    Native.Copying.Interpretation.preserves initial next,
    ((Native.Copying.Interpretation.factor initial).mp next).1⟩

theorem composed (order : Nat → Bool) (frames : Control.FrameSet) :
    ContextualReduction.Trace
      (segment .equational order frames (receiver.result Batch.target).program)
      [Native.Route.observation left,Native.Route.observation right]
      (scope (merged.term Split.original.start)) (scope (merged.term Split.original.finish)) := by
  obtain ⟨fit,valid⟩ := Native.Copying.Interpretation.path initial next
  exact Native.Route.trace receiver Batch.target order .equational frames fit.2 valid

def atChild := (merged.slot 0 0).slot 3 0

theorem disconnected :
    atChild.steps Split.slow =
      [Split.OpenJob.single .early Split.x,Split.OpenJob.single .early Split.x] ∧
    ¬ atChild.Fits Split.slow := by
  decide +kernel

theorem blocked :
    ¬Native.Copying.Interpretation.accepts .rows merged Batch.source Split.entry.language
      Batch.target receiver.definition Split.original := by
  intro yes
  have sent := Native.Copying.Interpretation.accepts_iff.mp yes
  have job := sent.child (box_panels .source Split.x) (n := 0)
    (ms := [.step Split.joint]) rfl List.mem_cons_self
  have child := job.child (branch_panels .source Split.x) (n := 0)
    (ms := [.step Split.slow]) rfl List.mem_cons_self
  exact disconnected.2 child.fits

theorem no_flattening :
    ¬Native.Copying.Interpretation.Connected .rows Batch.source Split.entry.language
      merged Split.original := by
  intro path
  exact blocked (Native.Copying.Interpretation.accepts_iff.mpr
    ((Native.Copying.Interpretation.compose_iff initial next).mpr path))

#print axioms initial
#print axioms further
#print axioms whole
#print axioms covered
#print axioms composed
#print axioms disconnected
#print axioms no_flattening

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain
