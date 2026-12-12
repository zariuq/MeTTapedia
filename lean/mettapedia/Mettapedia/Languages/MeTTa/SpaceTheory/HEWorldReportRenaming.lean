module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming
public import Mettapedia.Languages.MeTTa.HE.WorldObservations
public import Mettapedia.GSLT.Contracts.OccurrenceExecution
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Renaming an entire live HE execution

Concrete port transports lift to paths with exactly the renamed intermediate states and
continuations. The trace uses the same renaming for every publication. This is a transport law
for the existing source evaluator, independent of a policy for enumerating or choosing fresh
names when compiling it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming

open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed nodes batches reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (WorldEnvironment Policy Result)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (worldObserve WorldStepWith)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation)
open EvaluationObservations (HEView heView heEmit)

variable {Context World : Type}

/-- The cells of this source theory are exactly the live HE configurations, without any
serialization or selection constraint on its judgments. -/
def sourceTheory (environment : WorldEnvironment Context World) (policy : Policy) : Mettapedia.GSLT.GSLT :=
  equalityGSLT (WorldConfiguration Context World)
    (WorldStepWith environment.arguments environment.view environment.services environment.dispatch environment.lookup policy)

theorem step_iff (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (forward : Ports p worlds source target)
    (back : Ports p.symm worlds.symm target source) (policy : Policy) (a b : WorldConfiguration Context World) :
    (sourceTheory source policy).Step a b ↔
    (sourceTheory target policy).Step (configuration p worlds a) (configuration p worlds b) := by
  refine ⟨step p worlds forward policy, fun next => ?_⟩
  have reverted := step p.symm worlds.symm back policy next
  rw [configuration_inverse, configuration_inverse] at reverted
  exact reverted

theorem transport_path (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (laws : Ports p worlds source target) (policy : Policy)
    {start finish : WorldConfiguration Context World}
    (run : ExecutionPath (sourceTheory source policy) start finish) :
    ∃ mapped : ExecutionPath (sourceTheory target policy)
      (configuration p worlds start) (configuration p worlds finish),
      nodes mapped = (nodes run).map (configuration p worlds) := by
  induction run with
  | refl state => exact ⟨.refl _, rfl⟩
  | @cons before next final move rest ih =>
    obtain ⟨mapped, same⟩ := ih
    exact ⟨.cons ⟨step p worlds laws policy move.down⟩ mapped,
      congrArg (fun states : List (WorldConfiguration Context World) => configuration p worlds before :: states) same⟩

def renameView (p : Equiv.Perm String) (view : HEView) : HEView :=
  ⟨view.published.map (Result.rename p), view.finished⟩

@[simp] theorem world_observe_transport (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    (before : WorldConfiguration Context World) :
    (worldObserve (configuration p worlds before)).isSome = (worldObserve before).isSome := by
  rcases before with ⟨world, context, control, stack, emitted⟩
  cases control with
  | work => rfl
  | context => rfl
  | returning rows => cases rows <;> cases stack <;> rfl

@[simp] theorem view_transport (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    (before : WorldConfiguration Context World) :
    heView (configuration p worlds before) = renameView p (heView before) := by
  exact congrArg (fun done => HEView.mk (before.emitted.map (Result.rename p)) done)
    (world_observe_transport p worlds before)

theorem emit_transport (p : Equiv.Perm String) (first second : HEView) :
    heEmit (renameView p first) (renameView p second) = (heEmit first second).map (Result.rename p) := by
  simp [heEmit, renameView]

def renameTrace (p : Equiv.Perm String) (trace : Trace Result) : Trace Result :=
  trace.map (List.map (Result.rename p))

private theorem batches_cons_cons (a b : HEView) (tail : List HEView) :
    batches heEmit (a :: b :: tail) = heEmit a b :: batches heEmit (b :: tail) := rfl

theorem batches_transport (p : Equiv.Perm String) (views : List HEView) :
    batches heEmit (views.map (renameView p)) = renameTrace p (batches heEmit views) := by
  induction views with
  | nil => rfl
  | cons first tail ih =>
    cases tail with
    | nil => rfl
    | cons second rest =>
      simp only [List.map_cons, batches_cons_cons, emit_transport, renameTrace] at ih ⊢
      exact congrArg (fun tail => (heEmit first second).map (Result.rename p) :: tail) ih

@[simp] theorem renameTrace_inverse (p : Equiv.Perm String) (trace : Trace Result) :
    renameTrace p.symm (renameTrace p trace) = trace := by
  induction trace with
  | nil => rfl
  | cons head tail ih => simp [renameTrace, List.map_map, Function.comp_def] at ih ⊢

theorem completed_transport (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (laws : Ports p worlds source target) (policy : Policy)
    (start : WorldConfiguration Context World) (trace : Trace Result)
    (ran : completed (sys := sourceTheory source policy) heView (·.finished = true) heEmit start trace) :
    completed (sys := sourceTheory target policy) heView (·.finished = true) heEmit
      (configuration p worlds start) (renameTrace p trace) := by
  obtain ⟨finish, path, done, emitted⟩ := ran
  obtain ⟨mapped, states⟩ := transport_path p worlds laws policy path
  refine ⟨configuration p worlds finish, mapped, ?_, ?_⟩
  · let last : WorldConfiguration Context World := finish
    exact (congrArg HEView.finished (view_transport p worlds last)).trans done
  · have reads (ss : List (WorldConfiguration Context World)) :
        (ss.map (configuration p worlds)).map heView = (ss.map heView).map (renameView p) := by
      simp only [List.map_map, Function.comp_def, view_transport]
    exact (congrArg (fun ss : List (WorldConfiguration Context World) => batches heEmit (ss.map heView)) states).trans
      ((congrArg (batches heEmit) (reads (nodes path))).trans
        ((batches_transport p _).trans (congrArg (renameTrace p) emitted)))

theorem completed_iff (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (forward : Ports p worlds source target)
    (back : Ports p.symm worlds.symm target source) (policy : Policy) (start : WorldConfiguration Context World)
    (trace : Trace Result) :
    completed (sys := sourceTheory source policy) heView (·.finished = true) heEmit start trace ↔
    completed (sys := sourceTheory target policy) heView (·.finished = true) heEmit
      (configuration p worlds start) (renameTrace p trace) := by
  refine ⟨completed_transport p worlds forward policy start trace, fun ran => ?_⟩
  simpa only [configuration_inverse, renameTrace_inverse] using
    completed_transport p.symm worlds.symm back policy _ _ ran

/-- Every completed demand reads the coherently renamed trace, rather than choosing a new
variable naming convention for each value. -/
theorem renamed_reports (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (laws : Ports p worlds source target) (policy : Policy)
    (start : WorldConfiguration Context World) (trace : Trace Result)
    (ran : completed (sys := sourceTheory source policy) heView (·.finished = true) heEmit start trace)
    (demand : Demand) :
    reports (completed (sys := sourceTheory target policy) heView (·.finished = true) heEmit
      (configuration p worlds start)) demand (observe demand (renameTrace p trace)) :=
  ⟨_, completed_transport p worlds laws policy start trace ran, rfl⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming
