module

public import Mettapedia.GSLT.Compilation.DispatchPublicStages
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel

/-! # Dispatch state readback at intermediate evaluator configurations

Plugging the focused guest expression into its continuation recovers a
reachable source dispatch state. Conversely, each reachable dispatch state
has a reachable evaluator configuration with precisely that plugged term.
Different visits to the same term may have different histories.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchPublicStages.Prepared
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open LanguageDef.ModuleSource (ApplicationPolicy Module)
open LanguageDef.WellSorted (checkOpenPatternWellSorted_sound)
open EvaluationMachineLowering (load)
open EvaluationMachineLowering.StrictExecution (Node initial)
open DispatchRunRefinement (guest)
open DispatchStageMachine (State Move wire Invariant alphabet)
open private located from Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel
variable {lib : ModuleProgram.Library} {src : Module} {text : String} {supply : List String}
    {f : AuthoredDispatchMachine.Interface} {policy : ApplicationPolicy} (b : Prepared lib src text supply f policy)

/-- Every target configuration has a typed refocusing node and an actual
    dispatch readback, even while the machine is inspecting an operand. -/
theorem readback (w : Pattern) (well : b.acceptsStore w = true) {endpoint : Pattern}
    (path : Relation.ReflTransGen (Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata) (b.start w) endpoint) :
    ∃ node x, endpoint = EvaluationMachineLowering.SortedExecution.wire b.stage b.out.code.layout b.dispatch.sort node ∧
      Node.readback b.stage node = wire b.dispatch.stem x ∧
      Relation.ReflTransGen (Move (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms) (.scan 0 w) x ∧
      Invariant (alphabet b.dispatch.guest) b.dispatch.declaration.arms x ∧
      EvaluationMachineLowering.SortedExecution.Typed b.stage b.dispatch.sort node := by
  obtain ⟨⟨pure_,typed⟩,_⟩ := (by simpa only [acceptsStore,Bool.and_eq_true] using well : _ ∧ _)
  let run := EvaluationMachineLowering.SortedExecution.realization b.read b.aligned b.signatures b.frames
    RelationEnv.empty RelationEnv.empty b.empty_rows
  have live : run.Invariant (initial b.stage (wire b.dispatch.stem (.scan 0 w))) := ⟨trivial,checkOpenPatternWellSorted_sound typed⟩
  obtain ⟨node,wireEq,valid,sourcePath,_⟩ := run.reflected_endpoint live path
  obtain ⟨x,visited,inside,plug⟩ := (DispatchStageMachine.reached b.qualifies
    (x := .scan 0 w) ⟨Nat.zero_le _,pure_⟩ _).mp sourcePath
  exact ⟨node,x,wireEq,plug,visited,inside,valid⟩

/-- The source phase may be in the middle of a service call. Its realizing
    evaluator configuration can retain a genuine outer continuation. -/
theorem realize_state (w : Pattern) (well : b.acceptsStore w = true) {x : State}
    (visited : Relation.ReflTransGen (Move (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms) (.scan 0 w) x) :
    ∃ node, Node.readback b.stage node = wire b.dispatch.stem x ∧
      Relation.ReflTransGen (Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata) (b.start w)
        (EvaluationMachineLowering.SortedExecution.wire b.stage b.out.code.layout b.dispatch.sort node) := by
  obtain ⟨⟨pure_,typed⟩,_⟩ := (by simpa only [acceptsStore,Bool.and_eq_true] using well : _ ∧ _)
  let run := EvaluationMachineLowering.SortedExecution.realization b.read b.aligned b.signatures b.frames
    RelationEnv.empty RelationEnv.empty b.empty_rows
  have live : run.Invariant (initial b.stage (wire b.dispatch.stem (.scan 0 w))) := ⟨trivial,checkOpenPatternWellSorted_sound typed⟩
  have seed : Invariant (alphabet b.dispatch.guest) b.dispatch.declaration.arms (.scan 0 w) := ⟨Nat.zero_le _,pure_⟩
  have sourcePath := (DispatchStageMachine.reached b.qualifies seed _).mpr
    ⟨x,visited,DispatchStageMachine.preserves_path b.qualifies seed visited,rfl⟩
  obtain ⟨_,ctx,t,plug,ok,path⟩ := located run live sourcePath
  exact ⟨.scanning (.eval t ctx),plug,(run.reaches_iff live _).mpr ⟨_,path,ok,rfl⟩⟩
end Mettapedia.GSLT.Compilation.DispatchPublicStages.Prepared
