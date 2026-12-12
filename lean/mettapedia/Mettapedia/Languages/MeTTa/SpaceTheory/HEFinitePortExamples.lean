module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts
public import Mettapedia.Languages.MeTTa.SpaceTheory.HENativeTransformExamples

/-! Exact finite ports for the authored two-context model, including a silent edit. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts.Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (World services execute)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open HENativeTransformExamples (code)
open HENativeOnTransform (atom answerField)

def fetch : NativeList Bool World := fun scope before name op arg frame =>
  if name = .symbol "model-store" then
    let acted := execute scope before op arg
    [(acted.1.map (fun value => (Entry.Value.ofAtom value, frame)), acted.2)]
  else []

theorem uses_the_original_service : (listService services fetch).nativeCall = services.nativeCall := by
  funext scope before name op arg frame outcomes after
  apply propext
  by_cases recognized : name = .symbol "model-store" <;>
    simp [listService, fetch, services, recognized]

theorem executable_model_native (scope : Bool) (world : World) (name op arg : Atom) (frame : Frame)
    (reply : Expr) :
    reply ∈ nativeReplies code fetch scope world name op arg frame ↔
      HENativeOnTransform.operations code services 0 (nativeArguments code scope world name op arg frame) reply := by
  simpa only [HENativeOnTransform.operations, uses_the_original_service] using
    native_exact code services fetch scope world name op arg frame reply

def empty : World := fun _ => []
def edited : World := Function.update empty true [.symbol "token"]

theorem silent_edit_has_one_reply :
    nativeReplies code fetch true empty (.symbol "model-store") (.symbol "silent-put") (.symbol "token") Frame.empty =
      [.app (atom (code.world edited)) (answerField [])] := by
  decide +kernel

theorem unknown_native_service_has_no_reply :
    nativeReplies code fetch true empty (.symbol "other-service") (.symbol "silent-put") (.symbol "token") Frame.empty = [] := by
  decide +kernel

def sharesHandle := { services with contextPayload := fun _ => .int 1 }
def request : HEContextEntry.Request := ⟨[], [], none, .active, .evalc (.symbol "f") (.int 1), Frame.empty⟩

theorem shared_handle_keeps_two_contexts : (enterReplies code sharesHandle .unmarked [false, true] request).length = 2 := by
  decide +kernel

def childTask : Task := .invocation [] [] none (Frame.empty.read .unmarked (.symbol "f")) Frame.empty

theorem covering_one_handle_value_is_not_covering_its_fibre :
    ∃ reply, HEContextOnTransform.enterRead code sharesHandle .unmarked [atom (taskData request.task)] reply ∧
      reply ∉ enterReplies code sharesHandle .unmarked [false] request := by
  refine ⟨childReply code true childTask, ⟨request, .int 1, childTask, true, rfl, rfl, rfl, rfl⟩, ?_⟩
  decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts.Examples
