module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEContextOnTransform

/-!
# Finite realizations of the native and context ports

A native operation may be arbitrary in the HE model. Here its authority is a list-valued
service. At an encoded input, the result of mapping that list is exact for the existing
port relation. For context entry, enumerate the contexts that carry the returned handle;
an omitted context is not licensed by the fact that another context shares the handle.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result WorldServices Policy)
open Mettapedia.Languages.MeTTa.HE.ContextualData (frameData frameData_injective taskData taskData_injective)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open HENativeOnTransform (Presentation atom atom_injective answerField ordinaryTag)
open HEContextEntry (Request)

variable {Context World : Type}

abbrev NativeList (Context World : Type) := Context → World → Atom → Atom → Atom → Frame → List (List Result × World)

def listService (base : WorldServices Context World) (fetch : NativeList Context World) : WorldServices Context World :=
  { base with nativeCall := fun scope world name op arg frame answers after =>
      (answers, after) ∈ fetch scope world name op arg frame }

def nativeArguments (code : Presentation Context World) (scope : Context) (world : World)
    (name op arg : Atom) (frame : Frame) : List Expr :=
  [atom (code.context scope), atom (code.world world), atom name, atom op, atom arg, atom (frameData frame)]

def nativeReplies (code : Presentation Context World) (fetch : NativeList Context World)
    (scope : Context) (world : World) (name op arg : Atom) (frame : Frame) : List Expr :=
  (fetch scope world name op arg frame).map fun answer =>
    .app (atom (code.world answer.2)) (answerField answer.1)

theorem native_exact (code : Presentation Context World) (base : WorldServices Context World)
    (fetch : NativeList Context World) (scope : Context) (world : World) (name op arg : Atom) (frame : Frame)
    (reply : Expr) :
    reply ∈ nativeReplies code fetch scope world name op arg frame ↔
      HENativeOnTransform.operations code (listService base fetch) 0
        (nativeArguments code scope world name op arg frame) reply := by
  constructor
  · intro contained
    obtain ⟨⟨answers, after⟩, present, rfl⟩ := List.mem_map.mp contained
    exact ⟨rfl, scope, world, name, op, arg, frame, answers, after, rfl, present, rfl⟩
  · rintro ⟨_, actualScope, actualWorld, actualName, actualOp, actualArg, actualFrame, answers, after,
      shape, present, rfl⟩
    simp only [nativeArguments, List.cons.injEq, and_true] at shape
    obtain ⟨hs, hw, hn, ho, hg, hf⟩ := shape
    have scopeEq := code.context_injective (atom_injective hs)
    have worldEq := code.world_injective (atom_injective hw)
    have frameEq := frameData_injective (atom_injective hf)
    cases scopeEq
    cases worldEq
    cases atom_injective hn
    cases atom_injective ho
    cases atom_injective hg
    cases frameEq
    exact List.mem_map.mpr ⟨(answers, after), present, rfl⟩

private theorem recover_request {first second : Request}
    (equal : atom (taskData first.task) = atom (taskData second.task)) : first = second := by
  have flat := congrArg Request.recognize (taskData_injective (atom_injective equal))
  simpa only [Request.recognize_task, Option.some.injEq] using flat

section Context

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)

variable (code : Presentation Context World) (services : WorldServices Context World) (policy : Policy)

def childReply (child : Context) (task : Task) : Expr :=
  .app (atom (code.context child)) (.app (.sym (ordinaryTag task)) (atom (taskData task)))

def enterReplies (candidates : List Context) (request : Request) : List Expr :=
  match request.childTask policy with
  | none => []
  | some (handle, task) =>
    (candidates.filter fun child => decide (services.contextPayload child = handle)).map fun child => childReply code child task

theorem enter_sound (candidates : List Context) (request : Request) (reply : Expr)
    (present : reply ∈ enterReplies code services policy candidates request) :
    HEContextOnTransform.enterRead code services policy [atom (taskData request.task)] reply := by
  cases childTask : request.childTask policy with
  | none => simp [enterReplies, childTask] at present
  | some pair =>
    obtain ⟨handle, task⟩ := pair
    rw [enterReplies, childTask] at present
    obtain ⟨child, filtered, rfl⟩ := List.mem_map.mp present
    have same := of_decide_eq_true (List.mem_filter.mp filtered).2
    exact ⟨request, handle, task, child, rfl, childTask, same, rfl⟩

theorem enter_exact (candidates : List Context) (request : Request) (reply : Expr)
    (cover : ∀ handle task child, request.childTask policy = some (handle, task) →
      services.contextPayload child = handle → child ∈ candidates) :
    reply ∈ enterReplies code services policy candidates request ↔
      HEContextOnTransform.enterRead code services policy [atom (taskData request.task)] reply := by
  constructor
  · exact enter_sound code services policy candidates request reply
  · rintro ⟨other, handle, task, child, same, childTask, contextHandle, rfl⟩
    have codes := List.cons.inj same
    have sameRequest := recover_request codes.1
    subst other
    rw [enterReplies, childTask]
    exact List.mem_map.mpr ⟨child, List.mem_filter.mpr
      ⟨cover _ _ _ childTask contextHandle, decide_eq_true contextHandle⟩, rfl⟩

def currentReplies (scope : Context) (request : Request) : List Expr :=
  match request.childTask policy with
  | some _ => []
  | none => [answerField [(.grounded (services.contextPayload scope), request.frame)]]

theorem current_exact (scope : Context) (request : Request) (reply : Expr) :
    reply ∈ currentReplies services policy scope request ↔
      HEContextOnTransform.currentRead code services policy [atom (code.context scope), atom (taskData request.task)] reply := by
  constructor
  · intro present
    cases shape : request.childTask policy with
    | some _ => simp [currentReplies, shape] at present
    | none =>
      rw [currentReplies, shape, List.mem_singleton] at present
      exact ⟨scope, request, rfl, shape, present⟩
  · rintro ⟨target, other, same, current, rfl⟩
    simp only [List.cons.injEq, and_true] at same
    have sameScope := code.context_injective (atom_injective same.1)
    have sameRequest := recover_request same.2
    subst target
    subst other
    rw [currentReplies, current]
    exact List.mem_singleton_self _

end Context

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts
