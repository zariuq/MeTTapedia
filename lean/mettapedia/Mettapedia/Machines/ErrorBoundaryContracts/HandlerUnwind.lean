module

public import Mettapedia.Machines.ContextualCBPV

/-!
# The nearest handler of a reached exception

Transparent frames pass raised control outward without running their
ordinary continuations. The first handler resumes in its saved context,
with just its outside alternatives. The effect world is not rolled back.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ContextualCBPV

variable {A Call Effect E Delay Suspension Context World Worker : Type}

local notation "St" => KernelState (Value := A) (Call := Call) (Effect := Effect)
  (Fault := E) (Delay := Delay) (Suspension := Suspension) (Context := Context)
  (World := World) (Worker := Worker)
local notation "Sem" => KernelSemantics (Value := A) (Call := Call) (Effect := Effect)
  (Fault := E) (Delay := Delay) (Suspension := Suspension) (Context := Context)
  (World := World) (Worker := Worker)
local notation "Frames" => List (Frame A Call Effect E Delay Suspension Context)

def raising (state : St) (context : Context) (frames : Frames) (error : E) : St :=
  { state with focus := ⟨.returned context (.raised error), frames⟩ }

abbrev KernelPath (sem : Sem) := Relation.ReflTransGen (fun a b : St => step sem a = some b)

/-- Only frames without a handler occur before the selected handler.
Their restoration operations determine the reached logical context. -/
inductive Unwind (sem : Sem) : Context → Frames → Context → Prop where
  | nil (context : Context) : Unwind sem context [] context
  | sequence {incoming saved outgoing : Context}
      {body : NativeCallReturn.Packet A E Delay → Code A Call Effect E Delay Suspension} {tail : Frames} :
      Unwind sem (sem.resume saved incoming) tail outgoing →
      Unwind sem incoming (.sequence saved body :: tail) outgoing
  | restore {incoming saved outgoing : Context} {tail : Frames} :
      Unwind sem (sem.resume saved incoming) tail outgoing →
      Unwind sem incoming (.restore saved :: tail) outgoing
  | scope {incoming outgoing : Context} {tail : Frames} (floor : Nat) :
      Unwind sem incoming tail outgoing →
      Unwind sem incoming (.scope floor :: tail) outgoing

theorem unwind_to_delimiter (sem : Sem) (state : St) (error : E)
    {incoming reached : Context} {inside : Frames} (transparent : Unwind sem incoming inside reached)
    (outside : Frames) :
    KernelPath sem (raising state incoming (inside ++ outside) error)
      (raising state reached outside error) := by
  induction transparent with
  | nil => exact .refl
  | sequence tail ih =>
    apply Relation.ReflTransGen.trans _ ih
    apply Relation.ReflTransGen.single
    simp [raising, step, advance, debit, origin]
  | restore tail ih =>
    apply Relation.ReflTransGen.trans _ ih
    apply Relation.ReflTransGen.single
    simp [raising, step, advance, debit, origin]
  | scope floor tail ih =>
    apply Relation.ReflTransGen.trans _ ih
    apply Relation.ReflTransGen.single
    simp [raising, step, advance, debit, origin]

theorem unwind_to_nearest_handler (sem : Sem) (state : St) (error : E)
    {incoming reached : Context} {inside : Frames} (transparent : Unwind sem incoming inside reached)
    (saved : Context) (floor : Nat) (handler : E → Code A Call Effect E Delay Suspension)
    (outside : Frames) :
    KernelPath sem (raising state incoming (inside ++ .handler saved floor handler :: outside) error)
      { state with
        focus := ⟨.compute saved (handler error), outside⟩
        alternatives := retainOutside floor state.alternatives } := by
  apply (unwind_to_delimiter sem state error transparent _).tail
  simp [raising, step, advance, debit, origin, retainOutside]

theorem unwind_uncaught (sem : Sem) (state : St) (error : E)
    {incoming reached : Context} {inside : Frames} (transparent : Unwind sem incoming inside reached) :
    KernelPath sem (raising state incoming inside error) { state with focus := ⟨.unhandled error, []⟩ } := by
  have reachedEnd := unwind_to_delimiter sem state error transparent []
  apply (by simpa only [List.append_nil] using reachedEnd : KernelPath sem
    (raising state incoming inside error) (raising state reached [] error)).tail
  simp [raising, step, advance, debit, origin]

theorem catch_data_is_an_ordinary_publication (sem : Sem) (state : St) (error : E)
    {incoming reached : Context} {inside : Frames} (transparent : Unwind sem incoming inside reached)
    (saved : Context) (floor : Nat) (encode : E → A) :
    ∃ after : St,
      KernelPath sem (raising state incoming (inside ++ [.handler saved floor
        (fun fault => .returned (encode fault))]) error) after ∧
      publication after.focus = some (saved, .value .completed (encode error)) ∧
      after.alternatives = retainOutside floor state.alternatives ∧ after.world = state.world := by
  let handler : E → Code A Call Effect E Delay Suspension := fun fault => .returned (encode fault)
  let prepared : St := { state with
    focus := ⟨.compute saved (handler error), []⟩
    alternatives := retainOutside floor state.alternatives }
  let after : St := { prepared with focus := ⟨.returned saved (.value .completed (encode error)), []⟩ }
  have found : KernelPath sem (raising state incoming (inside ++ [.handler saved floor handler]) error)
      prepared := unwind_to_nearest_handler sem state error transparent saved floor handler []
  refine ⟨after, found.tail ?_, rfl, rfl, rfl⟩
  simp [prepared, after, handler, step, advance, debit, origin]

end Mettapedia.Machines.ContextualCBPV
