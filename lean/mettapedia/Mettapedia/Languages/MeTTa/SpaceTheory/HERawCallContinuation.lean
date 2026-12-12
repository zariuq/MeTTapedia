module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

@[expose] public section

/-!
# Saved head and operand continuations for raw HE calls

A declared function enters its head at the selected arrow. Once the
head has returned, the pending operand/parameter pairs are exposed
together. A tuple walks its components at the unconstrained type.
Both traversals keep the completed values in the enclosing scope.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawCallContinuation

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open HERawTypedPreparation (Job Site ReturnTo Request requests aroundCall aroundPending)
open HERawEquationEntry (Call Result)

inductive Return where
  | typed (target : ReturnTo)
  | tuple (written : Site) (completed : List Value) (current : Value) (pending : List Value)

/-- A previously evaluated operand may mention a name that the written
application did not. Its support remains live in the saved result packet. -/
def valueNames (values : List Value) : List String :=
  atomListVariables (values.map Value.erase)

def Return.scope : Return → List String
  | .typed (.head job) => aroundPending job job.site.operator (requests job)
  | .typed (.operand job operator completed _ pending) => aroundPending job operator pending ++ valueNames completed
  | .tuple written completed _ pending => written.parentNames ++ valueNames (completed ++ pending)

def Return.demand : Return → Value × Atom
  | .typed (.head job) => (job.site.operator, job.signature.functionType)
  | .typed (.operand _ _ _ current _) => current.ordinary
  | .tuple _ _ current _ => (current, Atom.undefinedType)

def Return.cast (target : Return) (outer : List String) (record : Bindings) : HEPullRawCast.Request :=
  match target with
  | .typed destination => destination.requestAt record (outer ++ target.scope)
  | .tuple written completed current _ =>
    ⟨outer ++ target.scope, completed.map Value.erase ++ written.live, current, Atom.undefinedType, record⟩

def Return.stops : Return → Value → Bool
  | .typed destination => destination.stops
  | .tuple .. => fun value => isEmptyOrError value.erase

def Return.live : Return → List Atom
  | .typed destination => (destination.request Bindings.empty).live
  | .tuple written completed .. => completed.map Value.erase ++ written.live

def Return.initialTuple (written : Site) : Return :=
  .tuple written [] written.operator written.arguments

inductive Tail where
  | arguments (job : Job) (operator : Value) (completed : List Value) (pending : List Request)
  | tuple (written : Site) (completed : List Value) (pending : List Value)

def Tail.scope : Tail → List String
  | .arguments job operator completed _ => aroundCall job operator ++ valueNames completed
  | .tuple written completed _ => written.parentNames ++ valueNames completed

def Tail.packet : Tail → Value
  | .arguments _ _ _ pending => Request.packet pending
  | .tuple _ _ pending => .expression .active pending

def readRequests : List Value → Option (List Request)
  | [] => some []
  | .expression _ [atom,expected] :: rest => (readRequests rest).map (⟨atom,expected⟩ :: ·)
  | _ => none

def Tail.openNext (tail : Tail) (exposed : Value) : Option Return :=
  match tail, exposed with
  | .arguments job operator completed _, .expression _ operands =>
    match readRequests operands with
    | some (current :: pending) => some (.typed (.operand job operator completed current pending))
    | _ => none
  | .tuple written completed _, .expression _ (current :: pending) =>
    some (.tuple written completed current pending)
  | _, _ => none

theorem read_own_requests (requests : List Request) :
    readRequests (requests.map fun request => .expression .active [request.operand,request.demand]) = some requests := by
  induction requests with
  | nil => rfl
  | cons first rest read =>
    cases first
    simp only [List.map_cons, readRequests, read, Option.map_some]

theorem open_unchanged_pending (job : Job) (operator : Value) (completed : List Value) (first : Request)
    (rest : List Request) :
    (Tail.arguments job operator completed (first :: rest)).openNext (Request.packet (first :: rest)) =
      some (.typed (.operand job operator completed first rest)) := by
  simp only [Tail.openNext, Request.packet, read_own_requests]

inductive Next where
  | stopped (answer : Result)
  | arguments (tail : Tail)
  | invoke (call : Call)

def Return.proceed (target : Return) (value : Value) (frame : RawBindingScopeExit.Frame) : Next :=
  if target.stops value then .stopped (value,frame) else
  match target with
  | .typed (.head job) =>
    match requests job with
    | [] => .invoke (.assemble job value [] frame)
    | first :: rest => .arguments (.arguments job value [] (first :: rest))
  | .typed (.operand job operator completed _ pending) =>
    match pending with
    | [] => .invoke (.assemble job operator (completed.reverse ++ [value]) frame)
    | first :: rest => .arguments (.arguments job operator (value :: completed) (first :: rest))
  | .tuple written completed _ pending =>
    match pending with
    | [] => .invoke ⟨.expression .active (completed.reverse ++ [value]),written.expected,written.live,written.scope,frame⟩
    | first :: rest => .arguments (.tuple written (value :: completed) (first :: rest))

theorem stopped_returns_never_start_a_tail (target : Return) (value : Value) (frame : RawBindingScopeExit.Frame)
    (stops : target.stops value = true) : target.proceed value frame = .stopped (value,frame) := by
  simp [Return.proceed, stops]

theorem typed_last_operand_resumes_actual_call (job : Job) (operator : Value) (completed : List Value)
    (current : Request) (value : Value) (frame : RawBindingScopeExit.Frame)
    (continues : (ReturnTo.operand job operator completed current []).stops value = false) :
    (Return.typed (.operand job operator completed current [])).proceed value frame =
      .invoke (.assemble job operator (completed.reverse ++ [value]) frame) := by
  simp [Return.proceed, Return.stops, continues]

/-- Only the declared function's operand traversal distinguishes an
unchanged literal from a failure produced by evaluation. The tuple
traversal uses its unconditional return-on-error step. -/
theorem literal_failure_separates_typed_arguments_from_tuple (job : Job) (operator : Value)
    (completed : List Value) (current : Request) (pending : List Request) (later : List Value)
    (literal : Spec.Eval.IsEmptyOrErrorRel current.operand.erase) :
    (Return.typed (.operand job operator completed current pending)).stops current.operand = false ∧
      (Return.tuple job.site completed current.operand later).stops current.operand = true := by
  constructor
  · simp [Return.stops, ReturnTo.stops]
  · exact (Spec.Type.Conformance.isEmptyOrErrorRel_iff_isEmptyOrError _).mp literal

theorem completed_operand_names_stay_live (job : Job) (operator : Value) (completed : List Value)
    (current : Request) (pending : List Request) :
    valueNames completed ⊆ (Return.typed (.operand job operator completed current pending)).scope :=
  fun _ member => List.mem_append_right _ member

#print axioms read_own_requests
#print axioms open_unchanged_pending
#print axioms stopped_returns_never_start_a_tail
#print axioms typed_last_operand_resumes_actual_call
#print axioms literal_failure_separates_typed_arguments_from_tuple
#print axioms completed_operand_names_stay_live

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawCallContinuation

end
