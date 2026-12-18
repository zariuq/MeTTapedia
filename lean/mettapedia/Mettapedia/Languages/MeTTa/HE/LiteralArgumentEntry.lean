module

public import Mettapedia.Languages.MeTTa.HE.TupleProjection

/-! # Rebinding literal arguments of a prepared HE call

A call may mix scalar operands with tuples produced by earlier steps.
The evidence for an unmarked tuple belongs to the current equation
space. Under undefined demand we can complete the entire packet before
passing it to any continuation. This law concerns HE argument execution.
Admission of a native representation and of dependent demands is separate.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.HE.LiteralArgumentEntry

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open CompletedDelivery TupleProjection

inductive Field where
  | scalar (value : GroundedValue)
  | tupleOf (items : List GroundedValue)

def term : Field → Atom
  | .scalar x => .grounded x
  | .tupleOf xs => tuple xs

def allowance : Field → Nat
  | .scalar _ => 2
  | .tupleOf xs => xs.length + 4

def need : List Field → Nat
  | [] => 1
  | f :: fs => 1 + max (allowance f) (need fs)

variable (s : Space) (d : GroundedDispatch)

def safe : Field → Prop
  | .scalar _ => True
  | .tupleOf xs => Inert s d xs

theorem packet (args : List Field) (b : Bindings)
    (checked : ∀ f ∈ args, safe s d f)
    {fuel : Nat} (room : need args ≤ fuel) (live : List Atom) :
    interpretArgs s d (args.map term) (List.replicate args.length Atom.undefinedType)
      b fuel live = [(argumentPacket (args.map term), b)] := by
  induction args generalizing fuel live with
  | nil =>
    cases fuel with
    | zero => simp [need] at room
    | succ n => exact interpretArgs_nil_self b n live
  | cons f fs ih =>
    rw [need] at room
    cases fuel with
    | zero => omega
    | succ n =>
      rw [List.map_cons, List.length_cons, List.replicate_succ]
      apply interpretArgs_cons_self
      · intro scope
        have h : allowance f ≤ n := by omega
        have known := checked f List.mem_cons_self
        cases f with
        | scalar x => exact literal s d b x scope h
        | tupleOf xs => exact evaluate_suffix s d b xs known scope h
      · exact ih (fun x mem => checked x (List.mem_cons_of_mem _ mem)) (by omega)

/-- Future calls can use different operands and a different world.
Only the new arguments are supplied to the continuation. -/
theorem resume {α : Type} (args : List Field) (b : Bindings)
    (checked : ∀ f ∈ args, safe s d f)
    {fuel : Nat} (room : need args ≤ fuel) (live : List Atom)
    (k : Atom × Bindings → List α) :
    (interpretArgs s d (args.map term) (List.replicate args.length Atom.undefinedType)
      b fuel live).flatMap k = k (argumentPacket (args.map term), b) := by
  rw [packet s d args b checked room live]
  simp

/-- A tuple that could be passed unchanged can become callable.
The change is visible in the argument packet, before the callee runs. -/
theorem edited :
    let a := tuple [.int 1, .int 2]
    let r := tuple [.int 9]
    let base := Space.ofList []
    let changed := base.add (CompletedDelivery.Controls.equation a r)
    let run := fun space => interpretArgs space GroundedDispatch.none
      [a] [Atom.undefinedType] Bindings.empty 18 []
    run base = [(argumentPacket [a], Bindings.empty)] ∧
    run changed = [(argumentPacket [r], Bindings.empty)] ∧
    run changed ≠ run base := by
  decide +kernel

theorem budget_control :
    interpretArgs (Space.ofList []) GroundedDispatch.none
      [tuple [.int 1]] [Atom.undefinedType] Bindings.empty 0 [] ≠
        [(argumentPacket [tuple [.int 1]], Bindings.empty)] := by
  rw [interpretArgs]
  simp

end Mettapedia.Languages.MeTTa.HE.LiteralArgumentEntry
