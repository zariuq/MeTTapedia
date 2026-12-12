module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveFaults
public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

/-!
# Explicit native invocation on annotated atoms

`call-native` passes its arguments and binding frame to a recognized
native function. Its result is a word of atoms with full binding frames.
The saved invocation is the expression made from the name and arguments;
it is neither the whole primitive instruction nor a type demand.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawNativePrimitive

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval.Entry (Value Status)
open RawBindingScopeExit (Frame)
open HERawPrimitiveFaults (Access Primitive Reads inspect inspect_exact recognize_exact arguments rejects)

structure Invocation where
  status : Status
  name : Value
  function : GroundedValue
  args : Value

def Invocation.atom (call : Invocation) : Value :=
  .expression call.status [.symbol "call-native",call.name,.grounded call.function,call.args]

def Invocation.saved (call : Invocation) : Value := .expression .active [call.name,call.args]

def decode : Value → Option Invocation
  | .expression status [.symbol "call-native",name,.grounded token,args] => some ⟨status,name,token,args⟩
  | _ => none

theorem decode_atom (call : Invocation) : decode call.atom = some call := by cases call; rfl

theorem Invocation.atom_injective : Function.Injective Invocation.atom := by
  intro first second same
  exact Option.some.inj (by simpa only [decode_atom] using congrArg decode same)

def Invocation.scope (call : Invocation) (outer : List String) : List String :=
  outer ++ atomVariables call.saved.erase

abbrev Result := Value × Frame

/-- Installing a yielded atom can render a malformed wrapper before the
iterator advances to its next yield. Retain that reached observation. -/
structure Emission (World : Type) where
  world : World
  result : Result

/-- The name is retained by the invocation frame, not passed as an
argument to the native operation. The reached result retains every
occurrence, including an empty word and duplicate results. -/
abbrev Production (Context World : Type) :=
  Context → World → GroundedValue → Value → Frame → List (Emission World) → World → Prop

variable {Context World : Type} {payload : Context → GroundedValue}

structure Ready (access : Access World payload) (world : World) (input : Value) (call : Invocation) : Prop where
  input_eq : input = call.atom
  recognized : access.kind world .nativeFunction call.function = some true

theorem Ready.embedded {access : Access World payload} {world : World} {input : Value} {call : Invocation}
    (ready : Ready access world input call) : Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  rw [ready.input_eq]
  simp [Invocation.atom,Value.erase,Spec.Eval.Minimal.embeddedInstruction]

theorem Ready.unique {access : Access World payload} {world : World} {input : Value} {first second : Invocation}
    (one : Ready access world input first) (other : Ready access world input second) : first = second :=
  Invocation.atom_injective (one.input_eq.symm.trans other.input_eq)

theorem Ready.no_fault {access : Access World payload} {world : World} {input result : Value} {call : Invocation}
    (ready : Ready access world input call) (fault : Reads access world input result) : False := by
  have read := (inspect_exact access world input result).mpr fault
  have head : HERawPrimitiveFaults.recognize "call-native" = some .callNative :=
    (recognize_exact _ _).mpr rfl
  rw [ready.input_eq] at read
  simp [Invocation.atom,inspect,head,arguments,rejects,ready.recognized] at read

theorem ready_requires_a_recognized_payload (access : Access World payload) (world : World)
    (call : Invocation) (unknown : access.kind world .nativeFunction call.function = none) :
    ¬Ready access world call.atom call := by
  intro ready
  have seen := ready.recognized
  rw [unknown] at seen
  cases seen

#print axioms Ready.embedded
#print axioms Ready.unique
#print axioms Ready.no_fault
#print axioms ready_requires_a_recognized_payload

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawNativePrimitive
