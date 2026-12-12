module

public import Mettapedia.Machines.TIsa.X86FuelPrefix

/-!
# Observations at actual fetch offsets

The trace is proof evidence, not a runtime list. Its
offsets are relative to the start of the fragment.
Composing fragments shifts later offsets by the number
of instructions already fetched.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeChoiceTrace

open _root_.X86Registers X86Execution X86RegisterRefinement
local instance : MemoryPrimitives := X86Memory.ordinary

abbrev Trace := List (ℕ × State)

variable {A : Type*} [OtherOpcodeHandlers] [VectorOpcodeHandlers]

def Witnesses (observe : A → State → Prop) (before : State) (cost : ℕ) (trace : Trace) (answers : List A) : Prop :=
  List.Forall₂ (fun entry answer =>
    entry.1 ≤ cost ∧ (X86FuelPrefix.fetches entry.1).run before = .ok () entry.2 ∧ observe answer entry.2)
    trace answers

def shift (cost : ℕ) (trace : Trace) : Trace := trace.map fun sample => (cost + sample.1, sample.2)

theorem extend {observe : A → State → Prop} {before : State} {cost more : ℕ} {trace : Trace} {answers : List A}
    (known : Witnesses observe before cost trace answers) (expanded : cost ≤ more) :
    Witnesses observe before more trace answers :=
  known.imp (fun _ _ proof => ⟨proof.1.trans expanded, proof.2⟩)

theorem refine_observations {first next : A → State → Prop} {before : State} {cost : ℕ} {trace : Trace} {answers : List A}
    (known : Witnesses first before cost trace answers)
    (implies : ∀ a native, first a native → next a native) :
    Witnesses next before cost trace answers :=
  known.imp (fun _ _ proof => ⟨proof.1, proof.2.1, implies _ _ proof.2.2⟩)

theorem shift_known {observe : A → State → Prop} {before middle : State} {leading cost : ℕ} {trace : Trace} {answers : List A}
    (ran : (X86FuelPrefix.fetches leading).run before = .ok () middle)
    (known : Witnesses observe middle cost trace answers) :
    Witnesses observe before (leading + cost) (shift leading trace) answers := by
  induction known with
  | nil => exact .nil
  | cons proof _ ih =>
    exact .cons ⟨Nat.add_le_add_left proof.1 _, X86FuelPrefix.fetches_then leading _ before middle _ ran proof.2.1, proof.2.2⟩ ih

theorem append {observe : A → State → Prop} {before : State} {cost : ℕ} {first rest : Trace} {a b : List A}
    (known : Witnesses observe before cost first a) (more : Witnesses observe before cost rest b) :
    Witnesses observe before cost (first ++ rest) (a ++ b) := by
  induction known with
  | nil => exact more
  | cons proof _ ih => exact .cons proof ih

theorem no_missing_observation {observe : A → State → Prop} {before : State} {cost : ℕ} {trace : Trace} {answers : List A}
    (known : Witnesses observe before cost trace answers) : trace.length = answers.length := known.length_eq

end Mettapedia.Machines.TIsa.StoreInstructions.NativeChoiceTrace
