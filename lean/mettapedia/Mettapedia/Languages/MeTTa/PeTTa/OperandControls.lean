module

public import Mettapedia.Languages.MeTTa.PeTTa.OperandEvaluator

/-!
# Controls for binder-machine substitution inside PeTTa

The controls use evaluation of the compiled program through its readback
theorem. In particular a returned quotation retains the data it encloses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands.Controls

open OSLFCore (Atom)
open Serial (form)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)

def exampleProgram : SpaceSemantics.Program := { equations := [], declarations := [] }
def openArguments : Subst :=
  [("x",.var "y"),("x",.symbol "late"),("y",.symbol "captured"),("unused",.symbol "extra")]
def openBody := form "f" [.var "x",.var "missing",.var "x"]
def localQuote := form "let" [.var "x",.symbol "kept",
  form "quote" [form "empty" [.var "x",.var "x"]]]
def observe (e : Atom) (n : Nat) : Option (List Atom) := do
  let .complete _ xs [] [] ← fires exampleProgram Effects.empty [] e n | none
  return xs

theorem shadow :
    specialize openArguments openBody =
      some (form "f" [.var "y",.var "missing",.var "y"]) := by
  rw [specialize_eq]
  decide +kernel

theorem simultaneous :
    specialize openArguments (.var "x") ≠ some (.symbol "captured") := by
  rw [specialize_eq]
  decide +kernel

theorem irrelevant_binding :
    specialize openArguments openBody = specialize [("x",.var "y")] openBody := by
  apply reuse
  intro x mem
  have two : support openBody = ["missing","x"] := by decide +kernel
  rw [two] at mem
  rcases List.mem_cons.mp mem with rfl | rest
  · decide +kernel
  · obtain rfl := List.mem_singleton.mp rest
    decide +kernel

theorem malformed :
    evaluate (.fvar "bindings") (.fvar "body") = [] := by decide +kernel

theorem quotation :
    observe localQuote 20 = some [form "empty" [.symbol "kept",.symbol "kept"]] := by
  rw [observe,observation _ _ _ _ _ Effects.empty_empty_tail (fun _ _ => rfl)]
  decide +kernel

theorem exhausted : observe localQuote 0 = none := by
  rw [observe,observation _ _ _ _ _ Effects.empty_empty_tail (fun _ _ => rfl)]
  decide +kernel

theorem no_answer : observe (form "empty" []) 8 = some [] := by
  rw [observe,observation _ _ _ _ _ Effects.empty_empty_tail (fun _ _ => rfl)]
  decide +kernel

theorem multiplicity :
    observe (form "superpose" [.expression [.symbol "a",.symbol "b",.symbol "a"]]) 30 =
      some [.symbol "a",.symbol "b",.symbol "a"] := by
  rw [observe,observation _ _ _ _ _ Effects.empty_empty_tail (fun _ _ => rfl)]
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands.Controls
