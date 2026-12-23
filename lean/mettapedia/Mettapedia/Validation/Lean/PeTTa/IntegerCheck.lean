module

public import Mettapedia.Validation.Lean.PeTTa.Sorts
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Integers

/-!
# The number tests in the kernel

Numeric fields of a witness are checked as data. Successful natural
number tests give nonnegative integers even when the input is arbitrary
and the state contains custom function declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

open Serial (Clause)
open Intern (int)

namespace TestSyntax

def action (test x : Atom) := form "kernel:do" [test, x]
def num := Atom.symbol "Number"
def nat := Atom.symbol "Natural"
def isGrounded := form "==" [form "get-metatype" [.var "x"], .symbol "Grounded"]
def numberBody := form "if" [isGrounded, GroundSyntax.numberTest, Effects.boolean false]
def checkNat := form "if" [action num (.var "x"),
  form "<=" [number 0, .var "x"], Effects.boolean false]

end TestSyntax

open TestSyntax (action num nat)

structure IntegerCode (p : Program) : Prop where
  numberClause : Clause p "kernel:do" [num, .var "x"] TestSyntax.numberBody
  naturalClause : Clause p "kernel:do" [nat, .var "x"] TestSyntax.checkNat

variable {p : Program} {s t : State} {b : Subst} {x a test e : Atom}

theorem IntegerCode.dispatch (code : IntegerCode p) : FunctionAt p "kernel:do" 2 :=
  code.numberClause.dispatch

theorem invoke_test {test name : String} (dispatch : FunctionAt p "kernel:do" 2)
    (bound : b.lookup name = some x)
    (run : Gives p s b (action (.symbol test) (.var name)) t a) :
    Invokes p s "kernel:do" [.symbol test,x] t [a] := by
  obtain ⟨u, tag, v, arg, first, second, call⟩ := dispatch.binary_inv rfl run
  obtain ⟨same, eq⟩ := first.symbol
  subst u tag
  obtain ⟨same, eq⟩ := second.lookup bound
  subst v arg
  exact call

theorem IntegerCode.read (code : IntegerCode p)
    (run : Invokes p s "kernel:do" [num,x] t [Effects.boolean true]) :
    ∃ i : Int, x = int i ∧ t = s := by
  have act := code.numberClause.invoked (b := [("x",x)]) (by with_unfolding_all rfl) run
  obtain ⟨mid, value, test, chosen⟩ := Gives.branch act
  obtain ⟨u, tag, ref, left, right, eq⟩ := test.equal
  obtain ⟨v, atX, identity⟩ := left.metatype
  obtain ⟨s₁, e₁⟩ := atX.lookup (v := x) rfl
  obtain ⟨s₂, _⟩ := right.symbol
  subst v mid u
  split at chosen
  · obtain ⟨w, name, actual, expected⟩ := chosen.equal_true
    obtain ⟨same, eqName⟩ := expected.symbol
    subst name w
    obtain ⟨i, check⟩ := actual.type_number
    obtain ⟨same, val⟩ := check.lookup (v := x) rfl
    exact ⟨i, val.symm, same⟩
  · cases chosen.grounded.2

theorem IntegerCode.natural (code : IntegerCode p)
    (run : Invokes p s "kernel:do" [nat,x] t [Effects.boolean true]) :
    ∃ n : Nat, x = number n ∧ t = s := by
  have act := code.naturalClause.invoked (b := [("x",x)]) (by with_unfolding_all rfl) run
  obtain ⟨u, value, test, chosen⟩ := Gives.branch act
  split at chosen
  · rename_i h
    have same := beq_iff_eq.mp h
    subst value
    have invoked := invoke_test code.dispatch (x := x) rfl test
    obtain ⟨i, hx, hu⟩ := code.read invoked
    subst x u
    obtain ⟨v, zero, w, right, leftArg, rightArg, call⟩ := chosen.binary_builtin rfl rfl rfl rfl rfl
    obtain ⟨same, zeroEq⟩ := leftArg.grounded
    obtain ⟨same', data⟩ := rightArg.lookup (v := int i) rfl
    subst w v zero right
    obtain ⟨same, result⟩ := Serial.le_integer call
    have nonneg : 0 ≤ i := by simpa [Effects.boolean] using result.symm
    exact ⟨i.toNat, by simp [int, number, nonneg], same⟩
  · cases chosen.grounded.2

end Mettapedia.Validation.Lean.PeTTa
