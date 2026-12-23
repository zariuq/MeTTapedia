module

public import Mettapedia.Validation.Lean.PeTTa.Universe

/-!
# Checking a universe before interning it

The HasParam traversal has two results. One is explicit, the bit recording
whether a parameter occurs. The other follows from reaching an answer at
all. Every input which gets an answer denotes a level, even on a branch
where the bit is false. Both arguments of a maximum are inspected.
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

open Lean4Lean (VLevel)
open Serial (Clause)
open TestSyntax (action num)

namespace Universe
namespace Syntax

def either := form "if" [.var "a", Effects.boolean true, .var "b"]
def has := Atom.symbol "HasParam"
def param := form "if" [action num (.var "n"), Effects.boolean true, form "empty" []]
def recA := action has (.var "a")
def recB := action has (.var "b")
def combine := form "kernel:either" [recA, recB]
def arms : Cases := [
  (.symbol "Zero", Effects.boolean false),
  (form "Param" [.var "n"], param),
  (form "Succ" [.var "a"], recA),
  (form "Max" [.var "a", .var "b"], combine),
  (form "IMax" [.var "a", .var "b"], combine)]
def body := casesOn (.var "l") arms

end Syntax

structure ParameterCode (p : Program) : Prop where
  number : IntegerCode p
  either : Definition p "kernel:either" [.var "a",.var "b"] Syntax.either
  traverse : Clause p "kernel:do" [Syntax.has, .var "l"] Syntax.body

variable {p : Program} {s t : State} {x a : Atom} {b : Subst}

theorem ParameterCode.either_value (code : ParameterCode p) {l r : Bool}
    (call : Invokes p s "kernel:either" [Effects.boolean l, Effects.boolean r] t [a]) :
    t = s ∧ a = Effects.boolean (l || r) := by
  obtain ⟨mid, value, test, chosen⟩ := Gives.branch (code.either.binary_vars (by decide) call)
  obtain ⟨same, eq⟩ := test.lookup (v := Effects.boolean l) rfl
  subst mid value
  cases l with
  | false =>
    rw [ite_eq_right (by decide)] at chosen
    exact chosen.lookup rfl
  | true =>
    rw [ite_eq_left (by rfl)] at chosen
    exact chosen.grounded

private theorem ParameterCode.param (code : ParameterCode p) {n : Atom}
    (found : b.lookup "n" = some n) (run : Gives p s b Syntax.param t a) :
    ∃ i : Nat, n = label i ∧ a = Effects.boolean true ∧ t = s := by
  obtain ⟨u, v, test, chosen⟩ := Gives.branch run
  split at chosen
  · rename_i h
    have truth := beq_iff_eq.mp h
    subst v
    obtain ⟨i, rfl, same⟩ := code.number.read (invoke_test code.traverse.dispatch found test)
    obtain ⟨same', result⟩ := chosen.grounded
    exact ⟨_, (label_of_int i).symm, result, same'.trans same⟩
  · exact chosen.no_empty.elim

def Inspected (p : Program) (x : Atom) :=
  ∀ {s t a}, Invokes p s "kernel:do" [Syntax.has,x] t [a] →
    ∃ u, x = term u ∧ a = Effects.boolean (uses u) ∧ t = s

private theorem ParameterCode.combine (code : ParameterCode p) {x y : Atom}
    (left : b.lookup "a" = some x) (right : b.lookup "b" = some y)
    (ih : Inspected p x) (jh : Inspected p y) (run : Gives p s b Syntax.combine t a) :
    ∃ u v, x = term u ∧ y = term v ∧ a = Effects.boolean (uses u || uses v) ∧ t = s := by
  obtain ⟨z, first, w, second, pre, post, call⟩ := code.either.dispatch.binary_inv rfl run
  obtain ⟨u, xEq, firstEq, same⟩ := ih (invoke_test code.traverse.dispatch left pre)
  obtain ⟨v, yEq, secondEq, same'⟩ := jh (invoke_test code.traverse.dispatch right post)
  subst first second w z
  obtain ⟨identical, result⟩ := code.either_value call
  exact ⟨u, v, xEq, yEq, result, identical⟩

private theorem smaller {head : String} {x : Atom} {xs : List Atom} (member : x ∈ xs) :
    sizeOf x < sizeOf (form head xs) := by
  have := List.sizeOf_lt_of_mem member
  simp [form]
  omega

theorem ParameterCode.inspect (code : ParameterCode p) (x : Atom) : Inspected p x := by
  induction x using WellFounded.induction (measure (fun v : Atom => sizeOf v)).wf with
  | h x ih =>
    intro s t a run
    have act := code.traverse.invoked (b := [("l",x)]) (by with_unfolding_all rfl) run
    obtain ⟨mid, value, env, action, arg, chosen, reply⟩ := Gives.casesOn act
    obtain ⟨same, input⟩ := arg.lookup (v := x) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨hit, rfl⟩ | ⟨_, more⟩
    · obtain ⟨rfl, _⟩ := Serial.match_symbol hit
      obtain ⟨identical, eq⟩ := reply.grounded
      exact ⟨.zero, rfl, eq, identical⟩
    rcases Serial.select_cons more with ⟨hit, rfl⟩ | ⟨_, next⟩
    · obtain ⟨n, rfl, found⟩ := Serial.capture_form (by decide) hit
      obtain ⟨i, rfl, truth, same⟩ := code.param (Serial.matched_variable found) reply
      exact ⟨.param i, rfl, by simpa [uses, VLevel.bound] using truth, same⟩
    rcases Serial.select_cons next with ⟨hit, rfl⟩ | ⟨_, lastTwo⟩
    · obtain ⟨l, rfl, found⟩ := Serial.capture_form (by decide) hit
      have call := invoke_test code.traverse.dispatch (Serial.matched_variable found) reply
      obtain ⟨u, rfl, result, same⟩ := ih l (smaller (by simp)) call
      exact ⟨.succ u, rfl, result, same⟩
    rcases Serial.select_cons lastTwo with ⟨hit, rfl⟩ | ⟨_, last⟩
    · obtain ⟨l, r, tmp, rfl, field, rest⟩ := Serial.match_pair (by decide) hit
      have head := SpaceSemantics.matchValue_lookup_extends rest _ _ (Serial.matched_variable field)
      obtain ⟨u, v, rfl, rfl, eq, same⟩ := code.combine head (Serial.matched_variable rest)
        (ih l (smaller (by simp))) (ih r (smaller (by simp))) reply
      exact ⟨.max u v, rfl, by rw [uses_max, eq], same⟩
    · obtain ⟨hit, rfl⟩ := Serial.select_single last
      obtain ⟨l, r, tmp, rfl, field, rest⟩ := Serial.match_pair (by decide) hit
      have head := SpaceSemantics.matchValue_lookup_extends rest _ _ (Serial.matched_variable field)
      obtain ⟨u, v, rfl, rfl, eq, same⟩ := code.combine head (Serial.matched_variable rest)
        (ih l (smaller (by simp))) (ih r (smaller (by simp))) reply
      exact ⟨.imax u v, rfl, by rw [uses_imax, eq], same⟩

theorem ParameterCode.valid (code : ParameterCode p)
    (run : Invokes p s "kernel:do" [Syntax.has,x] t [a]) :
    Intern.Level x ∧ t = s := by
  obtain ⟨u, rfl, _, same⟩ := code.inspect x run
  exact ⟨level u, same⟩

theorem ParameterCode.no_number (code : ParameterCode p) (i : Int) :
    ¬ Invokes p s "kernel:do" [Syntax.has,Intern.int i] t [a] := by
  intro run
  cases (code.valid run).1

end Universe

end Mettapedia.Validation.Lean.PeTTa
