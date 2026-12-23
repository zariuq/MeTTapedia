module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Store

/-!
# Primitive tests on integers

The number type is obtained from the value itself. These lemmas
account for both the primitive result and the state after evaluating
the arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s t : State} {b : Subst} {x y a : Atom}

/-- A successful Number response identifies an integer value. -/
theorem type_number (call : StdLib.apply s "get-type" [x] = .ok (t, [.symbol "Number"])) :
    ∃ i : Int, x = .grounded (.int i) ∧ t = s := by
  cases x with
  | grounded v =>
    cases v with
    | int i =>
      change Except.ok (ε := Effects.Fault) (s, [Atom.symbol "Number"]) =
        .ok (t, [.symbol "Number"]) at call
      cases call
      exact ⟨i, rfl, rfl⟩
    | string str =>
      change Except.ok (ε := Effects.Fault) (s, [Atom.symbol "String"]) =
        .ok (t, [.symbol "Number"]) at call
      simp at call
    | bool v =>
      change Except.ok (ε := Effects.Fault) (s, [Atom.symbol "Bool"]) =
        .ok (t, [.symbol "Number"]) at call
      simp at call
    | custom =>
      change Except.error (Effects.Fault.invalidArguments "get-type") =
        .ok (t, [Atom.symbol "Number"]) at call
      contradiction
  | _ =>
    change Except.error (Effects.Fault.invalidArguments "get-type") =
      .ok (t, [Atom.symbol "Number"]) at call
    contradiction

theorem Gives.type_number (run : Gives p s b (form "get-type" [x]) t (.symbol "Number")) :
    ∃ i : Int, Gives p s b x t (.grounded (.int i)) := by
  obtain ⟨u, v, arg, call⟩ := run.unary_builtin rfl rfl rfl rfl
  obtain ⟨i, rfl, rfl⟩ := Serial.type_number call
  exact ⟨_, arg⟩

theorem Gives.equal_true (run : Gives p s b (form "==" [x,y]) t (Effects.boolean true)) :
    ∃ u v, Gives p s b x u v ∧ Gives p u b y t v := by
  obtain ⟨u, v, w, left, right, eq⟩ := run.equal
  have same : v = w := by simpa [Effects.boolean] using eq.symm
  subst w
  exact ⟨u, v, left, right⟩

theorem le_integer {i j : Int} (call : StdLib.apply s "<="
    [.grounded (.int i), .grounded (.int j)] = .ok (t,[a])) :
    t = s ∧ a = Effects.boolean (i ≤ j) := by
  change Except.ok (ε := Effects.Fault) (s, [Effects.boolean (i ≤ j)]) = .ok (t,[a]) at call
  cases call
  exact ⟨rfl,rfl⟩

theorem lt_integer {i j : Int} (call : StdLib.apply s "<"
    [.grounded (.int i), .grounded (.int j)] = .ok (t,[a])) :
    t = s ∧ a = Effects.boolean (i < j) := by
  change Except.ok (ε := Effects.Fault) (s, [Effects.boolean (i < j)]) = .ok (t,[a]) at call
  cases call
  exact ⟨rfl,rfl⟩

theorem add_integer {i j : Int} (call : StdLib.apply s "+"
    [.grounded (.int i), .grounded (.int j)] = .ok (t,[a])) :
    t = s ∧ a = .grounded (.int (i+j)) := by
  change Except.ok (ε := Effects.Fault) (s, [Atom.grounded (.int (i+j))]) = .ok (t,[a]) at call
  cases call
  exact ⟨rfl,rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
