module

public import Mettapedia.Logic.FiniteGroundCongruence
import Mathlib.Tactic.FinCases

/-!
# A fixed head key cannot decide argument-sensitive ground equality

Two same-arity applications can be equal only at one of their arguments.
Equating the names to recover that match would also equate a different
pair of applications. This is a limit on deciding the relation by a fixed
named key, not on using such a key as one stage of a separately justified
prefilter. No evaluation or argument demand policy is chosen here.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ArgumentSensitiveDispatch

open Mettapedia.Logic.FiniteGroundCongruence

theorem no_argument_blind_decision {Head Arg : Type}
    (eligible : Head → Head → Arg → Prop) (left right : Head)
    {a b : Arg} (equalAtA : eligible left right a) (differentAtB : ¬ eligible left right b) :
    ¬ ∃ decidePair : Head → Head → Prop,
        ∀ x y argument, eligible x y argument ↔ decidePair x y := by
  rintro ⟨decidePair, exact_⟩
  exact differentAtB ((exact_ left right b).mpr ((exact_ left right a).mp equalAtA))

namespace GroundExample

/-- Nodes 0 and 1 are f(a), g(a). Nodes 2 and 3 are f(b), g(b).
Nodes 4–7 are the four distinct atomic leaves. -/
def shapes : Shape (Fin 8) := fun v =>
  if v = 0 then some [4, 6]
  else if v = 1 then some [5, 6]
  else if v = 2 then some [4, 7]
  else if v = 3 then some [5, 7]
  else none

def equations : Finset (Fin 8 × Fin 8) := {(0, 1)}

def application (head argument : Bool) : Fin 8 :=
  match head, argument with
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

private def separate (v : Fin 8) : Nat := if v = 1 then 0 else v.val

private theorem separates_classes {a b : Fin 8} (eq : Entails shapes equations a b) :
    separate a = separate b := by
  have seeds : ∀ p ∈ equations, separate p.1 = separate p.2 := by decide
  have compatible : ∀ x y, respectsApplications shapes separate x y := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [respectsApplications, shapes, separate] <;> decide
  exact entails_respects separate seeds compatible eq

theorem same_at_a : Entails shapes equations (application false false) (application true false) :=
  .given (by decide)

theorem different_at_b : ¬ Entails shapes equations (application false true) (application true true) := by
  intro equality
  have impossible := separates_classes equality
  exact (by decide : separate (application false true) ≠ separate (application true true)) impossible

theorem operators_not_aliased : ¬ Entails shapes equations 4 5 := by
  intro equality
  exact (by decide : separate 4 ≠ separate 5) (separates_classes equality)

/-- Even with equality keys of arbitrary type, no fixed head-based key
implements the two application comparisons. Both are unary. -/
theorem no_named_key_for_both_applications (Key : Type) :
    ¬ ∃ key : Bool → Key, ∀ x y arg,
        Entails shapes equations (application x arg) (application y arg) ↔ key x = key y := by
  rintro ⟨key, exact_⟩
  exact no_argument_blind_decision
    (fun x y arg => Entails shapes equations (application x arg) (application y arg))
    false true same_at_a different_at_b ⟨fun x y => key x = key y, exact_⟩

end GroundExample
end Mettapedia.Languages.MeTTa.SpaceTheory.ArgumentSensitiveDispatch
