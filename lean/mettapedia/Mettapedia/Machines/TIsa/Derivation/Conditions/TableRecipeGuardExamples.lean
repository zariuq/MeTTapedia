module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuard
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableExamples

/-!
Two executed conditions share a grounded argument but write their result
into different unknowns. The second condition admits the table only at
the same scope and within the stated price cap.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuard.Examples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig)
open NamesOnTheStep (Expr)
open Mettapedia.Machines.MachineCore.ObservedPrefix (initial)
open ScopedTableExamples

def enteredPair : State rowSig Nat Expr :=
  .solve 1 store [.condition entered, .condition (query 6 9)] started .fire .quiescent

def sameView (_ : State rowSig Nat Expr) : Nat := 5

def laterView : State rowSig Nat Expr → Nat
  | .solve _ _ (.condition condition :: _) _ _ _ => if condition.value = .var 9 then 6 else 5
  | _ => 5

def reached (scope : State rowSig Nat Expr → Nat) (fuel : Nat) :
    Calls Rows.matcher source [] scope enteredPair :=
  (initial (machine := core Rows.matcher source []) (observe := asked scope) (entry := enteredPair)).run fuel

def cheap : Budget := ⟨⟨12, 3, 1, 1, 1, 32, 12, 4⟩, 2, 2⟩

theorem the_first_entered_call_is_not_a_repeat :
    eligible cheap .count (reached sameView 0) = false := by decide +kernel

theorem observed_variant_at_the_second_call :
    (reached sameView 3).events.length = 1 ∧ eligible cheap .count (reached sameView 3) = true := by
  decide +kernel

theorem a_new_view_is_not_a_repeat :
    (reached laterView 3).events.length = 1 ∧ eligible cheap .count (reached laterView 3) = false := by
  decide +kernel

theorem an_executed_repeat_cannot_pay_for_an_expensive_probe :
    eligible { cheap with probe := 100 } .count (reached sameView 3) = false := by
  decide +kernel

theorem a_repeat_preserves_the_demand_gate :
    eligible cheap .first (reached sameView 3) = false ∧ eligible cheap .ordered (reached sameView 3) = false ∧
      eligible cheap .timed (reached sameView 3) = false :=
  order_demands_decline cheap (reached sameView 3)

theorem price_bound_for_every_positive_number_of_uses (uses : Nat) (positive : 1 ≤ uses) :
    cheap.charged (reached sameView 3).events.length uses ≤ 2 * (TableWork.plain cheap.prices uses).work :=
  cheap.work_le _ uses positive (by decide +kernel)

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuard.Examples
