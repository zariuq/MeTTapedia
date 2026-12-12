module

public import Mettapedia.Tools.KernelReflexivity
public meta import Mettapedia.Tools.KernelReflexivity

/-!
# Kernel checks along a captured list's concatenations

The leaves are checked by the existing closed equality tactic. The
concatenation law proves the same Boolean assertion for the original list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.KernelListChecks

open Lean Meta Elab Tactic

/-- The append proof emitted by `kernel_all_reflexivity` in the importing module. -/
theorem all_append_of_true {α : Type _} (test : α → Bool) (left right : List α)
    (checkedLeft : left.all test = true) (checkedRight : right.all test = true) :
    (left ++ right).all test = true := by
  simp only [List.all_append, checkedLeft, checkedRight, Bool.true_and]

private meta def exposeAppend (list : Expr) : MetaM Expr :=
  withTransparency .all <|
    withCanUnfoldPred (fun _ info => pure (info.name != ``List.append)) (whnf list)

private meta partial def proveAll (all element test list : Expr) : TacticM Expr := do
  let exposed ← withCurrHeartbeats (exposeAppend list)
  if exposed.isAppOfArity ``List.append 3 then
    let arguments := exposed.getAppArgs
    let left := arguments[1]!
    let right := arguments[2]!
    let checkedLeft ← proveAll all element test left
    let checkedRight ← proveAll all element test right
    return mkAppN (Lean.mkConst ``all_append_of_true all.constLevels!)
      #[element, test, left, right, checkedLeft, checkedRight]
  else
    withCurrHeartbeats do
      let goal ← mkEq (mkApp3 all element list test) (Lean.mkConst ``Bool.true)
      elabTerm (← `(by kernel_reflexivity)) (some goal)

elab "kernel_all_reflexivity" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, all, asserted) := target.eq? | throwError "Expected an equality"
  unless asserted.isConstOf ``Bool.true && all.isAppOfArity ``List.all 3 do
    throwError "Expected List.all with value true"
  let arguments := all.getAppArgs
  let proof ← proveAll all.getAppFn arguments[0]! arguments[2]! arguments[1]!
  withCurrHeartbeats (goal.assign proof)
  replaceMainGoal []

/-! ## Controls -/

example : ([1, 2] ++ ([3] ++ [4])).all (· < 5) = true := by
  kernel_all_reflexivity

private def invalidChunk : List Nat := [1, 2] ++ ([3] ++ [9])

example : invalidChunk.all (· < 5) = false := by
  fail_if_success have : invalidChunk.all (· < 5) = true := by kernel_all_reflexivity
  kernel_reflexivity

end Mettapedia.Tools.KernelListChecks
