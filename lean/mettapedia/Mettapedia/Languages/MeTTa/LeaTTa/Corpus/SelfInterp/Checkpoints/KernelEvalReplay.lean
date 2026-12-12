module

public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.KernelEvalReplay.Quotation
public meta import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.KernelEvalReplay.Quotation
public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.ReplayTrace
public meta import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.ReplayTrace
public import Mettapedia.Tools.KernelReflexivity
public meta import Mettapedia.Tools.KernelReflexivity

/-!
# Generated checkpoints for closed evaluation proofs

An equivalent evaluator proposes the intermediate terms. The kernel
checks each proposed checkpoint. Adjacent steps keep the exact fuel
and endpoint required by the reference evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints

open Lean Elab Tactic Meta
open MeTTaIL

private meta def kernelEquality (left right : Expr) : TacticM Expr := do
  let equality ← mkEq left right
  let checkpoint ← mkFreshExprSyntheticOpaqueMVar equality
  let pending ← evalTacticAt (← `(tactic| kernel_reflexivity)) checkpoint.mvarId!
  unless pending.isEmpty do
    throwError "The checkpoint equality was not checked"
  instantiateMVars checkpoint

/-- Use an evaluator agreement theorem whose right side is the reference
evaluation. The chunk size is given explicitly. -/
elab "kernel_replay_eval " chunk:num " using " equality:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let environment ← getEnv
    if target.hasFVar || target.hasMVar || target.hasLevelParam ||
        target.hasSorry || environment.hasUnsafe target then
      throwError "Expected a closed safe evaluation equality"
    let some (_, lhs, final) := target.eq? | throwError "Expected an equality"
    unless lhs.getAppFn.isConstOf ``MeTTaIL.eval do
      throwError "Expected reference evaluation on the left"
    let #[program, budget, input] := lhs.getAppArgs | throwError "Expected a full evaluation"
    let some fuel ← getNatValue? budget | throwError "Expected a numeral fuel"
    let chunkSize := chunk.getNat
    unless chunkSize > 0 do throwErrorAt chunk "Checkpoint size must be positive"
    let equivalent ← elabTerm equality none
    let mut remaining := fuel
    let mut state := input
    let mut steps : Array Expr := #[]
    while remaining > 0 do
      let used := min chunkSize remaining
      let agreement := mkApp2 equivalent (mkNatLit used) state
      let some (_, faster, reference) := (← inferType agreement).eq?
        | throwErrorAt equality "Expected indexed evaluation equal to reference evaluation"
      unless ← isDefEq reference (mkApp3 (mkConst ``MeTTaIL.eval) program (mkNatLit used) state) do
        throwErrorAt equality "The reference side of the agreement differs from the requested evaluation"
      let value ← unsafe evalExpr' AST ``AST faster
      let proposed := toExpr value
      let checked ← kernelEquality faster proposed
      let reversed ← mkAppM ``Eq.symm #[agreement]
      steps := steps.push (← mkAppM ``Eq.trans #[reversed, checked])
      remaining := remaining - used
      state := proposed
    let mut replay ← mkAppOptM ``ReplayTrace.done #[some program, some state]
    for step in steps.reverse do
      replay ← mkAppM ``ReplayTrace.next #[step, replay]
    let evaluated ← mkAppM ``ReplayTrace.evaluated #[replay]
    let endpoint ← kernelEquality state final
    let proof ← mkAppM ``Eq.trans #[evaluated, endpoint]
    unless ← isDefEq (← inferType proof) target do
      throwError "The checked replay does not have the requested type"
    goal.assign proof
    replaceMainGoal []

end Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints
