module

public import Mettapedia.Languages.MeTTa.PeTTa.ScopedSource
public import Lean.Elab.Tactic
public import Lean.Meta.Reduce

/-!
# Kernel-checked finite computations of the unifying source machine

Normalize one configuration and one transition at a time, then compose the
existing `run_succ_of_step` equations. This avoids repeatedly reducing an
entire stateful prefix when checking closed controls. The metaprogram only
proposes reflexivity and equality-composition terms; the kernel checks them.
It adds no evaluator, native decision axiom or completion assumption.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.UnifyingComputation

open Lean Meta Elab Tactic
open Unifying

elab "unifying_run" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_,left,_) := target.eq? | throwError "expected an equality observation"
  let observer := left.getAppFn
  unless observer.isConstOf ``observed || observer.isConstOf ``shown do
    throwError "expected observed or shown around a source run"
  let arguments := left.getAppArgs
  unless arguments.size == 1 do throwError "expected one source run"
  let computation := arguments[0]!
  unless computation.isAppOfArity ``Unifying.run 3 do throwError "unfold the source-run wrapper first"
  let inputs := computation.getAppArgs
  let registry := inputs[0]!
  let some fuel := (← whnf inputs[1]!).rawNatLit? | throwError "expected a concrete scheduler allowance"
  let mut remaining := fuel
  let mut current ← withTransparency .all <| reduce inputs[2]!
  let mut agreement ← mkEqRefl (mkApp3 (mkConst ``Unifying.run) registry (mkNatLit fuel) current)
  let mut terminal := false
  while !terminal do
    let stopped ← withTransparency .all <|
      reduce (mkApp3 (mkConst ``Unifying.run) registry (mkNatLit 0) current)
    if remaining == 0 || !(stopped.isAppOf ``Outcome.exhausted) then
      terminal := true
    else
      let advanced ← withTransparency .all <| reduce (mkApp2 (mkConst ``step) registry current)
      if advanced.isAppOf ``Option.some then
        let next := advanced.getAppArgs.back!
        let reflexive ← mkEqRefl advanced
        let equation ← withTransparency .all <| mkAppM ``run_succ_of_step
          #[registry,mkNatLit (remaining - 1),current,next,reflexive]
        agreement ← mkEqTrans agreement equation
        current := next
        remaining := remaining - 1
      else
        terminal := true
  let final ← withTransparency .all <|
    reduce (mkApp3 (mkConst ``Unifying.run) registry (mkNatLit remaining) current)
  agreement ← mkEqTrans agreement (← mkEqRefl final)
  let proof ← mkCongrArg observer agreement
  unless ← withTransparency .all <| isDefEq (← inferType proof) target do
    throwError "the checked source computation does not match the requested observation"
  goal.assign proof
  replaceMainGoal []

protected theorem endpoint_next (registry : SpaceSemantics.Program) (n : Nat)
    (source target : Configuration) (next : step registry source = some target) :
    ScopedSource.endpoint registry (n+1) source = ScopedSource.endpoint registry n target := by
  simp [ScopedSource.endpoint, Mettapedia.Machines.BoundedDeterministicRun.run, next]

protected theorem endpoint_stopped (registry : SpaceSemantics.Program) (n : Nat)
    (source : Configuration) (stopped : step registry source = none) :
    ScopedSource.endpoint registry n source = source :=
  Mettapedia.Machines.BoundedDeterministicRun.run_of_none (step registry) source stopped n

/-- A reached source configuration with evidence of its prefix. Its
continuation can be checked separately without recomputing that prefix. -/
abbrev CheckedPrefix (registry : SpaceSemantics.Program) (source : Configuration) (n : Nat) :=
  {reached // ScopedSource.endpoint registry n source = reached}

theorem endpoint_add (registry : SpaceSemantics.Program) (first second : Nat) (source : Configuration) :
    ScopedSource.endpoint registry (first+second) source =
      ScopedSource.endpoint registry second (ScopedSource.endpoint registry first source) :=
  Mettapedia.Machines.BoundedDeterministicRun.run_add (step registry) first second source

def CheckedPrefix.append {registry : SpaceSemantics.Program} {source : Configuration} {first second : Nat}
    (p : CheckedPrefix registry source first) (q : CheckedPrefix registry p.val second) :
    CheckedPrefix registry source (first+second) :=
  ⟨q.val, (endpoint_add registry first second source).trans
    ((congrArg (ScopedSource.endpoint registry second) p.property).trans q.property)⟩

/-- Produce a concrete reached configuration with an equality proof.
This also supports a cut before completion. Later proofs can inspect
the configuration without renormalizing the entire source prefix. -/
elab "unifying_snapshot" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnf (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``Subtype 2 do
    throwError "expected a configuration subtype with endpoint evidence"
  let targetParts := target.getAppArgs
  let initial ← withLocalDeclD `reached targetParts[0]! fun reached => do
    let condition ← whnf (mkApp targetParts[1]! reached)
    let some (_,lhs,rhs) := condition.eq? | throwError "expected an endpoint equality"
    unless rhs == reached do throwError "expected the endpoint on the left"
    unless lhs.isAppOfArity ``ScopedSource.endpoint 3 do
      throwError "expected ScopedSource.endpoint on the left"
    pure lhs
  let parts := initial.getAppArgs
  let registry := parts[0]!
  let some fuel := (← whnf parts[1]!).rawNatLit? | throwError "expected a concrete scheduler allowance"
  let mut remaining := fuel
  let mut current ← withTransparency .all <| reduce parts[2]!
  let endpoint (n : Nat) (c : Expr) := mkApp3 (mkConst ``ScopedSource.endpoint) registry (mkNatLit n) c
  let first := endpoint fuel current
  let trans (middle last left right : Expr) := mkAppN (mkConst ``Eq.trans [.succ .zero])
    #[targetParts[0]!,first,middle,last,left,right]
  let mut agreement ← mkEqRefl first
  let mut terminal := false
  while remaining > 0 && !terminal do
    let advanced ← withTransparency .all <| reduce (mkApp2 (mkConst ``step) registry current)
    if advanced.isAppOf ``Option.some then
      let next := advanced.getAppArgs.back!
      let edge := mkAppN (mkConst ``UnifyingComputation.endpoint_next)
        #[registry,mkNatLit (remaining-1),current,next,← mkEqRefl advanced]
      agreement := trans (endpoint remaining current) (endpoint (remaining-1) next) agreement edge
      current := next
      remaining := remaining - 1
    else if advanced.isAppOf ``Option.none then
      let stopped := mkAppN (mkConst ``UnifyingComputation.endpoint_stopped)
        #[registry,mkNatLit remaining,current,← mkEqRefl advanced]
      agreement := trans (endpoint remaining current) current agreement stopped
      terminal := true
    else
      throwError "the source transition did not compute a closed verdict"
  unless terminal do
    agreement := trans (endpoint 0 current) current agreement (← mkEqRefl current)
  goal.assign (mkAppN (mkConst ``Subtype.mk [.succ .zero])
    #[targetParts[0]!,targetParts[1]!,current,agreement])
  replaceMainGoal []

end Mettapedia.Languages.MeTTa.PeTTa.UnifyingComputation
