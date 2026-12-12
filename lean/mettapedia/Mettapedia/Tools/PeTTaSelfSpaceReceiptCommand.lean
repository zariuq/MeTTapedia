module

public meta import Lean
public meta import Mettapedia.Tools.PeTTaSelfSpaceReceipt

/-! Elaborate a proposed self-space receipt in the surrounding namespace. -/

public meta section

namespace Mettapedia.Tools.PeTTaSelfSpaceReceipt

open Lean Elab Command
open Mettapedia.Languages.MeTTa.PeTTa

/-- Read the local `receiptRegistry` and generate private checkpoint declarations.
    The surrounding namespace supplies `receiptView` and the logical receipt imports.
    Generation proposes all the states. Lean still elaborates and checks every hop. -/
elab "derive_petta_self_space_receipt " fuel:num " from " initial:term : command => do
  let source ← liftTermElabM do
    let registryTerm ← Term.elabTermEnsuringType (mkIdent `receiptRegistry)
      (mkConst ``SpaceSemantics.Program)
    let stateTerm ← Term.elabTermEnsuringType initial (mkConst ``Streaming.State)
    Term.synthesizeSyntheticMVarsNoPostponing
    let registry ← unsafe Meta.evalExpr SpaceSemantics.Program (mkConst ``SpaceSemantics.Program)
      (← instantiateMVars registryTerm)
    let state ← unsafe Meta.evalExpr Streaming.State (mkConst ``Streaming.State)
      (← instantiateMVars stateTerm)
    match propose registry state fuel.getNat with
    | .ok text => pure text
    | .error problem => throwErrorAt initial "could not propose a self-space receipt: {problem}"
  for line in source.splitOn "\n" do
    unless line.isEmpty do
      match Parser.runParserCategory (← getEnv) `command line with
      | .ok declaration => elabCommand declaration
      | .error problem => throwErrorAt initial "could not parse a proposed receipt declaration: {problem}"

end Mettapedia.Tools.PeTTaSelfSpaceReceipt
