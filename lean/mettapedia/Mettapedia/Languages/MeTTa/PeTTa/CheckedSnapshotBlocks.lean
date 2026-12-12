module

public import Mettapedia.Languages.MeTTa.PeTTa.BridgeKit
public import Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
public import Mettapedia.Tools.KernelReflexivity
public meta import Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay

/-!
# Kernel-checked blocks for closed PeTTa runs

The evaluator proposes finite snapshots. Every proposed endpoint is checked
against the original transition function before its remaining budget can
be resumed. The proof retains the whole decoded configuration and the
original allowance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open SpaceSemantics (Program)
open Eval ProgramReplay
open Lean Meta Elab Term

protected theorem run_after_block (program : Program) (fuel remaining : Nat)
    (source target : Snapshot) (checked : retainedSnapshot program fuel source = target) :
    run program (fuel + remaining) source.decode = run program remaining target.decode := by
  rw [← checked, retainedSnapshot_decode, ← run_advance program remaining, advance_split, run_advance]

protected def withCore (core : List Atom) (snapshot : Snapshot) : Snapshot :=
  { snapshot with core }

protected def propose (program : Program) (fuel width : Nat)
    (initial : Snapshot) : List (Nat × Bool × Snapshot) := Id.run do
  let mut proposals := []
  let mut previous := initial
  let mut remaining := fuel
  for _ in [: (fuel + width - 1) / width] do
    let paid := min width remaining
    let reached := retainedSnapshot program paid previous
    let sharesCore := reached.core == initial.core
    let payload := if sharesCore then CheckedSnapshotBlocks.withCore [] reached else reached
    proposals := (paid, sharesCore, payload) :: proposals
    remaining := remaining - paid
    previous := reached
    if (step program reached.decode).isNone then break
  return proposals.reverse

meta section Elaboration

local instance : ToExpr Atom where
  toExpr := BridgeKit.atomToExpr
  toTypeExpr := Lean.mkConst ``Atom

deriving instance ToExpr for Effects.Fault
deriving instance ToExpr for Target
deriving instance ToExpr for Control
deriving instance ToExpr for Frame
deriving instance ToExpr for Snapshot

protected def closedArgument (stx : Syntax) (type : Expr) : TermElabM Expr := do
  let term ← elabTermEnsuringType stx type
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  if term.hasFVar || term.hasMVar || term.hasLevelParam || term.hasSorry || (← getEnv).hasUnsafe term then
    throwErrorAt stx "Expected a closed safe argument"
  return term
open Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks (closedArgument)

protected def verifiedEquality (target : Expr) : TermElabM Expr := do
  let proof ← elabTerm (← `(by kernel_reflexivity)) (some target)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars proof
open Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks (verifiedEquality)

syntax "retained_run% " term:max ", " term:max ", " num ", " num : term

elab_rules : term
  | `(retained_run% $program, $initial, $fuel:num, $width:num) => do
      let program ← closedArgument program (Lean.mkConst ``Program)
      let snapshotType := Lean.mkConst ``Snapshot
      let initial ← closedArgument initial snapshotType
      let fuel := fuel.getNat
      let width := width.getNat
      if width = 0 then throwError "The replay block size must be positive"
      let budget := mkNatLit fuel
      let code := mkApp4 (Lean.mkConst ``Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks.propose) program budget (mkNatLit width) initial
      let proposals ← unsafe evalExpr (List (Nat × Bool × Snapshot))
        (toTypeExpr (List (Nat × Bool × Snapshot))) code
      let core := mkApp (Lean.mkConst ``Snapshot.core) initial
      let start := mkApp3 (Lean.mkConst ``run) program budget (mkApp (Lean.mkConst ``Snapshot.decode) initial)
      let mut previous := initial
      let mut remaining := fuel
      let mut result ← mkEqRefl start
      for (paid, sharesCore, packet) in proposals do
        unless 0 < paid && paid ≤ remaining do throwError "Invalid proposed replay block"
        remaining := remaining - paid
        let literal := toExpr packet
        let staged := if sharesCore then mkApp2 (Lean.mkConst ``Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks.withCore) core literal else literal
        let target ← mkAuxDefinition (← mkAuxName `replaySnapshot) snapshotType staged (compile := false)
        let actual := mkApp3 (Lean.mkConst ``retainedSnapshot) program (mkNatLit paid) previous
        let checked ← verifiedEquality (← mkEq actual target)
        let hop := mkAppN (Lean.mkConst ``Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks.run_after_block)
          #[program, mkNatLit paid, mkNatLit remaining, previous, target, checked]
        result ← mkEqTrans result hop
        previous := target
      return result

end Elaboration

end Mettapedia.Languages.MeTTa.PeTTa.CheckedSnapshotBlocks
