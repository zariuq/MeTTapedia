import Lean
open Lean

def flipN : Nat → Bool → Bool
  | 0, b => b
  | n+1, false => flipN n true
  | n+1, true => flipN n false

theorem odd : flipN 5 false = true := rfl

private def operand (e : Expr) : MetaM String := do
  if e.isConstOf ``Bool.true then return "true"
  if e.isConstOf ``Bool.false then return "false"
  let #[n,b] := e.getAppArgs | throwError "expected a flipN application"
  unless e.getAppFn.isConstOf ``flipN do throwError "unknown application"
  let some i ← Meta.getNatValue? n | throwError "expected a natural literal"
  let value := if b.isConstOf ``Bool.true then "true" else "false"
  unless b.isConstOf ``Bool.true || b.isConstOf ``Bool.false do throwError "expected bool"
  return s!"(flipN {i} {value})"

private def inspectProof (n : Name) : MetaM Unit := do
  let .thmInfo info ← getConstInfo n | throwError "expected theorem"
  let #[_,l,r] := info.type.getAppArgs | throwError "expected equality"
  let value ← Meta.whnf info.value
  let #[_,a] := value.getAppArgs | throwError "expected reflexivity"
  unless info.type.getAppFn.isConstOf ``Eq && value.getAppFn.isConstOf ``Eq.refl do
    throwError "unrecognized proof"
  IO.println s!"SOURCE {n} (= {← operand l} {← operand r}) (refl {← operand a})"
#eval inspectProof ``odd
