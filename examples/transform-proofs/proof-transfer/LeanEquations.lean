import Lean

open Lean Meta

namespace CurriculumEquations

private def numeral (n : Nat) : String :=
  n.rec "Nat.zero" fun _ rest => s!"(ap Nat.succ {rest})"

private def apply (head : String) (args : Array String) : String :=
  args.foldl (fun f a => s!"(ap {f} {a})") head

private partial def encode (xs : Array Expr) (e : Expr) : MetaM String := do
  if let some i := xs.idxOf? e then return s!"$x{i}"
  if let .lit (.natVal n) := e then return numeral n
  let .const head _ := e.getAppFn | throwError "unsupported ground equation term {e}"
  let args := e.getAppArgs
  match head, args with
  | ``OfNat.ofNat, #[t, .lit (.natVal n), _] =>
    unless ← isDefEq t (mkConst ``Nat) do throwError "expected a natural literal"
    unless ← isDefEq e (mkNatLit n) do throwError "nonstandard natural literal"
    return numeral n
  | ``HAdd.hAdd, #[_, _, _, _, a, b] =>
    unless ← isDefEq (mkAppN e.getAppFn (args.extract 0 4)) (mkConst ``Nat.add) do
      throwError "expected standard natural addition"
    return apply "Nat.add" #[← encode xs a, ← encode xs b]
  | _, _ => return apply head.toString (← args.mapM (encode xs))

private def rule (name : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo name).type fun xs body => do
    let .const ``Eq _ := body.getAppFn | throwError "{name} is not an equation"
    let #[type, lhs, rhs] := body.getAppArgs | throwError "malformed equality"
    unless ← isDefEq type (mkConst ``Nat) do throwError "expected a natural-number equation"
    for x in xs do
      unless ← isDefEq (← inferType x) (mkConst ``Nat) do throwError "expected a natural parameter"
    IO.println s!"EQUATION ({name} {xs.size} {← encode xs lhs} {← encode xs rhs})"

def dump (theoremName : Name) (definitions : List Name) : MetaM Unit := do
  rule theoremName
  for defn in definitions do
    let some equations ← getEqnsFor? defn | throwError "no defining equations for {defn}"
    equations.forM rule

end CurriculumEquations
