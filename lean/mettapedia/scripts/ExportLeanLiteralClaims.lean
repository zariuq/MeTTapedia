import Mettapedia.Languages.Lean.Spec.NatLitArith
import Lean.Data.Json

/-!
Run `lake env lean --run scripts/ExportLeanLiteralClaims.lean --write` from
the Lean package to regenerate the literal-operation test data. Use --check to compare it with this source.
-/

set_option autoImplicit false

namespace ExportLeanLiteralClaims

open Mettapedia.Languages.Lean.Spec
open NatLitArith
open Lean (Json toJson)

/-- Keep string components and numerical components distinct. -/
def nameParts : Lean.Name → List Json
  | .anonymous => []
  | .str n s => toJson s :: nameParts n
  | .num n i => toJson i :: nameParts n

def name (n : Lean.Name) : Json := toJson (nameParts n).reverse

/-- All expressions occurring in the literal families. An extension of
the source grammar must have an explicit reading here. -/
def term : Expr → Except String Json
  | .bvar i => .ok (.arr #[.str "var", toJson i])
  | .const n [] => .ok (.arr #[.str "const", name n])
  | .lit (.natVal n) => .ok (.arr #[.str "nat", toJson n])
  | .app f x => do return .arr #[.str "app", ← term f, ← term x]
  | .forallE A B => do return .arr #[.str "pi", ← term A, ← term B]
  | _ => .error "unrecognized expression in a literal operation claim"

def claim (c : OpClaim) : Except String Json := do
  return .mkObj [
    ("context", toJson (← c.ctx.mapM term)), ("type", ← term c.ty),
    ("left", ← term c.lhs), ("right", ← term c.rhs)]

def family (op : NatOp) : Except String Json := do
  return .mkObj [
    ("constant", name op.name), ("result", name op.ty),
    ("claims", toJson (← op.claims.mapM claim)), ("sample", ← term (op.eval 2 2))]

def emit : Except String String := do
  let families ← NatOp.all.mapM family
  return (Json.mkObj [
    ("source", .str (``NatOp.claims).toString),
    ("operations", toJson families)]).pretty ++ "\n"

end ExportLeanLiteralClaims

def main (args : List String) : IO Unit := do
  let file := "../../metta/gslt/examples/LeanLiteralClaims.json"
  let result ← IO.ofExcept ExportLeanLiteralClaims.emit
  match args with
  | ["--write"] =>
    IO.FS.writeFile file result
  | ["--check"] =>
    unless (← IO.FS.readFile file) == result do
      throw (IO.userError "the literal families differ from NatOp.claims")
    IO.println "All literal operation families match their source."
  | [] => IO.print result
  | _ => throw (IO.userError "use --check, --write or no argument")
