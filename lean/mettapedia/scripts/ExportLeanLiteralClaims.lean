import Mettapedia.Languages.Lean.Spec.NatLitArith
import Lean.Data.Json

/-!
Run `lake env lean --run scripts/ExportLeanLiteralClaims.lean --write` from
the Lean package to regenerate the literal-operation obligations consumed
by the Transform examples and the authored declaration reader. Use `--check`
to compare both the data and the generated module with this source.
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

/-! The same claims as terms in the authored kernel vocabulary. -/

namespace Source

def app (label : String) (xs : List String := []) : String :=
  "\"" ++ label ++ "\"(" ++ String.intercalate ", " xs ++ ")"

def key (n : Lean.Name) : String :=
  ((n.toString.splitOn ".").map String.capitalize |> String.join).decapitalize

def localName (n : Lean.Name) : String := "c" ++ (key n).capitalize

def idx : Nat → String
  | 0 => app "nat.z"
  | n+1 => app "nat.s" [idx n]

def positive (n : Nat) : String :=
  if n ≤ 1 then app "pos.one"
  else app (if n % 2 = 0 then "pos.bit0" else "pos.bit1") [positive (n / 2)]
termination_by n
decreasing_by omega

def expression : Expr → Except String (String × List Lean.Name)
  | .const n [] => .ok (app "e.const" [localName n, app "lvs.nil"],[n])
  | .bvar i => .ok (app "e.bvar" [idx i],[])
  | .lit (.natVal n) =>
    .ok (app "e.nat" [if n = 0 then app "num.zero" else app "num.pos" [positive n]],[])
  | .app f x => do
    let (a,ns) ← expression f
    let (b,ms) ← expression x
    return (app "e.app" [a,b],ns ++ ms)
  | .forallE A B => do
    let (a,ns) ← expression A
    let (b,ms) ← expression B
    return (app "e.pi" [a,b],ns ++ ms)
  | _ => .error "unrecognized literal operation term"

def premise (c : OpClaim) : Except String (String × List Lean.Name) := do
  let ctx ← c.ctx.mapM expression
  let g := ctx.foldr (fun x z => app "es.cons" [x.1,z]) (app "es.nil")
  let terms ← [c.lhs,c.rhs,c.ty].mapM expression
  return (app "cl.mk" (idx 0 :: g :: terms.map Prod.fst),(ctx ++ terms).flatMap Prod.snd)

def claims (op : NatOp) : Except String String := do
  let (.str _ opName) := op.name | throw "expected a named literal operation"
  let cs ← op.claims.mapM premise
  let names := (cs.flatMap Prod.snd).eraseDups
  let variables := names.map fun n => localName n ++ ":Name"
  let premises := names.map fun n =>
    app "lean-name" [app ("kn." ++ key n),app "opt.some" [localName n]]
  let rhs := cs.foldr (fun x z => app "cls.cons" [x.1,"\n        " ++ z]) (app "cls.nil")
  return "      \"Claims." ++ opName ++ "\". " ++ String.intercalate ", " variables ++ " |\n" ++
    "        " ++ String.intercalate ",\n        " premises ++ "\n" ++
    "        |- " ++ app "op.claims" [app ("op." ++ opName)] ++ " ~>\n        " ++ rhs ++ ";"

def render : Except String String := do
  let rows ← NatOp.all.mapM claims
  return r#"-- Generated from NatOp.claims by ExportLeanLiteralClaims.lean.
import "CheckedCalls.module" as calls

Module LeanLiteralClaims {
  Theory Operations() {
    calls.Comparisons()
    Terms {
      "kn.natPred". |- "kn.natPred" : LeanKey;
      "op.claims". op:NatOp |- "op.claims" op : Claims;
      "op.admit". e:Env, ds:Eqns, f:Num, op:NatOp |- "op.admit" e ds f op : Bool;
    }
    Rewrites {
      AdmitOperation. e:Env, ds:Eqns, f:Num, op:NatOp, n:Name, z:Name, s:Name,
        c:ConstInfo, valid:Bool, cs:Claims, ok:Bool |
        "lean-name"("kn.nat"(), "opt.some"(n)),
        "lean-name"("kn.natZero"(), "opt.some"(z)),
        "lean-name"("kn.natSucc"(), "opt.some"(s)),
        "env.lookup"(e, n) ~> "opt.some"(c),
        "ci.isNat"(c, "names.cons"(n, "names.cons"(z, "names.cons"(s, "names.nil"())))) ~> valid,
        "op.claims"(op) ~> cs,
        "bool.andThen"(valid, "bt.claims"("bool.t"(), "pg.strictNeverZero"(), e, ds,
          "safety.safe"(), f, cs)) ~> ok
        |- "op.admit"(e, ds, f, op) ~> ok;

"# ++ String.intercalate "\n\n" rows ++ "\n    }\n  }\n  theory Operations()\n}\n"

end Source

end ExportLeanLiteralClaims

def main (args : List String) : IO Unit := do
  let file := "../../metta/gslt/examples/LeanLiteralClaims.json"
  let moduleFile := "../../metta/gslt/examples/LeanLiteralClaims.module"
  let result ← IO.ofExcept ExportLeanLiteralClaims.emit
  let rules ← IO.ofExcept ExportLeanLiteralClaims.Source.render
  match args with
  | ["--module"] => IO.print rules
  | ["--write"] =>
    IO.FS.writeFile file result
    IO.FS.writeFile moduleFile rules
  | ["--check"] =>
    unless (← IO.FS.readFile file) == result do
      throw (IO.userError "the literal families differ from NatOp.claims")
    unless (← IO.FS.readFile moduleFile) == rules do
      throw (IO.userError "the literal operation rules differ from NatOp.claims")
    IO.println "All literal operation families match their source."
  | [] => IO.print result
  | _ => throw (IO.userError "use --check, --write, --module or no argument")
