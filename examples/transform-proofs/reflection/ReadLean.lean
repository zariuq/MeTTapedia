import Lean
open Lean

namespace ReadLean
def once (A : Type) (B : A → Type) (x y z : A) (p : x = y) (_q : y = z) (u : B x) : B y :=
  Eq.ndrec (motive := B) u p
def twice (A : Type) (B : A → Type) (x y z : A) (p : x = y) (q : y = z) (u : B x) : B z :=
  Eq.ndrec (motive := B) (Eq.ndrec (motive := B) u p) q

private partial def project (term : Expr) : Except String String := do
  let e := term.consumeMData
  if let .bvar i := e then return toString i
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``Eq.ndrec && args.size == 6 then
    let ports ← [0,2,1,4,5,3].mapM fun i => project args[i]!
    return "(move " ++ String.intercalate " " ports ++ ")"
  throw "outside the transport fragment"

private def body : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .lam _ _ b _ => body n b
  | _, _ => none

private def inspectProof (n : Name) : CoreM Unit := do
  let .defnInfo c ← getConstInfo n | throwError "expected a transparent definition"
  let some e := body 8 c.value | throwError "expected the eight-parameter telescope"
  let .ok w := project e | throwError "unrecognized proof body"
  IO.println s!"WIRE {n.getString!} {w}"

#eval inspectProof ``once
#eval inspectProof ``twice
end ReadLean
