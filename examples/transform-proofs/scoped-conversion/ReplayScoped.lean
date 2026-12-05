import Mettapedia.Logic.TierZero.ComputedConversion
import Lean.Data.Json

open Lean Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.ComputedConversion

namespace ScopedSpecimen
inductive DefName | f | g deriving DecidableEq, Repr
inductive Expr
  | var (name : Nat)
  | lam (name : Nat) (body : Expr)
  | wrap (rule : DefName) (body : Expr)
  deriving DecidableEq, Repr
inductive Pos | root | body deriving DecidableEq, Repr

def root (r : DefName) : Expr → Option Expr
  | .wrap w t => if w = r then some t else none
  | _ => none

abbrev semantics : DeclaredComputation where
  T := Expr
  Rule := DefName
  Pos := Pos
  fire r place t := match place, t with
    | .root, _ => root r t
    | .body, .lam n b => Expr.lam n <$> root r b
    | .body, _ => none

def readExpr : Nat → List Nat → Json → Option Expr
  | n+1, bs, .arr #[.str "lam",x,t] => do
    let x ← x.getNat?.toOption
    return .lam x (← readExpr n (x::bs) t)
  | _+1, bs, .arr #[.str "var",x] => do
    let x ← x.getNat?.toOption
    guard (x ∈ bs)
    return .var x
  | n+1, bs, .arr #[.str "f",t] => .wrap .f <$> readExpr n bs t
  | n+1, bs, .arr #[.str "g",t] => .wrap .g <$> readExpr n bs t
  | _,_,_ => none

def instruction : Json → Option (DefName × Pos)
  | .arr #[.str "body-f"] => some (.f,.body)
  | .arr #[.str "body-g"] => some (.g,.body)
  | .arr #[.str "root-f"] => some (.f,.root)
  | .arr #[.str "root-g"] => some (.g,.root)
  | _ => none

structure Receipt where
  left : Expr
  right : Expr
  common : Expr
  lhsStep : DefName × Pos
  rhsStep : DefName × Pos

def decode (fuel : Nat) : Json → Option Receipt
  | .arr #[.str "conv",a,b,.arr #[.str "via",z,l,r]] => do
    return ⟨← readExpr fuel [] a, ← readExpr fuel [] b, ← readExpr fuel [] z,
      ← instruction l, ← instruction r⟩
  | _ => none

def proof (c : Receipt) : List (Node (conversion semantics)) :=
  [(.firing,.firing c.left c.lhsStep.1 c.lhsStep.2,[]),
   (.firing,.firing c.right c.rhsStep.1 c.rhsStep.2,[]),
   (.symm,.terms [c.right,c.common],[.node 1]),
   (.trans,.terms [c.left,c.common,c.right],[.node 0,.node 2])]

def accept (c : Receipt) := check (P := conversion semantics) [] (proof c) (.node 3) (c.left,c.right)

theorem accepted_derivable {c : Receipt} (yes : accept c = true) :
    Derivable (conversion semantics) [] (c.left,c.right) := check_sound (P := conversion semantics) (proof := proof c) (root := .node 3) yes

def validate (s : String) : Bool := match (Json.parse s).toOption.bind (decode (s.length+1)) with
  | some c => accept c
  | none => false

#print axioms accepted_derivable
end ScopedSpecimen

def main (files : List String) : IO Unit := do
  let good :: bad := files | throw (IO.userError "expected a receipt and its negative controls")
  unless ScopedSpecimen.validate (← IO.FS.readFile good) do throw (IO.userError "source receipt rejected")
  for f in bad do
    if ScopedSpecimen.validate (← IO.FS.readFile f) then throw (IO.userError s!"accepted {f}")
  IO.println s!"Checked exported conversion with four Tier-0 instructions and refused {bad.length} controls."
