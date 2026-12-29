module

public import Mettapedia.Validation.Lean.NestedReadback
public import Mettapedia.Languages.Lean.Spec.NestedEquations

/-!
# Checking the declarations that use a restored recursor

The theorem statements and proofs retain local definitions. The same
declarations are checked with the restored computation rules, then with
those rules withheld. An exhausted check cannot establish a difference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedReadback

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-- Preserve let annotations when reading a theorem into the kernel syntax. -/
def expression : ArenaExpr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (expression f) (expression a)
  | .lam t b => .lam (expression t) (expression b)
  | .forallE t b => .forallE (expression t) (expression b)
  | .letE t v b => .letE (expression t) (expression v) (expression b)

theorem expression_ofVExpr (v : Lean4Lean.VExpr) :
    expression (.ofVExpr v) = ofV v := by
  induction v <;> simp_all [ArenaExpr.ofVExpr, expression, ofV]

def theoremDecl (t : ArenaTheorem) : Check.Decl :=
  .thmDecl t.name t.levelParams.length (expression t.rawType.expr) (expression t.rawValue.expr)

/-- Suffix declarations are admitted in order, under a sealed axiom policy. -/
def checkAt (E : Env) (eqL : List Equation) (fuel : Nat) (d : Check.Decl) : Check.Res Unit :=
  Check.verdict true .strictNeverZero { allowedAxioms := some [] } E eqL [] fuel d

/-- Count uses for which the checker needs the target block's rules.
The comparison keeps all other equations, including those installed later. -/
def checkSuffix (i : Input) (d : InductDecl) (fuel : Nat := 160) : Except String Nat := do
  unless agrees i.block d do throw s!"restored records disagree for {i.primaryName}"
  let recs := (List.range d.ntypes).map d.recNameOf
  let mut E := (Check.Decl.inductDecl false d).env i.E
  let mut eqL := i.eqL ++ Block.blockEqns d false
  let mut withoutBlock := i.eqL
  let mut uses := 0
  for item in i.remaining do
    let decl ← match item with
      | .induct b => do
        let next ← source E eqL fuel (← declaredSource b)
        unless agrees b next do throw s!"suffix records disagree for {b.primaryName}"
        unless Block.parametersB next do
          throw s!"parameters are not written in the type of {b.primaryName}"
        pure (Check.Decl.inductDecl false next)
      | .thm t => pure (theoremDecl t)
      | _ => throw s!"unsupported suffix declaration {item.name}"
    match checkAt E eqL fuel decl with
    | .ok () => pure ()
    | .no => throw s!"checker declined {item.name}"
    | .out => throw s!"out of fuel checking {item.name}"
    if let .thmDecl n _ ty body := decl then
      if ty.mentions recs || body.mentions recs then
        match checkAt E withoutBlock fuel decl with
        | .ok () => pure ()
        | .no => uses := uses + 1
        | .out => throw s!"out of fuel checking {n} without the block equations"
    E := decl.env E
    eqL := eqL ++ decl.eqns
    withoutBlock := withoutBlock ++ decl.eqns
  return uses

end Mettapedia.Validation.Lean.NestedReadback
