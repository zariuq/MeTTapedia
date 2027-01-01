module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPrograms
public import Mettapedia.GSLT.Compilation.Correctness.DeclarationFamilies

/-! # The signature, ordered arguments and scoped calls of a selected reading

These data allow independent comparison with the declarations consumed by
the interpreter. The ordinal and every alternative are retained. The name
of a constructor is distinct from the notation for application. -/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DeclarationRecord

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open ScopedEquationExecution (orientedRule)
open TypedOccurrences (Demand)

private def list (xs : List String) : String := "[" ++ String.intercalate "," xs ++ "]"

private def tag (s : String) (args : List String) := list (jsonStrSyntax s :: args)

def kind : CollType → String
  | .vec => "Vec"
  | .hashBag => "HashBag"
  | .hashSet => "HashSet"

def sort : TypeExpr → String
  | .base s => jsonStrSyntax s
  | .arrow a b => tag "arrow" [sort a, sort b]
  | .multiBinder v => tag "multiple" [sort v]
  | .collection k t => tag (kind k) [sort t]

mutual
def term : Pattern → String
  | .fvar x => tag "var" [jsonStrSyntax x]
  | .bvar i => tag "bound" [toString i]
  | .apply op args =>
    match Pattern.Head.read op with
    | .constructor name => tag "op" (jsonStrSyntax name :: terms args)
    | .eval => tag "apply" (terms args)
    | .map => tag "map" (terms args)
    | .zip => tag "zip" (terms args)
  | .lambda hint body => tag "lam" [(hint.map jsonStrSyntax).getD "null",term body]
  | .multiLambda n ns body => tag "block" [toString n,list (ns.map jsonStrSyntax),term body]
  | .subst body arg => tag "open" [term body,term arg]
  | .collection k xs rest =>
    tag "items" [jsonStrSyntax (kind k),list (terms xs),(rest.map jsonStrSyntax).getD "null"]
termination_by structural p => p

def terms : List Pattern → List String
  | [] => []
  | p :: ps => term p :: terms ps
termination_by structural ps => ps
end

def condition : Premise → String
  | .freshness c => tag "fresh" [jsonStrSyntax c.varName,term c.term]
  | .relationQuery j xs => tag "relation" (jsonStrSyntax j :: terms xs)
  | .congruence s t => tag "step" [term s,term t]
  | .scopedStep p => tag "step" [term p.source,term p.target]
  | .forAll c x p => tag "each" [jsonStrSyntax c,jsonStrSyntax x,condition p]

def demand : Demand → String
  | .fresh => tag "fresh" []
  | .call Γ a b => tag "step" [list (Γ.map sort),sort a,sort b]
  | .relation xs => tag "relation" (xs.map sort)
  | .each Γ t d => tag "each" [list (Γ.map sort),sort t,demand d]

def arguments (o : MetavariableOccurrence) : String :=
  let loc := match o.site with
    | .left => tag "left" []
    | .right => tag "right" []
    | .premise i depth j => tag "premise" [toString i,toString depth,toString j]
  list [jsonStrSyntax o.name, loc, list (o.path.map toString), list (terms o.arguments)]

private def row (owner label : String) (i : Nat) (key : String) (r : RewriteRule)
    (a b : TypeExpr) (ps : List Demand) (locals : TypedOccurrences.Context)
    (formation : List String := []) :=
  let args := r.bindings.toList.flatMap (·.occurrences)
  list [jsonStrSyntax owner,toString i,jsonStrSyntax key,jsonStrSyntax label,
    sort a,sort b,term r.left,term r.right,list (r.premises.map condition),
    list (ps.map demand),list (args.map arguments),
    list (locals.map fun (x,Γ,t) => list [jsonStrSyntax x,list (Γ.map sort),sort t]), list formation]

def instruction (owner label : String) {base l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
    (v : ResolvedCollections.Visit base R) : String :=
  let f := v.result.formation
  row owner label v.offer.position.val "rewrite" v.result.source f.input f.output f.premises f.locals

def equation (owner label : String) {base l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
    (v : ResolvedEquations.Visit base R) : Except String String := do
  let c := v.formation.choice
  let ⟨.inr (.holds .equation),σ⟩ := c.site.body.2.head | throw "unexpected judgment for a law"
  let t ← TypedOccurrenceReader.original (σ ParametricSource.before)
  let r := orientedRule v.law .forward
  let ps := if (EquationFormation.tests (v.compiled.atSide .forward)).isSome then
      (v.direction .forward).demands else (v.direction .reverse).demands
  let locals := r.typeContext.map fun (x,u) =>
    (x, (r.bindings.bind fun d => RuleBinding.dependencies? d x).getD [], u)
  return row owner label v.offer.position.val "equation" r t t ps locals

/-- A marked equation becomes an inference. Its two endpoint checks
share precisely the index tuple occurring in the conclusion. The issue
step has already supplied the actual arguments at each binder. -/
def conversion (owner label : String) (r : FormationLaws.Record) (ps : List Demand) : String :=
  let locals := r.inference.context.map fun (x,u) => (x,[],u)
  let t := TypeExpr.base r.carrier
  let indices := r.indices.map fun (x,u) => list [jsonStrSyntax x,sort u]
  row owner label r.position "formation" {r.rule with bindings := none}
    t t ps locals (jsonStrSyntax r.declaration.name :: indices)

end Mettapedia.Validation.GSLT.DeclarationRecord
