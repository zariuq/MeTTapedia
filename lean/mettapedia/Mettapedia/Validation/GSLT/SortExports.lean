module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

/-!
# An exported sort with the spelling of a bound parameter

In the declaration of `Lam[a]`, the domain of the abstraction is
initially the global `Name`. Its body has sort `Term(a)`, using the
local parameter. Exporting `Name` as `a` and `Term` as `Syntax` puts
both meanings in one field. An explicit instantiation still refers
to the local parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SortExports

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)
open ParametricDecode (Context)

/-- Check the signature tree before supplying any arguments. -/
def distinctScopes (c : Context) : Bool := Id.run do
  let some lam := c.signature.constructors.find? (fun p => p.body.label == "Lam") | return false
  let [field] := lam.body.fields | return false
  let [(some "x",domain)] := field.binders | return false
  let .con "Syntax" [.param x] := field.body.expr | return false
  let .con "Syntax" [.param y] := lam.body.result.expr | return false
  let [r] := c.signature.rules | return false
  return domain.expr == .con "a" [] && x.val == "a" && y.val == "a" &&
    r.names == ["a"] && r.body.instances.length == 3 && r.body.instances.all fun i =>
      i.head == "Lam" && match i.arguments with
        | [a] => match a.expr with | .param v => v.val == "a" | _ => false
        | _ => false

def scene (poly exposed : Bool) (clause : String) (equation := false) : String :=
  let ty := if poly then "Term(a)" else "Term"
  let value := if poly then "Term(Color)" else "Term"
  let names := if poly then "[a]" else ""
  let sorts := if poly then "Name; Color; Term(a);" else "Name; Term;"
  let owner := if exposed then "Base" else "Operators"
  let emit := if exposed then
    "Theory Operators() { Base() Exports { Term => Syntax; Name => a; } }" else ""
  let segment := if equation then "Equations" else "Rewrites"
  "Module ApplicationScopes { Theory " ++ owner ++ "() { Types { " ++ sorts ++ " } Terms {" ++
    " B . |- \"b\" : Name; Var . x:Name |- \"var\" x : " ++ value ++ ";" ++
    " Lam" ++ names ++ " . ^x.p:[Name -> " ++ ty ++ "] |- \"lam\" p : " ++ ty ++ ";" ++
    " \"$eval\"" ++ names ++ " . f:" ++ ty ++ ", n:Name |- \"pair\" f n : " ++ ty ++ ";" ++
    " Wrap" ++ names ++ " . l:" ++ ty ++ ", n:Name |- \"wrap\" l n : " ++ ty ++ ";" ++
    " Dup" ++ names ++ " . u:" ++ ty ++ ", v:" ++ ty ++ ", n:Name |- \"dup\" u v n : " ++ ty ++ ";" ++
    " } " ++ segment ++ " { Reduce" ++ names ++ " . p:" ++ ty ++ ", n:Name |- " ++ clause ++
    "; } } " ++ emit ++ " theory Operators() }"

def nested (p outer : String) (poly exposed : Bool) : String :=
  let lam := if exposed then "\"Lam\"[a]" else "\"Lam\""
  scene poly exposed ("\"Wrap\"(" ++ lam ++ "(^s." ++ lam ++ "(" ++ p ++ ")),n) ~> " ++
    lam ++ "(^" ++ outer ++ ".(subst p n))")

def positive : List (String × Bool) :=
  ["p","^x.p"].flatMap fun p =>
    ["s","renamed"].flatMap fun outer =>
      [(false,false),(true,false),(true,true)].map fun (poly,exposed) =>
        (nested p outer poly exposed,exposed)

def laws : List String :=
  let l := "\"Wrap\"(\"Lam\"(^x.p),n)"
  let r := "(subst p n)"
  [scene false false (l ++ " = " ++ r) true,scene false false (r ++ " = " ++ l) true]

def malformed : List String :=
  [scene false false "\"Dup\"(\"Lam\"(^x.p),p,n) ~> (subst p n)",
   scene false false "\"Dup\"(p,\"Lam\"(^x.p),n) ~> (subst p n)",
   scene true false "\"Wrap\"(\"Lam\"(^x.p),n) ~> (subst p \"Var\"(n))"]

def conflicting : List String :=
  let text := nested "^x.p" "s" true true
  [text.replace "Name => a" "Name => Color",text.replace "Name => a" "Unknown => a"]

def accept (exposed : Bool) (tree : Atom) : Decode Unit := do
  let e ← ParametricAssembly.read [] tree
  let d := e.declarations.signature
  unless d.rules.length = 1 && ParametricSource.scopedAdmitted d do
    throw "the selected declaration did not yield one typed inference"
  if exposed && !distinctScopes e.declarations then
    throw "export captured a sort parameter or its explicit instance"

def reject (tree : Atom) : Decode Unit := do
  let e ← ParametricAssembly.read [] tree
  let d := e.declarations.signature
  unless d.rules.length = 1 && !ParametricSource.scopedAdmitted d do
    throw "an application ignored its missing slot or its argument sort"

end Mettapedia.Validation.GSLT.SortExports
