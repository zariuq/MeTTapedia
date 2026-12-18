module

import all Mettapedia.Validation.GSLT.FamilyRecord
public import Mettapedia.Validation.GSLT.IndexedRecord

/-!
# Argument order of a dependent fold method

The three operands are a length, a vector of children and a vector of
answers. The field type of each vector mentions the first operand.
These checks use the method under the additional traversal binder.
The explicit grouped parameters shadow two names of the equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedRecord

open Lean (Json toJson)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource.LbnfDecode (Decode)
open FamilyRecord (array tag)

namespace Controls

open ModuleSource (ModuleData)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-- Expansion uses the outermost local argument first even beneath an
arbitrary number of surrounding binders. -/
theorem ternary {n : Nat} (v : TelescopeRecord.Symbols) (scope : TelescopeRecord.Scope)
    (i : Fin n) (x : String) (slot : scope[i.val]? = some (.formal x)) :
    TelescopeRecord.term v scope (DependentArguments.expand 3 (.var i)) =
      .ok (tag "lam" [tag "lam" [tag "lam" [tag "apply"
        [tag "var" [.str x],tag "bound" [toJson 2],tag "bound" [toJson 1],
         tag "bound" [toJson 0]]]]]) := by
  have found :
      TelescopeRecord.index (.bound :: .bound :: .bound :: scope) i.succ.succ.succ.val =
        .ok (tag "var" [.str x]) := by
    simp [TelescopeRecord.index,slot,pure,Except.pure]
  simp only [DependentArguments.expand,rename,wk,TelescopeRecord.term,found]
  have inside : 2 % (n+1+1+1) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [TelescopeRecord.index,inside,bind,pure,Except.bind,Except.pure]
  rfl

#print axioms ternary

def binders := ["n","children","results"]

def traversal (args : List String) : Pattern :=
  let method := Pattern.multiLambda 3 binders
    (.apply Pattern.evalHead (.fvar "node" :: args.map Pattern.fvar))
  let body := Pattern.apply "Fold" [.fvar "P",.fvar "leaf",method,.bvar 0]
  .apply "MapVector" [.fvar "n",.apply "VectorTree" [],.fvar "P",
    .lambda (some "child") body,.fvar "children"]

/-- Compare the grouped spelling and the implicit expansion. Wrong
permutations must still resolve as names. They must fail both receipt
replay and a fresh check of the equation at its own result type. -/
def permutations (p : Program) : Decode Unit := do
  let [r] := p.equations | throw "expected a single traversal equation"
  let expected := r.result.endpoints.right
  let orders := [binders,["results","children","n"],["n","results","children"],
    ["children","n","results"],["children","results","n"],["results","n","children"]]
  for args in orders do
    let body := traversal args
    let .ok rhs := read p.entry p.forms r.clause.frame.scope none body
      | throw "unresolved method argument"
    let held := p.entry.verify r.clause.frame.context rhs r.result.receipt.rightType
      r.result.receipt.right
    let fresh := issue p.entry .equation p.forms p.fuel {r.written with right := body}
    let right := args == binders
    unless decide (rhs = expected) == right && held == right && fresh.isOk == right do
      throw s!"unexpected method reading at {args}"
  let printed ← TelescopeRecord.term (symbols p.entry)
    (TelescopeRecord.roles (r.clause.frame.slots.reverse.map Prod.fst)) expected
  let wanted ← Json.parse r#"["op","MapVector",["var","n"],["op","VectorTree"],["var","P"],
    ["lam",["op","Fold",["var","P"],["var","leaf"],
      ["lam",["lam",["lam",["apply",["var","node"],["bound",2],["bound",1],["bound",0]]]]],
      ["bound",0]]],["var","children"]]"#
  unless printed == wanted do throw "changed arguments under the traversal binder"

def check (lib : Library) (plain folds : ModuleData) : Decode Unit := do
  let p ← prepareAt lib folds "VectorTree"
  permutations p
  let part ← componentRows "VectorTree" plain p
  unless part.length == 2 && part == (← rows "VectorTree" p).take 2 do
    throw "the linked fold rules moved"
  let other ← prepareAt lib folds "Search"
  if (componentRows "Search" plain other).isOk then throw "wrong traversal linked"
  if (prepareAt lib folds "WrongIndex").isOk then throw "off-index traversal accepted"

end Controls

end Mettapedia.Validation.GSLT.IndexedRecord
