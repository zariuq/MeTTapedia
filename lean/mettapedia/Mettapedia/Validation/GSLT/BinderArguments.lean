module

public import Mettapedia.GSLT.Compilation.Correctness.BinderSupport

/-!
# Reading declarations in the presence of equal display names

A duplicate label on a dependency cannot recover two separate variables
from one projection. A known function may still be applied to the same
argument twice. Renaming a binder, reordering binders, lexical shadowing
and opening fresh anonymous arguments have different effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.BinderArguments

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL
open Syntax
open TypedOccurrenceReader (Reading)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open LbnfDecode (Decode)
open ModuleGrammar

def operands (source target : List String) :=
  BinderArguments.select (source.reverse.map some) (target.reverse.map some)

example : operands ["x","y"] ["a","b"] = some [0,1] := by decide +kernel
example : operands ["x","y"] ["x","z"] = some [0,1] := by decide +kernel
example : operands ["x","y"] ["y","x"] = some [1,0] := by decide +kernel
example : operands ["x","y"] ["y","z"] = none := by decide +kernel
example : operands ["x","x"] ["x","x"] = some [0,0] := by decide +kernel
example : operands ["x","x"] ["x","y"] = some [1,1] := by decide +kernel
example : BinderArguments.select [none,none,none] [none,none,none,some "child"] = some [0,1,2] := by decide +kernel
example : BinderArguments.select [some "y",some "x"] [some "z",some "a",some "b"] = some [1,2] := by decide +kernel
example : CoreReduction.bindNames [some "x",some "x"] (.fvar "x") = .bvar 0 := by decide +kernel
example : (CoreReduction.sites .left [some "x",some "x"] [] (.fvar "x")).isEmpty := by decide +kernel

def heads (spec : RuleBindingSpec) (name : String) : List (List Pattern) :=
  spec.occurrences.filterMap fun v => if v.name = name then some v.arguments else none

/-- Use the selected declaration to recover an actual process and bag
remainder. Both restrictions exchange their roles and the remainder
is retained, in the same occurrence. -/
def exchanged (eq : Equation) (spec : RuleBindingSpec) : Bool :=
  let r := ScopedEquationExecution.orientedRule eq .forward
  let nu := fun label body => Pattern.apply "Nu" [.lambda (some label) body]
  let pair := fun x y => Pattern.apply "Out" [.bvar x,.bvar y]
  let beside := fun body => Pattern.collection .hashBag [body,.apply "Nil" []] none
  let start := beside (nu "x0" (nu "x1" (pair 1 0)))
  let finish := beside (nu "x1" (nu "x0" (pair 0 1)))
  let unchanged := beside (nu "x1" (nu "x0" (pair 1 0)))
  let matchesAt := ScopedRuleMatching.matchRuleAt r spec 0 start
  let answers := matchesAt.filterMap (ScopedRuleMatching.reduct? r spec 0)
  answers.contains finish && !answers.contains unchanged

def law (e : Entry) (rejected : Bool) : Decode Bool := do
  let [source] := e.labelled.equations | throw "expected a single written equation"
  let [eq] := e.language.equations | throw "expected a single equation"
  let r ← TypedOccurrenceReader.read e.language []
  let readings ← EquationFormation.inspect r ⟨source,eq⟩ eq 0
  unless !readings.isEmpty do throw "the equation has no formation"
  return readings.all fun reading =>
    match BinderArguments.equation reading with
    | .error msg => rejected && msg == "no injective binding occurrence for P"
    | .ok spec =>
      !rejected && heads spec "P" == [[.bvar 0,.bvar 1],[.bvar 1,.bvar 0]] &&
        heads spec "r" == [[],[]] && exchanged eq spec

def wrongScope (e : Entry) : Decode Bool := do
  let r ← TypedOccurrenceReader.read e.language []
  let [i] := List.finRange e.language.rewrites.length | throw "expected a single rewrite"
  let s ← r.propose i
  return match BinderArguments.rewrite e s.val with
    | .error msg => msg == "incompatible binder arguments for p"
    | .ok _ => false

/-- Alter only the second argument scope of the real mirror call.
The shared y occupies a different place while one label is missing. -/
def moved (r : RewriteRule) : Decode RewriteRule := do
  let [.relationQuery name [s,first,.apply n [.lambda (some "y") (.apply m [.lambda (some "x") q])]]] :=
    r.premises | throw "no two-binder mirror call"
  let changed := Pattern.apply n [.lambda (some "y") (.apply m [.lambda (some "z") q])]
  return {r with premises := [.relationQuery name [s,first,changed]]}

def mirror (e : Entry) (rels : List LogicRelationDecl) : Decode Bool := do
  let l := e.language
  let some seen := l.rewrites.find? fun rule => rule.name == "CheckBoth" | throw "no mirror clause"
  let check := fun (rule : RewriteRule) => do
    let language := {l with «rewrites» := [rule]}
    let r ← TypedOccurrenceReader.read language rels
    let chosen ← r.propose ⟨0,by simp [language]⟩
    return BinderArguments.infer rule.bindings .rewrite chosen.val.result.scopedUses
  let original ← check seen
  let changed ← check (← moved seen)
  match original,changed with
  | .ok spec,.error msg =>
    let args := heads spec "q"
    return msg == "incompatible binder arguments for q" &&
      args == [[.bvar 0,.bvar 1],[.bvar 1,.bvar 0],[.bvar 0,.bvar 1]]
  | _,_ => return false

def repeated (e : Entry) : Decode Bool := do
  let rels ← (Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferLanguageSignatures e.language []).mapError reprStr
  let r ← TypedOccurrenceReader.read e.language rels
  let some i := (List.finRange e.language.rewrites.length).find? fun i =>
    (e.language.rewrites.get i).name == "Mixed" | throw "no Mixed clause"
  let s ← r.propose i
  let some written := s.val.result.source.bindings | throw "no explicit argument uses"
  let actual ← BinderArguments.rewrite e s.val
  return (← mirror e rels) && written.occurrences == actual.occurrences &&
    (heads actual "f").contains [.bvar 0,.bvar 0] &&
    (heads actual "f").contains [.bvar 0,.bvar 1]

end Mettapedia.Validation.GSLT.BinderArguments
