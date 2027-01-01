module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedFreshness
public import Mettapedia.Validation.GSLT.DisplayScopes
public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryLibrary

/-!
# Freshness across a theory application and shadowing binders

The tests use the named declarations, the public module elaborator,
the checked argument reader and typed replay on the selected entry.
A free parameter and an object binder can have the same spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ScopedFreshness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Entry Reader Files Assembled)
open LbnfDecode (Decode)
open AuthoredSteps (proposal steps atom)
open DisplayScopes (pair)

def selected (docs : Files Document) (target : String) : Decode Assembled := do
  let chosen :=
    {docs with main := {docs.main with presentation := {docs.main.presentation with entry := some ([target],[])}}}
  let some e := Assembled.choose chosen .nominal | throw s!"cannot select {target}"
  return e

def accepted (a : Assembled) : Decode (Entry × CoreLanguageDef) := do
  let some e := Entry.resolve a | throw "raw entry rejected"
  let .ok core := a.written.toCore | throw "core rejected"
  unless (elaborateValue a.name a.value).isOk do throw "module rejected"
  return (e,core)

def termSort := TypeExpr.base "Term"
def nameSort := TypeExpr.base "Name"
def varTerm (x : Pattern) := Pattern.apply "Var" [x]
def lam (p : Pattern) := Pattern.apply "Lam" [.lambda (some "a") p]
def guarded (p : Pattern) := Pattern.apply "Guard" [.lambda (some "A") (.lambda (some "B") p)]
def keep (p : Pattern) := Pattern.apply "Keep" [.lambda (some "B") p]

def explicit (docs : Files Document) : Decode (List (String × Bool)) := do
  let (e,core) ← accepted (← selected docs "Use")
  let s ← proposal e
  let c ← s.issue
  let free := FreeTypeContext.ofList [("x",nameSort),("y",nameSort)]
  let a := Pattern.fvar "x"
  let q := varTerm (.bvar 0)
  let fire := fun (mixed : Bool) (x : String) (supply : Bool) =>
    let p := varTerm (.fvar x)
    let before := if mixed then Pattern.apply "Triple" [a,p,lam q] else .apply "Free" [a,p]
    let after := if mixed then pair p (lam q) else lam p
    let args := if mixed then [("p",p),("q",q),("a",a)] else [("p",p),("a",a)]
    let i := if mixed then 1 else 0
    let w := Witness.rule i args (if supply then [.base args] else [])
    AuthoredFormation.execute .empty free [] termSort termSort before w after s (steps termSort [i]) 0
  let retained := fun (l : LanguageDef.Source) =>
    l.rewrites.map (·.premises) == List.replicate 2 [.freshness ⟨"a",.fvar "p"⟩]
  return [
    ("selected source",retained e.language),
    ("selected core",OrderedQueries.noPrimitive core.language &&
      core.language.rewrites.map (·.premises) == List.replicate 2
        [.relationQuery (OrderedQueries.key core.namespaceWidth "a") [.fvar "p"]] &&
      retained core.presentation),
    ("installed calls",retained c.chosen.language),
    ("same free name",!fire false "x" true),
    ("distinct free names",fire false "y" true),
    ("missing original guard",!fire false "y" false),
    ("unrelated binder",!fire true "x" true),
    ("independent occurrence",fire true "y" true),
    ("missing guard beside binder",!fire true "y" false)]

def lexical (docs : Files Document) : Decode (List (String × Bool)) := do
  let (e,core) ← accepted (← selected docs "Lexical")
  let s ← proposal e
  let c ← s.issue
  let a := Pattern.bvar 1
  let b := Pattern.bvar 0
  let fire := fun i before result args =>
    AuthoredFormation.execute .empty .empty [] termSort termSort before
      (.rule i args (if i == 0 then [.base args] else []))
      result s (steps termSort [i]) 0
  let shadow := fun p => fire 0 (guarded (pair p (pair a b))) (guarded p) [("p",p)]
  let quoted := fun p => fire 1 (guarded (pair p a)) (keep p) [("p",p)]
  let partialUse := fun p q =>
    fire 2 (guarded (pair (pair p q) b)) (guarded (pair q p)) [("q",q),("p",p)]
  let [shadowed,quotedCase,combined] := core.language.rewrites | throw "wrong number of rules"
  let fields := fun (r : RewriteRule) => (r.bindings.map (·.dependencies)).getD []
  return [
    ("local guards only",c.chosen.language.rewrites.map (·.premises.length) == [1,0,0]),
    ("shadow retains both slots",(fields shadowed).lookup "p" == some [termSort,termSort]),
    ("quoted constructor retains B",(fields quotedCase).lookup "p" == some [termSort]),
    ("partial guard restricts p",(fields combined).lookup "p" == some [termSort]),
    ("nested shadow protects q",(fields combined).lookup "q" == some [termSort,termSort]),
    ("use shadowed A",shadow a),
    ("use shadowed pair",shadow (pair a b)),
    ("forbidden A",!quoted a),
    ("unaffected B",quoted b),
    ("constructor A",quoted (atom "A")),
    ("two supported positions",partialUse b a),
    ("A invalid at p",!partialUse a b)]

/-- A nonlocal name remains nominal even when another occurrence
binds a variable with that spelling. Shared subjects preserve one
left operand. Inspect both capture and declared readings. -/
def literals (docs : Files Document) : Decode (List (String × Bool)) := do
  let (e,core) ← accepted (← selected docs "Literals")
  let s ← proposal e
  let c ← s.issue
  let free := FreeTypeContext.ofList [("a",nameSort),("b",nameSort)]
  let apply := fun (i : Nat) start output (args : Match.Bindings) (test : Bool) =>
    let w := Witness.rule i args (if test then [.base args] else [])
    AuthoredFormation.execute .empty free [] termSort termSort start w output s (steps termSort [i]) 0
  let a := varTerm (.fvar "a")
  let b := varTerm (.fvar "b")
  let bound := varTerm (.bvar 0)
  let tied := lam bound
  let under := fun p => Pattern.apply "Lam" [.lambda (some "b") p]
  let sibling := fun p => apply 0 (pair p tied) (atom "Ok") [("q",bound),("p",p)] true
  let output := fun p => apply 1 (.apply "Check" [p]) (lam p) [("p",p)] true
  let other := fun p => apply 5 (.apply "Other" [under p,tied]) (under p)
    [("q",bound),("p",p)] true
  let split := fun p q => apply 7 (.apply "Cases" [lam p,q]) (pair (lam p) q)
    [("q",q),("p",p)] false
  let nested := fun p q => apply 6 (.apply "Cases" [lam p,q]) (atom "Ok")
    [("q",q),("p",p)] true
  let param := fun n p q => apply 8 (.apply "Triple" [.fvar n,lam p,q]) (pair (lam p) q)
    [("p",p),("q",q),("a",.fvar n)] true
  let recursive := fun p =>
    let args : Match.Bindings := [("p",p)]
    let child := Witness.rule 4 [("body",bound)] []
    let step := Witness.premiseStep child tied [] args
    let proof := Witness.rule 2 args [.base args,step]
    AuthoredFormation.execute .empty free [] termSort termSort (.apply "Test" [p])
      proof (atom "Ok") s (steps termSort [2,4]) 0
  let each := fun p items =>
    let terms := Pattern.collection .hashBag items none
    let args : Match.Bindings := [("items",terms),("p",p)]
    let children := items.map fun v =>
      let child := Witness.rule 4 [("body",v)] []
      let row : Match.Bindings := [("y",v)]
      let done_ := (Inputs.schematic.combine (bindParameter args "y" v) row).getD []
      Witness.premiseStep child (lam v) row done_
    let proof := Witness.rule 3 args [.base args,.forAll children]
    AuthoredFormation.execute .empty free [] termSort termSort (.apply "Batch" [p,terms])
      proof (atom "Ok") s (steps termSort (3 :: items.map fun _ => 4)) 0
  let profile := fun (l : LanguageDef.Source) =>
    l.rewrites.map (fun r => r.premises.length) == [1,1,2,2,0,1,1,0,1]
  return [
    ("core guards",profile core.language && OrderedQueries.noPrimitive core.language),
    ("issued guards",profile c.chosen.language),
    ("sibling free",!sibling a),("sibling unrelated",sibling b),
    ("output free",!output a),("output unrelated",output b),
    ("call excluded",!recursive a),("call unaffected",recursive b),
    ("empty quantifier",each b []),("nonempty quantifier",each b [a]),
    ("quantifier excluded",!each a [b]),
    ("open closure",other bound),("open closure on free name",!other a),
    ("open closure on another free name",other b),
    ("shadowed free",!nested bound a),("shadowed unrelated",nested bound b),
    ("hidden literal in closure",!nested a b),("hidden other",nested b b),
    ("local dependency",!split bound b),("literal under local binder",split a a),
    ("literal in independent operand",split b a),
    ("parameter under binder",param "a" bound b),
    ("parameter in closure",!param "a" a b),("parameter outside",!param "a" bound a),
    ("parameter changed",param "b" a a),("second parameter",!param "b" b a)]

/-- A supplied argument at the binding site determines the argument
observed by the caller, even if a formal shares the forbidden name. -/
def functions (docs : Files Document) : Decode (List (String × Bool)) := do
  let some e := Entry.resolve (← selected docs "Functions") | throw "application rejected"
  let s ← proposal e
  let c ← s.issue
  let free := FreeTypeContext.ofList [("a",nameSort),("b",nameSort)]
  let n := Pattern.fvar "a"
  let m := Pattern.fvar "b"
  let test : Nat → String → Pattern → Decode Bool := fun i key p => do
    let some r := c.chosen.language.rewrites[i]? | throw "missing applied guard"
    let before := Pattern.apply key [n,m,.lambda (some "c") (.lambda (some "d") (varTerm p))]
    let [args] := Inputs.schematic.matchLeft r before | throw "unexpected binding occurrences"
    let check := fun ps => AuthoredFormation.execute .empty free [] termSort termSort before
      (.rule i args ps) (atom "Ok") s (steps termSort [i]) 0
    if check [] then throw "applied guard was lost"
    return check [.base args]
  let first := Pattern.bvar 1
  let second := Pattern.bvar 0
  let swapped := test 0 "Choose"
  let straight := test 1 "TestBoth"
  return [
    ("first parameter under exchange",← swapped first),
    ("second parameter under exchange",!(← swapped second)),
    ("first parameter without exchange",!(← straight first)),
    ("second parameter without exchange",← straight second),
    ("literal in swapped body",!(← swapped n)),
    ("other name in swapped body",← swapped m),
    ("literal in ordinary body",!(← straight n)),
    ("other name in ordinary body",← straight m)]

def equations (docs : Files Document) : Decode (List (String × Bool)) := do
  let (e,core) ← accepted (← selected docs "Exchange")
  let c ← (← proposal e).issue
  let l := c.chosen.language
  let [law] := l.equations | throw "wrong number of equations"
  let lib := core.library .empty
  let [clause] := lib.laws | throw "wrong number of issued equations"
  let accepts := fun x (rev : Bool) =>
    let body := varTerm (.fvar x)
    let tied := lam (varTerm (.bvar 0))
    let lhs := pair body tied
    let rhs := pair tied body
    let (a,b,side) := if rev then (rhs,lhs,ScopedEquationExecution.Orientation.reverse)
      else (lhs,rhs,.forward)
    let offers := ConditionalSearch.outputs lib.image [] ScopedSearch.unchanged 8 0 a (clause.atSide side)
    offers.any (Frame.agrees b)
  return [
    ("core retains equation guard",core.language.equations.map (·.premises.length) == [1] &&
      OrderedQueries.noPrimitive core.language),
    ("retained equation guard",law.premises == [.freshness ⟨"a",.fvar "p"⟩]),
    ("free name at left",!accepts "a" false),("different name at left",accepts "b" false),
    ("free name at right",!accepts "a" true),("different name at right",accepts "b" true)]

def failures (docs : Files Document) : Decode (List (String × Bool)) := do
  let bad ← selected docs "Contradiction"
  let missing ← selected docs "LostName"
  let unknown :=
    match Entry.resolve missing with
    | none => true
    | some e => !(proposal e).isOk
  return [
    ("bare A contradicts freshness",match bad.written.toCore with
      | .error (.freshnessConflict "Contains" "A") => true
      | _ => false),
    ("constructor collision in module",!(elaborateValue bad.name bad.value).isOk),
    ("constructor collision in raw entry",(Entry.resolve bad).isNone),
    ("renaming lost surviving B",match missing.written.toCore with
      | .error (.outOfScope "Renamed" "p" "B") => true
      | _ => false),
    ("renaming in module",!(elaborateValue missing.name missing.value).isOk),
    ("named dependency in the checked reading",unknown)]

def inspect (files : Files Atom) : Decode Nat := do
  let some docs := Reader.readFiles files | throw "not a module"
  let checks := (← explicit docs) ++ (← lexical docs) ++ (← literals docs) ++
    (← equations docs) ++ (← functions docs) ++ (← failures docs)
  let errors := (checks.filter (!·.2)).map Prod.fst
  unless errors.isEmpty do throw s!"freshness checks failed {errors}"
  return checks.length

def chart (text : String) : Decode Nat := do
  let some r := ModuleGrammar.Notation.moduleReader | throw "missing grammar"
  let some trees := r.packed ⟨[],text⟩ 8192 some | throw "incomplete chart"
  if trees.isEmpty then throw "missing syntax"
  return (← trees.mapM (inspect ·.2)).sum

end Mettapedia.Validation.GSLT.ScopedFreshness
