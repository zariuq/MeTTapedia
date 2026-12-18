module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Typed steps from independently parsed declarations

Each example names the expected final term and the sequence of source
positions a proof should visit. The receiver reconstructs the binder
declarations, application arguments and typed comparison evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.AuthoredSteps

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Entry Reader Files)
open AuthoredFormation (Installation Submission Receipt)

def proposal (e : Entry) : Decode (Submission e) := do
  let r ← TypedOccurrenceReader.read e.language []
  AuthoredFormation.submit e r .source

def steps {e : Entry} (root : TypeExpr) (positions : List Nat) : Receipt e := fun c =>
  let offers := positions.zipIdx.mapM fun (i,j) => do
    if ix : i < c.chosen.language.rewrites.length then
      let choices ← (AuthoredFormation.inspected e e.labelled c.receiver ⟨i,ix⟩ (some 0)).toOption
      let x ← choices.find? fun (s : c.receiver.Selection) => j != 0 ||
        (s.result.formation.input == root && s.result.formation.output == root)
      return ModuleReplay.record c.receiver x
    else none
  offers.getD []

def offer (root : TypeExpr) (positions : List Nat) (complete : Bool) (e : Entry) : Option (Submission e × Receipt e) := do
  let declaration ← (proposal e).toOption
  let supplied := if complete then declaration else
    {declaration with choices := {declaration.choices with rules := declaration.choices.rules.drop 1}}
  return (supplied,steps root positions)

structure Sample where
  context : List TypeExpr
  sort : TypeExpr
  argument : Pattern
  proof : Witness
  expected : Pattern
  sites : List Nat
  complete : Bool := true

def Sample.accept (x : Sample) (reader : Reader) (input : Files String) (p : Reader.Parse) : Bool :=
  AuthoredFormation.check .empty .empty x.context x.sort x.sort x.argument x.proof x.expected
    reader input .nominal p (offer x.sort x.sites x.complete) 0

def check (e : Entry) (sample : Sample) : Bool :=
  (offer sample.sort sample.sites sample.complete e).any fun pair =>
    AuthoredFormation.execute .empty .empty sample.context sample.sort sample.sort
      sample.argument sample.proof sample.expected pair.1 pair.2 0

abbrev Examples := List (String × Sample × Bool)

def atom (s : String) := Pattern.apply s []

def applications : Examples :=
  let t := TypeExpr.base "T"
  let a := atom "A"
  let outer := Pattern.bvar 0
  let pair := fun x y => Pattern.apply "Pair" [x,y]
  let under := fun p => Pattern.apply "Bind" [.lambda (some "y") p]
  let body := under (pair (.bvar 1) outer)
  let call : Sample := ⟨[t],t,.apply "Call" [.lambda (some "x") body,outer],
    .rule 4 [("a",outer),("f",body)] [],body,[4],true⟩
  let first : Bindings := [("f",.bvar 0)]
  let swap : Sample := ⟨[],t,.apply "Send" [.lambda (some "z") (.lambda (some "w") (.bvar 0))],
    .rule 1 first [.premiseStep (.rule 0 [("t",.bvar 1)] []) (.bvar 1) [] first],a,[1,0],true⟩
  [("open operand",call,true),
   ("captured by inner binder",{call with expected := under (pair outer outer)},false),
   ("wrong ambient context",{call with context := []},false),
   ("missing declaration",{call with complete := false},false),
   ("permuted call",swap,true),
   ("wrong order",{swap with sites := [0,1]},false),
   ("wrong premise",{swap with sites := [1,1]},false)]

def inPlace (e : Entry) : Decode Examples := do
  let bound := Pattern.apply "Var" [.bvar 0]
  let subject := Pattern.apply "Check" [bound]
  let result := atom "Ok"
  let wrap := fun p => Pattern.apply "Lam" [.lambda none p]
  let initial : Bindings := [("P",subject)]
  let args : Bindings := [("body",bound)]
  let matched : Bindings := [("Q",result)]
  let some final := Inputs.schematic.combine initial matched | throw "overlapping formals"
  let child := Witness.rule 1 args [.base args]
  let proof := Witness.rule 3 initial [.premiseStep child result matched final]
  let s : Sample := ⟨[],.base "Term",wrap subject,proof,wrap result,[3,1],true⟩
  let t := checkStep .empty e.language s.argument s.proof
  unless t == some s.expected do throw s!"in-place reference {repr t}"
  let c ← (← proposal e).issue
  let y := checkStep .empty c.chosen.language s.argument s.proof
  unless y == some s.expected do throw s!"in-place declaration {repr y}"
  return [("captured subject",s,true),
          ("forged premise",{s with sites := [3,0]},false),
          ("constituted outside binder",{s with expected := result},false)]

def exported : Examples :=
  let onTerm := atom "On"
  let s : Sample := ⟨[],.base "Proc",.apply "Box" [onTerm],.rule 0 [("x",onTerm)] [],onTerm,[0],true⟩
  [("exported sort",s,true),
   ("old name",{s with sort := .base "Elem"},false),
   ("wrong output",{s with expected := atom "Off"},false)]

def replaced : Examples :=
  let a := atom "A0"
  let b := atom "B0"
  let s : Sample := ⟨[],.base "A",.apply "L" [b,a],.rule 0 [("x",a),("y",b)] [],a,[0],true⟩
  [("replaced head",s,true),
   ("old argument order",{s with argument := .apply "L" [a,b]},false),
   ("old head",{s with argument := .apply "K" [a,b]},false)]

def imported (e : Entry) : Decode Examples := do
  let c ← (← proposal e).issue
  let some r := c.chosen.language.rewrites.head? | throw "no imported rules"
  let zero := atom "PZero"
  let channel := Pattern.apply "NQuote" [zero]
  let body := Pattern.apply "PDrop" [.bvar 0]
  let message := Pattern.apply "POutput" [channel,zero]
  let receive := Pattern.apply "PInput" [channel,.lambda none body]
  let input := Pattern.collection .hashBag [receive,message] none
  let expected := Pattern.collection .hashBag [.apply "PDrop" [channel]] none
  let some bs := (Inputs.schematic.matchLeft r input).find? fun values =>
      values.lookup "n" == some channel && values.lookup "p" == some body &&
      values.lookup "q" == some zero && values.lookup "rest" == some (.collection .hashBag [] none)
    | throw "the communication did not capture its channel, body, payload and empty remainder"
  let s : Sample := ⟨[],.base "Proc",input,.rule 0 bs [],expected,[0],true⟩
  return [("imported communication",s,true),
          ("unlabelled process bag",{s with sort := .collection .hashBag (.base "Proc")},true),
          ("name used as process",{s with sort := .base "Name"},false),
          ("unopened body",{s with expected := .collection .hashBag [body] none},false),
          ("wrong source occurrence",{s with sites := [1]},false)]

end Mettapedia.Validation.GSLT.AuthoredSteps
