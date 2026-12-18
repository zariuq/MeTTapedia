module

public import Mettapedia.Validation.GSLT.OrdinaryRecord
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Mettapedia.Validation.GSLT.OrdinaryRecord
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Controls for selected ordinary signatures

The same arrow type can describe a plain argument and a binder.
A second exercise places guarded and unguarded ports in the same
constructor and spells two independent operations using vectors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OrdinaryRecord.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TermParam TypeExpr Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open ModuleGrammar
open LbnfDecode (Decode)
open Lean (Json)

def library := r#"
Module Library {
  Theory First() { Types { A; } }
  Theory Second() { Types { B; } }
}
"#

def abstraction := r#"
Module Roles {
  Theory TermsAndBinders() {
    Types { fm; }
    Terms {
      Lam . ^body:[fm] |- "lam" body : fm;
      Apply . f:fm -> fm, a:fm |- "app" f a : fm;
      Name . ^v.e:[fm] |- "bind" e : fm;
      Two . ^[x,y].p:[fm -> fm -> fm] |- "two" p : fm;
      Many . ^[].body:[fm] |- "many" body : fm;
    }
  }
  theory TermsAndBinders()
}
"#

def input (unit : String) : Files Proofs.Authored :=
  let ty := TypeExpr.base "T"
  let marked := TypeExpr.base "M"
  let op (name sort : String) (ps : List TermParam) : GrammarRule :=
    {label := Pattern.literalHead name,category := sort,params := ps,syntaxPattern := []}
  let bag := op "Group" "T" [.simple "xs" (.collection .hashBag ty)]
  let vec := TermParam.simple "fields" (.collection .vec ty)
  let terms := [op "Zero" "T" [],op "Marked" "M" [.simple "x" ty],
    op "Mix" "T" [.simple "a" marked,.simple "b" ty],
    op "$$eval" "T" [.abstractionNamed (some "i") "body" (.arrow marked ty)],
    {bag with algebra? := some ⟨true,some unit⟩},
    op "Vector" "T" [vec],op "Other" "M" [vec],
    {op "Raw" "T" [vec] with collectionRepresentation := .wrapped}]
  let blocks : List Block := [.types [.plain "T",.plain "M"],.terms terms ["Group"]]
  let doc : Document := ⟨⟨[],"Signature",[⟨"App",[],.extend none blocks⟩],some (["App"],[])⟩,[]⟩
  let fact : Judgments.Call := ⟨"given",[.fvar "x"]⟩
  let rules : Judgments.Blocks :=
    {declarations := [⟨"conv",[marked,marked],[ty],.ordinary⟩,
      ⟨"given",[ty],[],.ordinary⟩,⟨"copy",[ty],[ty],.step⟩,⟨"same",[ty],[ty],.equation⟩],
     formation := [("M","conv")], inferences :=
      [⟨"Fresh",[],[.fresh "x" ty [.assuming fact [.assuming fact [.call fact]]]],
       ⟨"given",[.apply "Zero" []]⟩⟩]}
  Files.mk [] ⟨doc,[("App",[⟨2,rules⟩])]⟩

def records (docs : Files Proofs.Authored) : Decode (Json × Json) := do
  let src ← FormationLaws.source docs
  let p ← if (FormationLaws.annotations src.proof).isEmpty then pure none else
    some <$> FormationLaws.compile src 0
  let first ← constructors "sample" src.family p
  let second ← judgments "sample" src.proof
  return (← Json.parse first,← Json.parse second)

def mixed : Decode Bool := do
  let (ops,js) ← records (input "Zero")
  let expected ← Json.parse r#"
  {"kind":"ordinary-constructors","literalCarriers":[],"owner":"sample","sorts":["T","M"],
   "formations":[["M","conv"]],"constructors":[
     [0,"Zero","T","result-sort",[],null],
     [1,"Marked","M","telescope",[["x","argument",null,"T",false]],null],
     [2,"Mix","T","telescope",[["a","argument",null,"M",false],["b","argument",null,"T",true]],null],
     [3,"$$eval","T","telescope",[["body","binder","i",["arrow","M","T"],false]],null],
     [4,"Group","T","collection",[["xs","argument",null,["HashBag","T"],false]],
       ["HashBag",["HashBag","T"],true,"Zero"]],
     [5,"Vector","T","collection",[["fields","argument",null,["Vec","T"],false]],
       ["Vec",["Vec","T"],false,null]],
     [6,"Other","M","collection",[["fields","argument",null,["Vec","T"],false]],
       ["Vec",["Vec","T"],false,null]],
     [7,"Raw","T","result-sort",[["fields","argument",null,["Vec","T"],true]],null]]}
  "#
  let modes ← Json.parse r#"
  {"kind":"ordinary-judgments","owner":"sample","families":["given"],"judgments":[
   [0,"conv","ordinary",["M","M"],["T"]],[1,"given","ordinary",["T"],[]],
   [2,"copy","step",["T"],["T"]],[3,"same","equation",["T"],["T"]]]}
  "#
  return ops == expected && js == modes

def chart (text : String) (pick : Option String) (expected : String) : Decode Unit := do
  let some reader := Notation.moduleReader | throw "no grammar"
  let some parsed := reader.packed ⟨[],text⟩ 4096 Proofs.decode | throw "incomplete chart"
  if parsed.isEmpty then throw "missing input"
  for (_,docs) in parsed do
    let selected := FormationLaws.selectEntry docs pick
    let (ops,_) ← records selected
    unless ops == (← Json.parse expected) do throw s!"unexpected signature {ops.compress}"

def rejects (text expected : String) : Decode Unit := do
  let some reader := Notation.moduleReader | throw "no grammar"
  let some parsed := reader.packed ⟨[],text⟩ 4096 Proofs.decode | throw "incomplete chart"
  if parsed.isEmpty then throw "missing input"
  for (_,docs) in parsed do
    match records (FormationLaws.selectEntry docs none) with
    | .error msg => unless msg == expected do throw s!"unexpected refusal {msg}"
    | .ok _ => throw "accepted conflicting carriers"

def verify : Decode Unit := do
  rejects r#"
    Module Clash {
      Theory Plain() { Types { A; } }
      Theory Later() { Plain() Terms { token A digit+ ; } }
      theory Later()
    }
  "# "conflicting carriers at A"
  rejects r#"
    Module DoubleToken {
      Theory Left() { Terms { token A digit+ ; } }
      Theory Right() { Terms { token A letter+ ; } }
      Theory Both() { (Left() \/ Right()) }
      theory Both()
    }
  "# "conflicting token declarations at A"
  chart library (some "First") r#"
    {"owner":"sample","kind":"ordinary-constructors","literalCarriers":[],"sorts":["A"],
      "formations":[],"constructors":[]}
  "#
  chart r#"
    Module Carriers {
      Theory Mixed() {
        Types { Text = String; N = Int; String; }
        Terms { Wrap . v:Double |- "wrap" v : String; }
      }
      theory Mixed()
    }
  "# none r#"
    {"owner":"sample","kind":"ordinary-constructors","sorts":["Text","N","String","Double"],
     "literalCarriers":[["String","Text"],["Integer","N"],["Double","Double"]],
     "formations":[],"constructors":[
       [0,"Wrap","String","result-sort",[["v","argument",null,"Double",true]],null]]}
  "#
  chart r#"
    Module Words {
      Theory Names() { Terms { token Name letter (letter | digit | '_')* ; } }
      theory Names()
    }
  "# none r#"
    {"owner":"sample","kind":"ordinary-constructors","sorts":["Name"],
     "literalCarriers":[["Token","Name",["letter","(","letter","|","digit","|",["character","_"],")","*"]]],
     "formations":[],"constructors":[]}
  "#
  chart abstraction none r#"
    {"owner":"sample","kind":"ordinary-constructors","literalCarriers":[],"sorts":["fm"],
     "formations":[],"constructors":[
       [0,"Lam","fm","result-sort",[["body","binder",null,["arrow","fm","fm"],true]],null],
       [1,"Apply","fm","result-sort",[["f","argument",null,["arrow","fm","fm"],true],
         ["a","argument",null,"fm",true]],null],
       [2,"Name","fm","result-sort",[["e","binder","v",["arrow","fm","fm"],true]],null],
       [3,"Two","fm","result-sort",[["p","binder",["x","y"],
         ["arrow","fm",["arrow","fm","fm"]],true]],null],
       [4,"Many","fm","result-sort",[["body","multiple",[],
         ["arrow",["multiple","fm"],"fm"],true]],null]]}
  "#

#guard verify.isOk
#guard mixed.toOption == some true
#guard !(records (input "Marked")).isOk

end Mettapedia.Validation.GSLT.OrdinaryRecord.Controls
