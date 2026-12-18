module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
public import Mettapedia.GSLT.Compilation.Correctness.ModuleIndexedData
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleIndexedData

/-!
# Textual controls for typed firings

Each exercise starts with an entire source document. The imported
projection has its arguments reversed by a named replacement. Both
branches of the paired call visit the same declaration at different
sorts. The quantified call reuses it at two independent arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleFiringExamples

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open ModuleGrammar ModuleGrammar.Notation ModuleReplay
open Mettapedia.GSLT.LanguageDef.ModuleSource

def atom (s : String) := Pattern.apply s []

def projectText := include_str "../../../../../../metta/gslt/module/NamedReplacementControl.module"
def countText := include_str "../../../../../../metta/gslt/module/NativeNaturalCounter.module"
def rootText := r#"
import "NamedReplacementControl.module" as pair
import "NativeNaturalCounter.module" as clock
Module Combined {
  Theory Machine(p : pair.Target, n : clock.NaturalCounter) { p \/ n }
  theory Machine(pair.Target(pair.Source()), clock.NaturalCounter())
}
"#

def sample (s : String) : Files String :=
  ⟨[("NamedReplacementControl.module",projectText),("NativeNaturalCounter.module",countText)],s⟩

def one (e : Entry) (i : Nat) (s : Pattern) (bs : Bindings) (t : Pattern)
    (sort : String) : Option Bool := do
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  if valid : i < e.language.rewrites.length then
    let pos := (⟨i,valid⟩ : Fin e.language.rewrites.length)
    let k ← (r.propose pos).toOption
    return verify r .empty .empty [] (.base sort) (.base sort) s (.rule i bs [])
      t [record r k.val] 0
  else none

def combined : Option Bool := do
  let R ← moduleReader
  let [(_,e)] ← R.entries 768 (sample rootText) .nominal | none
  let changed := rootText.replace "pair.Target(pair.Source())" "pair.Source()"
  let [(_,wrong)] ← R.catalogue 768 changed | none
  let a := atom "A0"
  let b := atom "B0"
  let lhs := Pattern.apply "L" [b,a]
  let initial : Bindings := [("x",a),("y",b)]
  let swapped := Pattern.apply "L" [a,b]
  let sw : Bindings := [("x",b),("y",a)]
  let zero := atom "NZero"
  let ok ← one e 0 lhs initial a "A"
  let bad ← one e 0 swapped sw b "A"
  let advance ← one e 1 (.apply "Counter" [zero]) [("n",zero)]
    (.apply "Counter" [.apply "NSucc" [zero]]) "State"
  return e.name == "Combined.Machine" &&
    e.language.rewrites.map (·.name) == ["Project","Advance","NatZero","NatSucc"] &&
    (Entry.choose ⟨e.files.library,wrong⟩ .nominal).isNone &&
    (e.annotate .inferred).isSome &&
    checkStep .empty e.language lhs (.rule 0 initial []) == some a &&
    checkStep .empty e.language swapped (.rule 0 sw []) == some b &&
    ok && !bad && advance

#guard combined == some true

def mixed := r#"
Module Choice {
  Theory T() {
    Types { X; Y; S; }
    Terms {
      B . |- "b" : X;
      C . |- "c" : X;
      D . |- "d" : Y;
      Start . |- "start" : S;
      Done . |- "done" : S;
      Many . xs:Vec(X) |- "many" xs : S ![wrapped];
    }
    Rewrites {
      Hold : x ~> x;
      Both : if (B) ~> (B), (D) ~> (D) then (Start) ~> (Done);
      Every . xs:Vec(X), item:X | forAll(xs, item, item ~> item)
        |- (Many xs) ~> (Done);
    }
  }
  theory T()
}
"#

def bothWitness : Witness := .rule 1 []
  [.premiseStep (.rule 0 [("x",atom "B")] []) (atom "B") [] [],
   .premiseStep (.rule 0 [("x",atom "D")] []) (atom "D") [] []]

def xs := Pattern.collection .vec [atom "B",atom "C"] none
def batch := Pattern.apply "Many" [xs]
def element (x : Pattern) : Witness :=
  .premiseStep (.rule 0 [("x",x)] []) x [("item",x)] (bindParameter [("xs",xs)] "item" x)
def batchWitness (x y : Pattern) : Witness :=
  .rule 2 [("xs",xs)] [.forAll [element x,element y]]

def checkMixed (e : Entry) : Option Bool := do
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let check (s : Pattern) (w : Witness) (v : List (Offer r)) :=
     verify r .empty .empty [] (.base "S") (.base "S") s w (atom "Done") v 0
  let x : Offer r := ⟨0,{extra := [("x",.base "X")]},[]⟩
  let y : Offer r := ⟨0,{extra := [("x",.base "Y")]},[]⟩
  let bad : Offer r := ⟨0,{extra := [("x",.base "Unknown")]},[]⟩
  let both : Offer r := ⟨1,{},[]⟩
  let every : Offer r := ⟨2,{},[]⟩
  let run := check (atom "Start") bothWitness
  let allB := batchWitness (atom "B") (atom "C")
  return run [both,x,y] && !run [both,x,x] && !run [both,y,x] && !run [both,x,bad] &&
    !run [both,x] && !run [both,x,y,x] && !run [every,x,y] &&
    check batch allB [every,x,x] && !check batch allB [every,x,y] &&
    !check batch (batchWitness (atom "C") (atom "B")) [every,x,x] &&
    checkStep .empty e.language batch allB == some (atom "Done")

def distinct : Option Bool := do
  let R ← moduleReader
  let [(_,e)] ← R.entries 768 ⟨[],mixed⟩ .nominal | none
  checkMixed e

#guard distinct == some true

def touch := Pattern.apply "Touch" [.bvar 0]
def box (x : String) := Pattern.apply "Box" [.lambda (some x) touch]
def kept := Pattern.apply "Keep" [.lambda (some "x") (atom "Ok")]
def bodyBindings : Bindings := [("body",touch)]
def scopeWitness (term : Pattern) : Witness :=
  .rule 1 bodyBindings
    [.premiseStep (.rule 0 [("key",term)] []) (atom "Ok") [("next",atom "Ok")]
      (("next",atom "Ok") :: bodyBindings)]

def scopedInput := include_str "../../../../../../metta/gslt/module/controls/ScopedPremises.module"

def underBinder : Option Bool := do
  let R ← moduleReader
  let [(_,e)] ← R.entries 1024 ⟨[],scopedInput⟩ .nominal | none
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let root ← if h : 1 < e.language.rewrites.length then (r.propose ⟨1,h⟩).toOption.map Subtype.val else none
  let child ← if h : 0 < e.language.rewrites.length then (r.propose ⟨0,h⟩).toOption.map Subtype.val else none
  let run (s : String) (w : Witness) :=
    verify r .empty .empty [] (.base "Term") (.base "Term") (box s) w kept
      [record r root,record r child] 0
  let ok := scopeWitness (.bvar 0)
  return (r.sites.rule root).name == "ReadBody" &&
    checkStep .empty e.language (box "renamed") ok == some kept &&
    run "x" ok && run "renamed" ok && !run "x" (scopeWitness (.bvar 1))

#guard underBinder == some true

def guardFile := r#"
Module Guards {
  Theory Tests() {
    Types { T; }
    Terms {
      Inspect . a:T, b:T |- "inspect" a b : T;
    }
    Rewrites {
      Guarded . x:T, y:T | x # y, permit(y) |- (Inspect x y) ~> y;
    }
  }
  theory Tests()
}
"#

def guardRun (a b allowed : String) (e : Entry) : Option (List Bool) := do
  let t := TypeExpr.base "T"
  let r ← (TypedOccurrenceReader.read e.language [⟨"permit",[t]⟩]).toOption
  let env : RelationEnv := ⟨fun name _ => if name == "permit" then [[.fvar allowed]] else []⟩
  let free : FreeTypeContext := fun _ => some t
  let body := Pattern.apply "Inspect" [.fvar a,.fvar b]
  let bs : Bindings := [("y",.fvar b),("x",.fvar a)]
  let w := Witness.rule 0 bs [.base bs,.base bs]
  let run := verify r env free [] t t body w (.fvar b) [⟨0,{},[]⟩] 0
  return [r.covers, run,checkStep env e.language body w == some (.fvar b)]


def guards : Option Bool := do
  let R ← moduleReader
  let [(_,e)] ← R.entries 512 ⟨[],guardFile⟩ .nominal | none
  let ok ← guardRun "u" "v" "v" e
  let same ← guardRun "v" "v" "v" e
  let wrong ← guardRun "u" "v" "w" e
  return ok == [true,true,true] && same == [true,false,false] && wrong == [true,false,false]

#guard guards == some true

/-- Two occurrences of the root production give two derivations, even
though the emitted programs and the checked proof tree coincide. -/
def suite := "Module Root { Theory T() { Types { X; } Terms { B . |- \"b\" : X; C . |- \"c\" : X; } Rewrites { Move : \"B\" ~> \"C\"; } } theory T() }"

def ambiguous : Option Bool := do
  let fmt ← readFormat source
  let file ← fmt.rules.find? (fun p => p.name == "MFile")
  let R ← reader? {fmt with rules := file :: fmt.rules}
  let pairs ← answers R ⟨[],suite⟩ .nominal 512 [] .empty .empty [] (.base "X") (.base "X")
    (.apply "B" []) (.rule 0 [] []) (.apply "C" []) (fun _ _ => [⟨0,{},[]⟩]) 0
  let [(p,e),(q,f)] := pairs | none
  return p.main != q.main && e.name == f.name && e.language.rewrites.map (·.name) == ["Move"] &&
    f.language.rewrites.map (·.name) == ["Move"]

#guard ambiguous == some true

section
open Mettapedia.GSLT.Compilation.IndexedDataFormation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax

def indexedInput := include_str "../../../../../../metta/gslt/module/IndexedNatVec.module"

def lengths : Option Bool := do
  let R ← moduleReader
  let [(_,d)] ← R.catalogue 512 indexedInput | none
  let program ← install d.presentation
  let nat := Term.name "Nat"
  let zero := Term.name "Zero"
  let one := apps "Succ" [zero]
  let vec := apps "Cons" [nat,zero,one,apps "Nil" [nat]]
  return program.answer? vec (apps "Vec" [nat,one]) == some true &&
    program.answer? vec (apps "Vec" [nat,zero]) == some false &&
    (program.answer? (.arrow nat nat) (.name "Type")).isNone

#guard lengths == some true
end

end Mettapedia.GSLT.Compilation.Correctness.ModuleFiringExamples
