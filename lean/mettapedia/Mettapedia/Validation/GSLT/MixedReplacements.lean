module

public import Mettapedia.GSLT.Compilation.Correctness.MovementSelections
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Original arities at mixed source positions

Each selected theory replaces Pair(l,r) by Link(r,l). The local
variable r also exists at every use. The reader must still reject
Pair(x) and Pair(x,r,r), both when reading the object theory and
when reading the attached judgments. A shadowing example checks that
a spelling can denote a constructor and a fresh name at different
positions in the same declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MixedReplacements

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open ModuleGrammar
open LbnfDecode (Decode)

def spelling : List (String × String) := [("Whole","x,r"),("Short","x"),("Long","x,r,r")]

def variations (kind suffix args : String) : String :=
  let t := "\"Pair\"(" ++ args ++ ")"
  let statement := match kind with
    | "Job" => "Inferences { Before . x:Point, r:Point |- mark(" ++ t ++ "); }"
    | "Law" => "Equations { Before . x:Point, r:Point |- \"Pair\"(x,r) = " ++ t ++ "; }"
    | _ => "Rewrites { Before . x:Point, r:Point |- \"Pair\"(x,r) ~> " ++ t ++ "; }"
  "Theory " ++ kind ++ suffix ++ "() { Base() " ++ statement ++ " }\n"

def groups := ["Job","Law","Move"]

def text :=
  r#"
Module Arity {
  Theory Base() {
    Types { Point; Flag; }
    Terms {
      A . |- "a" : Point;
      Pair . l:Point, r:Point |- "pair" l r : Flag;
    }
    Judgments { mark(Flag); seen(Point); }
  }
  Theory Rename(t:Base) {
    t
    Replacements {
      Pair => Link . r:Point, l:Point |- "link" r l : Flag;
      A => Origin . |- "origin" : Point;
    }
  }
  Theory Same() {
    Base()
    Judgments { Pair(Flag); }
    Inferences {
      Before . x:Point, r:Point |
        with Pair("Pair"(x,r)) in {Pair("Pair"(x,r))} |- Pair("Pair"(x,r));
    }
  }
  Theory BadHead() {
    Base()
    Judgments { Pair(Flag); }
    Inferences { Before . x:Point, r:Point |- Pair("Pair"(x,r),"Pair"(r,x)); }
  }
  Theory BadTerm() {
    Base()
    Judgments { Pair(Flag); }
    Inferences { Before . x:Point, r:Point |- Pair("Pair"(x)); }
  }
  Theory Ambiguous() {
    Base()
    Terms { Pair . x:Point |- "another" x : Flag; }
    Inferences { Before . x:Point, r:Point |- mark("Pair"(x,r)); }
  }
  Theory TwoHeads() {
    Base()
    Judgments { Pair(Flag); Pair(Point,Point); }
    Inferences { Before . x:Point, r:Point |- Pair("Pair"(x,r)); }
  }
  Theory AllThree() {
    Same()
    Exports { Flag => Pair; }
    Replacements { Pair => Link . r:Point, l:Point |- "link" r l : Pair; }
  }
  Theory Scope() {
    Base()
    Inferences {
      Visible . | seen(A), fresh A:Point in {with seen(A) in {seen(A)}} |- seen(A);
      Parameter . A:Point |- seen(A);
    }
  }
"# ++ String.join (groups.flatMap fun kind => spelling.map fun (name,args) =>
    variations kind name args) ++ r#"
  theory Rename(JobWhole())
}
"#

def raw (src : Proofs.Authored) (name : String) :=
  Proofs.select ⟨[],src.select ["Rename"] [.apply [name] []]⟩

def movement (tree : Atom) (name : String) : Decode Bool := do
  let src ← Movements.read tree ["Rename"] [.apply [name] []]
  let .ok p := ModuleGrammar.Movements.collect ⟨[],src⟩ | return false
  let some s := p.issue 0 [0] | return false
  return s.typed.signature.rules.map (·.body.label) == ["Before"]

def lexical (src : Proofs.Authored) : Decode Bool := do
  let some s := raw src "Scope" | throw "no scope reading"
  let [visible,param] := s.family.contents.flatMap (·.inferences)
    | throw "missing lexical declarations"
  let origin := Pattern.apply "Origin" []
  let localVar := Pattern.fvar "A"
  let seen := fun p => Judgments.Call.mk "seen" [p]
  let outer := Judgments.Premise.call (seen origin)
  let inner := Judgments.Premise.fresh "A" (.base "Point")
    [.assuming (seen localVar) [.call (seen localVar)]]
  return visible.premises == [outer,inner] && visible.conclusion == seen origin &&
    param.conclusion == seen localVar && ParametricSource.scopedAdmitted s.typed.context.signature

def distinct (s : Proofs.Assembly) : Bool :=
  match s.family.contents.flatMap (·.inferences) with
  | [before] =>
    let q := Judgments.Call.mk "Pair" [.apply "Link" [.fvar "r",.fvar "x"]]
    before.conclusion == q && before.premises == [.assuming q [.call q]] &&
      ParametricSource.scopedAdmitted s.typed.context.signature
  | _ => false

def inspect (files : Files Atom) : Decode Nat := do
  let src ← Owned.read files.main
  let mut count := 0
  for kind in groups do
    for (suffix,_) in spelling do
      let name := kind ++ suffix
      let expected := suffix == "Whole"
      unless (raw src name).isSome == expected do throw s!"original declaration arity at {name}"
      unless (← movement files.main name) == expected do throw s!"movement arity at {name}"
      count := count + 2
  unless ← lexical src do throw "the shadowed constructor moved at the wrong sites"
  unless (raw src "Same").any distinct && (← movement files.main "Same") do
    throw "a constructor replacement changed a judgment predicate"
  for name in ["BadHead","BadTerm","Ambiguous","TwoHeads"] do
    unless (raw src name).all (fun t => !ParametricSource.scopedAdmitted t.typed.context.signature) &&
        !(← movement files.main name) do
      throw s!"a conflicting name or arity was admitted at {name}"
  unless (Proofs.select ⟨[],src.select ["AllThree"]⟩).any distinct do
    throw "a shared spelling for the sort, constructor and predicate was conflated"
  return count + 12

def verify : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let some docs := reader.packed ⟨[],text⟩ 4096 some | throw "incomplete packed chart"
  if docs.isEmpty then throw "no syntax reading"
  let results ← docs.mapM (fun d => inspect d.2)
  return results.sum

def binderText := include_str "../../../../../metta/gslt/examples/BinderClash.module"

def binder (files : Files Atom) : Decode Nat := do
  let src ← Owned.read files.main
  let some e := Entry.choose (Proofs.modules ⟨[],src⟩) .nominal | throw "no lexical reading"
  let [eq] := e.language.equations | throw "missing lexical equation"
  let [r] := e.language.rewrites | throw "missing lexical rewrite"
  let left := Pattern.apply "Abs" [.lambda (some "A") (.bvar 0)]
  let right := Pattern.apply "A" []
  unless eq.left == left && eq.right == right && r.left == left && r.right == right do
    throw "the nullary constructor captured its enclosing binder"
  let docs ← Movements.read files.main ["Test"]
  let actual ← ModuleGrammar.Movements.select ⟨[],docs⟩ 0
  let [a,b] := actual.typed.signature.rules | throw "wrong number of lexical statements"
  let .equation x y := a.body.goal | throw "first position is not the selected equation"
  let .rewriting u v := b.body.goal | throw "second position is not the selected rewrite"
  unless x == left && y == right && u == left && v == right do
    throw "the movement reading lost a lexical distinction"
  return 4

def binderChart : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let some docs := reader.packed ⟨[],binderText⟩ 4096 some | throw "incomplete packed chart"
  if docs.isEmpty then throw "no syntax reading"
  return (← docs.mapM (fun d => binder d.2)).sum

end Mettapedia.Validation.GSLT.MixedReplacements
