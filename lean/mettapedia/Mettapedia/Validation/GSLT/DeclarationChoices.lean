module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleOrigins
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Shared declarations and later changes of signature

An inherited constructor is renamed and its two arguments are exchanged.
A judgment written before the change must follow both operations, even
under a local hypothesis. An operation introduced later reuses the old
spelling at a new sort. The diamond evaluates the common theory once.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DeclarationChoices

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar
open LbnfDecode (Decode)

def text := r#"
Module Owners {
  Theory Base() {
    Types { Point; Flag; }
    Terms {
      A . |- "a" : Point;
      B . |- "b" : Point;
      Pair . l:Point, r:Point |- "pair" l r : Flag;
    }
    Judgments { mark(Flag); seen(Point); same(Point,Point,Point); }
    Formation { Point : same; }
    Inferences {
      Start . |- mark("Pair"("A"(),"B"()));
      Under . x:Point | fresh y:Point in {
        with seen(x) in {mark("Pair"(x,y))}
      } |- seen(x);
    }
  }
  Theory Later(base:Base) {
    base
    Inferences {
      Before . x:Point | seen(x) |- mark("Pair"(x,"A"()));
    }
    Exports { Point => Position; Flag => Carrier; }
    Replacements {
      Pair => Link . r:Position, l:Position |- "link" r l : Carrier;
      A => Origin . |- "origin" : Position;
    }
    Types { Point; }
    Terms { A . |- "new" : Point; }
    Judgments { local(Point); }
    Inferences { After . |- local("A"()); }
  }
  Theory Left(v:Later) {
    v
    Inferences { Repeat . |- seen("Origin"()); }
  }
  Theory Right(v:Later) {
    v
    Inferences { Repeat . |- seen("B"()); }
  }
  Theory Shared() { let x = Later(Base()) in (Left(x) \/ Right(x)) }
  Theory Separate() { Left(Later(Base())) \/ Right(Later(Base())) }
  theory Shared()
}
"#

def inspect (files : Files Atom) : Decode Nat := do
  let some assembled := Proofs.assemble files | throw "no checked shared application"
  let d := assembled.typed.context.signature
  unless ParametricSource.scopedAdmitted d do throw "the transported inferences are not well formed"
  let [start,under,before,after,left,right] := assembled.inferences
    | throw "a shared declaration was lost or repeated"
  let a := Pattern.apply "A" []
  let origin := Pattern.apply "Origin" []
  let b := Pattern.apply "B" []
  let x := Pattern.fvar "x"
  let y := Pattern.fvar "y"
  let link := fun p q => Pattern.apply "Link" [p,q]
  let point := TypeExpr.base "Position"
  let scope := Judgments.Premise.fresh "y" point [
    .assuming ⟨"seen",[x]⟩ [.call ⟨"mark",[link y x]⟩]]
  let some docs := Proofs.decode files | throw "the selected source was lost"
  let separate := Proofs.select {docs with main := docs.main.select ["Separate"]}
  let sites := assembled.origins
  let tests : List (String × Bool) := [
    ("owners",sites.map (·.owner) ==
      ["Owners.Base","Owners.Base","Owners.Later","Owners.Later","Owners.Left","Owners.Right"]),
    ("addresses",sites[4]?.map (·.address) != sites[5]?.map (·.address)),
    ("repeated label",left.name == "Repeat" && right.name == left.name),
    ("ordered source positions",d.rules.map (·.body.label) ==
      ["Start","Under","Before","After","Repeat","Repeat"]),
    ("original head",sites.head?.any (fun loc => loc.inference.conclusion.args ==
      [.apply "Pair" [a,b]])),
    ("replacement",start.conclusion.args == [link b origin]),
    ("earlier declaration",before.context == [("x",point)] &&
      before.conclusion.args == [link origin x]),
    ("hypothesis",under.context == [("x",point)] && under.premises == [scope]),
    ("formation",assembled.typed.formation == [("Position","same")]),
    ("later declaration",after.conclusion.args == [a]),
    ("distinct instances",separate.isNone)]
  let failures := tests.filter (!·.2)
  unless failures.isEmpty do throw s!"failed {failures.map Prod.fst}"
  return tests.length

def verify : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let some docs := reader.packed ⟨[],text⟩ 4096 some | throw "incomplete packed chart"
  if docs.isEmpty then throw "no syntax reading"
  let results ← docs.mapM (fun d => inspect d.2)
  return results.sum

end Mettapedia.Validation.GSLT.DeclarationChoices
