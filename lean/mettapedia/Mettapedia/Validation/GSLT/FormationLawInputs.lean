module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawLayouts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Mettapedia.GSLT.Compilation.Correctness.FormationLawLayouts

/-!
# Multiple checked readings and fresh index binders
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationLaws.Inputs

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Commands
open ModuleGrammar

/- At each law a vector can stay structural or both endpoints can
use the same named carrier. Only the carrier readings are marked. -/
Module Multiple {
  Theory Syntax() {
    Types { A; Index; }
    Terms {
      First . |- "first" : A;
      Red . items:Vec(A) |- "[" items sep(",") "]" : A ![bare];
      Blue . items:Vec(A) |- "(" items sep(",") ")" : A ![bare];
      Here . |- "here" : Index;
    }
    Equations {
      Grow . |- ["First"] = ["First","First"];
      Trim . |- ["First","First","First"] = ["First"];
    }
  }
  theory Syntax()
}

Module Occupied {
  Theory Syntax() {
    Types { A; Index; }
    Terms {
      Pair . u:A, v:A |- "pair" u v : A;
      Here . |- "here" : Index;
    }
    Equations {
      Swap . index0:A, index0_:A |- "Pair"(index0,index0_) = "Pair"(index0_,index0);
    }
  }
  theory Syntax()
}

def declaration (is : List TypeExpr) : Judgments.Declaration :=
  ⟨"conv",[.base "A",.base "A"],is,.ordinary⟩

def inputs (m : ModuleData) (ds : List Judgments.Declaration) : Files Proofs.Authored :=
  let b : Judgments.Blocks := {declarations := ds,formation := [("A","conv")]}
  Files.mk [] (Owned.Source.mk ⟨m,[]⟩ [("Syntax",[⟨2,b⟩])])

def multi := inputs Multiple.module [declaration [.base "Index"]]

def matrix : Except String Bool := do
  let p ← prepare multi
  let positions := p.conversions.map (·.position)
  let heads := p.conversions.map fun r => (r.rule.left,r.rule.right)
  return p.rows.length == 6 && positions == [0,0,1,1] &&
    heads.eraseDups.length == 4 &&
    heads.all (fun (x,y) => ResolvedCollections.carrierHead x == ResolvedCollections.carrierHead y) &&
    (language p.rows).equations.map (·.name) == p.input.family.signature.equations.map (·.name) &&
    p.signature.rules.length == 6

def occupied := inputs Occupied.module [declaration [.base "Index",.base "Index"]]

def binders : Except String Bool := do
  let p ← prepare occupied
  let [r] := p.conversions | throw "lost swap"
  return r.indices == [("index0__",.base "Index"),("index1",.base "Index")] &&
    r.inference.conclusion.args.drop 2 == [.fvar "index0__",.fvar "index1"]

#guard matrix.toOption == some true
#guard binders.toOption == some true
#guard !(prepare (inputs Occupied.module [declaration []])).isOk
#guard !(prepare (inputs Occupied.module [])).isOk
#guard !(prepare (inputs Occupied.module [declaration [.base "Index"],
  declaration [.base "Index"]])).isOk

end Mettapedia.Validation.GSLT.FormationLaws.Inputs
