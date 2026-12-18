module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionReader
public import Mettapedia.GSLT.Compilation.Correctness.FormationActionDiagonals

/-!
# Two constructor names becoming one at a guarded equation
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationActions.Identification

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Patterns.Closed
open Transport

open ModuleGrammar (Files)
open Judgments (Declaration Inference)

def constant (label sort : String) : GrammarRule where
  label := label
  category := sort
  params := []
  syntaxPattern := []

def lit (s : String) : Pattern := .apply s []
def pair (op : String) (x y : Pattern) := Pattern.apply op [x,y]

structure Vocabulary where
  sort : String
  index : String
  flag : String
  values : List String
  op : String
  home : String
  active : String
  equal : String
  permit : String
  formation : String
  separate : String
  grant : String
  swap : String

def original : Vocabulary :=
  ⟨"Expr","Index","Flag",["A","B","C"],"Pair","Here","Hot",
    "conv","permit","PairForm","Apart","AnyPermit","Swap"⟩

def receiving : Vocabulary :=
  ⟨"Object","Place","Mode",["Z","W"],"Both","There","On",
    "related","grant","PairAt","Separate","Grant","Exchange"⟩

/-- Two indices keep the order of the declaration. The receiving
theory changes names and independently reorders its rule sites. -/
def file (v : Vocabulary) (reorder reverse : Bool) : Files ModuleGrammar.Proofs.Authored :=
  let ty := TypeExpr.base v.sort
  let fields := [("x",ty),("y",ty)]
  let binary : GrammarRule := {
    label := v.op,category := v.sort,
    params := [.simple "x" ty,.simple "y" ty],syntaxPattern := [] }
  let terms := v.values.map (constant · v.sort) ++
    [constant v.home v.index,constant v.active v.flag,binary]
  let x := Pattern.fvar "x"
  let y := Pattern.fvar "y"
  let p := pair v.op x y
  let swap : Equation := ⟨v.swap,fields,[.relationQuery v.permit [x,y]],p,pair v.op y x,none⟩
  let blocks : List Block :=
    [.types [.plain v.sort,.plain v.index,.plain v.flag],.terms terms [],.equations [swap]]
  let doc : Document :=
    ⟨⟨[],"Pairs",[⟨"Pairs",[],.extend none blocks⟩],some (["Pairs"],[])⟩,[]⟩
  let indices := if reverse then [v.flag,v.index] else [v.index,v.flag]
  let values := if reverse then [v.active,v.home] else [v.home,v.active]
  let eq : Declaration := ⟨v.equal,[ty,ty],indices.map TypeExpr.base,.ordinary⟩
  let permit : Declaration := ⟨v.permit,[ty,ty],[],.ordinary⟩
  let form : Inference := ⟨v.formation,fields,[],⟨v.equal,[p,p] ++ values.map lit⟩⟩
  let distinct : Inference :=
    ⟨v.separate,fields,[.proving .apart ty ty x y],⟨v.permit,[x,y]⟩⟩
  let any : Inference := ⟨v.grant,fields,[],⟨v.permit,[x,y]⟩⟩
  let statements : Judgments.Blocks :=
    ⟨if reorder then [permit,eq] else [eq,permit],[(v.sort,v.equal)],
      if reorder then [any,form,distinct] else [form,distinct,any]⟩
  Files.mk [] ⟨doc,[("Pairs",[⟨2,statements⟩])]⟩

def stage (v : Vocabulary) (reorder reverse : Bool) : Except String Stage := do
  let p ← prepare (file v reorder reverse)
  let some s := Stage.check p | throw "a literal changed in the selected scheme"
  return s

def identify : Plan where
  symbols := {
    sorts := [("Expr","Object"),("Index","Place"),("Flag","Mode")]
    constructors := [("A","Z"),("B","Z"),("C","W"),("Pair","Both"),("Here","There"),("Hot","On")]
    relations := [("conv","related"),("permit","grant")]
    equations := [("PairForm","PairAt"),("Apart","Separate"),("AnyPermit","Grant"),
      ("Swap@0","Exchange@0")] }
  heads := [1,0]
  rules := [1,2,0,3]

def args (v : Vocabulary) (x y : Pattern) :=
  [pair v.op x y,pair v.op y x,lit v.home,lit v.active]

def proof (v : Vocabulary) (p : Program) (x y : Pattern) (guard : String) : Proposal :=
  .apply p.original.length [x,y,lit v.home,lit v.active]
    [byName p guard [x,y],byName p v.formation [x,y],byName p v.formation [y,x]]

end Mettapedia.Validation.GSLT.FormationActions.Identification
