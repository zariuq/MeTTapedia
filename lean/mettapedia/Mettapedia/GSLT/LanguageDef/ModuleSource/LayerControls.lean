module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerReading
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerReading
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode

/-!
# Resource declarations beside their ordinary spelling

One action spends a coin. Another has two steps separated by a
judgment. A second layer records the coins visible in the first.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Judgments.Decode.Controls
open LbnfDecode (Decode node list)

def terms (ops : List Atom) := nodeOf "BTerms" [listOf ops]
def fields (ts : List Atom) :=
  listOf (ts.zipIdx.map fun (t,i) => nodeOf "TPSimple" [ident s!"x{i}",t])
def op (label sort : String) (ts : List String) : Atom :=
  nodeOf "TDecl" [ident label,fields (ts.map base),listOf [],ident sort]

def words := terms [
  op "A" "Tree" [], op "B" "Tree" [], op "Two" "Tree" ["Tree","Tree"],
  op "Is" "Tree" ["Name"], op "None" "Coins" [], op "Coin" "Coins" ["Coins"],
  op "Heap" "Coins" ["Coins","Coins"], op "For" "Coins" ["Tree","Coins"],
  op "Now" "Time" [], op "Tick" "Time" ["Time"], op "Note" "Time" ["Coins","Time"]]

def put (label subject held resource result : String) (tolls : List Atom) :=
  nodeOf "BLayer" [ident "Layer",nodeOf "PName" [nodeOf "Identifier" [ident label]],
    nodeOf "RBody" [base result,listOf [nodeOf "RICategory" [base subject],
      nodeOf "RIName" [ident held,base resource]]],listOf tolls]

def paid := put "Paid" "Tree" "R" "Coins" "Account"
def timed := put "Timed" "Account" "T" "Time" "Session"

def rewrite (label : String) (l r : Atom) (ps : List Atom := [])
    (ctx : List (String × String) := []) : Atom :=
  let names := context (ctx.map fun (x,t) => (x,base t))
  if ps.isEmpty then nodeOf "RwNamedCore" [ident label,names,l,r] else
    nodeOf "RwNamedCoreIf" [ident label,names,listOf ps,l,r]

def rule (label : String) (l r : Atom) : Atom :=
  nodeOf "RwPlain" [listOf [nodeOf "CName" [ident label]],l,r]
def rules (rs : List Atom) := nodeOf "BRewrites" [listOf rs]
def step (l r : Atom) := nodeOf "PrStep" [l,r]
def asks (j : String) (p : Atom) := nodeOf "PrNamedQuery" [ident j,arguments [p]]
def charge (p : Atom) := constant "Coin" [p]
def held := var "R"
def toll := rule "Go" (charge held) held
def a := nodeOf "PApp" [ident "A",listOf []]
def b := nodeOf "PApp" [ident "B",listOf []]
def go := rewrite "Go" a b
def both := rewrite "Both" (constant "Two" [var "t",var "u"]) (constant "Two" [var "v",var "w"])
  [step (var "t") (var "v"),asks "good" (var "v"),step (var "u") (var "w")]
  [("t","Tree"),("u","Tree"),("v","Tree"),("w","Tree")]
def test := rewrite "Both" (charge (charge held)) (charge held) [asks "rich" held]

def pair (p : Pattern) (r : String) := Pattern.apply "Paid" [p,.fvar r]
def two (x y : String) := Pattern.apply "Two" [.fvar x,.fvar y]

def priced : List RewriteRule := [
  {name := "Go",typeContext := [("R",.base "Coins")],premises := [],
   left := .apply "Paid" [.apply "A" [],.apply "Coin" [.fvar "R"]],
   right := pair (.apply "B" []) "R"},
  {name := "Both",typeContext := [("t",.base "Tree"),("u",.base "Tree"),("v",.base "Tree"),("w",.base "Tree"),
      ("R",.base "Coins"),("R'",.base "Coins"),("R''",.base "Coins")],
   premises := [.relationQuery "rich" [.fvar "R"],
     .congruence (pair (.fvar "t") "R") (pair (.fvar "v") "R'"),
     .relationQuery "good" [.fvar "v"],
     .congruence (pair (.fvar "u") "R'") (pair (.fvar "w") "R''")],
   left := .apply "Paid" [two "t" "u",.apply "Coin" [.apply "Coin" [.fvar "R"]]],
   right := .apply "Paid" [two "v" "w",.apply "Coin" [.fvar "R''"]]}]

def small := [words,rules [go,both]]
def first := paid [toll,test]

def actions (rows : List Atom) : Decode (List RewriteRule) := do
  return (← language "Tree" (← blocks rows)).rewrites

#guard decodes (actions (small ++ [first])) priced
#guard decodes ((read "Tree" small first).map (·.output.rewrites)) priced

def second := timed [rule "Go" (constant "Tick" [var "T"]) (constant "Note" [held,var "T"])]

def twice : List RewriteRule := [
  {name := "Go",typeContext := [("R",.base "Coins"),("T",.base "Time")],premises := [],
   left := .apply "Timed" [.apply "Paid" [.apply "A" [],.apply "Coin" [.fvar "R"]],.apply "Tick" [.fvar "T"]],
   right := .apply "Timed" [pair (.apply "B" []) "R",.apply "Note" [.fvar "R",.fvar "T"]]}]

def once := [words,rules [go],paid [toll]]
#guard decodes (actions (once ++ [second])) twice
#guard decodes ((do
    let s ← read "Tree" (← blocks once) second
    return s.output.rewrites : Decode _)) twice

def refused (before : List Atom) (layer : Atom) := (Layers.apply before layer).toOption.isNone

-- A named path could otherwise observe steps before the charge was added.
def visits (tag name sort : String) (params : List String := []) :=
  let places := listOf [nodeOf "JSort" [base sort]]
  let vars := if params.isEmpty then [] else [listOf (params.map ident)]
  nodeOf "BJudgments" [listOf [nodeOf "JPlain"
    [nodeOf tag ([ident name] ++ vars ++ [places,places])]]]

#guard refused (small ++ [visits "JPath" "visit" "Tree"]) first
#guard refused (small ++ [visits "JPathPoly" "visit" "S" ["S"]]) first
#guard refused (small ++ [visits "JStepPoly" "move" "S" ["S"]]) first
#guard !refused (small ++ [visits "JPath" "visit" "Coins"]) first
#guard !hasStep "Tree" (visits "JPathPoly" "Tree" "Coins" ["Tree"])

#guard refused small (paid [toll,toll])
#guard refused small (paid [rule "Missing" held held])
#guard refused small (paid [rule "Go" (constant "Unknown" [held]) held])
#guard refused small (paid [rule "Go" (constant "Heap" [held]) held])
#guard refused small (paid [rule "Go" (charge (constant "None" [])) held])
#guard refused small (paid [rule "Go" held (constant "Heap" [held,held])])
#guard refused small (paid [rule "Both" (constant "For" [var "v",held]) held])
#guard refused small (paid [rewrite "Go" held held [step a b]])
#guard refused small (paid [rewrite "Both" held held [asks "good" (var "v")]])
#guard refused small (put "Is" "Tree" "R" "Coins" "Account" [])
#guard refused small (put "Paid" "Tree" "R" "Unknown" "Account" [])
#guard refused (small ++ [terms [op "Bad" "Tree" ["Unknown"]]])
  (put "Paid" "Tree" "R" "Unknown" "Account" [])
#guard refused (small ++ [rules [rewrite "Path" a b [nodeOf "PrPath" [a,b]]]]) first
#guard refused (small ++ [rules [rewrite "Each" a b
    [nodeOf "PrForAll" [ident "ts",ident "t",step (var "t") b]]]]) first
#guard refused (small ++ [rules [rewrite "Again" a (var "R'")]]) first
#guard refused (small ++ [rules [rewrite "Spend" (charge (var "r")) (var "r")]]) first
#guard refused (small ++ [rules [rewrite "Any" (var "x") (var "x")]]) first

def anyTree := rewrite "Any" (var "x") (var "x") [] [("x","Tree")]
#guard !(refused (small ++ [rules [anyTree]]) first)
#guard (read "Tree" (small ++ [rules [anyTree]]) first).toOption.isSome
def turn := rewrite "Turn" (constant "Is" [var "n"]) b [] [("n","Name")]
#guard refused (small ++ [rules [turn]]) (paid [rule "Turn" (constant "For" [var "n",held]) held])
#guard refused (small ++ [rules [turn]]) (paid [rewrite "Turn" held held [] [("n","Tree")]])

def carrier := terms [nodeOf "TDeclMod" [ident "Par",
  fields [nodeOf "TyColl" [ident "HashBag",base "Tree"]],listOf [],ident "Tree",
  listOf [nodeOf "MWord" [ident "flatten"]]]]
def beside (x : String) := nodeOf "PBagRest" [listOf [nodeOf "EElem" [var x]],ident "others"]
def among := rewrite "Among" (beside "s") (beside "t") [step (var "s") (var "t")]
def bag := [words,carrier,rules [go,among]]
def inBag (x : String) := Pattern.apply "Par" [.collection .hashBag [.apply x []] (some "rest")]
def passing : List RewriteRule := [
  {name := "Go",typeContext := [("R",.base "Coins")],premises := [],
   left := .apply "Paid" [inBag "A",.apply "Coin" [.fvar "R"]],
   right := pair (inBag "B") "R"}]

#guard decodes (actions (bag ++ [paid [toll]])) passing
#guard decodes ((read "Tree" bag (paid [toll])).map (·.output.rewrites)) passing
#guard decodes ((actions (bag ++ [paid [rule "Among" (charge held) held]])).map (·.map RewriteRule.name))
    ["Go","Among"]

def fold := nodeOf "BEquations" [listOf [
  nodeOf "EqNamedCore" [ident "Fold",context [("x",base "Tree")],
    constant "Two" [var "x",var "x"],var "x"]]]
def all := rules [rewrite "All" (beside "s") (constant "Two" [var "s",var "others"])]
#guard decodes ((actions (bag ++ [fold,paid [toll]])).map (·.map RewriteRule.name)) ["Go","Among"]
#guard decodes ((actions (bag ++ [all,paid [toll]])).map (·.map RewriteRule.name)) ["Go","Among","All"]

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers.Controls
