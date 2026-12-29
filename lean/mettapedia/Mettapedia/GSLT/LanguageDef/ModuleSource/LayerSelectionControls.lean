module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerControls
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection

/-!
# Inheritance before charging

A layer changes the inherited actions. The selected owner must lose the
original instance as a free source of steps. Reusing the same lexical
base twice still introduces one occurrence of each action.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Judgments.Decode.Controls
open LbnfDecode (Decode node list)

def name (x : String) := nodeOf "MPathOne" [ident x]
def ref (x : String) := nodeOf "MRef" [name x]
def use (x : String) := nodeOf "MApply" [name x,listOf []]
def closed (x : String) (body : Atom) := nodeOf "MClosed" [ident x,body]
def more (x : String) (parent part : Atom) := closed x (nodeOf "MExtend" [parent,part,listOf []])
def baseDecl := closed "Basic" (nodeOf "MBlocks" [words,listOf [rules [go]]])
def charged := more "Charged" (ref "Basic") (paid [toll])
def timedDecl := more "Measured" (ref "Charged") second
def shared := nodeOf "MLet" [ident "x",use "Basic",nodeOf "MJoin" [ref "x",ref "x"]]
def copies := nodeOf "MJoin" [use "Basic",use "Basic"]
def wrong := more "Wrong" copies (paid [toll])
def aliasDecl := more "Aliased" shared (paid [toll])
def mixed := closed "Mixed" (nodeOf "MLet" [ident "x",use "Basic",nodeOf "MJoin"
  [ref "x",nodeOf "MExtend" [ref "x",paid [toll],listOf []]]])
def inside := closed "Inside" (nodeOf "MLet" [ident "x",use "Basic",
  nodeOf "MExtend" [ref "x",paid [toll],listOf []]])
def sharedPrice := closed "Shared" (nodeOf "MLet" [ident "x",
  nodeOf "MExtend" [use "Basic",paid [toll],listOf []],nodeOf "MJoin" [ref "x",ref "x"]])

def file := nodeOf "MFile" [listOf [],ident "M",listOf
  [baseDecl,charged,timedDecl,aliasDecl,wrong,mixed,inside,sharedPrice],nodeOf "MChosen" [name "Measured"]]

def chosen (pick : String) : Decode (List RewriteRule) := do
  let root ← TheorySelection.retain file [pick]
  let (_,_,rows,_,_) ← LbnfDecode.checkedFields root
  let some item := (← list rows).getLast? | throw "no declaration"
  let (t,bs) ← ParametricAssembly.theory item
  let .extend none [] := t.body | throw "the uncharged actions are still inherited"
  return (← language pick bs).rewrites

#guard decodes (chosen "Charged") (priced.take 1)
#guard decodes (chosen "Measured") twice
#guard decodes (chosen "Aliased") (priced.take 1)
#guard decodes (chosen "Inside") (priced.take 1)
#guard decodes (chosen "Shared") (priced.take 1)
#guard (chosen "Wrong").toOption.isNone
#guard match chosen "Mixed" with
  | .error msg => msg == "two meanings of the same rewrite Go in a join"
  | .ok _ => false
#guard decodes ((chosen "Basic").map (·.map RewriteRule.name)) ["Go"]

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers.Controls
