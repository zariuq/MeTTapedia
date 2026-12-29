module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadings
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection
public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSupport
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadings
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSupport

/-!
# Judgment places and the scope of source declarations

Omitted outputs are available to negative questions. A bound underscore
still denotes its value. Indexing the declarations of a file keeps the
spans of every theory, including those refused on selection.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadingControls

open ClauseWords
open Judgments.Decode.Controls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

/-- Infix and prefix spelling use the same binary constructor. A
following explicit instance counts the infix occurrence too. -/
def arrow (x y : Atom) := nodeOf "PRewrite" [x,y]

#guard decodes (LbnfDecode.pattern (arrow (var "x") (var "y")))
  (.apply "~>" [.fvar "x",.fvar "y"])
#guard (LbnfDecode.pattern (binder "x" (arrow (var "x") (var "y")))).toOption ==
  (LbnfDecode.pattern (binder "x" (constant "~>" [var "x",var "y"]))).toOption
#guard (LbnfDecode.pattern (nodeOf "PRewrite" [var "x"])).toOption.isNone

def explicitArrow := nodeOf "PInstance"
  [tokenOf "String" "~>",listOf [base "Term"],arguments [var "x",var "y"]]

def arrowPositions (p : Atom) : Option (List Nat) := do
  let (_,uses) ← ((ParametricDecode.readApplications [] p).run {}).toOption
  return uses.written.map (·.occurrence)

#guard arrowPositions (arrow (var "x") explicitArrow) == some [1]
#guard arrowPositions (constant "~>" [var "x",explicitArrow]) == some [1]
#guard arrowPositions (constant "Other" [var "x",explicitArrow]) == some [0]

def rewriteWords : Vocabulary :=
  {constructors := [⟨"~>","Task",["a","b"],
     [.text "install",.field {key := "a",sort := "Atom"},.field {key := "b",sort := "Atom"}]⟩]}

def readArrow (v : Vocabulary) (sort : String) : List String :=
  let words := ["(","x","~>","y",")"]
  (offered v (chart v [("x","Atom"),("y",sort)] words) words "Task").map Reading.text

#guard readArrow rewriteWords "Atom" == ["\"~>\"(x, y)"]
#guard readArrow rewriteWords "Other" == []
#guard readArrow {} "Atom" == []

def withWord (ops : Words) : Vocabulary :=
  {constructors := ops.map fun op => ⟨op,"Atom",["a"],[.field {key := "a",sort := "Name"}]⟩
   judgments := [⟨"known",1,["Name"],[false],[]⟩, ⟨"seen",1,["Atom"],[false],[]⟩]}

def sharedWord (ops : Words) : Decode String :=
  clause (withWord ops) .inferences [] ["R",":","if","known","(","n",")","then","seen","(","n",")"]

#guard decodes (sharedWord ["Word"]) "R: if known(n) then seen(\"Word\"(n))"
#guard (sharedWord ["Word","Alias"]).toOption.isNone

def language : Vocabulary :=
  {judgments := [⟨"typed",1,["Expr","Expr"],[false,false],[.binary "in"]⟩,
                 ⟨"odd",1,["Expr"],[false],[]⟩]}

def contextual := {language with
  constructors := [⟨"As","Expr",["a","b"],
     [.field {key := "a",sort := "Expr"},.text "as",.field {key := "b",sort := "Expr"}]⟩,
     ⟨"Give","Expr",["x"],[.text "give",.field {key := "x",sort := "Atom"}]⟩,
     ⟨"Tell","Other",["x"],[.text "tell",.field {key := "x",sort := "Atom"}]⟩,
     ⟨"Space","Expr",["x"],[.text "&",.field {key := "x",sort := "Number"}]⟩,
     ⟨"Own","Expr",[],[.text "&",.text "self"]⟩,
     ⟨"Unit","Expr",[],[.text "unit"]⟩]}

def readWord (xs : Words) (known : Types := []) :=
  clause contextual .inferences known (["R",":","odd","("] ++ xs ++ [")"])

#guard decodes (readWord ["as"]) "R: odd(as)"
#guard decodes (readWord ["as","as","unit"]) "R: odd(\"As\"(as, \"Unit\"()))"
#guard decodes (readWord ["unit","as","as"] [("unit","Expr"),("as","Expr")]) "R: odd(\"As\"(unit, as))"
#guard (readWord ["unit","as"]).toOption.isNone
#guard (readWord ["as"] [("as","Other")]).toOption.isNone
#guard (readWord ["give"]).toOption.isNone
#guard (readWord ["give","give"]).toOption.isNone
#guard decodes (readWord ["give","as"]) "R: odd(\"Give\"(as))"
#guard decodes (readWord ["tell"]) "R: odd(tell)"
#guard decodes (readWord ["give"] [("give","Expr")]) "R: odd(give)"
#guard decodes (readWord ["«give»"]) "R: odd(give)"
#guard decodes (readWord ["&","self"]) "R: odd(\"Own\"())"
#guard decodes (readWord ["&","x"]) "R: odd(\"Space\"(x))"
#guard (readWord ["&","x"] [("x","Expr")]).toOption.isNone

def punctuated := {language with
  constructors := [⟨"Comma","Expr",[],[.text ","]⟩]}

#guard decodes (clause punctuated .inferences [] ["R",":","odd","(",",",")"]) "R: odd(\"Comma\"())"
#guard decodes (clause punctuated .inferences [] ["R",":","typed","(",",",",","a",")"])
  "R: typed(\"Comma\"(), a)"
#guard (clause language .inferences [] ["R",":","odd","(",",",")"]).toOption.isNone

def test (premise : Words) (known : Types := []) :=
  clause language .inferences known
    (["Test",".","a",":","Expr","|"] ++ premise ++ ["|-","odd","(","a",")"])

def why := "an output is left out or written _ only after not"

#guard refuses (test ["a","in","_"]) why
#guard refuses (test ["typed","(","a",",","_",")"]) why
#guard refuses (test ["typed","(","a",")"]) why
#guard (test ["not","a","in","_"]).toOption.isSome
#guard (test ["not","typed","(","a",")"]).toOption.isSome
#guard (test ["a","in","_"] [("_","Expr")]).toOption.isSome
#guard (test ["a","in","a"]).toOption.isSome
#guard (test ["odd","(","a",")",",","fresh","x",":","Expr","in","{","odd","(","x",")","}",",",
    "odd","(","a",")"]).toOption.isSome
#guard refuses (clause language .inferences [] ["Test",":","a","in","_"]) why
#guard (clause language .inferences [] ["Test","(","_",":","Expr",")",":","a","in","_"]).toOption.isSome

def basic := nodeOf "MClosed" [ident "Base",nodeOf "MBlocks"
  [nodeOf "BTypes" [listOf [nodeOf "SRow" [ident "Term"]]],listOf []]]

def conflict : Atom :=
  let decl := fun x t => nodeOf "CDeclared" [ident x, base t]
  let head := nodeOf "CDeclares" [ident "R",listOf [decl "t" "Term",decl "x" "Name"]]
  let row := nodeOf "RwPlain" [listOf [head],constant "Lam" [binder "x" (var "t")],constant "Var" [var "x"]]
  nodeOf "MTheory" [ident "NameAndBinder",listOf [],nodeOf "MBlocks"
    [nodeOf "BRewrites" [listOf [row]],listOf []]]

def input := nodeOf "MFile" [listOf [],ident "M",listOf [basic,conflict],
  nodeOf "MChosen" [nodeOf "MPathOne" [ident "Base"]]]

#guard decodes (ContextualInputs.theoryRows input) [basic,conflict]
#guard decodes (ContextualInputs.selectors input) [("Base",0),("NameAndBinder",0)]
#guard decodes ((ParametricAssembly.headers input).map (fun d => d.theories.map Theory.name))
  ["Base","NameAndBinder"]
#guard (LbnfDecode.checkedFields input).toOption.isNone
#guard (TheorySelection.retain input ["Base"]).toOption.isSome
#guard (TheorySelection.retain input ["NameAndBinder"]).toOption.isNone
#guard (ContextualInputs.theoryRows (nodeOf "MOther" [listOf [],ident "M",listOf [basic],listOf []])).toOption.isNone

def typedSlot (x : String) :=
  nodeOf "OPSimple" [nodeOf "IBinder" [ident x,nodeOf "ITName" [ident "Nat"]]]

def dependent := nodeOf "JTelescopeOutputs"
  [ident "indexed",listOf [typedSlot "x"],listOf [typedSlot "y"]]

def grouped := nodeOf "JInputs" [ident "grouped",listOf [
  nodeOf "JSort" [nodeOf "TyMultiArrow" [ident "Nat",base "Nat"]]]]

def profile (raw : Atom) : Option (String × Bool) := do
  let family ← (Variadic.family raw).toOption
  return (family.name,match family with | .fixed _ => true | .indexed _ => false)

#guard profile (nodeOf "JPlain" [dependent]) == some ("indexed",true)
#guard profile (nodeOf "JWritten" [dependent,listOf [
  nodeOf "JPlace" [],nodeOf "JWord" [nodeOf "JEquivalent" []],nodeOf "JPlace" []]]) == some ("indexed",true)
#guard profile (nodeOf "JPlain" [grouped]) == some ("grouped",false)
#guard (profile (nodeOf "JPlain" [nodeOf "JTelescopeOutputs" [ident "bad"]])).isNone

#print axioms ClauseWords.positive_iff

end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadingControls
