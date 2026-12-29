module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.WrittenConditions
public meta import Mettapedia.GSLT.Compilation.Correctness.ContextualSources
public meta import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DenialHeaders
public meta import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InferenceBindings
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementDeclarations

/-!
# Negative calls, comparisons and rests in selected declarations

The examples start from labeled grammar productions or from the
corresponding selected rows. They distinguish output omission from
input omission and a known rest from an unbound one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionControls

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Judgments.Decode.Controls
open IndCompiler.Contextual
open DependentJudgments
open LbnfDecode (Decode)
open JudgmentTelescopes (Header Rule)
open Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations (Argument)

def typed (v : String) : Atom := nodeOf "JSort" [base v]

def declaration : Atom :=
  nodeOf "JWritten" [nodeOf "JOutputs" [ident "listed",listOf [typed "Name"],listOf [typed "Kind"]],
    listOf [nodeOf "JPlace" [],nodeOf "JWord" [nodeOf "JMember" []],nodeOf "JPlace" []]]

#guard decodes (Judgments.Decode.declaration declaration)
  ⟨"listed",[.base "Name"],[.base "Kind"],.ordinary⟩

def absence (word : String) : Atom :=
  nodeOf "JPAbsent" [ident word,judgment "listed" [var "n"]]

#guard decodes (Judgments.Decode.premise (absence "not")) (.call ⟨"not:listed",[.fvar "n"]⟩)
#guard (Judgments.Decode.premise (absence "no")).toOption.isNone

def signed (word : String) (lhs rhs : String) : Atom :=
  nodeOf "JPAbsent" [ident word,nodeOf "JSigned" [nodeOf "JBinary" [var lhs,nodeOf "JMember" [],var rhs]]]

def readSigned (lhs rhs : String) :=
  Judgments.Notation.lower [(.binary "∈",ident "listed")] (signed "not" lhs rhs) >>= Judgments.Decode.premise

#guard decodes (readSigned "n" "_") (.call ⟨"not:listed",[.fvar "n"]⟩)
#guard (readSigned "_" "n").toOption.isNone

#guard decodes (Movements.premise (nodeOf "PrAbsent" [ident "not",ident "listed",arguments [var "n"]]))
  (.call ⟨"not:listed",[.fvar "n"]⟩)
#guard decodes (Movements.premise (nodeOf "PrEquation" [base "Name",var "n",var "m"]))
  (.proving (.holds .equation) [] (some (.base "Name",.base "Name")) (.fvar "n") (.fvar "m"))
#guard decodes (Movements.premise (nodeOf "PrApart" [base "Name",var "n",var "m"]))
  (.proving .apart [] (some (.base "Name",.base "Name")) (.fvar "n") (.fvar "m"))

def field (x : String) : Argument := ⟨x,[],.name "Name"⟩

def listed : Header := ⟨"listed",[field "x"],[field "y"],.ordinary,none,false⟩
def free : Header := ⟨"free",[field "x"],[],.ordinary,none,false⟩

def deny (name x : String) := Judgments.Premise.call ⟨"not:" ++ name,[.fvar x]⟩

def inferred (premises : List Judgments.Premise) : Rule :=
  ⟨"default",[field "x",field "m"],premises,⟨"free",[.fvar "x"]⟩,none,[]⟩

def page (row : Rule) : MovementTelescopes.Selection where
  target := ["Names"]
  parts := [.objects (.types [.plain "Name"]),.judgments [listed,free]]
  sites := [⟨⟨[],0,"Names",1,0,0⟩,.inference row,1⟩]
  distinct := by simp

def accepted (row : Rule) (providers : List Service := []) : Decode Bool := do
  let src ← withDenials (page row)
  let program ← IndCompiler.Contextual.compile src providers Motion.infer
  return program.validLayout

#guard decodes (accepted (inferred [deny "listed" "x"])) true
#guard decodes (accepted (inferred [deny "free" "x"])) false
#guard (accepted (inferred [deny "missing" "x"])).toOption.isNone
#guard decodes (accepted (inferred [deny "listed" "m"])) false
#guard (accepted (inferred [.call ⟨"not:listed",[]⟩])).toOption.isNone
#guard (accepted (inferred [.call ⟨"not:listed",[.fvar "x",.fvar "m"]⟩])).toOption.isNone

-- A table can answer the positive question. It cannot supply the denial.
#guard decodes (accepted (inferred [deny "listed" "x"])
  [⟨"listed",.table [.const `Name,.const `Name] []⟩]) true
#guard decodes (accepted (inferred [deny "listed" "x"])
  [⟨"not:listed",.table [.const `Name] []⟩]) false

def compare : Judgments.Premise :=
  .proving (.holds .equation) (.base "Name") (.base "Name") (.fvar "m") (.fvar "x")

#guard decodes (accepted (inferred [compare,deny "listed" "m"])) true
#guard decodes (accepted (inferred [deny "listed" "m",compare])) false

def body := Judgments.Premise.assuming ⟨"listed",[.fvar "m",.fvar "x"]⟩ [deny "listed" "x"]

#guard decodes (accepted (inferred [body])) false
#guard decodes (accepted (inferred [.fresh "m" (.base "Name") [deny "listed" "m"]])) true

def mode : InferenceBindings.Vocabulary := ⟨[listed,free],["Bag"]⟩
def withRest : Pattern := .apply "Bag" [.collection .hashBag [.fvar "x"] (some "m")]
def result (input output : Pattern) (ps : List Judgments.Premise := []) :=
  InferenceBindings.check mode {inferred ps with conclusion := ⟨"listed",[input,output]⟩}

#guard (result (.fvar "x") withRest).toOption.isNone
#guard (result (.fvar "x") (.apply "Bag" [.fvar "m"])).toOption.isNone
#guard (result withRest (.apply "Bag" [.fvar "m"])).toOption.isSome
#guard (result (.fvar "x") withRest [.call ⟨"listed",[.fvar "x",withRest]⟩]).toOption.isSome
#guard (result withRest (.fvar "x")
  [.proving .apart (.base "Name") (.base "Name") withRest (.fvar "x")]).toOption.isSome
#guard (result (.fvar "x") (.fvar "x")
  [.proving .apart (.base "Name") (.base "Name") withRest (.fvar "x")]).toOption.isNone
#guard (result withRest (.fvar "x")
  [.proving (.holds .equation) (.base "Name") (.base "Name") withRest (.fvar "x")]).toOption.isNone

/- A step inside a premise may be the only mention of a collection
in the whole page. Its element type comes from either endpoint. -/
def bare (x y : Pattern) (ends : Option (TypeExpr × TypeExpr) := none) : Decode Bool := do
  let e ← assemble [.objects (.types [.plain "T",.plain "U"]), .objects (.terms [
    {label := "NewU",category := "U",params := [],syntaxPattern := [.terminal "newu"]}])] [.hashBag]
  let some ds := signature e [] | throw "bad signature"
  let some p := parameters e [] | throw "bad context"
  let s : Motion.Scope p.size := ⟨p.context,p.names,p.sorts,fun _ => 0⟩
  let guess : Motion.Suggestions := Motion.synthesize e (Motion.allowance e)
  return (Motion.below e ds guess (.holds .step) ends x y [] s).isSome

def nilBag := Pattern.collection .hashBag [] none
def oneBag := Pattern.collection .hashBag [.apply "NewU" []] none
def bagType := TypeExpr.collection .hashBag (.base "U")

#guard decodes (bare nilBag oneBag) true
#guard decodes (bare oneBag nilBag) true
#guard decodes (bare nilBag nilBag) false
#guard decodes (bare nilBag nilBag (some (bagType,bagType))) true
#guard decodes (bare nilBag oneBag (some (.base "U",bagType))) false
#guard decodes (bare (.collection .hashBag [] (some "missing")) oneBag) false

/-- A constructor introduces a result category even when its
declaration shares a block with uses of that category. -/
def introducing : MovementTelescopes.Selection where
  target := ["NewType"]
  parts := [.objects (.types [.plain "T"]), .objects (.terms [
    {label := "Bad", category := "T", params := [.simple "x" (.base "Misspelled")], syntaxPattern := []},
    {label := "First", category := "U", params := [], syntaxPattern := []}])]
  sites := []
  distinct := by simp

#guard (Motion.resultSorts introducing).map (·.name) == ["U"]

/-- A repeated tail has one type in the context of a sort parameter.
If both bags are empty, this evidence for its element type is absent. -/
def parameterized (elements : List Pattern) : ParametricDeclarations.Written ParametricDecode.Rule :=
  ⟨["Item"],by simp,
    {label := "Rest", context := [("x",.param ⟨"Item",by simp⟩)], hypotheses := [],
     goal := .equation (.collection .hashBag elements (some "tail"))
                       (.collection .hashBag [] (some "tail"))}⟩

def inferredTail (xs : List Pattern) := ParametricRemainders.extend ⟨[],{}⟩ (parameterized xs)

#guard match inferredTail [.fvar "x"] with
  | .ok s => match s.body.context with
    | [("x",.param x),("tail",.collection .hashBag (.param t))] => x.val == t.val
    | _ => false
  | .error _ => false
#guard (inferredTail []).toOption.isNone

/- The two arguments of a family application survive together.
All the obvious candidate names for its local reference already occur
in the declaration, including one in a type position. -/
def familyCondition : Decode Bool := do
  let t := InductiveSyntax.Term.name "Nat"
  let both := (InductiveSyntax.Term.name "Two").app t |>.app t
  let test : ParametricDecode.Hypothesis LocalSortReferences.Annotation :=
    .proving (.holds .equation) [] (some (.inr both,.inr both)) (.fvar "x") (.fvar "y")
  let ps := [ParametricDecode.Hypothesis.fresh "z" (.inl (.base "sort__")) [test]]
  let (entries,items) ← LocalSortReferences.prepare ["sort","sort_"] ps
  let [.fresh _ (.base "sort__") [.proving _ [] (some (.base a,.base b)) _ _]] := items
    | throw "lost an annotation"
  return decide (entries.map Prod.fst).Nodup && !(entries.map Prod.fst).any ["sort","sort_","sort__"].contains &&
    entries.lookup a == some both && entries.lookup b == some both

#guard decodes familyCondition true
#guard (LocalSortReferences.refer [] (.inr (.name "missing"))).toOption.isNone

end Mettapedia.GSLT.Compilation.Correctness.ConditionControls
