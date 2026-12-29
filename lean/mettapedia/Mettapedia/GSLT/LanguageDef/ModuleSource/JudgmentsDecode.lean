module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Judgment and inference rows from a grammar-driven parse

The `.module` grammar's `Judgments` and `Inferences` blocks (`BJudgments`, `BInferences`) parse to
labelled syntax trees, as every block does. These decoders read such trees as the rows of
`Judgments`, reading types, typed contexts and patterns with `LbnfDecode`'s decoders, so a row's
patterns keep their authored names as every other row's do.

* `declaration`: `JInputs` (`j(A, B);`), `JOutputs` (`j(A) -> (B);`), `JStep` (`j(A) ~> (B);`),
  `JPath` (`j(A) ~>* (B);`), `JEquation` (`j(A) == (B);`).
* `call`: `JApply` (`j(p, …)`). The block reader expands local infix forms and the
  combined binder and assumption through `Judgments.Notation` first.
* `premise`: `JPCall`, `JPAbsent` (`not j(a)`), `JPFresh` (`fresh x:A in {…}`) and `JPWith` (`with j(…) in {…}`), whose
  first word the grammar reads as an identifier, so the decoder checks its spelling; `JPEquation`
  (`[A] l == r`), `JPStep` (`[A] l ~> r`), `JPStepBetween` (`[A, B] l ~> r`), `JPPath`
  (`[A] l ~>* r`), `JPPathBetween` (`[A, B] l ~>* r`).
* `inference`: `IConclusion` (no premises) and `IConditional`.
* `judgmentsBlock`, `inferencesBlock`: the rows of a `BJudgments` or `BInferences` node.

The application of a formal, `?b[x]` (`PApplyFormal`), retains the formal and the
ordered argument spine under `Pattern.evalHead`, including under binders.

Controls (`Controls`): trees built as the grammar's productions build them, for each production a
positive case (its row) and negative cases (a wrong keyword, a production of another block).
The premise decoder descends structurally through both binders and local hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Decode

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token typeExpr pattern bindings Child subterms elements)

/-- The sorts of a declaration's places. -/
def sorts (atom : Atom) : Decode (List TypeExpr) := do
  (← list atom).mapM fun field => do typeExpr (← Notation.argumentType field)

/-- **A judgment declaration.** -/
def declaration (atom : Atom) : Decode Declaration := do
  match ← node (← Notation.signature atom) with
  | ("JInputs", [name, inputs]) => pure ⟨← token name, ← sorts inputs, [], .ordinary⟩
  | ("JOutputs", [name, inputs, outputs]) =>
      pure ⟨← token name, ← sorts inputs, ← sorts outputs, .ordinary⟩
  | ("JStep", [name, inputs, outputs]) =>
      pure ⟨← token name, ← sorts inputs, ← sorts outputs, .step⟩
  | ("JPath", [name, inputs, outputs]) =>
      pure ⟨← token name, ← sorts inputs, ← sorts outputs, .path⟩
  | ("JEquation", [name, inputs, outputs]) =>
      pure ⟨← token name, ← sorts inputs, ← sorts outputs, .equation⟩
  | (label, _) => throw s!"unexpected judgment declaration {label}"

/-- **A call of a judgment.** -/
def call (atom : Atom) : Decode Call := do
  match ← node atom with
  | ("JApply", [name, arguments]) => pure ⟨← token name, ← pattern.callArguments arguments⟩
  | (label, _) => throw s!"unexpected judgment call {label}"

/-- **A premise of an inference.** -/
def premise (atom : Atom) : Decode Premise := do
  match ← subterms atom with
  | ("JPCall", [judgment]) => pure (.call (← call judgment))
  | ("JPAbsent", [word, judgment]) =>
      pure (.call (← Notation.absence word (← call judgment)))
  | ("JPFresh", [keyword, name, sort, body]) =>
      let word ← token keyword
      unless word == "fresh" do throw s!"a binder premise begins with fresh, found {word}"
      pure (.fresh (← token name) (← typeExpr sort) (← (← elements body).mapM (fun (item : Child body) => premise item)))
  | ("JPWith", [keyword, fact, body]) =>
      let word ← token keyword
      unless word == "with" do throw s!"an assumption premise begins with with, found {word}"
      pure (.assuming (← call fact) (← (← elements body).mapM (fun (item : Child body) => premise item)))
  | ("JPEquation", [sort, left, right]) =>
      let sort ← typeExpr sort
      pure (.proving (.holds .equation) sort sort (← pattern left) (← pattern right))
  | ("JPApart", [sort, left, right]) =>
      let sort ← typeExpr sort
      pure (.proving .apart sort sort (← pattern left) (← pattern right))
  | ("JPStep", [sort, left, right]) =>
      let sort ← typeExpr sort
      pure (.proving (.holds .step) sort sort (← pattern left) (← pattern right))
  | ("JPStepBetween", [input, output, left, right]) =>
      pure (.proving (.holds .step) (← typeExpr input) (← typeExpr output) (← pattern left)
        (← pattern right))
  | ("JPPath", [sort, left, right]) =>
      let sort ← typeExpr sort
      pure (.proving .path sort sort (← pattern left) (← pattern right))
  | ("JPPathBetween", [input, output, left, right]) =>
      pure (.proving .path (← typeExpr input) (← typeExpr output) (← pattern left)
        (← pattern right))
  | (label, _) => throw s!"unexpected judgment premise {label}"
termination_by sizeOf atom

/-- **An inference.** -/
def inference (atom : Atom) : Decode Inference := do
  match ← node atom with
  | ("IConclusion", [name, context, conclusion]) =>
      pure ⟨← token name, ← bindings context, [], ← call conclusion⟩
  | ("IConditional", [name, context, premises, conclusion]) =>
      pure ⟨← token name, ← bindings context, ← (← list premises).mapM premise,
        ← call conclusion⟩
  | (label, _) => throw s!"unexpected inference {label}"

/-- The rows of a `Judgments` block. -/
def judgmentsBlock (atom : Atom) : Decode (List Declaration) := do
  match ← node atom with
  | ("BJudgments", [rows]) => (← list rows).mapM declaration
  | (label, _) => throw s!"expected a Judgments block, found {label}"

/-- The rows of an `Inferences` block. -/
def inferencesBlock (atom : Atom) : Decode (List Inference) := do
  match ← node atom with
  | ("BInferences", [rows]) => (← Notation.inferences rows).mapM inference
  | (label, _) => throw s!"expected an Inferences block, found {label}"

/-- Replace only the children. The original source span, production
label and syntactic category all stay with their node. -/
def setItems (tree : Atom) (xs : List Atom) : Decode Atom :=
  match tree with
  | .expression [.symbol "LbnfAstNodeV1", sort, label, span, _] =>
    return .expression [.symbol "LbnfAstNodeV1",sort,label,span,LbnfDecode.packItems xs]
  | .expression [.symbol "LbnfAstListV1", sort, span, _] =>
    return .expression [.symbol "LbnfAstListV1",sort,span,LbnfDecode.packItems xs]
  | _ => throw "expected a production or a list"

def splitBlocks (blocks : List Atom) : Decode (Blocks × List Atom) := do
  let mut data : Blocks := {}
  let mut syntaxBlocks := #[]
  for block in blocks do
    let (label, fields) ← node block
    match label with
    | "BJudgments" =>
      data := {data with declarations := data.declarations ++ (← judgmentsBlock block)}
    | "BInferences" =>
      let checked ← inferencesBlock block
      data := {data with inferences := data.inferences ++ checked}
    | "BFormation" =>
      let [args] := fields | throw "malformed Formation block"
      for item in ← list args do
        let ("FConversion",[sort,relation]) ← node item | throw "malformed Formation field"
        data := {data with formation := data.formation ++ [(← token sort, ← token relation)]}
    | _ => syntaxBlocks := syntaxBlocks.push block
  return (data, syntaxBlocks.toList)

/-- Keep proof declarations indexed by their introducing theory. Send
the language component to the normal module elaborator. -/
def splitTheory (tree : Atom) : Decode ((String × Blocks) × Atom) := do
  let ("MTheory", [name, params, content]) ← node tree | throw "expected theory"
  let n ← token name
  let parts := match ← node content with
    | ("MExtend", [base, first, rest]) => some (some base, first, rest)
    | ("MBlocks", [first, rest]) => some (none, first, rest)
    | _ => none
  let some (parent, first, rest) := parts | return ((n,{}),tree)
  let (proof, terms) ← splitBlocks (first :: (← list rest))
  let body ← match parent, terms with
    | some base, [] => pure base
    | none, [] => throw "a theory of judgments needs a language"
    | some base, t :: ts => setItems content [base,t,← setItems rest ts]
    | none, t :: ts => setItems content [t,← setItems rest ts]
  return ((n,proof),← setItems tree [name,params,body])

/-- Split the declaration and proof parts of a document, including all
its local strategy declarations. Each theory occurrence keeps its own
evidence in source order. -/
def annotated (tree : Atom) : Decode (Document × List (String × Blocks)) := do
  let (label, im :: name :: theories :: suffix) ← node tree | throw "expected module"
  unless label == "MFile" || label == "MFileAttached" do throw "expected module"
  let results ← (← list (← DefinitionSyntax.theories theories)).mapM splitTheory
  let language ← setItems theories (results.map Prod.snd)
  let plain ← setItems tree (im :: name :: language :: suffix)
  return (← LbnfDecode.decodeDocument plain, results.map Prod.fst)

/-- Projection for a strategy-free module. -/
def document (tree : Atom) : Decode (Module × List (String × Blocks)) := do
  let ("MFile",_) ← node tree | throw "expected module"
  let (d,bs) ← annotated tree
  return (d.presentation,bs)

/-! ## Controls -/

namespace Controls

/-- The labelled tree's list of children, `(LCons a rest)` ending in `LNil`. -/
def chain : List Atom → Atom :=
  List.foldr (fun a rest => .expression [.symbol "LCons", a, rest]) (.symbol "LNil")

/-- Scalar text. -/
def text (s : String) : Atom :=
  s.toList.foldr (fun c rest =>
    .expression [.symbol "bnf-v1:text-cons", .grounded (.int c.toNat), rest])
    (.symbol "bnf-v1:text-nil")

/-- A token of a category. -/
def tokenOf (category value : String) : Atom :=
  .expression [.symbol "LbnfAstTokenV1", .grounded (.string category), .symbol "LNil", text value,
    .symbol "LNil", .symbol "LNil", .symbol "LNil"]

/-- An identifier. -/
def ident (s : String) : Atom := tokenOf "Ident" s

/-- A node of a production. -/
def nodeOf (label : String) (children : List Atom) : Atom :=
  .expression [.symbol "LbnfAstNodeV1", .symbol "LNil", .grounded (.string label), .symbol "LNil",
    chain children]

/-- A list node. -/
def listOf (items : List Atom) : Atom :=
  .expression [.symbol "LbnfAstListV1", .symbol "LNil", .symbol "LNil", chain items]

/-- `A`, a base sort. -/
def base (s : String) : Atom := nodeOf "TyBase" [ident s]

/-- `x`, a variable. -/
def var (x : String) : Atom := nodeOf "PVar" [ident x]

/-- Call arguments. -/
def arguments (ps : List Atom) : Atom := listOf (ps.map fun p => nodeOf "CArg" [p])

/-- `"c"(p, …)`. -/
def constant (c : String) (ps : List Atom) : Atom :=
  nodeOf "PCall" [tokenOf "String" c, arguments ps]

/-- `?b[p, …]`. -/
def applyFormal (b : String) (ps : List Atom) : Atom :=
  nodeOf "PApplyFormal" [ident b, arguments ps]

/-- `^x.p`. -/
def binder (x : String) (body : Atom) : Atom := nodeOf "PBinder" [ident x, body]

/-- `j(p, …)`. -/
def judgment (j : String) (ps : List Atom) : Atom := nodeOf "JApply" [ident j, arguments ps]

/-- A typed context. -/
def context (entries : List (String × Atom)) : Atom :=
  listOf (entries.map fun e => nodeOf "CBinding" [ident e.1, e.2])

/-- The decoder's result is the expected row. -/
def decodes {α : Type} [DecidableEq α] (r : Decode α) (expected : α) : Bool :=
  match r with
  | .ok v => decide (v = expected)
  | .error _ => false

/-- The decoder refuses with the expected message. -/
def refuses {α : Type} (r : Decode α) (message : String) : Bool :=
  match r with
  | .ok _ => false
  | .error m => m == message

/-! ### Declarations -/

/-- `eq(Expr, Expr, Expr);` -/
def eqTree : Atom := nodeOf "JInputs" [ident "eq", listOf [base "Expr", base "Expr", base "Expr"]]

/-- `typing(Expr) -> (Expr);` -/
def typingTree : Atom :=
  nodeOf "JOutputs" [ident "typing", listOf [base "Expr"], listOf [base "Expr"]]

def eqDeclaration : Declaration := ⟨"eq", [.base "Expr", .base "Expr", .base "Expr"], [], .ordinary⟩

#guard decodes (declaration eqTree) eqDeclaration
#guard decodes (declaration typingTree) ⟨"typing", [.base "Expr"], [.base "Expr"], .ordinary⟩
-- `typing(Expr) -> (Expr);` is not `typing(Expr, Expr);`: the places are the same, the inputs not.
#guard !decodes (declaration typingTree) ⟨"typing", [.base "Expr", .base "Expr"], [], .ordinary⟩
#guard decodes (declaration (nodeOf "JStep" [ident "step", listOf [base "A"], listOf [base "B"]]))
  ⟨"step", [.base "A"], [.base "B"], .step⟩
#guard decodes (declaration (nodeOf "JPath" [ident "visit", listOf [base "A"], listOf [base "B"]]))
  ⟨"visit", [.base "A"], [.base "B"], .path⟩
#guard !decodes (declaration (nodeOf "JPath" [ident "visit", listOf [base "A"], listOf [base "B"]]))
  ⟨"visit", [.base "A"], [.base "B"], .step⟩
#guard decodes
    (declaration (nodeOf "JEquation" [ident "conv", listOf [base "A"], listOf [base "A"]]))
  ⟨"conv", [.base "A"], [.base "A"], .equation⟩
-- A call is no declaration.
#guard refuses (declaration (judgment "eq" [var "x"])) "unexpected judgment declaration JApply"

/-! ### Premises -/

/-- `fresh x:Expr in {with lookup(x, A) in {eq(x, x, A)}}`. -/
def binderTree (keyword assumption : String) : Atom :=
  nodeOf "JPFresh" [ident keyword, ident "x", base "Expr", listOf [
    nodeOf "JPWith" [ident assumption, judgment "lookup" [var "x", var "A"],
      listOf [nodeOf "JPCall" [judgment "eq" [var "x", var "x", var "A"]]]]]]

#guard decodes (premise (binderTree "fresh" "with")) Judgments.Controls.binderPremise
-- The binder premise's first word is `fresh`, the assumption's `with`.
#guard refuses (premise (binderTree "frsh" "with")) "a binder premise begins with fresh, found frsh"
#guard refuses (premise (binderTree "fresh" "wth"))
  "an assumption premise begins with with, found wth"
-- `[Expr] a == b`, `[Expr] a ~> b`, `[Expr, Level] a ~> b`.
#guard decodes (premise (nodeOf "JPEquation" [base "Expr", var "a", var "b"]))
  (.proving (.holds .equation) (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
#guard decodes (premise (nodeOf "JPApart" [base "Expr", var "a", var "b"]))
  (.proving .apart (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
#guard refuses (premise (nodeOf "JPApart" [base "Expr", base "Level", var "a", var "b"]))
  "unexpected judgment premise JPApart"
#guard decodes (premise (nodeOf "JPStep" [base "Expr", var "a", var "b"]))
  (.proving (.holds .step) (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
#guard decodes (premise (nodeOf "JPStepBetween" [base "Expr", base "Level", var "a", var "b"]))
  (.proving (.holds .step) (.base "Expr") (.base "Level") (.fvar "a") (.fvar "b"))
-- An equation between two sorts is not a step.
#guard !decodes (premise (nodeOf "JPEquation" [base "Expr", var "a", var "b"]))
  (.proving (.holds .step) (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
-- `[Expr] a ~>* b`, `[Expr, Level] a ~>* b`: zero or more steps, within a sort or between two.
#guard decodes (premise (nodeOf "JPPath" [base "Expr", var "a", var "b"]))
  (.proving .path (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
#guard decodes (premise (nodeOf "JPPathBetween" [base "Expr", base "Level", var "a", var "b"]))
  (.proving .path (.base "Expr") (.base "Level") (.fvar "a") (.fvar "b"))
-- A path is not one step, and one step is not a path.
#guard !decodes (premise (nodeOf "JPPath" [base "Expr", var "a", var "b"]))
  (.proving (.holds .step) (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
#guard !decodes (premise (nodeOf "JPStep" [base "Expr", var "a", var "b"]))
  (.proving .path (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))
-- A path between two sorts keeps both.
#guard !decodes (premise (nodeOf "JPPathBetween" [base "Expr", base "Level", var "a", var "b"]))
  (.proving .path (.base "Expr") (.base "Expr") (.fvar "a") (.fvar "b"))

/-! ### Inferences -/

/-- `Var . x:Expr, T:Expr | lookup(x, T) |- eq(x, x, T);` -/
def varTree : Atom :=
  nodeOf "IConditional" [ident "Var", context [("x", base "Expr"), ("T", base "Expr")],
    listOf [nodeOf "JPCall" [judgment "lookup" [var "x", var "T"]]],
    judgment "eq" [var "x", var "x", var "T"]]

#guard decodes (inference varTree) Judgments.Controls.var

/-- `SortEq . l:Level, m:Level | level(l, m)
  |- eq("lean:sort"(l), "lean:sort"(m), "lean:sort"("lean:succ"(l)));` -/
def sortEqTree : Atom :=
  nodeOf "IConditional" [ident "SortEq", context [("l", base "Level"), ("m", base "Level")],
    listOf [nodeOf "JPCall" [judgment "level" [var "l", var "m"]]],
    judgment "eq" [constant "lean:sort" [var "l"], constant "lean:sort" [var "m"],
      constant "lean:sort" [constant "lean:succ" [var "l"]]]]

/-- The row `SortEq`. -/
def sortEqRow : Inference :=
  ⟨"SortEq", [("l", .base "Level"), ("m", .base "Level")],
    [.call ⟨"level", [.fvar "l", .fvar "m"]⟩],
    ⟨"eq", [.apply "lean:sort" [.fvar "l"], .apply "lean:sort" [.fvar "m"],
      .apply "lean:sort" [.apply "lean:succ" [.fvar "l"]]]⟩⟩

#guard decodes (inference sortEqTree) sortEqRow
-- The quoted constant `"lean:sort"(l)` is an application, not a variable.
#guard !decodes (inference sortEqTree)
  { sortEqRow with conclusion := ⟨"eq", [.fvar "lean:sort", .fvar "m", .fvar "l"]⟩ }

-- `Ax . T:Expr |- eq(T, T, T);`, without premises.
#guard decodes (inference (nodeOf "IConclusion" [ident "Ax", context [("T", base "Expr")],
    judgment "eq" [var "T", var "T", var "T"]]))
  ⟨"Ax", [("T", .base "Expr")], [], ⟨"eq", [.fvar "T", .fvar "T", .fvar "T"]⟩⟩

/-- `Eta . e:Expr, A:Expr, B:Expr -> Expr | eq(e, e, "lean:pi"(A, ^x.?B[x]))
  |- eq("lean:lam"(A, ^x."lean:app"(e, x)), e, "lean:pi"(A, ^x.?B[x]));` -/
def etaTree : Atom :=
  let pi := constant "lean:pi" [var "A", binder "x" (applyFormal "B" [var "x"])]
  nodeOf "IConditional" [ident "Eta",
    context [("e", base "Expr"), ("A", base "Expr"),
      ("B", nodeOf "TyArrow" [base "Expr", base "Expr"])],
    listOf [nodeOf "JPCall" [judgment "eq" [var "e", var "e", pi]]],
    judgment "eq"
      [constant "lean:lam" [var "A", binder "x" (constant "lean:app" [var "e", var "x"])],
      var "e", pi]]

def etaPi : Pattern :=
  .apply "lean:pi" [.fvar "A", .lambda (some "x") (.apply Pattern.evalHead [.fvar "B", .fvar "x"])]

#guard decodes (inference etaTree)
  ⟨"Eta", [("e", .base "Expr"), ("A", .base "Expr"), ("B", .arrow (.base "Expr") (.base "Expr"))],
    [.call ⟨"eq", [.fvar "e", .fvar "e", etaPi]⟩],
    ⟨"eq", [.apply "lean:lam" [.fvar "A",
      .lambda (some "x") (.apply "lean:app" [.fvar "e", .fvar "x"])], .fvar "e", etaPi]⟩⟩
#guard decodes (pattern (applyFormal "f" [var "a", var "b"]))
  (.apply Pattern.evalHead [.fvar "f", .fvar "a", .fvar "b"])
#guard !decodes (pattern (applyFormal "f" [var "a", var "b"]))
  (.apply Pattern.evalHead [.fvar "f", .fvar "b", .fvar "a"])
#guard refuses (pattern (nodeOf "PApplyFormal" [ident "f", listOf [var "x"]]))
  "unexpected argument PVar"

/-! ### Blocks -/

#guard decodes (judgmentsBlock (nodeOf "BJudgments" [listOf [eqTree, typingTree]]))
  [eqDeclaration, ⟨"typing", [.base "Expr"], [.base "Expr"], .ordinary⟩]
#guard decodes (inferencesBlock (nodeOf "BInferences" [listOf [varTree, sortEqTree]]))
  [Judgments.Controls.var, sortEqRow]
-- The rows of one block are not the other's.
#guard refuses (inferencesBlock (nodeOf "BJudgments" [listOf [eqTree]]))
  "expected an Inferences block, found BJudgments"
#guard refuses (judgmentsBlock (nodeOf "BJudgments" [listOf [varTree]]))
  "unexpected judgment declaration IConditional"

end Controls

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Decode
