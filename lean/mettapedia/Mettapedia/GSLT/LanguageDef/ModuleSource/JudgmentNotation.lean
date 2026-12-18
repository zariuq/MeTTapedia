module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree
public import Mettapedia.GSLT.LanguageDef.ExtensionComposition
public import Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler

/-!
# Local notation for judgments

An Inferences block can declare a binary or ascribed infix spelling.
The symbol and the presence of the final type determine the form. A
declaration supplies only the head. Arguments, including formal
applications under binders, remain in source order. The ordinary judgment
checker owns formation and typing. No sign has built-in logical meaning.

The declaration list is an ordered authoring document. Linking a block
refuses two meanings for one form. No name or notation escapes the block.
The grammar determines which trees exist before this interpretation.

A combined fresh premise expands to a fresh binder around an assumption
before any binding read. In particular, shadowing applies to the fact as
well as to every premise in its body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef SyntaxItem GrammarRule Pattern)
open Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token packItems subterms elements)

inductive Form where
  | binary (sign : String)
  | ascribed (sign : String)
  deriving DecidableEq, Repr

/-- An authored production uses the same syntax items as term notation. -/
def Form.items : Form → List SyntaxItem
  | .binary op => [.nonTerminal "left", .terminal op, .nonTerminal "right"]
  | .ascribed op => [.nonTerminal "left", .terminal op, .nonTerminal "right",
      .terminal ":", .nonTerminal "type"]

def Form.production (form : Form) (head : String) : GrammarRule where
  label := head
  category := "JudgmentCall"
  params := form.items.filterMap fun
    | .nonTerminal x => some (.simple x (.base "Pattern"))
    | _ => none
  syntaxPattern := form.items

theorem Form.compiled_items (form : Form) (head : String) (binding : Binding)
    (atoms : List StructuralAtom)
    (h : compileItems? binding (form.production head) = some atoms) :
    atoms.map StructuralAtom.sourceSyntax = form.items :=
  compileItems_sourceSyntax binding (form.production head) atoms h

abbrev Table (α : Type) := List (Form × α)

/-- A syntax layer for a local vocabulary. Its meaning is checked at the
block using it, so concatenation never silently overrides a declaration. -/
def documents : ExtensionComposition.FreeDocumentLayer LanguageDef where
  Fiber _ := Table String
  system _ := GSLT.FreeDocumentElaboration.orderedList (Form × String)

abbrev extension := documents.toCompositionalLayer

theorem roundtrip (language : LanguageDef) (forms : Table String) :
    extension.elaborate language (extension.quote language forms) = some forms :=
  extension.elaborate_quote language forms

variable {α : Type}

def register (forms : Table α) (form : Form) (head : α) : Decode (Table α) :=
  if form ∈ forms.map Prod.fst then throw s!"duplicate judgment notation {repr form}"
  else return (form, head) :: forms

def resolve (forms : Table α) (form : Form) : Decode α :=
  match forms.lookup form with
  | some head => pure head
  | none => throw s!"undeclared judgment notation {repr form}"

theorem registered {forms : Table α} {form : Form} {head : α} {out : Table α}
    (ok : register forms form head = .ok out) :
    resolve out form = .ok head ∧
    ∀ other, other ≠ form → resolve out other = resolve forms other := by
  unfold register at ok
  split at ok
  · contradiction
  · cases ok
    constructor
    · simp [resolve]
      rfl
    · intro other ne
      simp only [resolve, List.lookup_cons, beq_false_of_ne ne]

/-- Words between quotes use the lexer-decoded token. Common mathematical
signs have a bare spelling as well. -/
def sign (raw : Atom) : Decode String := do
  match ← node raw with
  | ("JEquivalent", []) => return "≡"
  | ("JApprox", []) => return "≈"
  | ("JMember", []) => return "∈"
  | ("JLiteral", [s]) => token s
  | _ => throw "expected a judgment infix sign"

def makeNode (sort tag : String) (span : Atom) (args : List Atom) : Atom :=
  .expression [.symbol "LbnfAstNodeV1", .grounded (.string sort), .grounded (.string tag),
    span, packItems args]

def makeList (sort : String) (span : Atom) (xs : List Atom) : Atom :=
  .expression [.symbol "LbnfAstListV1", .grounded (.string sort), span, packItems xs]

def application (span head : Atom) (args : List Atom) : Atom :=
  makeNode "JudgmentCall" "JApply" span [head,
    makeList "[CallArg]" span (args.map fun a => makeNode "CallArg" "CArg" span [a])]

def freshWith (span kw x ty usingWord fact body : Atom) : Atom :=
  makeNode "JudgmentPremise" "JPFresh" span [kw, x, ty,
    makeList "[JudgmentPremise]" span
      [makeNode "JudgmentPremise" "JPWith" span [usingWord, fact, body]]]

/-- Interpret the newly introduced productions only. Old syntax and
each original pattern retain their source spans. -/
def lowerNode (forms : Table Atom) (category : Atom) (tag : String) (span : Atom)
    (args : List Atom) : Decode Atom := do
  match tag, args with
  | "JBinary", [l, op, r] =>
      return application span (← resolve forms (.binary (← sign op))) [l, r]
  | "JAscribed", [l, op, r, ty] =>
      return application span (← resolve forms (.ascribed (← sign op))) [l, r, ty]
  | "JPFreshWith", [kw, x, ty, withKw, fact, body] =>
      return freshWith span kw x ty withKw fact body
  | _, _ =>
      return .expression [.symbol "LbnfAstNodeV1", category, .grounded (.string tag),
        span, packItems args]

theorem lower_binary {forms : Table Atom} {op head : Atom} {symbol : String}
    (seen : sign op = .ok symbol) (bound : resolve forms (.binary symbol) = .ok head)
    (category span l r : Atom) :
    lowerNode forms category "JBinary" span [l,op,r] = .ok (application span head [l,r]) := by
  simp only [lowerNode, seen, Bind.bind, Except.bind, bound]
  rfl

theorem lower_ascribed {forms : Table Atom} {op head : Atom} {symbol : String}
    (seen : sign op = .ok symbol) (bound : resolve forms (.ascribed symbol) = .ok head)
    (category span l r ty : Atom) :
    lowerNode forms category "JAscribed" span [l,op,r,ty] =
      .ok (application span head [l,r,ty]) := by
  simp only [lowerNode, seen, Bind.bind, Except.bind, bound]
  rfl

/-- Descend through inference syntax. Patterns and types are leaves here,
so ordinary formal applications still have exactly one reader. -/
def lower (forms : Table Atom) (raw : Atom) : Decode Atom := do
  match raw with
  | .expression [.symbol "LbnfAstNodeV1", category, .grounded (.string tag), span, children] =>
      if tag ∈ ["IConclusion","IConditional","IConclusionPoly","IConditionalPoly",
          "ITelescopeConclusion","ITelescopeConditional","JPCall","JPWith","JPFresh",
          "JPFreshWith","JBinary","JAscribed"] then
        let (_, args) ← subterms (.expression [.symbol "LbnfAstNodeV1", category,
          .grounded (.string tag), span, children])
        lowerNode forms category tag span (← args.mapM fun x => lower forms x.val)
      else return raw
  | .expression [.symbol "LbnfAstListV1", category, span, children] =>
      let args ← elements (.expression [.symbol "LbnfAstListV1", category, span, children])
      return .expression [.symbol "LbnfAstListV1",category,span,
        packItems (← args.mapM fun x => lower forms x.val)]
  | _ => return raw
termination_by sizeOf raw
decreasing_by all_goals exact x.property

/-- The declarations form a prefix, followed by ordinary inferences.
Elaboration retains inference order and the enclosing block. -/
def inferences (items : Atom) : Decode (List Atom) := do
  let mut forms := []
  let mut result := #[]
  for item in ← list items do
    let (tag, fields) ← node item
    if tag = "IBinary" || tag = "IAscribed" then
      unless result.isEmpty do throw "judgment notation must precede the inferences using it"
      let [head, op] := fields | throw "malformed judgment notation"
      let symbol ← sign op
      let form := if tag = "IBinary" then Form.binary symbol else Form.ascribed symbol
      forms ← register forms form head
    else
      result := result.push (← lower forms item)
  return result.toList

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation
