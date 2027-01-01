module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree
public import Mettapedia.GSLT.LanguageDef.ModuleSource.InferenceRows
public import Mettapedia.GSLT.LanguageDef.ExtensionComposition
public import Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler

/-!
# Local notation for judgments

An Inferences block can declare a binary or ascribed infix spelling.
The symbol and the presence of the final type determine the form. Any
other spelling is a list of words and places, as in
`typed ::= _ "⊢" _ ":" _;`, and an infix one is a case of it. A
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

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source SyntaxItem GrammarRule Pattern)
open Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token packItems subterms elements)

/-- A place stands for the next argument. -/
inductive Item where
  | place
  | word (text : String)
  deriving DecidableEq, Repr

/-- A spelling of a judgment: its words and the places of its arguments. -/
structure Form where
  items : List Item
  deriving DecidableEq, Repr

def Form.binary (sign : String) : Form := ⟨[.place, .word sign, .place]⟩

def Form.ascribed (sign : String) : Form := ⟨[.place, .word sign, .place, .word ":", .place]⟩

/-- The number of arguments which a spelling shows. -/
def Form.arity (form : Form) : Nat := form.items.count .place

/-- An authored production uses the same syntax items as term notation. The
places from `i` on get different names. -/
def Item.production (i : Nat) : List Item → List SyntaxItem
  | [] => []
  | .place :: items => .nonTerminal s!"argument{i}" :: Item.production (i + 1) items
  | .word text :: items => .terminal text :: Item.production i items

def Form.production (form : Form) (head : String) : GrammarRule where
  label := head
  category := "JudgmentCall"
  params := (Item.production 0 form.items).filterMap fun
    | .nonTerminal x => some (.simple x (.base "Pattern"))
    | _ => none
  syntaxPattern := Item.production 0 form.items

theorem Form.compiled_items (form : Form) (head : String) (binding : Binding)
    (atoms : List StructuralAtom)
    (h : compileItems? binding (form.production head) = some atoms) :
    atoms.map StructuralAtom.sourceSyntax = Item.production 0 form.items :=
  compileItems_sourceSyntax binding (form.production head) atoms h

/-- The production has one parameter for each place. -/
theorem Form.production_arity (form : Form) (head : String) :
    (form.production head).params.length = form.arity := by
  have places (items : List Item) (i : Nat) :
      ((Item.production i items).filterMap fun
        | .nonTerminal x => some (Mettapedia.OSLF.MeTTaIL.Syntax.TermParam.simple x (.base "Pattern"))
        | _ => none).length = items.count .place := by
    induction items generalizing i with
    | nil => rfl
    | cons item items ih => cases item <;> simp [Item.production, ih]
  exact places form.items 0

abbrev Table (α : Type) := List (Form × α)

/-- A syntax layer for a local vocabulary. Its meaning is checked at the
block using it, so concatenation never silently overrides a declaration. -/
def documents : ExtensionComposition.FreeDocumentLayer LanguageDef.Source where
  Fiber _ := Table String
  system _ := GSLT.FreeDocumentElaboration.orderedList (Form × String)

abbrev extension := documents.toCompositionalLayer

theorem roundtrip (language : LanguageDef.Source) (forms : Table String) :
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

def item (raw : Atom) : Decode Item := do
  match ← node raw with
  | ("JPlace", []) => return .place
  | ("JColon", []) => return .word ":"
  | ("JWord", [text]) => return .word (← sign text)
  | _ => throw "expected a place, a colon or a sign"

/-- A line which declares a spelling gives the judgment and the form. -/
def declaration (raw : Atom) : Decode (Option (Atom × Form)) := do
  match ← node raw with
  | ("IBinary", [head, op]) => return some (head, .binary (← sign op))
  | ("IAscribed", [head, op]) => return some (head, .ascribed (← sign op))
  | ("INotation", [head, items]) => return some (head, ⟨← (← list items).mapM item⟩)
  | ("IBinary", _) | ("IAscribed", _) | ("INotation", _) => throw "malformed judgment notation"
  | _ => return none

def application (span head : Atom) (args : List Atom) : Atom :=
  makeNode "JudgmentCall" "JApply" span [head,
    makeList "[CallArg]" span (args.map fun a => makeNode "CallArg" "CArg" span [a])]

/-- The telescope is independent of the additional spelling on a row.
The spelling itself is used when resolving calls. -/
def signature (row : Atom) : Decode Atom := do
  match ← node row with
  | ("JPlain", [decl]) | ("JWritten", [decl, _]) => return decl
  | ("JPlain", _) | ("JWritten", _) => throw "malformed judgment row"
  | _ => return row

def argumentType (field : Atom) : Decode Atom := do
  match ← node field with
  | ("JSort", [ty]) | ("JHanded", [_, ty]) => return ty
  | ("JSort", _) | ("JHanded", _) => throw "malformed judgment sort"
  | _ => return field

/-- A colon cannot occur in a judgment identifier. A denial therefore
has its own name, even when the ordinary judgment itself is called `not`. -/
def denialName (head : String) : String := "not:" ++ head

def denied? (name : String) : Option String :=
  match name.toList with
  | 'n' :: 'o' :: 't' :: ':' :: suffix => some (String.ofList suffix)
  | _ => none

/-- A negative call names only the inputs. A written sign may show
the omitted outputs as trailing blanks. -/
def absence (word : Atom) (q : Call) : Decode Call := do
  unless (← token word) = "not" do throw "expected not before a negative judgment"
  let xs := (q.args.reverse.dropWhile (· == Pattern.fvar "_")).reverse
  if xs.contains (.fvar "_") then throw "a blank in a negative judgment must be an output"
  return ⟨denialName q.head,xs⟩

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
  | "JSigned", [call] => return call
  | "PrSigned", [call] =>
      let ("JApply", fields) ← node call | throw "expected a signed judgment"
      return makeNode "Premise" "PrNamedQuery" span fields
  | "PrAbsentSigned", [word, call] =>
      let ("JApply", fields) ← node call | throw "expected a signed judgment after not"
      return makeNode "Premise" "PrAbsent" span (word :: fields)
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
          "JPFreshWith","JPAbsent","JSigned","PrSigned","PrAbsentSigned","JBinary","JAscribed"] then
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
    match ← declaration item with
    | some (head, form) =>
      unless result.isEmpty do throw "judgment notation must precede the inferences using it"
      forms ← register forms form head
    | none =>
      for row in ← inferenceRows item do
        result := result.push (← lower forms row)
  return result.toList

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation
