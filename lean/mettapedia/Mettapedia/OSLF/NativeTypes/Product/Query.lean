module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Resumption
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Verdicts
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BackwardReach
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Hints
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedCongruences
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagCanonicalForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagJudgmentPremises
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagStores
public import Mettapedia.OSLF.NativeTypes.Product.CertifiedForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.FrontDoorParts
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SortWitnesses
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.StaticDecider
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ContextLabels
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Substitution
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.WorldQueries
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagQueries
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagQueries
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSRecPartnerAdequacy
public import Mettapedia.OSLF.NativeTypes.Executable.ContextualControls

@[expose] public section

/-!
# The command-line front door: queries as text

The `oslf` executable reads a language from a `.module` file and asks the front door a question about a term, at a
list of budgets, resuming the question from one budget to the next.

- **Text** (`SExp`, `readSExp`): atoms, quoted strings and parenthesized lists.
- **Terms** (`patternOf`): an atom is a constant; `(C t₁ … tₙ)` applies a constructor; `(set …)`, `(bag …)`, `(vec …)`
  and `(list …)` are collections, with `...r` last for a rest; `(lam t)` binds a variable, optionally named, `(lams n
  (x …) t)` binds several, `(bvar i)` is the variable bound `i` binders up, `(fvar x)` a free variable and
  `(subst t u)` a substitution.
- **Formulas** (`formulaOf`), in negation normal form with named fixed-point variables, every former of the generated
  language: `top`, `bot`, `(and φ ψ)`, `(or φ ψ)`, `(dia φ)` and `(box φ)` for a step and every step, `(before φ)`
  and `(alwaysBefore φ)` for the past, each optionally with a label after the former (`any`, `(rule R)`,
  `(under R ℓ)`, rules by number or name); `(atLeast n φ)` and `(allButFewer n φ)`, optionally with a direction and a
  label; `(mu X φ)`, `(nu X φ)` and `X`; `(is t)`, `(isNot t)`, `(typed T)`, `(untyped T)`; `(built C φ …)`,
  `(everyBuilt C φ …)`; `(split k φ ψ)`, `(everySplit k φ ψ)`, `(empty k)`, `(nonEmpty k)`, `(single k φ)`,
  `(everySingle k φ)`; `(body φ)`, `(everyBody φ)`, `(multiBody n φ)`, `(everyMultiBody n φ)`, `(bound i)`,
  `(notBound i)`, `(mapsAll φ ψ)`, `(mapsSome φ ψ)`; `(someOf T φ)`, `(everyOf T φ)`; `(inRelation r)`,
  `(notInRelation r)`. Two abbreviations: `(not φ)`, the dual, and `(reach t …)`, the formula of reaching one of the
  terms.
- **Printing** (`patternText`, `typeText`, `formulaText`): the inverse of reading, so that rows checked in the library
  are written out as the executable's matrix.
- **Answers** (`report`): the status at each budget, as the progress of the question resumed from the previous budget
  gives it, which is the answer of asking afresh with that budget (`resumed_answer`). The question's settings are the
  premise fuel and the bound of the finder's hint search (`Settings`), and a language with bags is read through its
  sorted bags (`formsOf`).
-/

namespace Mettapedia.OSLF.NativeTypes.Product

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (readsByCapture leftByCapture captureSites)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

/-! ## S-expressions -/

/-- An S-expression: an atom or a list. -/
inductive SExp where
  | atom (text : String)
  | list (items : List SExp)
  deriving Repr, Inhabited

/-- The tokens of a text: parentheses, quoted strings and atoms. -/
partial def tokens (text : String) : List String :=
  let rec go (chars : List Char) (current : List Char) (out : List String) : List String :=
    let flush := if current.isEmpty then out else String.ofList current.reverse :: out
    match chars with
    | [] => flush.reverse
    | '(' :: rest => go rest [] ("(" :: flush)
    | ')' :: rest => go rest [] (")" :: flush)
    | '"' :: rest =>
      let quoted := rest.takeWhile (· != '"')
      go (rest.drop (quoted.length + 1)) [] (String.ofList quoted :: flush)
    | c :: rest => if c.isWhitespace then go rest [] flush else go rest (c :: current) out
  go text.toList [] []

/-- Read one S-expression from tokens. -/
partial def readTokens : List String → Except String (SExp × List String)
  | [] => .error "unexpected end of input"
  | ")" :: _ => .error "unexpected ')'"
  | "(" :: rest => do
    let mut items : Array SExp := #[]
    let mut remaining := rest
    repeat
      match remaining with
      | ")" :: after => return (.list items.toList, after)
      | [] => throw "missing ')'"
      | _ =>
        let (item, after) ← readTokens remaining
        items := items.push item
        remaining := after
    return (.list items.toList, remaining)
  | token :: rest => .ok (.atom token, rest)

/-- **Read an S-expression** from a text. -/
def readSExp (text : String) : Except String SExp := do
  let (expression, rest) ← readTokens (tokens text)
  if rest.isEmpty then pure expression else throw s!"unexpected text after the expression: {rest}"

/-! ## Terms -/

/-- The collection kind an atom names. -/
def kindOf : String → Option CollType
  | "set" => some .hashSet
  | "bag" => some .hashBag
  | "vec" => some .vec
  | "list" => some .vec
  | _ => none

/-- The atom that names a collection kind. -/
def kindName : CollType → String
  | .hashSet => "set"
  | .hashBag => "bag"
  | .vec => "vec"

/-- A rest marker `...r` in a collection: the name of the rest. -/
def restName? : SExp → Option String
  | .atom text => if text.startsWith "..." then some (text.drop 3).toString else none
  | .list _ => none

/-- **A term** from an S-expression. -/
partial def patternOf : SExp → Except String Pattern
  | .atom name => .ok (.apply name [])
  | .list [] => .error "an empty application"
  | .list [.atom "lam", body] => do pure (.lambda none (← patternOf body))
  | .list [.atom "lam", .atom binder, body] => do pure (.lambda (some binder) (← patternOf body))
  | .list [.atom "lams", .atom count, .list binders, body] => do
    let some number := count.toNat? | throw s!"not a count: {count}"
    let names ← binders.mapM fun binder => match binder with
      | .atom name => pure name
      | .list _ => throw "a binder name is an atom"
    pure (.multiLambda number names (← patternOf body))
  | .list [.atom "bvar", .atom index] =>
    match index.toNat? with
    | some number => .ok (.bvar number)
    | none => .error s!"not a de Bruijn index: {index}"
  | .list [.atom "fvar", .atom name] => .ok (.fvar name)
  | .list [.atom "subst", body, argument] => do pure (.subst (← patternOf body) (← patternOf argument))
  | .list (.atom head :: arguments) => do
    match kindOf head with
    | some kind =>
      match arguments.getLast? >>= restName? with
      | some rest => pure (.collection kind (← arguments.dropLast.mapM patternOf) (some rest))
      | none => pure (.collection kind (← arguments.mapM patternOf) none)
    | none => pure (.apply head (← arguments.mapM patternOf))
  | .list _ => .error "an application must start with a constructor name"

/-- The surface parser retains display names. Subject, goal and context
positions use de Bruijn indices, so alpha-equivalent binder spellings
have the same semantic representation at the query boundary. -/
def objectOf (expression : SExp) : Except String Pattern :=
  (patternOf expression).map Pattern.eraseBinderMetadata

/-- Words separated by spaces, in parentheses. -/
def parenthesized (words : List String) : String := "(" ++ " ".intercalate words ++ ")"

/-- **A term as text**, which `patternOf` reads back. -/
def patternText : Pattern → String
  | .bvar index => parenthesized ["bvar", toString index]
  | .fvar name => parenthesized ["fvar", name]
  | .apply head [] => head
  | .apply head arguments => parenthesized (head :: arguments.attach.map fun ⟨argument, _⟩ => patternText argument)
  | .lambda none body => parenthesized ["lam", patternText body]
  | .lambda (some binder) body => parenthesized ["lam", binder, patternText body]
  | .multiLambda count binders body => parenthesized ["lams", toString count, parenthesized binders, patternText body]
  | .subst body argument => parenthesized ["subst", patternText body, patternText argument]
  | .collection kind elements rest =>
    parenthesized (kindName kind :: elements.attach.map (fun ⟨element, _⟩ => patternText element) ++
      (rest.map ("..." ++ ·)).toList)

/-! ## Types -/

/-- **A type** from an S-expression. -/
partial def typeOf : SExp → Except String TypeExpr
  | .atom name => .ok (.base name)
  | .list [.atom "arrow", domain, codomain] => do pure (.arrow (← typeOf domain) (← typeOf codomain))
  | .list [.atom "multi", inner] => do pure (.multiBinder (← typeOf inner))
  | .list [.atom kind, element] => do
    match kindOf kind with
    | some collection => pure (.collection collection (← typeOf element))
    | none => throw s!"unknown type former {kind}"
  | _ => .error "a type is a name, (arrow A B), (multi A) or (set A), (bag A), (vec A)"

/-- **A type as text**, which `typeOf` reads back. -/
def typeText : TypeExpr → String
  | .base name => name
  | .arrow domain codomain => parenthesized ["arrow", typeText domain, typeText codomain]
  | .multiBinder inner => parenthesized ["multi", typeText inner]
  | .collection kind element => parenthesized [kindName kind, typeText element]

/-! ## Labels and directions -/

/-- The index of a rule, by number or by name among the language's rules. -/
def ruleIndex (rules : List String) (text : String) : Except String ℕ :=
  match text.toNat? with
  | some index => .ok index
  | none =>
    match rules.idxOf? text with
    | some index => .ok index
    | none => .error s!"unknown rule {text}"

/-- **A step label**: `any`, `(rule R)` for one rule's steps, `(under R ℓ)` for the steps at the site of rule `R`'s
congruence whose premise step has label `ℓ`, `(in x C ℓ)` for the steps with label `ℓ` of the term placed in the context
`C` at its metavariable `x`; a rule by number or by name. -/
partial def labelOf (rules : List String) : SExp → Except String StepLabel
  | .atom "any" => .ok .any
  | .list [.atom "rule", .atom rule] => do pure (.rule (← ruleIndex rules rule))
  | .list [.atom "under", .atom rule, inner] => do pure (.under (← ruleIndex rules rule) (← labelOf rules inner))
  | .list [.atom "in", .atom hole, context, inner] => do
    pure (.context hole (← objectOf context) (← labelOf rules inner))
  | _ => .error "a label is any, (rule R), (under R label) or (in x context label)"

/-- A label as text, rules by number. -/
def labelText : StepLabel → String
  | .any => "any"
  | .rule index => parenthesized ["rule", toString index]
  | .under index label => parenthesized ["under", toString index, labelText label]
  | .context hole context label => parenthesized ["in", hole, patternText context, labelText label]

/-- A direction: `forward` or `backward`. -/
def directionOf : SExp → Except String Direction
  | .atom "forward" => .ok .forward
  | .atom "backward" => .ok .backward
  | _ => .error "a direction is forward or backward"

/-- A direction as text. -/
def directionText : Direction → String
  | .forward => "forward"
  | .backward => "backward"

/-! ## Formulas -/

/-- The index of a fixed-point variable among the names in scope, innermost first. -/
def variableIndex (names : List String) (name : String) : Option (Fin names.length) :=
  match names.idxOf? name with
  | some index => if h : index < names.length then some ⟨index, h⟩ else none
  | none => none

/-- A collection kind named by an atom. -/
def collectionOf : SExp → Except String CollType
  | .atom kind => match kindOf kind with
    | some collection => .ok collection
    | none => .error s!"unknown collection kind {kind}"
  | .list _ => .error "a collection kind is set, bag or vec"

/-- A number written as an atom. -/
def numberOf : SExp → Except String ℕ
  | .atom text => match text.toNat? with
    | some number => .ok number
    | none => .error s!"not a number: {text}"
  | .list _ => .error "a number is an atom"

mutual
/-- **A formula** from an S-expression, with the language's rule names and the fixed-point variables in scope. -/
partial def formulaOf (rules : List String) (names : List String) : SExp → Except String (Formula names.length)
  | .atom "top" => .ok .top
  | .atom "bot" => .ok .bot
  | .atom name =>
    match variableIndex names name with
    | some index => .ok (.var index)
    | none => .error s!"unknown formula or variable {name}"
  | .list [.atom "and", left, right] => do pure (.and (← formulaOf rules names left) (← formulaOf rules names right))
  | .list [.atom "or", left, right] => do pure (.or (← formulaOf rules names left) (← formulaOf rules names right))
  | .list [.atom "not", inner] => do pure (← formulaOf rules names inner).dual
  | .list [.atom "dia", inner] => do pure (.possibly .any (← formulaOf rules names inner))
  | .list [.atom "dia", label, inner] => do
    pure (.possibly (← labelOf rules label) (← formulaOf rules names inner))
  | .list [.atom "box", inner] => do pure (.necessarily .any (← formulaOf rules names inner))
  | .list [.atom "box", label, inner] => do
    pure (.necessarily (← labelOf rules label) (← formulaOf rules names inner))
  | .list [.atom "before", inner] => do pure (.sometimeBefore .any (← formulaOf rules names inner))
  | .list [.atom "before", label, inner] => do
    pure (.sometimeBefore (← labelOf rules label) (← formulaOf rules names inner))
  | .list [.atom "alwaysBefore", inner] => do pure (.alwaysBefore .any (← formulaOf rules names inner))
  | .list [.atom "alwaysBefore", label, inner] => do
    pure (.alwaysBefore (← labelOf rules label) (← formulaOf rules names inner))
  | .list [.atom "atLeast", count, inner] => do
    pure (.atLeast (← numberOf count) .forward .any (← formulaOf rules names inner))
  | .list [.atom "atLeast", count, direction, label, inner] => do
    pure (.atLeast (← numberOf count) (← directionOf direction) (← labelOf rules label) (← formulaOf rules names inner))
  | .list [.atom "allButFewer", count, inner] => do
    pure (.allButFewer (← numberOf count) .forward .any (← formulaOf rules names inner))
  | .list [.atom "allButFewer", count, direction, label, inner] => do
    pure (.allButFewer (← numberOf count) (← directionOf direction) (← labelOf rules label)
      (← formulaOf rules names inner))
  | .list [.atom "mu", .atom name, body] => do
    let inner ← formulaOf rules (name :: names) body
    pure (.mu inner)
  | .list [.atom "nu", .atom name, body] => do
    let inner ← formulaOf rules (name :: names) body
    pure (.nu inner)
  | .list [.atom "is", term] => do pure (.is (← objectOf term))
  | .list [.atom "isNot", term] => do pure (.isNot (← objectOf term))
  | .list [.atom "typed", type] => do pure (.typed (← typeOf type))
  | .list [.atom "untyped", type] => do pure (.untyped (← typeOf type))
  | .list (.atom "built" :: .atom constructor :: arguments) => do
    pure (.built constructor (← formulasOf rules names arguments))
  | .list (.atom "everyBuilt" :: .atom constructor :: arguments) => do
    pure (.everyBuilt constructor (← formulasOf rules names arguments))
  | .list [.atom "split", kind, left, right] => do
    pure (.split (← collectionOf kind) (← formulaOf rules names left) (← formulaOf rules names right))
  | .list [.atom "everySplit", kind, left, right] => do
    pure (.everySplit (← collectionOf kind) (← formulaOf rules names left) (← formulaOf rules names right))
  | .list [.atom "empty", kind] => do pure (.empty (← collectionOf kind))
  | .list [.atom "nonEmpty", kind] => do pure (.nonEmpty (← collectionOf kind))
  | .list [.atom "single", kind, inner] => do pure (.single (← collectionOf kind) (← formulaOf rules names inner))
  | .list [.atom "everySingle", kind, inner] => do
    pure (.everySingle (← collectionOf kind) (← formulaOf rules names inner))
  | .list [.atom "body", inner] => do pure (.body (← formulaOf rules names inner))
  | .list [.atom "everyBody", inner] => do pure (.everyBody (← formulaOf rules names inner))
  | .list [.atom "multiBody", count, inner] => do pure (.multiBody (← numberOf count) (← formulaOf rules names inner))
  | .list [.atom "everyMultiBody", count, inner] => do
    pure (.everyMultiBody (← numberOf count) (← formulaOf rules names inner))
  | .list [.atom "bound", index] => do pure (.bound (← numberOf index))
  | .list [.atom "notBound", index] => do pure (.notBound (← numberOf index))
  | .list [.atom "mapsAll", argument, result] => do
    pure (.mapsAll (← formulaOf rules names argument) (← formulaOf rules names result))
  | .list [.atom "mapsSome", argument, result] => do
    pure (.mapsSome (← formulaOf rules names argument) (← formulaOf rules names result))
  | .list [.atom "someOf", type, inner] => do pure (.someOf (← typeOf type) (← formulaOf rules names inner))
  | .list [.atom "everyOf", type, inner] => do pure (.everyOf (← typeOf type) (← formulaOf rules names inner))
  | .list [.atom "inRelation", .atom relation] => .ok (.inRelation relation)
  | .list [.atom "notInRelation", .atom relation] => .ok (.notInRelation relation)
  | .list (.atom "reach" :: goals) => do
    let goalTerms ← goals.mapM objectOf
    pure ((reachFormula goalTerms).rename Fin.elim0)
  | other => .error s!"unknown formula: {repr other}"

/-- Formulas for the arguments of a constructor. -/
partial def formulasOf (rules : List String) (names : List String) : List SExp → Except String (Formulas names.length)
  | [] => .ok .nil
  | item :: items => do pure (.cons (← formulaOf rules names item) (← formulasOf rules names items))
end

/-- The name of the fixed-point variable bound at a depth. -/
def variableName (depth : ℕ) : String := s!"X{depth}"

/-- A modality as text: the short form for every step. -/
def modalText (former : String) (label : StepLabel) (inner : String) : String :=
  match label with
  | .any => parenthesized [former, inner]
  | label => parenthesized [former, labelText label, inner]

/-- A counting modality as text: the short form for every step forward. -/
def countingText (former : String) (count : ℕ) (direction : Direction) (label : StepLabel) (inner : String) : String :=
  match direction, label with
  | .forward, .any => parenthesized [former, toString count, inner]
  | direction, label => parenthesized [former, toString count, directionText direction, labelText label, inner]

mutual
/-- **A formula as text**, which `formulaOf` reads back: the fixed-point variable bound at depth `d` is `Xd`, and
rules are named by number. -/
def formulaText : {n : ℕ} → Formula n → String
  | _, .top => "top"
  | _, .bot => "bot"
  | _, .and left right => parenthesized ["and", formulaText left, formulaText right]
  | _, .or left right => parenthesized ["or", formulaText left, formulaText right]
  | n, .var index => variableName (n - 1 - index.val)
  | n, .mu inner => parenthesized ["mu", variableName n, formulaText inner]
  | n, .nu inner => parenthesized ["nu", variableName n, formulaText inner]
  | _, .possibly label inner => modalText "dia" label (formulaText inner)
  | _, .necessarily label inner => modalText "box" label (formulaText inner)
  | _, .sometimeBefore label inner => modalText "before" label (formulaText inner)
  | _, .alwaysBefore label inner => modalText "alwaysBefore" label (formulaText inner)
  | _, .atLeast count direction label inner => countingText "atLeast" count direction label (formulaText inner)
  | _, .allButFewer count direction label inner => countingText "allButFewer" count direction label (formulaText inner)
  | _, .built constructor arguments => parenthesized ("built" :: constructor :: formulasText arguments)
  | _, .everyBuilt constructor arguments => parenthesized ("everyBuilt" :: constructor :: formulasText arguments)
  | _, .split kind left right => parenthesized ["split", kindName kind, formulaText left, formulaText right]
  | _, .everySplit kind left right => parenthesized ["everySplit", kindName kind, formulaText left, formulaText right]
  | _, .empty kind => parenthesized ["empty", kindName kind]
  | _, .nonEmpty kind => parenthesized ["nonEmpty", kindName kind]
  | _, .single kind inner => parenthesized ["single", kindName kind, formulaText inner]
  | _, .everySingle kind inner => parenthesized ["everySingle", kindName kind, formulaText inner]
  | _, .body inner => parenthesized ["body", formulaText inner]
  | _, .everyBody inner => parenthesized ["everyBody", formulaText inner]
  | _, .multiBody count inner => parenthesized ["multiBody", toString count, formulaText inner]
  | _, .everyMultiBody count inner => parenthesized ["everyMultiBody", toString count, formulaText inner]
  | _, .bound index => parenthesized ["bound", toString index]
  | _, .notBound index => parenthesized ["notBound", toString index]
  | _, .typed type => parenthesized ["typed", typeText type]
  | _, .untyped type => parenthesized ["untyped", typeText type]
  | _, .is term => parenthesized ["is", patternText term]
  | _, .isNot term => parenthesized ["isNot", patternText term]
  | _, .mapsAll argument result => parenthesized ["mapsAll", formulaText argument, formulaText result]
  | _, .mapsSome argument result => parenthesized ["mapsSome", formulaText argument, formulaText result]
  | _, .someOf type inner => parenthesized ["someOf", typeText type, formulaText inner]
  | _, .everyOf type inner => parenthesized ["everyOf", typeText type, formulaText inner]
  | _, .inRelation relation => parenthesized ["inRelation", relation]
  | _, .notInRelation relation => parenthesized ["notInRelation", relation]

/-- The arguments of a constructor former as text. -/
def formulasText : {n : ℕ} → Formulas n → List String
  | _, .nil => []
  | _, .cons formula formulas => formulaText formula :: formulasText formulas
end

/-- **A closed formula** from a text, with the language's rule names. -/
def readFormula (rules : List String) (text : String) : Except String (Formula 0) := do
  formulaOf rules [] (← readSExp text)

/-- **A term** from a text. -/
def readPattern (text : String) : Except String Pattern := do
  objectOf (← readSExp text)

/-! ## Answers -/

/-- **Settings of a question**: the premise fuel, and the largest carrier, less one, over which the finder looks for
a certificate hint (none at zero). -/
structure Settings where
  fuel : ℕ := 2
  hintBound : ℕ := 1
  /-- The external world service of `answerFor` and `answersFor`. -/
  allocate : Option String := none
  deriving Repr

/-- Settings from words `fuel=N` and `hints=N`. -/
def Settings.read (words : List String) : Except String Settings :=
  words.foldlM (init := {}) fun settings word =>
    match word.splitOn "=" with
    | ["fuel", value] => match value.toNat? with
      | some number => .ok { settings with fuel := number }
      | none => .error s!"not a fuel: {value}"
    | ["hints", value] => match value.toNat? with
      | some number => .ok { settings with hintBound := number }
      | none => .error s!"not a hint bound: {value}"
    | ["allocate", value] =>
      if settings.allocate.isSome then .error "allocation may be supplied only once"
      else if value.isEmpty || value == "eq" then .error "allocation needs an external relation name"
      else .ok { settings with allocate := some value }
    | _ => .error s!"unknown setting {word}"

/-- Whether a row writes a binder with a name. -/
def namesBinders (left right : Pattern) (premises : List Premise) : Bool :=
  !(left.hasCanonicalBinderMetadata && right.hasCanonicalBinderMetadata &&
    (premises.flatMap LanguageDef.Source.premisePatterns).all Pattern.hasCanonicalBinderMetadata)

/-- **A language as its rows are written**: a rule or equation with named binders means its core reduction, in which
binder names decide each metavariable's dependencies and arguments (`CoreReduction.reduceRule`); a rule or equation
with anonymous binders means itself. -/
def directReading (language : LanguageDef.Source) : Except Mettapedia.OSLF.MeTTaIL.CoreReduction.Failure LanguageDef.Source := do
  let grammar := Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language
  let equations ← language.equations.mapM fun row =>
    if namesBinders row.left row.right row.premises then
      Mettapedia.OSLF.MeTTaIL.CoreReduction.reduceEquation grammar row
    else pure row
  let rewrites ← language.rewrites.mapM fun row =>
    if namesBinders row.left row.right row.premises then
      Mettapedia.OSLF.MeTTaIL.CoreReduction.reduceRewrite grammar row
    else pure row
  pure { language with «equations» := equations, «rewrites» := rewrites }

/-- **The languages certified in the environment of admitted definitions**: CCS with recursion, whose canonical forms
and decider hold in the environment its definitions serve (`askRecursive`). -/
def certifiedWithDefinitions : List LanguageDef.Source := [Mettapedia.Languages.ProcessCalculi.CCS.Recursive.ccsRecCalc]

/-- The contextual certificate checker recognizes the implicit-capture presentation of full β.
Its explicit core has binding declarations on the congruences, including the step under the abstraction.
Select the certified presentation by the entire sorted declaration, as for canonical forms. -/
def certifiedContextual : List LanguageDef.Source :=
  [Mettapedia.OSLF.NativeTypes.Executable.FiniteModelControls.fullLambda]

/-- Presentations with certified canonical forms, definition environments or contextual certificates. -/
def certifiedLanguages : List LanguageDef.Source :=
  certified.map (·.language) ++ certifiedWithDefinitions ++ certifiedContextual

/-- **The certified language a direct reading presents**: the first certified language whose rows, with the sorts
elaboration infers for their variables (`ModuleSource.inferSorts`), are the reading. An elaborated module carries
those sorts, so a certified language whose rows leave the sorts of some variables to their positions is the language
of its file in this way, and a language whose rows declare every sort is the language of its file when it is the
reading. Every certified language has the core of its rows so sorted (`certified_core`), so the language
presented has the reading's core. -/
def certifiedPresentation (direct : LanguageDef.Source) : Option LanguageDef.Source :=
  certifiedLanguages.find? fun language =>
    (Mettapedia.GSLT.LanguageDef.ModuleSource.inferSorts language).toOption.map Sigma.fst == some direct

/-- A certified modal presentation can have a different spelling of the
same declarations. Keep the issued core even when such a presentation
has been selected. The origin proof has no runtime fields. -/
structure ModuleReading where
  core : Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
  profile : Option LanguageDef.Source
  origin : ∃ source : LanguageDef.Source, source.toCore = .ok core ∧
    (directReading source).toOption.bind certifiedPresentation = profile

/-- Issue exactly once. The declaration reader remains the authority for
binding, clause order and the private relation namespace. -/
def issueModule (loaded : Except Mettapedia.GSLT.LanguageDef.ModuleSource.Error LanguageDef.Source) :
    Except String ModuleReading :=
  match loaded with
  | .error problem => .error s!"the module does not elaborate: {repr problem}"
  | .ok language =>
    match h : language.toCore with
    | .error problem => .error s!"the language has no core: {repr problem}"
    | .ok core =>
      .ok ⟨core, (directReading language).toOption.bind certifiedPresentation, language, h, rfl⟩

namespace ModuleReading

/-- Modal observations use declared relations. Generated input tests
remain private even when the caller provides a relation of the same name. -/
def presentation (reading : ModuleReading) : LanguageDef.Source :=
  reading.profile.getD reading.core.presentation

/-- Rule labels can be read directly from the issued clauses, before
a source observation needs the reconstructed binder syntax. -/
def ruleNames (reading : ModuleReading) : List String :=
  match reading.profile with
  | some p => p.rewrites.map (·.name)
  | none => reading.core.rewrites.map (·.name)

theorem ruleNames_exact (reading : ModuleReading) :
    reading.ruleNames = reading.presentation.rewrites.map (·.name) := by
  obtain ⟨core,_ | profile,origin⟩ := reading
  · change core.rewrites.map (·.name) = core.presentation.rewrites.map (·.name)
    induction core using Mettapedia.OSLF.MeTTaIL.CoreLanguageDef.induction with
    | step source checked =>
      simp only [Mettapedia.OSLF.MeTTaIL.CoreLanguageDef.presentation_ofResolved]
      simp only [Mettapedia.OSLF.MeTTaIL.CoreLanguageDef.ofResolved, List.map_map,
        Function.comp_def, Mettapedia.OSLF.MeTTaIL.OrderedQueries.Clause.ofRule]
  · rfl

end ModuleReading

/-- The presentation observed by the modal language, including any
specialized certificate reader selected by the full sorted declaration. -/
def readingOf (loaded : Except Mettapedia.GSLT.LanguageDef.ModuleSource.Error LanguageDef.Source) :
    Except String LanguageDef.Source :=
  (issueModule loaded).map ModuleReading.presentation

/-- Whether the language has bags. -/
def hasBags (language : LanguageDef.Source) : Bool := (signatureOf language).contains (.collectionUnit .hashBag)

/-- **Sorted bags in a relation environment that answers modulo the bag laws**, for a language with bags, no authored
equations, no collection algebra, and rules whose premises are queries over metavariables (the guards among them) or
judgment steps (a judgment over captures stepping to a first-order verdict, or such a step at each element of a captured
collection), in an environment whose tuples have no set. -/
def bagFormsIn (relEnv : RelationEnv) (respects : BagForms.RespectsQueries relEnv)
    (tuplesFree : BagForms.TuplesSetFree relEnv) (language : LanguageDef.Source) (fuel : ℕ) :
    Option (CanonicalForms relEnv language fuel) :=
  if hasBags language then
    if noEquations : language.equations = [] then
      if noAlgebra : language.hasAlgebraDeclarations = false then
        if guarded : language.rewrites.all BagForms.guardedRule = true then
          some (BagForms.forms noEquations noAlgebra guarded fuel)
        else if judged : language.rewrites.all BagForms.judgmentRule = true then
          some (BagForms.formsJudgments noEquations noAlgebra respects tuplesFree judged fuel)
        else none
      else none
    else none
  else none

/-- Sorted bags in the empty relation environment. -/
def bagFormsOf (language : LanguageDef.Source) (fuel : ℕ) : Option (CanonicalForms RelationEnv.empty language fuel) :=
  bagFormsIn RelationEnv.empty BagForms.respectsQueries_empty BagForms.tuplesSetFree_empty language fuel

/-- **The canonical forms the executable knows for a language**: the certified forms of a language that has them
(`certifiedProfileOf`); otherwise sorted bags, for a language with bags, no authored equations, no collection algebra,
and rules whose premises are guards, judgment steps or queries over metavariables. Otherwise none, and the language is
read as written. -/
def formsOf (language : LanguageDef.Source) (fuel : ℕ) : Option (CanonicalForms RelationEnv.empty language fuel) :=
  match certifiedProfileOf language fuel with
  | some profile => some profile.forms
  | none => bagFormsOf language fuel

/-- **A certified decider as the last strategy**: an answer the search left open is the decider's, when it gives one. -/
def thenDecide {relEnv : RelationEnv} {reading : LanguageReading} (decider : Decider relEnv language reading)
    (formula : Formula 0)
    (term : Pattern) : Answer → Answer
  | .unknown rounds =>
    match decider.decide formula term with
    | some true => .proved .decided
    | some false => .refuted .decided
    | none => .unknown rounds
  | settled => settled

theorem thenDecide_proved {relEnv : RelationEnv} {reading : LanguageReading} {decider : Decider relEnv language reading}
    {formula : Formula 0} {term : Pattern} {answer : Answer} {evidence : Evidence}
    (searched : ∀ {evidence}, answer = .proved evidence →
      (referenceStructure relEnv language reading).sat Env.closed formula term)
    (answered : thenDecide decider formula term answer = .proved evidence) :
    (referenceStructure relEnv language reading).sat Env.closed formula term := by
  unfold thenDecide at answered
  split at answered
  · split at answered
    · rename_i decided
      exact (decider.exact decided).mpr rfl
    · cases answered
    · cases answered
  · exact searched answered

theorem thenDecide_refuted {relEnv : RelationEnv} {reading : LanguageReading} {decider : Decider relEnv language reading}
    {formula : Formula 0} {term : Pattern} {answer : Answer} {evidence : Evidence}
    (searched : ∀ {evidence}, answer = .refuted evidence →
      ¬ (referenceStructure relEnv language reading).sat Env.closed formula term)
    (answered : thenDecide decider formula term answer = .refuted evidence) :
    ¬ (referenceStructure relEnv language reading).sat Env.closed formula term := by
  unfold thenDecide at answered
  split at answered
  · split at answered
    · cases answered
    · rename_i decided
      exact fun holds => Bool.false_ne_true ((decider.exact decided).mp holds)
    · cases answered
  · exact searched answered

/-- The witness deciders the executable uses, for the sort quantifiers and the past modalities: candidates to depth
three, at most sixty-four of them. -/
def sortsIn (relEnv : RelationEnv) (language : LanguageDef.Source) (fuel budget : ℕ) {reading : LanguageReading}
    (forms : Option (CanonicalForms relEnv language fuel)) (compatible : FormsFor forms reading) :
    Decider relEnv language reading :=
  (sortDecider relEnv language (signatureOf language) fuel forms compatible 3 64 budget).orElse
    (predecessorDecider relEnv language (signatureOf language) fuel forms compatible 3 64 budget)

/-- The witness deciders in the empty relation environment. -/
def sortsOf (language : LanguageDef.Source) (fuel budget : ℕ) {reading : LanguageReading}
    (forms : Option (CanonicalForms RelationEnv.empty language fuel)) (compatible : FormsFor forms reading) :
    Decider RelationEnv.empty language reading :=
  sortsIn RelationEnv.empty language fuel budget forms compatible

/-- **Ask with what the executable knows for a language**: the certified forms of a language that has them, or its
sorted bags' forms; then, for a question the search leaves open, for a certified language, its certified decider and the
witness deciders; for a language with sorted bags whose premises are
guards, the modal decider over its sorted successors, the bag parts decider and named terms by sorted forms; otherwise
the bag parts decider of a language with sorted bags; or, for an equation-free language, the modal decider, which evaluates the connectives and the step modalities, context
labels included, at the listed successors, over the cut decider and the static decider, which decide the structural
formers on closed parts regions and the static formers at the term; and the witness deciders, which search witnesses of
the sort quantifiers and predecessors for the past modalities. The finder's cells are the hint. -/
def askKnown (language : LanguageDef.Source) (fuel : ℕ) (formula : Formula 0) (term : Pattern) (hintBound budget : ℕ) :
    Answer :=
  match certifiedProfileOf language fuel with
  | some profile =>
    let forms := profile.forms
    thenDecide ((profile.decider budget).orElse
        (sortsOf language fuel budget (some forms) (rfl : FormsFor (some forms) forms.reading))) formula term
      (askFound RelationEnv.empty language fuel formula term hintBound budget (some forms))
  | none =>
    if hasBags language then
      if noEquations : language.equations = [] then
        if noAlgebra : language.hasAlgebraDeclarations = false then
          if guarded : language.rewrites.all BagForms.guardedRule = true then
            thenDecide
              (modalDecider (bagSuccessors fuel noEquations noAlgebra guarded)
                (((partsDecider (fuel := fuel) (presentations := List.singleton) (BagForms.canonical noEquations noAlgebra)
                  (BagForms.coherent noEquations noAlgebra guarded fuel) (BagForms.parts noEquations noAlgebra)
                  budget).orElse (namedDecider _ _ (BagForms.canonical noEquations noAlgebra))).orElse
                  (sortsOf language fuel budget (some (BagForms.forms noEquations noAlgebra guarded fuel)) rfl)))
              formula term
              (askFound RelationEnv.empty language fuel formula term hintBound budget
                (some (BagForms.forms noEquations noAlgebra guarded fuel)))
          else if judged : language.rewrites.all BagForms.judgmentRule = true then
            thenDecide
              ((partsDecider (fuel := fuel) (presentations := List.singleton) (BagForms.canonical noEquations noAlgebra)
                (BagForms.coherentJudgments noEquations noAlgebra BagForms.respectsQueries_empty BagForms.tuplesSetFree_empty judged fuel)
                (BagForms.parts noEquations noAlgebra) budget).orElse
                (sortsOf language fuel budget (some (BagForms.formsJudgments noEquations noAlgebra BagForms.respectsQueries_empty BagForms.tuplesSetFree_empty judged fuel)) rfl))
              formula term
              (askFound RelationEnv.empty language fuel formula term hintBound budget
                (some (BagForms.formsJudgments noEquations noAlgebra BagForms.respectsQueries_empty BagForms.tuplesSetFree_empty judged fuel)))
          else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
            (askFound RelationEnv.empty language fuel formula term hintBound budget none)
        else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
          (askFound RelationEnv.empty language fuel formula term hintBound budget none)
      else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
        (askFound RelationEnv.empty language fuel formula term hintBound budget none)
    else if free : language.isEquationFree = true then
      thenDecide (modalDecider (equationFreeSuccessors fuel free)
          (((equationFreeDecider free fuel budget).orElse (staticDecider free)).orElse
            (sortsOf language fuel budget none (formsFor_none (reading := .syntax)))))
        formula term (askFound RelationEnv.empty language fuel formula term hintBound budget none)
    else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
      (askFound RelationEnv.empty language fuel formula term hintBound budget none)

/-- **What `askKnown` establishes holds**, in the reading of the forms the executable knows. -/
theorem askKnown_proved {language : LanguageDef.Source} {fuel : ℕ} {formula : Formula 0} {term : Pattern}
    {hintBound budget : ℕ} {evidence : Evidence}
    (answered : askKnown language fuel formula term hintBound budget = .proved evidence) :
    (referenceStructure RelationEnv.empty language (formsReading (formsOf language fuel))).sat Env.closed formula term := by
  unfold askKnown at answered
  unfold formsOf
  split at answered
  · exact thenDecide_proved (fun found => askFound_proved found) answered
  · unfold bagFormsOf bagFormsIn
    split at answered
    · rw [ite_eq_left ‹_›]
      split at answered
      · rename_i noEquations
        rw [dite_eq_left noEquations]
        split at answered
        · rename_i noAlgebra
          rw [dite_eq_left noAlgebra]
          split at answered
          · rename_i guarded
            rw [dite_eq_left guarded]
            exact thenDecide_proved (fun found => askFound_proved found) answered
          · rename_i unguarded
            rw [dite_eq_right unguarded]
            split at answered
            · rename_i judged
              rw [dite_eq_left judged]
              exact thenDecide_proved (fun found => askFound_proved found) answered
            · rename_i unjudged
              rw [dite_eq_right unjudged]
              exact thenDecide_proved (fun found => askFound_proved found) answered
        · rename_i algebra
          rw [dite_eq_right algebra]
          exact thenDecide_proved (fun found => askFound_proved found) answered
      · rename_i equations
        rw [dite_eq_right equations]
        exact thenDecide_proved (fun found => askFound_proved found) answered
    · rw [ite_eq_right ‹_›]
      split at answered
      · exact thenDecide_proved (fun found => askFound_proved found) answered
      · exact thenDecide_proved (fun found => askFound_proved found) answered

/-- **What `askKnown` refutes fails**, in the reading of the forms the executable knows. -/
theorem askKnown_refuted {language : LanguageDef.Source} {fuel : ℕ} {formula : Formula 0} {term : Pattern}
    {hintBound budget : ℕ} {evidence : Evidence}
    (answered : askKnown language fuel formula term hintBound budget = .refuted evidence) :
    ¬ (referenceStructure RelationEnv.empty language (formsReading (formsOf language fuel))).sat Env.closed formula
      term := by
  unfold askKnown at answered
  unfold formsOf
  split at answered
  · exact thenDecide_refuted (fun found => askFound_refuted found) answered
  · unfold bagFormsOf bagFormsIn
    split at answered
    · rw [ite_eq_left ‹_›]
      split at answered
      · rename_i noEquations
        rw [dite_eq_left noEquations]
        split at answered
        · rename_i noAlgebra
          rw [dite_eq_left noAlgebra]
          split at answered
          · rename_i guarded
            rw [dite_eq_left guarded]
            exact thenDecide_refuted (fun found => askFound_refuted found) answered
          · rename_i unguarded
            rw [dite_eq_right unguarded]
            split at answered
            · rename_i judged
              rw [dite_eq_left judged]
              exact thenDecide_refuted (fun found => askFound_refuted found) answered
            · rename_i unjudged
              rw [dite_eq_right unjudged]
              exact thenDecide_refuted (fun found => askFound_refuted found) answered
        · rename_i algebra
          rw [dite_eq_right algebra]
          exact thenDecide_refuted (fun found => askFound_refuted found) answered
      · rename_i equations
        rw [dite_eq_right equations]
        exact thenDecide_refuted (fun found => askFound_refuted found) answered
    · rw [ite_eq_right ‹_›]
      split at answered
      · exact thenDecide_refuted (fun found => askFound_refuted found) answered
      · exact thenDecide_refuted (fun found => askFound_refuted found) answered

/-- **The answer** of the front door, with the settings' fuel and hint, and what the executable knows for the
language (`askKnown`). It asks the language with its fitting scoped steps written as congruences (`flattenScoped`),
which has the same native types, so that strategies reading congruences apply to congruences under binders in core
form. -/
def answerWith (settings : Settings) (language : LanguageDef.Source) (formula : Formula 0) (term : Pattern) (budget : ℕ) :
    Answer :=
  askKnown (flattenScoped language) settings.fuel formula term settings.hintBound budget

section Soundness

variable {settings : Settings} {language : LanguageDef.Source} {formula : Formula 0} {term : Pattern} {budget : ℕ}
  {evidence : Evidence}

/-- **What the executable establishes holds of the language read from the file**, in the reading of its forms. -/
theorem answerWith_proved (answered : answerWith settings language formula term budget = .proved evidence)
    (reference : (formsReading (formsOf (flattenScoped language) settings.fuel)).rules = .reference) :
    (referenceStructure RelationEnv.empty language (formsReading (formsOf (flattenScoped language) settings.fuel))).sat
      Env.closed formula term :=
  (sat_flattenScoped_iff RelationEnv.empty language _ reference Env.closed formula term).mp (askKnown_proved answered)

/-- **What the executable refutes fails of the language read from the file**, in the reading of its forms. -/
theorem answerWith_refuted (answered : answerWith settings language formula term budget = .refuted evidence)
    (reference : (formsReading (formsOf (flattenScoped language) settings.fuel)).rules = .reference) :
    ¬ (referenceStructure RelationEnv.empty language (formsReading (formsOf (flattenScoped language) settings.fuel))).sat
      Env.closed formula term := fun holds =>
  askKnown_refuted answered ((sat_flattenScoped_iff RelationEnv.empty language _ reference Env.closed formula term).mpr holds)

end Soundness

/-! ## Languages run in the environment of their definitions -/

open Mettapedia.Languages.ProcessCalculi.CCS.Recursive (Definition admits definitionsEnv ccsRecCalc)

/-- **Ask CCS with recursion in the environment of admitted definitions**: with the canonical forms its theorems
certify, then, for a question the search leaves open, its modal decider, which answers its partners' labels and named
terms. -/
def askRecursive (definitions : List Definition) (admitted : admits definitions = true) (fuel : ℕ) (formula : Formula 0)
    (term : Pattern) (hintBound budget : ℕ) : Answer :=
  thenDecide (CCSRecPartners.decider admitted) formula term
    (askFound (definitionsEnv definitions) ccsRecCalc fuel formula term hintBound budget
      (some (CCSRecForms.forms admitted fuel)))

/-- **What `askRecursive` establishes holds** of CCS with recursion in the environment of the definitions. -/
theorem askRecursive_proved {definitions : List Definition} {admitted : admits definitions = true} {fuel : ℕ}
    {formula : Formula 0} {term : Pattern} {hintBound budget : ℕ} {evidence : Evidence}
    (answered : askRecursive definitions admitted fuel formula term hintBound budget = .proved evidence) :
    (referenceStructure (definitionsEnv definitions) ccsRecCalc CCSRecForms.reading).sat Env.closed formula term :=
  thenDecide_proved (fun found => askFound_proved found) answered

/-- **What `askRecursive` refutes fails** of CCS with recursion in the environment of the definitions. -/
theorem askRecursive_refuted {definitions : List Definition} {admitted : admits definitions = true} {fuel : ℕ}
    {formula : Formula 0} {term : Pattern} {hintBound budget : ℕ} {evidence : Evidence}
    (answered : askRecursive definitions admitted fuel formula term hintBound budget = .refuted evidence) :
    ¬ (referenceStructure (definitionsEnv definitions) ccsRecCalc CCSRecForms.reading).sat Env.closed formula term :=
  thenDecide_refuted (fun found => askFound_refuted found) answered

/-! ## Definitions beside a language

CCS with recursion is asked in the environment of its definitions: a program, given beside the language, not part of
it. A definitions file writes one definition a line: its arity, then its summands in the executable's term syntax, the
parameters as bound variables, `1 | (CAct (bvar 0) (CCall CZ (CArgCons (bvar 0) CArgNil)))`. A call names its constant
by the definition's position, `CZ`, `(CS CZ)`, …. Blank lines and lines starting with `#` are skipped. -/

/-- **Definitions as text**, one a line. -/
def definitionsText (definitions : List Definition) : String :=
  String.join (definitions.map fun definition =>
    " | ".intercalate (toString definition.arity :: definition.guards.map patternText) ++ "\n")

/-- **Definitions from a text**, as `definitionsText` writes them. -/
def readDefinitions (text : String) : Except String (List Definition) :=
  (text.splitOn "\n").filterMap (fun line =>
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty || trimmed.startsWith "#" then none else some trimmed)
    |>.mapM fun line =>
      match (line.splitOn "|").map (·.trimAscii.toString) with
      | arity :: guards =>
        match arity.toNat? with
        | some arity => do pure ⟨arity, ← guards.mapM readPattern⟩
        | none => .error s!"not an arity: {arity}"
      | [] => .error s!"a definition needs its arity: {line}"

/-- The displayed status of an answer. -/
def display : Answer → String
  | .proved evidence => s!"established, by {Verdicts.describe evidence}"
  | .refuted evidence => s!"refuted, by {Verdicts.describe evidence}"
  | .unknown rounds => s!"suspended after {rounds} rounds"

/-! ## Resumed answers

The search is resumed from one budget to the next with the progress of the question (`Resumption.Progress`), grown
with the canonical forms the executable knows, so that a resumed question answers as asking afresh with all the rounds
(`Resumption.resumed_answer`); then what it leaves open is settled as `askKnown` settles it (`settleKnown`). So each
resumed answer is the executable's answer at its budget (`answers_eq`). -/

section Resumed

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {fuel : ℕ}
  {signature : Mettapedia.OSLF.Framework.FiniteModels.Signature} {formula : Formula 0} {term : Pattern}

/-- The answers at the budgets that follow, each from the progress resumed to it and settled at it. -/
def resumeAnswers (settle : ℕ → Answer → Answer) (forms : Option (CanonicalForms relEnv language fuel))
    (hint : Option CertificateCandidate) (progress : Progress language signature formula term) :
    List ℕ → List (ℕ × Answer)
  | [] => []
  | budget :: rest =>
    let resumed := progress.resume relEnv fuel (canonOf forms) (presentationsOf forms)
      (budget - progress.rounds) (rulesOf forms)
    (resumed.rounds, settle resumed.rounds (resumed.answer relEnv fuel forms hint)) ::
      resumeAnswers settle forms hint resumed rest

/-- **Each resumed answer is the answer afresh**, from a progress grown with the forms. -/
theorem resumeAnswers_eq (settle : ℕ → Answer → Answer) (forms : Option (CanonicalForms relEnv language fuel))
    (hint : Option CertificateCandidate) :
    ∀ (budgets : List ℕ) (rounds : ℕ) (entry : ℕ × Answer),
      entry ∈ resumeAnswers settle forms hint
        (Progress.at relEnv language fuel signature formula term (canonOf forms) (presentationsOf forms)
          rounds (rulesOf forms)) budgets →
      entry.2 = settle entry.1 (ask relEnv signature language fuel formula term hint entry.1 forms)
  | [], _, _, member => by simp [resumeAnswers] at member
  | budget :: rest, rounds, entry, member => by
    simp only [resumeAnswers, List.mem_cons] at member
    rw [resume_at (rules := rulesOf forms)] at member
    rcases member with rfl | later
    · exact congrArg (settle _) (answer_at _ _ _ _ _)
    · exact resumeAnswers_eq settle forms hint rest _ entry later

end Resumed

/-- **What the executable settles of an answer its search leaves open**, at a budget: the deciders `askKnown` takes for
the language. -/
def settleKnown (language : LanguageDef.Source) (fuel : ℕ) (formula : Formula 0) (term : Pattern) (budget : ℕ) :
    Answer → Answer :=
  match certifiedProfileOf language fuel with
  | some profile =>
    let forms := profile.forms
    thenDecide ((profile.decider budget).orElse
        (sortsOf language fuel budget (some forms) (rfl : FormsFor (some forms) forms.reading))) formula term
  | none =>
    if hasBags language then
      if noEquations : language.equations = [] then
        if noAlgebra : language.hasAlgebraDeclarations = false then
          if guarded : language.rewrites.all BagForms.guardedRule = true then
            thenDecide
              (modalDecider (bagSuccessors fuel noEquations noAlgebra guarded)
                (((partsDecider (fuel := fuel) (presentations := List.singleton) (BagForms.canonical noEquations noAlgebra)
                  (BagForms.coherent noEquations noAlgebra guarded fuel) (BagForms.parts noEquations noAlgebra)
                  budget).orElse (namedDecider _ _ (BagForms.canonical noEquations noAlgebra))).orElse
                  (sortsOf language fuel budget (some (BagForms.forms noEquations noAlgebra guarded fuel)) rfl)))
              formula term
          else if judged : language.rewrites.all BagForms.judgmentRule = true then
            thenDecide
              ((partsDecider (fuel := fuel) (presentations := List.singleton) (BagForms.canonical noEquations noAlgebra)
                (BagForms.coherentJudgments noEquations noAlgebra BagForms.respectsQueries_empty BagForms.tuplesSetFree_empty judged fuel)
                (BagForms.parts noEquations noAlgebra) budget).orElse
                (sortsOf language fuel budget (some (BagForms.formsJudgments noEquations noAlgebra BagForms.respectsQueries_empty BagForms.tuplesSetFree_empty judged fuel)) rfl))
              formula term
          else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
        else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
      else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term
    else if free : language.isEquationFree = true then
      thenDecide (modalDecider (equationFreeSuccessors fuel free)
          (((equationFreeDecider free fuel budget).orElse (staticDecider free)).orElse
            (sortsOf language fuel budget none (formsFor_none (reading := .syntax)))))
        formula term
    else thenDecide (sortsOf language fuel budget none (formsFor_none (reading := .syntax))) formula term

/-- **`askKnown` is the search with the forms the executable knows, settled.** -/
theorem askKnown_eq (language : LanguageDef.Source) (fuel : ℕ) (formula : Formula 0) (term : Pattern) (hintBound budget : ℕ) :
    askKnown language fuel formula term hintBound budget =
      settleKnown language fuel formula term budget
        (askFound RelationEnv.empty language fuel formula term hintBound budget (formsOf language fuel)) := by
  unfold askKnown settleKnown formsOf bagFormsOf bagFormsIn
  cases certifiedProfileOf language fuel with
  | some forms => rfl
  | none => split_ifs <;> rfl

/-- The general search accepts evidence only for the reference reading
or a behavioural formula covered by its canonical forms. Other queries
pass directly to the decider at their requested budget. -/
def needsProgress {env : RelationEnv} {language : LanguageDef.Source} {fuel : ℕ}
    (forms : Option (CanonicalForms env language fuel)) (formula : Formula 0) : Bool :=
  formsReference forms || forms.any fun profile => formula.behaviouralIn profile.labels

theorem askFound_without_progress {env : RelationEnv} {language : LanguageDef.Source} {fuel : ℕ}
    {forms : Option (CanonicalForms env language fuel)} {formula : Formula 0}
    (unused : needsProgress forms formula = false) (term : Pattern) (hintBound budget : ℕ) :
    askFound env language fuel formula term hintBound budget forms = .unknown budget := by
  have pair := Bool.or_eq_false_iff.mp unused
  have positive : ∀ e : Evidence, e.establishes env (signatureOf language) language fuel formula term forms = false := by
    intro e
    cases e <;> simp only [Evidence.establishes, pair.1, Bool.false_and]
    cases forms with
    | none => rfl
    | some profile =>
      have no : formula.behaviouralIn profile.labels = false := pair.2
      simp [no]
  have negative : ∀ e : Evidence, e.refutes env (signatureOf language) language fuel formula term forms = false := by
    intro e
    cases e <;> simp only [Evidence.refutes, pair.1, Bool.false_and]
    cases forms with
    | none => rfl
    | some profile =>
      have no : formula.behaviouralIn profile.labels = false := pair.2
      simp [no]
  have absent (xs : List Evidence) : xs.find? (fun _ => false) = none :=
    List.find?_eq_none.mpr (by simp)
  simp [askFound, ask, funext positive, funext negative, absent]

/-- **Ask the front door** about a term of a language, at each budget in turn, resuming the question's progress from
one budget to the next, grown with the canonical forms the executable knows, and settling each answer as `askKnown`
does. -/
def answers (settings : Settings) (language : LanguageDef.Source) (formula : Formula 0) (term : Pattern) (budgets : List ℕ) :
    List (ℕ × Answer) :=
  let language := flattenScoped language
  let forms := formsOf language settings.fuel
  let settle := fun budget => settleKnown language settings.fuel formula term budget
  if needsProgress forms formula then
    let signature := signatureOf language
    let hint := findHint signature language formula term settings.hintBound
    match budgets with
    | [] => []
    | first :: rest =>
      let start := Progress.at RelationEnv.empty language settings.fuel signature formula term (canonOf forms)
        (presentationsOf forms) first (rulesOf forms)
      (first, settle first (start.answer RelationEnv.empty settings.fuel forms hint)) ::
        resumeAnswers settle forms hint start rest
  else budgets.map fun budget => (budget, settle budget (.unknown budget))

/-- **Every resumed answer is the executable's answer at its budget**: resuming from one budget to the next answers as
asking afresh. -/
theorem answers_eq (settings : Settings) (language : LanguageDef.Source) (formula : Formula 0) (term : Pattern)
    (budgets : List ℕ) :
    ∀ entry ∈ answers settings language formula term budgets,
      entry.2 = answerWith settings language formula term entry.1 := by
  intro entry member
  simp only [answers] at member
  rw [answerWith, askKnown_eq]
  by_cases needed : needsProgress (formsOf (flattenScoped language) settings.fuel) formula = true
  · rw [ite_eq_left needed] at member
    split at member
    · simp at member
    · simp only [List.mem_cons] at member
      rcases member with rfl | later
      · simp only
        rw [answer_at]
        rfl
      · rw [resumeAnswers_eq _ _ _ _ _ entry later]
        rfl
  · rw [ite_eq_right needed] at member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    rw [askFound_without_progress (Bool.eq_false_iff.mpr needed)]

/-- **Ask CCS with recursion** in the environment of admitted definitions, at each budget in turn, resuming the
question's progress from one budget to the next, grown with the forms certified for that environment, and settling each
answer with its decider, as `askRecursive` does. -/
def answersRecursive (definitions : List Definition) (admitted : admits definitions = true) (settings : Settings)
    (formula : Formula 0) (term : Pattern) (budgets : List ℕ) : List (ℕ × Answer) :=
  let signature := signatureOf ccsRecCalc
  let hint := findHint signature ccsRecCalc formula term settings.hintBound
  let forms := some (CCSRecForms.forms admitted settings.fuel)
  let settle := fun (_ : ℕ) => thenDecide (CCSRecPartners.decider admitted) formula term
  match budgets with
  | [] => []
  | first :: rest =>
    let start := Progress.at (definitionsEnv definitions) ccsRecCalc settings.fuel signature formula term
      (canonOf forms) (presentationsOf forms) first (rulesOf forms)
    (first, settle first (start.answer (definitionsEnv definitions) settings.fuel forms hint)) ::
      resumeAnswers settle forms hint start rest

/-- **Every resumed answer of CCS with recursion is `askRecursive`'s at its budget.** -/
theorem answersRecursive_eq (definitions : List Definition) (admitted : admits definitions = true)
    (settings : Settings) (formula : Formula 0) (term : Pattern) (budgets : List ℕ) :
    ∀ entry ∈ answersRecursive definitions admitted settings formula term budgets,
      entry.2 = askRecursive definitions admitted settings.fuel formula term settings.hintBound entry.1 := by
  intro entry member
  unfold answersRecursive at member
  unfold askRecursive askFound
  split at member
  · simp at member
  · simp only [List.mem_cons] at member
    rcases member with rfl | later
    · simp only
      rw [answer_at]
    · exact resumeAnswers_eq _ _ _ _ _ entry later

/-! ## Languages run beside tables -/

open Mettapedia.GSLT.LanguageDef.DecidableRelations (Table tablesEnv isFirstOrderList isFirstOrderList_iff_firstOrder)

/-- **Ask a language in a relation environment that answers modulo the bag laws**: with its sorted bags, when it has
them, then, for a question the search leaves open, the bag parts decider (and, for guarded rules, the modal decider
over its sorted successors), then the witness deciders. -/
def askIn (relEnv : RelationEnv) (respects : BagForms.RespectsQueries relEnv) (tuplesFree : BagForms.TuplesSetFree relEnv)
    (language : LanguageDef.Source) (fuel : ℕ) (formula : Formula 0) (term : Pattern) (hintBound budget : ℕ) : Answer :=
  if hasBags language then
    if noEquations : language.equations = [] then
      if noAlgebra : language.hasAlgebraDeclarations = false then
        if guarded : language.rewrites.all BagForms.guardedRule = true then
          thenDecide
            (modalDecider (bagSuccessors fuel noEquations noAlgebra guarded)
              ((partsDecider (fuel := fuel) (presentations := List.singleton) (BagForms.canonical noEquations noAlgebra)
                (BagForms.coherent noEquations noAlgebra guarded fuel) (BagForms.parts noEquations noAlgebra)
                budget).orElse
                (sortsIn relEnv language fuel budget (some (BagForms.forms noEquations noAlgebra guarded fuel)) rfl)))
            formula term
            (askFound relEnv language fuel formula term hintBound budget
              (some (BagForms.forms noEquations noAlgebra guarded fuel)))
        else if judged : language.rewrites.all BagForms.judgmentRule = true then
          thenDecide
            ((partsDecider (fuel := fuel) (presentations := List.singleton) (BagForms.canonical noEquations noAlgebra)
              (BagForms.coherentJudgments noEquations noAlgebra respects tuplesFree judged fuel)
              (BagForms.parts noEquations noAlgebra) budget).orElse
              (sortsIn relEnv language fuel budget (some (BagForms.formsJudgments noEquations noAlgebra respects tuplesFree judged fuel)) rfl))
            formula term
            (askFound relEnv language fuel formula term hintBound budget
              (some (BagForms.formsJudgments noEquations noAlgebra respects tuplesFree judged fuel)))
        else thenDecide (sortsIn relEnv language fuel budget none (formsFor_none (reading := .syntax))) formula term
          (askFound relEnv language fuel formula term hintBound budget none)
      else thenDecide (sortsIn relEnv language fuel budget none (formsFor_none (reading := .syntax))) formula term
        (askFound relEnv language fuel formula term hintBound budget none)
    else thenDecide (sortsIn relEnv language fuel budget none (formsFor_none (reading := .syntax))) formula term
      (askFound relEnv language fuel formula term hintBound budget none)
  else thenDecide (sortsIn relEnv language fuel budget none (formsFor_none (reading := .syntax))) formula term
    (askFound relEnv language fuel formula term hintBound budget none)

section InEnvironment

variable {relEnv : RelationEnv} {respects : BagForms.RespectsQueries relEnv} {tuplesFree : BagForms.TuplesSetFree relEnv}
  {language : LanguageDef.Source} {fuel : ℕ} {formula : Formula 0} {term : Pattern} {hintBound budget : ℕ}
  {evidence : Evidence}

/-- **What `askIn` establishes holds** in the environment, in the reading of its sorted bags. -/
theorem askIn_proved
    (answered : askIn relEnv respects tuplesFree language fuel formula term hintBound budget = .proved evidence) :
    (referenceStructure relEnv language (formsReading (bagFormsIn relEnv respects tuplesFree language fuel))).sat
      Env.closed formula term := by
  unfold askIn at answered
  unfold bagFormsIn
  split at answered
  · rw [ite_eq_left ‹_›]
    split at answered
    · rename_i noEquations
      rw [dite_eq_left noEquations]
      split at answered
      · rename_i noAlgebra
        rw [dite_eq_left noAlgebra]
        split at answered
        · rename_i guarded
          rw [dite_eq_left guarded]
          exact thenDecide_proved (fun found => askFound_proved found) answered
        · rename_i unguarded
          rw [dite_eq_right unguarded]
          split at answered
          · rename_i judged
            rw [dite_eq_left judged]
            exact thenDecide_proved (fun found => askFound_proved found) answered
          · rename_i unjudged
            rw [dite_eq_right unjudged]
            exact thenDecide_proved (fun found => askFound_proved found) answered
      · rename_i algebra
        rw [dite_eq_right algebra]
        exact thenDecide_proved (fun found => askFound_proved found) answered
    · rename_i equations
      rw [dite_eq_right equations]
      exact thenDecide_proved (fun found => askFound_proved found) answered
  · rw [ite_eq_right ‹_›]
    exact thenDecide_proved (fun found => askFound_proved found) answered

/-- **What `askIn` refutes fails** in the environment, in the reading of its sorted bags. -/
theorem askIn_refuted
    (answered : askIn relEnv respects tuplesFree language fuel formula term hintBound budget = .refuted evidence) :
    ¬ (referenceStructure relEnv language (formsReading (bagFormsIn relEnv respects tuplesFree language fuel))).sat
      Env.closed formula term := by
  unfold askIn at answered
  unfold bagFormsIn
  split at answered
  · rw [ite_eq_left ‹_›]
    split at answered
    · rename_i noEquations
      rw [dite_eq_left noEquations]
      split at answered
      · rename_i noAlgebra
        rw [dite_eq_left noAlgebra]
        split at answered
        · rename_i guarded
          rw [dite_eq_left guarded]
          exact thenDecide_refuted (fun found => askFound_refuted found) answered
        · rename_i unguarded
          rw [dite_eq_right unguarded]
          split at answered
          · rename_i judged
            rw [dite_eq_left judged]
            exact thenDecide_refuted (fun found => askFound_refuted found) answered
          · rename_i unjudged
            rw [dite_eq_right unjudged]
            exact thenDecide_refuted (fun found => askFound_refuted found) answered
      · rename_i algebra
        rw [dite_eq_right algebra]
        exact thenDecide_refuted (fun found => askFound_refuted found) answered
    · rename_i equations
      rw [dite_eq_right equations]
      exact thenDecide_refuted (fun found => askFound_refuted found) answered
  · rw [ite_eq_right ‹_›]
    exact thenDecide_refuted (fun found => askFound_refuted found) answered

end InEnvironment

/-- The selected reading in a supplied environment. The registered
interpretation acts on the exact file presentation. The generic bag
route uses the flattened congruence presentation. -/
def tableReading (relEnv : RelationEnv) (respects : BagForms.RespectsQueries relEnv)
    (tuplesFree : BagForms.TuplesSetFree relEnv) (language : LanguageDef.Source) (fuel : ℕ) : LanguageReading :=
  match certifiedProfileIn relEnv language fuel with
  | some profile => profile.forms.reading
  | none => formsReading (bagFormsIn relEnv respects tuplesFree (flattenScoped language) fuel)

theorem bagFormsIn_reference (relEnv : RelationEnv) (respects : BagForms.RespectsQueries relEnv)
    (tuplesFree : BagForms.TuplesSetFree relEnv) (language : LanguageDef.Source) (fuel : ℕ) :
    (formsReading (bagFormsIn relEnv respects tuplesFree language fuel)).rules = .reference := by
  unfold bagFormsIn
  split_ifs <;> rfl

/-- Ask in the supplied environment. An unrelated table cannot displace
a certified reflective reading that is valid for this environment. -/
def answerIn (relEnv : RelationEnv) (respects : BagForms.RespectsQueries relEnv)
    (tuplesFree : BagForms.TuplesSetFree relEnv) (settings : Settings) (language : LanguageDef.Source) (formula : Formula 0)
    (term : Pattern) (budget : ℕ) : Answer :=
  match certifiedProfileIn relEnv language settings.fuel with
  | some profile =>
    thenDecide ((profile.decider budget).orElse
      (sortsIn relEnv language settings.fuel budget (some profile.forms) rfl)) formula term
      (askFound relEnv language settings.fuel formula term settings.hintBound budget (some profile.forms))
  | none =>
    askIn relEnv respects tuplesFree (flattenScoped language) settings.fuel formula term settings.hintBound budget

theorem answerIn_proved {relEnv : RelationEnv} {respects : BagForms.RespectsQueries relEnv}
    {tuplesFree : BagForms.TuplesSetFree relEnv} {settings : Settings}
    {language : LanguageDef.Source} {formula : Formula 0} {term : Pattern} {budget : ℕ} {evidence : Evidence}
    (answered : answerIn relEnv respects tuplesFree settings language formula term budget = .proved evidence) :
    (referenceStructure relEnv language (tableReading relEnv respects tuplesFree language settings.fuel)).sat
      Env.closed formula term := by
  unfold answerIn at answered
  unfold tableReading
  cases active : certifiedProfileIn relEnv language settings.fuel with
  | some profile =>
    rw [active] at answered
    exact thenDecide_proved (fun found => askFound_proved found) answered
  | none =>
    rw [active] at answered
    exact (sat_flattenScoped_iff relEnv language _ (bagFormsIn_reference _ _ _ _ _) Env.closed formula term).mp
      (askIn_proved answered)

theorem answerIn_refuted {relEnv : RelationEnv} {respects : BagForms.RespectsQueries relEnv}
    {tuplesFree : BagForms.TuplesSetFree relEnv} {settings : Settings}
    {language : LanguageDef.Source} {formula : Formula 0} {term : Pattern} {budget : ℕ} {evidence : Evidence}
    (answered : answerIn relEnv respects tuplesFree settings language formula term budget = .refuted evidence) :
    ¬ (referenceStructure relEnv language (tableReading relEnv respects tuplesFree language settings.fuel)).sat
      Env.closed formula term := by
  unfold answerIn at answered
  unfold tableReading
  cases active : certifiedProfileIn relEnv language settings.fuel with
  | some profile =>
    rw [active] at answered
    exact thenDecide_refuted (fun found => askFound_refuted found) answered
  | none =>
    rw [active] at answered
    exact fun holds => askIn_refuted answered
      ((sat_flattenScoped_iff relEnv language _ (bagFormsIn_reference _ _ _ _ _) Env.closed formula term).mpr holds)

/-- Add a row to the table of its relation, opening the table if it is new. -/
def addRow (tables : List Table) (relation : String) (row : List Pattern) : List Table :=
  if tables.any (·.relation == relation) then
    tables.map fun table => if table.relation == relation then { table with rows := table.rows ++ [row] } else table
  else tables ++ [{ relation, rows := [row] }]

/-- Close the table of a relation under the name of its complement, opening the table if it is new. -/
def closeTable (tables : List Table) (relation complement : String) : Except String (List Table) :=
  if relation == complement || relation == "eq" || complement == "eq" then
    .error s!"a table and its complement need distinct names other than eq: {relation}, {complement}"
  else if tables.any (fun table => table.names.contains complement) then
    .error s!"{complement} is already the name of a table or its complement"
  else if tables.any (fun table => table.relation == relation && table.complement.isSome) then
    .error s!"{relation} is closed twice"
  else if tables.any (·.relation == relation) then
    pure (tables.map fun table => if table.relation == relation then { table with complement := some complement } else table)
  else pure (tables ++ [{ relation, complement := some complement, rows := [] }])

/-- **Tables from a text**: a row is a term `(Relation argument …)`, one per line; `closed Relation Complement` closes the
table of a relation under the name of its complement. Blank lines and lines starting with `#` are skipped. -/
def readTables (text : String) : Except String (List Table) :=
  (text.splitOn "\n").foldlM (init := []) fun tables line => do
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty || trimmed.startsWith "#" then pure tables
    else match (trimmed.splitOn " ").filter (· ≠ "") with
      | ["closed", relation, complement] => closeTable tables relation complement
      | _ =>
        match readPattern trimmed with
        | .ok (.apply relation row) =>
          if relation == "eq" then .error "eq is built in, not a table"
          else if tables.any (fun table => table.complement == some relation) then
            .error s!"{relation} is the complement of a closed table and has no rows"
          else pure (addRow tables relation row)
        | .ok _ => .error s!"a row is a term (Relation argument …): {trimmed}"
        | .error problem => .error problem

/-- **The answers a language takes beside tables**: the tables read from a text, when their rows are first-order terms,
plugged in together as a relation environment that answers modulo the bag laws. -/
def withTables {α : Type} (text : String)
    (ask : (relEnv : RelationEnv) → BagForms.RespectsQueries relEnv → BagForms.TuplesSetFree relEnv → α) :
    Except String α := do
  let tables ← readTables text
  if first : (tables.all fun table => table.rows.all isFirstOrderList) = true then
    have rowsFirst := fun table member row inRows =>
      isFirstOrderList_iff_firstOrder.mp (List.all_eq_true.mp (List.all_eq_true.mp first table member) row inRows)
    pure (ask (tablesEnv tables) (BagForms.table_reads rowsFirst) (BagForms.tuplesSetFree_tablesEnv rowsFirst))
  else .error "the rows of a table are first-order terms"

/-- The answers CCS with recursion takes from a definitions text. -/
def withDefinitions {α : Type} (definitionsText : Option String)
    (ask : (definitions : List Definition) → admits definitions = true → α) : Except String α :=
  match definitionsText with
  | none => .error "CCS with recursion is asked in the environment of its definitions: give definitions=FILE"
  | some text => do
    let definitions ← readDefinitions text
    if admitted : admits definitions = true then pure (ask definitions admitted)
    else .error "the definitions are not admitted: each summand is a guard over its parameters"

/-- A requested service must actually have a binary request in the language. -/
def requests (relation : String) : Premise → Bool
  | .relationQuery r [_,_] => r == relation
  | .forAll _ _ p => requests relation p
  | _ => false

/-- These procedures use the resolved source rules, including their declared
binding spines. The fresh service is an explicit choice of relation environment.
The typed parallel reading is derived from the declarations. -/
inductive ScopedQuery (language : LanguageDef.Source) where
  | world (relation : String)
  | lexical (configuration : ScopedBags.Configuration language)
  | restricted (configuration : RestrictedBags.Configuration language)

def scopedQuery (settings : Settings) (language : LanguageDef.Source) :
    Except String (Option (ScopedQuery language)) := do
  if let some relation := settings.allocate then
    if language.rewrites.any (fun r => r.premises.any (requests relation)) then
      return some (.world relation)
    else throw s!"no binary request for {relation} in {language.name}"
  if language.hasAlgebraDeclarations && (certifiedProfileOf language settings.fuel).isNone then
    if let some conf := RestrictedBags.discover language then return some (.restricted conf)
    return (ScopedBags.discover language).map .lexical
  return none

def ScopedQuery.run {language : LanguageDef.Source} (query : ScopedQuery language) (env : RelationEnv)
    (fuel : ℕ) (f : Formula 0) (t : Pattern) (budget : ℕ) : Answer :=
  match query with
  | .world relation => WorldAllocation.answer env relation language fuel f t budget
  | .lexical conf => ScopedBags.answer conf env fuel f t budget
  | .restricted conf => RestrictedBags.answer conf env fuel f t budget

def ScopedQuery.structureAt {language : LanguageDef.Source} (query : ScopedQuery language) (env : RelationEnv)
    (t : Pattern) : NativeStructure Pattern :=
  match query with
  | .world relation => referenceStructure
      (WorldAllocation.service (Mettapedia.OSLF.MeTTaIL.Substitution.freeVars t) relation env) language .syntax
  | .lexical _ => referenceStructure env language ScopedBags.reading
  | .restricted conf => referenceStructure env (RestrictedBags.presentation language conf.block)
      (RestrictedBags.reading conf.block)

theorem ScopedQuery.proved {language : LanguageDef.Source} {query : ScopedQuery language} {env : RelationEnv}
    {fuel budget : ℕ} {f : Formula 0} {t : Pattern} {e : Evidence}
    (answered : query.run env fuel f t budget = .proved e) :
    (query.structureAt env t).sat Env.closed f t := by
  cases query with
  | world => exact WorldAllocation.answer_proved answered
  | lexical => exact ScopedBags.answer_proved answered
  | restricted => exact RestrictedBags.answer_proved answered

theorem ScopedQuery.refuted {language : LanguageDef.Source} {query : ScopedQuery language} {env : RelationEnv}
    {fuel budget : ℕ} {f : Formula 0} {t : Pattern} {e : Evidence}
    (answered : query.run env fuel f t budget = .refuted e) :
    ¬ (query.structureAt env t).sat Env.closed f t := by
  cases query with
  | world => exact WorldAllocation.answer_refuted answered
  | lexical => exact ScopedBags.answer_refuted answered
  | restricted => exact RestrictedBags.answer_refuted answered

def ScopedQuery.withEnvironment {language : LanguageDef.Source} {α : Type} (query : ScopedQuery language)
    (definitions tables : Option String) (run : RelationEnv → α) : Except String α := do
  if definitions.isSome then throw "definitions are only available for recursive CCS"
  let some text := tables | return run RelationEnv.empty
  if let .world relation := query then
    if (← readTables text).any (fun table => table.names.contains relation) then
      throw s!"the table and the allocator both supply {relation}"
  withTables text fun env _ _ => run env

/-- **The executable's answers at each budget**: a language beside tables in their environment (`answerIn`), CCS with
recursion in the environment of the definitions given beside it (`answersRecursive`), every other language in the empty
environment (`answers`). -/
def answersFor (settings : Settings) (language : LanguageDef.Source) (formula : Formula 0) (term : Pattern)
    (budgets : List ℕ) (definitionsText : Option String) (tablesText : Option String := none) :
    Except String (List (ℕ × Answer)) := do
  if let some query ← scopedQuery settings language then
    return ← query.withEnvironment definitionsText tablesText fun env =>
      budgets.map fun budget => (budget,query.run env settings.fuel formula term budget)
  match tablesText with
  | some text =>
    if definitionsText.isSome then .error "definitions and tables are not given together"
    else withTables text fun relEnv respects tuplesFree =>
      budgets.map fun budget => (budget, answerIn relEnv respects tuplesFree settings language formula term budget)
  | none =>
  if language = ccsRecCalc then
    withDefinitions definitionsText fun definitions admitted =>
      answersRecursive definitions admitted settings formula term budgets
  else
    match definitionsText with
    | some _ => .error s!"only CCS with recursion takes definitions, not {language.name}"
    | none => pure (answers settings language formula term budgets)

/-- **The executable's answer at a budget**: as `answersFor`, asked once. -/
def answerFor (settings : Settings) (language : LanguageDef.Source) (formula : Formula 0) (term : Pattern) (budget : ℕ)
    (definitionsText : Option String) (tablesText : Option String := none) : Except String Answer := do
  if let some query ← scopedQuery settings language then
    return ← query.withEnvironment definitionsText tablesText fun env =>
      query.run env settings.fuel formula term budget
  match tablesText with
  | some text =>
    if definitionsText.isSome then .error "definitions and tables are not given together"
    else withTables text fun relEnv respects tuplesFree =>
      answerIn relEnv respects tuplesFree settings language formula term budget
  | none =>
  if language = ccsRecCalc then
    withDefinitions definitionsText fun definitions admitted =>
      askRecursive definitions admitted settings.fuel formula term settings.hintBound budget
  else
    match definitionsText with
    | some _ => .error s!"only CCS with recursion takes definitions, not {language.name}"
    | none => pure (answerWith settings language formula term budget)

/-- The kind of a status: established, refuted or suspended. -/
def statusKind : Answer → String
  | .proved _ => "established"
  | .refuted _ => "refuted"
  | .unknown _ => "suspended"

/-- Whether an answer is as expected: a status (`established`, `refuted`, `suspended`), or an answer in brief (`P`
or `R` with the kind of evidence, or `open`). -/
def asExpected (expected : String) (answer : Answer) : Bool :=
  if ["established", "refuted", "suspended"].contains expected then statusKind answer == expected
  else Verdicts.answerSummary answer == expected

end Mettapedia.OSLF.NativeTypes.Product

end
