module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier
public import Mettapedia.OSLF.MeTTaIL.BinderApplications

/-!
# Printing `.module` text

`print` writes a module back in the format: imports, the module's theories and its entry. Rows are
written as `languageDef!` writes them:
- a named binder as `^x.p`, its bound variable by its name; an anonymous binder as `^.p`, its bound variable by index
  (`#0`); an abstraction parameter without a binder name as `^body:[A -> B]`;
- an application of a formal as `?f[x,y]`, an application of an abstraction as `(subst body argument)`, and the substitution for the bound variable
  of an open body as `[argument/#0]body`;
- a nullary constructor as `"Zero"`, a curried binder type as `[A -> B -> C]` (an arrow domain in parentheses);
- a variable name as `? "name"`, retaining punctuation and keywords with the same name resolution as an identifier;
- a separator item as `sep("|")`, a collection constructor's algebra as `![flatten, unit "Nil"]`, and a constructor
  declared bare as `![bare]`;
- an operator in a priorities line as a constructor's label, `priorities left "Mul" > left "Add"`;
- an equation under its name, except one with the name the reader gives an unnamed equation and no typing context,
  which is written unnamed.

`#module_roundtrip X` (in `ModuleSource.Commands`) prints `X.module`, reads the text back with the
same syntax and checks that the data is unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Printer

open Mettapedia.OSLF.MeTTaIL.Syntax

protected def quoteChar (character : Char) : List Char :=
  if character = '\n' then ['\\', 'n']
  else if character = '\t' then ['\\', 't']
  else if character = '\\' then ['\\', '\\']
  else if character = '"' then ['\\', '"']
  else if character.toNat ≤ 31 ∨ character.toNat = 127 then
    ['\\', 'x', Nat.digitChar (character.toNat / 16), Nat.digitChar (character.toNat % 16)]
  else [character]

/-- A string literal with explicit escapes for the module reader. -/
def stringLiteral (text : String) : String :=
  String.ofList ('"' :: (text.toList.flatMap Printer.quoteChar ++ ['"']))

protected def commas (parts : List String) : String := ", ".intercalate parts

/-! ## Rows -/

/-- A type as rows write it: an arrow's codomain without brackets, an arrow domain in parentheses. -/
def type : TypeExpr → String
  | .base name => name
  | .arrow domain codomain =>
      let left := match domain with
        | .arrow _ _ => "(" ++ type domain ++ ")"
        | _ => type domain
      left ++ " -> " ++ type codomain
  | .multiBinder element => type element ++ "*"
  | .collection kind element =>
      let collection := match kind with | .vec => "Vec" | .hashBag => "HashBag" | .hashSet => "HashSet"
      collection ++ "(" ++ type element ++ ")"

protected def bareName (x : String) : Bool :=
  match x.toList with
  | [] => false
  | first :: rest => Identifier.initial first && rest.all Identifier.subsequent

def application (arguments : List Pattern) (fields : List String) (fallback : String)
    (bodies : List String := []) : String :=
  match arguments with
  | .fvar name :: _ =>
    if bodies.contains name && fields.length == 2 then "(subst " ++ " ".intercalate fields ++ ")"
    else if Printer.bareName name then "?" ++ name ++ "[" ++ Printer.commas fields.tail ++ "]"
    else fallback
  | [_,_] => "(subst " ++ " ".intercalate fields ++ ")"
  | _ => fallback

/-- A pattern, with the names of the enclosing binders innermost first. Quoted constructor heads retain punctuation,
keywords and escaped literal contents. A named binder is written `^x.p` and its bound variable by its name; an
anonymous binder is written `^.p` and its bound variable by index, `#0`. A binder whose body is a collection writes
a space before the body, `^x. {…}`: `.{` is Lean's token for explicit universes. The substitution of `r` for the
bound variable `#0` of a body `b` is written `[r/#0]b`. -/
def renderPattern (forLabel : Bool) (bodies : List String) (names : List (Option String)) : Pattern → String
  | .bvar index =>
      match names[index]? with
      | some (some name) =>
        if names.findIdx? (· == some name) = some index then name else s!"#{index}"
      | _ => s!"#{index}"
  | .fvar name =>
      if forLabel then (if Printer.bareName name || name == "_" then name else "?" ++ stringLiteral name)
      else "? " ++ stringLiteral name
  | .apply label [] => stringLiteral (Pattern.displayHead label)
  | .apply label arguments =>
      let fields := arguments.map (renderPattern forLabel bodies names)
      let call := stringLiteral (Pattern.displayHead label) ++ "(" ++ Printer.commas fields ++ ")"
      if label == Pattern.evalHead then application arguments fields call bodies else call
  | .lambda binder body =>
      let head := match binder with
        | some name => s!"^{name}."
        | none => "^."
      let text := renderPattern forLabel bodies (binder :: names) body
      match body with
      | .collection .. => head ++ (if forLabel then "" else " ") ++ text
      | _ => head ++ text
  | .multiLambda count binders body =>
      let slots := if binders.isEmpty && count > 0 then toString count
                   else (if forLabel then ", " else ",").intercalate binders
      let scope := if binders.length = count then binders.reverse.map some else List.replicate count none
      let head := "^[" ++ slots ++ "]."
      let text := renderPattern forLabel bodies (scope ++ names) body
      match body with
      | .collection .. => head ++ (if forLabel then "" else " ") ++ text
      | _ => head ++ text
  | .subst body replacement =>
      "[" ++ renderPattern forLabel bodies names replacement ++ "/#0]" ++
        renderPattern forLabel bodies (if forLabel then none :: names else names) body
  | .collection kind elements rest =>
      let open_ := match kind with | .hashBag => "{" | .vec => "[" | .hashSet => "#{"
      let close := match kind with | .hashBag => "}" | .vec => "]" | .hashSet => "}"
      let items := elements.map (renderPattern forLabel bodies names) ++ (rest.map (fun name => s!"...{name}")).toList
      open_ ++ Printer.commas items ++ close
decreasing_by all_goals sizeOf_pattern_dec

def patternIn := renderPattern false
def pattern := patternIn []

theorem pattern_nullary (names : List (Option String)) (label : String) :
    pattern names (.apply label []) = stringLiteral (Pattern.displayHead label) := by
  rw [pattern,patternIn,renderPattern]

theorem pattern_free (names : List (Option String)) (name : String) :
    pattern names (.fvar name) = "? " ++ stringLiteral name := by
  rw [pattern,patternIn,renderPattern]
  rfl

theorem pattern_apply_one (names : List (Option String)) (label : String) (child : Pattern)
    (ordinary : label ≠ Pattern.evalHead) :
    pattern names (.apply label [child]) =
      stringLiteral (Pattern.displayHead label) ++ "(" ++ pattern names child ++ ")" := by
  rw [pattern,patternIn,renderPattern] <;> simp [ordinary, Printer.commas]

def premiseIn (bodies : List String) : Premise → String
  | .freshness condition =>
      match condition.term with
      | .collection .hashBag [] (some rest) => s!"{condition.varName} # ...{rest}"
      | term => s!"{condition.varName} # {patternIn bodies [] term}"
  | .congruence source target => s!"{patternIn bodies [] source} ~> {patternIn bodies [] target}"
  | .scopedStep step =>
      s!"scopedStep([{Printer.commas (step.binders.map type)}], {type step.resultType}, " ++
        s!"{patternIn bodies [] step.source}, {patternIn bodies [] step.target})"
  | .relationQuery relation arguments => s!"{stringLiteral relation}({Printer.commas (arguments.map (patternIn bodies []))})"
  | .forAll collection param body => s!"forAll({collection}, {param}, {premiseIn (bodies.erase param) body})"

def premise := premiseIn []

def termParam : TermParam → String
  | .simple name sort => s!"{name}:{type sort}"
  | .abstractionNamed none name sort => s!"^{name}:[{type sort}]"
  | .abstractionNamed (some binder) name sort => s!"^{binder}.{name}:[{type sort}]"
  | .multiAbstractionNamed binders name sort => s!"^[{",".intercalate binders}].{name}:[{type sort}]"

mutual

def syntaxOp : SyntaxPatternOp → String
  | .var name => name
  | .sep collection separator none => s!"{collection}.*sep({stringLiteral separator})"
  | .sep _ separator (some source) => s!"{syntaxOp source}.*sep({stringLiteral separator})"
  | .zip left right => s!"*zip({left}, {right})"
  | .map source params body => s!"{syntaxOp source}.*map(|{Printer.commas params}| {" ".intercalate (body.map syntaxItem)})"
  | .opt inner => s!"*opt({" ".intercalate (inner.map syntaxItem)})"

def syntaxItem : SyntaxItem → String
  | .terminal text => stringLiteral text
  | .nonTerminal name => name
  | .separator text => s!"sep({stringLiteral text})"
  | .delimiter left right => stringLiteral left ++ " " ++ stringLiteral right
  | .op op => syntaxOp op

end

/-- A constructor's syntax: a nonterminal followed by its delimiters is written `n.*delim("(", ")")`, as it is read.
(A delimiter after anything else has no spelling of its own; the reader makes one only after a nonterminal.) -/
def syntaxItems : List SyntaxItem → List String
  | .nonTerminal name :: .delimiter left right :: rest =>
      s!"{name}.*delim({stringLiteral left}, {stringLiteral right})" :: syntaxItems rest
  | item :: rest => syntaxItem item :: syntaxItems rest
  | [] => []

def evalPolicy : Option TermEvalPolicy → String
  | none => ""
  | some .rewrite => " ![rewrite]"
  | some .fold => " ![fold]"
  | some .oracle => " ![oracle]"

/-- A collection constructor's algebra and declared representation: `![flatten]`, `![flatten, unit "Nil"]`,
`![unit "Nil"]`, `![]` for neither law; `bare` first among the words when the constructor is declared bare,
`![bare]` with no algebra. (A constructor declared bare with an algebra of neither law has no spelling.) -/
def algebra (algebra : Option CollectionAlgebra) (bare : Bool := false) : String :=
  let laws := match algebra with
    | none => []
    | some { flatten, unit } => (if flatten then ["flatten"] else []) ++ (if unit.isSome then ["unit"] else [])
  let words := (if bare then ["bare"] else []) ++ laws
  let label := match algebra with
    | some { unit := some unit, .. } => " " ++ stringLiteral (Pattern.displayHead unit)
    | _ => ""
  if algebra.isNone && !bare then "" else " ![" ++ Printer.commas words ++ label ++ "]"

def presentationPart : PresentationRows.Part → String
  | .literal v => stringLiteral v
  | .category c => c
  | .listCategory c => "[" ++ c ++ "]"

def productionRow (label category : String) (items : List PresentationRows.Part) :=
  Pattern.displayHead label ++ " . " ++ category ++ " ::= " ++ " ".intercalate (items.map presentationPart) ++ ";"

/-- The delimiter is a single quote. A double quote in the character
payload is written literally, as required by the LBNF character lexer. -/
protected def regexChar (c : Char) : String :=
  let encoded := if c = '\'' || c = '\\' then ['\\', c]
    else if c = '\n' then ['\\', 'n'] else if c = '\t' then ['\\', 't']
    else if c = '\r' then ['\\', 'r'] else if c.toNat = 12 then ['\\', 'f'] else [c]
  String.ofList ('\'' :: encoded ++ ['\''])

protected def regexItem : PresentationRows.RegexItem → String
  | .character c => Printer.regexChar c
  | .stringLit text => String.ofList ('"' :: (text.toList.flatMap (fun c =>
      if c.toNat = 12 then ['\\', 'f'] else if c = '\r' then ['\\', 'r'] else Printer.quoteChar c) ++ ['"']))
  | .name value | .punctuation value => value

def directive : PresentationRows.Directive → String
  | .comment start stop => "comment " ++ stringLiteral start ++ (stop.map (fun d => " " ++ stringLiteral d)).getD "" ++ ";"
  | .token category expression => "token " ++ category ++ " " ++ " ".intercalate (expression.map Printer.regexItem) ++ ";"
  | .separator min category sep => "separator " ++ (if min then "nonempty " else "") ++ category ++ " " ++ stringLiteral sep ++ ";"
  | .terminator min category sep => "terminator " ++ (if min then "nonempty " else "") ++ category ++ " " ++ stringLiteral sep ++ ";"
  | .coercions category levels => "coercions " ++ category ++ " " ++ toString levels ++ ";"
  | .layout words => "layout " ++ Printer.commas (words.map stringLiteral) ++ ";"
  | .layoutStop words => "layout stop " ++ Printer.commas (words.map stringLiteral) ++ ";"
  | .layoutToplevel => "layout toplevel;"

/-- The operators of one level, behind the side from which they repeat. -/
def priorityGroup (group : PriorityOrder.Group String) : String :=
  (match group.side with
    | none => ""
    | some .left => "left "
    | some .right => "right ") ++
    Printer.commas (group.members.map fun label => stringLiteral (Pattern.displayHead label))

/-- A line `priorities right "Pow" > left "Mul", "Div";`, the tightest group first. -/
def priorities (line : PriorityOrder.Line String) : String :=
  "priorities " ++ " > ".intercalate (List.map priorityGroup line) ++ ";"

def rule (row : GrammarRule) (bare : Bool := false) : String := Id.run do
  if !bare && row.params.any (fun p => p.bodyName.startsWith "argument:") then
    if let some items := PresentationRows.parts? row then return productionRow row.label row.category items
  let representation := match row.collectionRepresentation with
    | .bare => ""
    | .wrapped => " ![wrapped]"
  return s!"{stringLiteral (Pattern.displayHead row.label)} . {Printer.commas (row.params.map termParam)} |- {" ".intercalate (syntaxItems row.syntaxPattern)} : " ++
    s!"{row.category}{evalPolicy row.evalPolicy?}{representation}{algebra row.algebra? bare};"

protected def guarded (premises : List Premise) (body : String) : String :=
  if premises.isEmpty then body else s!"if {Printer.commas (premises.map premise)} then {body}"

/-- Whether an equation's name is the one the reader gives an unnamed equation, `Theory:equation:i`. -/
def generatedEquationName (name : String) : Bool :=
  match name.splitOn ":equation:" with
  | [owner, index] => !owner.isEmpty && !index.isEmpty && index.all Char.isDigit
  | _ => false

/-- An equation: unnamed, `l == r;`, when its name is the reader's for an unnamed equation and it has no typing
context; otherwise under its name. -/
def equation (row : Equation) : String :=
  let bodies := Mettapedia.OSLF.MeTTaIL.CoreReduction.bodyNames row.typeContext
  if row.typeContext.isEmpty && generatedEquationName row.name then
    Printer.guarded row.premises s!"{patternIn bodies [] row.left} == {patternIn bodies [] row.right};"
  else
    let context := Printer.commas (row.typeContext.map fun (name, sort) => s!"{name}:{type sort}")
    let conditions := if row.premises.isEmpty then "" else " | " ++ Printer.commas (row.premises.map (premiseIn bodies))
    s!"{stringLiteral row.name} . {context}{conditions} |- {patternIn bodies [] row.left} = {patternIn bodies [] row.right};"

def rewrite (row : RewriteRule) : String :=
  let bodies := Mettapedia.OSLF.MeTTaIL.CoreReduction.bodyNames row.typeContext
  let context := Printer.commas (row.typeContext.map fun (name, sort) => s!"{name}:{type sort}")
  let conditions := if row.premises.isEmpty then "" else " | " ++ Printer.commas (row.premises.map (premiseIn bodies))
  s!"{stringLiteral row.name} . {context}{conditions} |- {patternIn bodies [] row.left} ~> {patternIn bodies [] row.right};"

/-! ## Modules -/

protected def blockLines (title : String) (rows : List String) : List String :=
  [title ++ " {"] ++ rows.map ("  " ++ ·) ++ ["}"]

/-- A type row: the sort, with its carrier when it is not the abstract syntax. CeTTa's core names the builtin
carriers `String`, `Int` and `Bool`; the token carriers keep the names of `languageDef!`. -/
def typeRow (declaration : TypeDecl) : String :=
  match declaration.carrier with
  | .ast => declaration.name ++ ";"
  | .builtinString => declaration.name ++ " = String;"
  | .builtinInt => declaration.name ++ " = Int;"
  | .builtinBool => declaration.name ++ " = Bool;"
  | .tokenLabel => declaration.name ++ " = label;"
  | .tokenRaw => declaration.name ++ " = raw;"
  | .tokenProof => declaration.name ++ " = proofTok;"
  | .tokenPath => declaration.name ++ " = path;"

def block : Block → List String
  | .types declarations => Printer.blockLines "Types" (declarations.map typeRow)
  | .exports rows => Printer.blockLines "Exports" (rows.map fun row => match row.renamed with
      | none => row.sort ++ ";"
      | some target => s!"{row.sort} => {target};")
  | .terms rows bare lines => Printer.blockLines "Terms"
      ((rows.map fun row => rule row (bare.contains row.label)) ++ lines.map priorities)
  | .replacements rows => Printer.blockLines "Replacements" (rows.map fun row => s!"{Pattern.displayHead row.old} => {rule row.rule}")
  | .equations rows => Printer.blockLines "Equations" (rows.map equation)
  | .rewrites rows => Printer.blockLines "Rewrites" (rows.map rewrite)
  | .inductives families => Printer.blockLines "Inductives" (families.map InductiveSyntax.Family.print)
  | .presentation rows => Printer.blockLines "Terms" (rows.map fun
      | .directive d => directive d
      | .production l c parts => productionRow l c parts
      | .constructor r bare => rule r bare
      | .priorities line => priorities line)
  | .operations rows => Printer.blockLines "Operations" (rows.map ContextualOperationDeclarations.Operation.print)

def path (parts : Path) : String := ".".intercalate parts

/-- A theory expression at a precedence: a join is 10, an extension 50, an atom 100. -/
partial def expr (context : Nat) : Expr → List String
  | .ref name => [name]
  | .apply target args => [path target ++ "(" ++ Printer.commas (args.map fun arg => " ".intercalate (expr 0 arg)) ++ ")"]
  | .join left right =>
      let text := expr 11 left ++ ["\\/"] ++ expr 0 right
      if context > 10 then ["{"] ++ text ++ ["}"] else text
  | .extend none [] => ["Empty"]
  | .extend base blocks =>
      let text := (base.map (expr 51)).getD [] ++ blocks.flatMap block
      if context > 50 then ["{"] ++ text ++ ["}"] else text
  | .letIn name value body =>
      let text := [s!"let {name} = " ++ " ".intercalate (expr 0 value) ++ " in ("] ++ expr 0 body ++ [")"]
      if context > 0 then ["("] ++ text ++ [")"] else text

def theory (row : Theory) : List String :=
  let params := Printer.commas (row.params.map fun param => s!"{param.name}: {path param.theory}")
  ["Theory " ++ row.name ++ "(" ++ params ++ ") {"] ++ (expr 0 row.body).map ("  " ++ ·) ++ ["}"]

protected def strategyName := QuotedIdentifier.render

open Control.AuthoredEvaluation.Named in
def questionLines (plan : QuestionPlan) : List String := Id.run do
  let givens := plan.inputs.map fun g =>
    let fields := g.fields.map (·.getD "_")
    Printer.strategyName g.judgment ++ (if fields.isEmpty then "" else "(" ++ Printer.commas fields ++ ")") ++ ";"
  let digitName : DigitForm → String
    | .term n => "(" ++ Printer.strategyName n ++ ")"
    | .head n => Printer.strategyName n
  let argument : Operand → String
    | .found => "_"
    | .known n => n
    | .pattern head xs => "(" ++ " ".intercalate (Printer.strategyName head :: xs) ++ ")"
  let numbers := plan.numbers.toList.flatMap fun a =>
    let lines := a.calculations.map fun row =>
      "    " ++ Printer.strategyName row.judgment ++ "(" ++ Printer.commas (row.arguments.map argument) ++
        ") by " ++ Printer.strategyName row.operation ++ ";"
    ["  Digits { " ++ " ".intercalate (a.digits.map fun d => digitName d ++ ";") ++ " }",
     "  Arithmetic {"] ++ lines ++ ["  }"]
  let words := plan.rows.map fun (name,items) =>
    let instruction : Instruction → String
      | .word word => if name.isSome then Printer.strategyName word else word
      | .units n => toString n
    "  " ++ (name.map Printer.strategyName).getD "*" ++ ": " ++ Printer.commas (items.map instruction) ++ ";"
  return ["  Given { " ++ " ".intercalate givens ++ " }"] ++ numbers ++ words

def strategy (b : Control.AuthoredEvaluation.Named.StrategyBlock) : List String := Id.run do
  let values := b.patterns.map fun (head,marks) =>
    Printer.strategyName head ++ (if marks.isEmpty then "" else "(" ++ Printer.commas (marks.map (fun v => if v then "Value" else "_")) ++ ")") ++ ";"
  let target := ".".intercalate ((b.target.splitOn ".").map Printer.strategyName)
  let header := "Strategy " ++ Printer.strategyName b.label ++ " for " ++ target ++ " {"
  let valuesLine := "  Value { " ++ " ".intercalate values ++ " }"
  match b.directives with
    | .questions plan => return [header] ++ questionLines plan ++ ["}"]
    | .seq rows => return [header,valuesLine,"  Eval {"] ++ (rows.map fun (row : String × List String) =>
        let (h,fs) := row
        "    seq " ++ Printer.strategyName h ++ "(" ++ Printer.commas (fs.map Printer.strategyName) ++ ");") ++ ["  }","}"]
    | .focus rows => return [header,valuesLine,"  Focus {"] ++ (rows.map fun (row : String × List Control.AuthoredEvaluation.Focus.Mark) =>
        let (h,marks) := row
        "    " ++ Printer.strategyName h ++ "(" ++ Printer.commas (marks.map fun (m : Control.AuthoredEvaluation.Focus.Mark) =>
          match m with | .wildcard => "_" | .hole => "■" | .value => "Value") ++ ");") ++ ["  }","}"]
    | .words finish rows fallback =>
      let visit (f : String) (m : Option String) := Printer.strategyName f ++ (m.map (fun k => "@" ++ Printer.strategyName k)).getD ""
      let item : Control.LocalStrategy.Item String String → String
        | .root => "root"
        | .field f m => visit f m
        | .guarded g f m => visit f m ++ (if g.positive then " when " else " unless ") ++
            Printer.strategyName g.field ++ " is " ++ Printer.strategyName g.head
      let wordRows := rows.map fun (h,w) => "  " ++ Printer.strategyName h ++ ": " ++ Printer.commas (w.map item) ++ ";"
      let fallbackName : Control.LocalStrategy.FallbackItem → String
        | .root => "root"
        | .demanded false => "demanded"
        | .demanded true => "demanded(root)"
      let defaultRow := fallback.toList.map fun word =>
        "  *: " ++ Printer.commas (word.map fallbackName) ++ ";"
      return [header] ++ (if finish == .declaredValue then [valuesLine] else []) ++
        defaultRow ++ wordRows ++ ["}"]

def familyValue : FamilySyntax.Value → String
  | .ref n => n
  | .text t => stringLiteral t
  | .nat n => toString n
  | .port n => "@" ++ toString n
  | .step => "~>"
  | .path => "~>*"
  | .equal => "="
  | .tuple xs => "[" ++ Printer.commas (xs.map familyValue) ++ "]"
  | .term n xs => stringLiteral n ++ "(" ++ Printer.commas (xs.map familyValue) ++ ")"
  | .node n xs => QuotedIdentifier.render n ++ "(" ++ Printer.commas (xs.map familyValue) ++ ")"
  | .abs n v => "^" ++ n ++ "." ++ familyValue v
  | .each n v => "each[" ++ n ++ "] " ++ familyValue v

def familyRow : FamilySyntax.Row → String
  | .define n body => n ++ " = " ++ familyValue body ++ ";"
  | .ask n d q => "ask " ++ n ++ " = " ++ familyValue d ++ ", " ++ familyValue q ++ ";"

def family (f : FamilySyntax.Declaration) : List String :=
  ["Family " ++ f.name ++ " {"] ++ f.rows.map (fun row => "  " ++ familyRow row) ++ ["}"]

/-- Place local clients after the declarations and before the root application. -/
def printWithFamilies (d : Document) (families : List FamilySyntax.Declaration) : String :=
  let module := d.presentation
  let imports := module.imports.map fun item => s!"import {stringLiteral item.file} as {item.qualifier}"
  let entry := match module.entry with
    | some (target, args) => [s!"theory {path target}(" ++ Printer.commas (args.map fun arg => " ".intercalate (expr 0 arg)) ++ ")"]
    | none => []
  let body := module.theories.flatMap theory ++ d.strategies.flatMap strategy ++
    families.flatMap family ++ entry
  "\n".intercalate (imports ++ ["Module " ++ module.name ++ " {"] ++ body.map ("  " ++ ·) ++ ["}"]) ++ "\n"

def printDocument (d : Document) : String := printWithFamilies d []

def print (source : Module) := printDocument ⟨source,[]⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
