module

public import Lean.Parser
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier

/-! # Ordinary syntax data and parsing for authored modules -/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

open Lean

/-- At most this many rows of a block are written in one declaration. -/
def rowsPerPart : Nat := 256

/-- The declaration of the `index`-th part of the module `base`: `base.module.part0`, … -/
def partName (base : Name) (index : Nat) : Name := base ++ `module ++ Name.mkSimple s!"part{index}"

/-- The state of expanding a module. Equations are numbered within their theory (`owner`), `numbered`
so far. With `split`, the rows of a block of more than `rowsPerPart` rows are set aside, in order, as
`parts`: fragments declared on their own, so that each declaration of a large module stays small enough
to compile. -/
structure Expansion where
  base : Name
  split : Bool
  owner : String
  numbered : Nat := 0
  parts : Array Term := #[]

abbrev Expand := StateT Expansion MacroM

/-- Whether a word is a name in a page although a row of `languageDef!` may begin with it. In the grammar
of pages `subst` stands only between a bracket and a term, and `eval` nowhere. `opened` tells that a bracket
stands before the word, `next` what stands behind it. -/
def nameOnly (word : List Char) (opened : Bool) (next : Option Char) : Bool :=
  word == "eval".toList || (word == "subst".toList && (!opened || next == some ',' || next == some ')'))

/-- Drop nested module comments and give Lean each bare identifier as one
token. Quote a name containing a mathematical prime, preserving its actual
spelling, and a name which `languageDef!` would read as a word (`nameOnly`).
Separate a following operator that Lean could read as a suffix.
Literals, comments and quoted labels are outside this tokenization step. -/
partial def stripBlockComments (text : String) : String :=
  let rec go (chars : List Char) (depth : Nat) (delimiter : Option Char) (opened : Bool) (out : List Char) : List Char :=
    match chars, delimiter with
    | [], _ => out.reverse
    | '\\' :: 'f' :: rest, some '"' => go rest 0 delimiter false ('c' :: '0' :: 'x' :: '\\' :: out)
    | '\'' :: '\\' :: 'f' :: '\'' :: rest, none =>
        if depth == 0 then go rest 0 none false ('\'' :: 'c' :: '0' :: 'x' :: '\\' :: '\'' :: out) else go rest depth none opened out
    | '\'' :: '\\' :: c :: '\'' :: rest, none =>
        if depth == 0 then go rest 0 none false ('\'' :: c :: '\\' :: '\'' :: out) else go rest depth none opened out
    | '\'' :: c :: '\'' :: rest, none =>
        if depth == 0 then go rest 0 none false ('\'' :: c :: '\'' :: out) else go rest depth none opened out
    | '\\' :: c :: rest, some '"' => go rest 0 delimiter false (c :: '\\' :: out)
    | c :: rest, some last =>
        go rest 0 (if c == last then none else delimiter) opened (c :: out)
    | '{' :: '-' :: rest, none => go rest (depth + 1) none opened (if depth == 0 then ' ' :: out else out)
    | '-' :: '}' :: rest, none =>
        if depth > 0 then go rest (depth - 1) none opened out else go rest 0 none false ('}' :: '-' :: out)
    | '-' :: '-' :: rest, none =>
        if depth == 0 then go rest 0 (some '\n') opened ('-' :: '-' :: out) else go ('-' :: rest) depth none opened out
    | c :: rest, none =>
        if depth > 0 then go rest depth none opened (if c == '\n' then c :: out else out)
        else if Identifier.initial c then
          let (name, tail) := Identifier.read c rest
          let next := (tail.dropWhile Char.isWhitespace).head?
          let token := if name.contains '′' || nameOnly name opened next then '«' :: name ++ ['»'] else name
          let emitted := token.reverseAux out
          let boundary := tail.head? == some '!' || tail.head? == some '?'
          go tail 0 none false (if boundary then ' ' :: emitted else emitted)
        else go rest 0 (if c == '«' then some '»' else if c == '"' then some '"' else none)
          (c == '(' || (opened && c.isWhitespace)) (c :: out)
  String.ofList (go text.toList 0 none false [])

/-- The syntax categories of the format: its own, and those of the rows of `languageDef!` it uses. -/
def formatCategories : List Name :=
  [`moduleFile, `moduleStrategy, `localWordRow, `localWordItem, `fallbackWordItem, `localFieldVisit,
    `strategyHead, `strategySeq, `strategyContext, `strategyMark, `strategyWild,
    `questionPlan, `askedArgument, `askedRow, `digitForm, `computedArgument, `computedRow, `questionItem, `questionRow,
    `moduleImport, `moduleEntry, `moduleTheory, `moduleParam, `moduleExpr, `moduleBlock,
    `judgmentDecl, `judgmentFormation, `judgmentSign, `judgmentCall, `judgmentPremise, `judgmentInference,
    `moduleSortRow, `moduleExport, `moduleReplacement, `moduleEquation, `moduleRewrite,
    `moduleRegexItem, `moduleTermRow, `modulePriorityGroup, `modulePriorityName, `moduleOperationRow, `moduleOperationParam, `moduleInductiveFamily, `moduleInductiveConstructor, `moduleInductiveBinder, `moduleInductiveTerm,
    `langDefTermDecl, `langDefTermParam, `langDefTypeExpr, `langDefTypeAtom, `langDefSyntaxAtom,
    `langDefSyntaxOp, `langDefSyntaxOpSource, `langDefRuleItem, `langDefEvalPolicy,
    `langDefEquationDecl, `langDefRewriteDecl, `langDefTypeBinding, `langDefPremise,
    `langDefPattern, `langDefPatternOp, `langDefPatternOpSource, `langDefRestVar]

/-- The tokens of the format: the atoms of the rules of its categories, as declared in `env`. -/
def formatTokens (env : Environment) : Parser.TokenTable := Id.run do
  let categories := (Parser.parserExtension.getState env).categories
  let mut tokens : Parser.TokenTable := {}
  for formatCategory in formatCategories do
    if let some category := Parser.getCategory categories formatCategory then
      let tables := category.tables
      let mut rules := tables.leadingParsers ++ tables.trailingParsers
      for (_, indexed) in tables.leadingTable do rules := indexed ++ rules
      for (_, indexed) in tables.trailingTable do rules := indexed ++ rules
      for (rule, _) in rules do
        for token in rule.info.collectTokens [] do
          tokens := tokens.insert token token
  return tokens

/-- The name at `start`, if a token of the format covers it. -/
def reservedName? (tokens : Parser.TokenTable) (input : String) (start : String.Pos.Raw) : Option String := do
  guard (Identifier.initial (start.get input))
  let name := ((Substring.Raw.mk input start input.rawEndPos).takeWhile Identifier.subsequent).toString
  let token ← tokens.matchPrefix input start
  guard (name.utf8ByteSize ≤ token.utf8ByteSize)
  return name

/-- Parse one category of the module grammar in an environment where its scopes are active.

A word of the format is that word wherever the format can continue with it. In any other place it is a
name, as in the grammar: a page may call a constructor `if` or `in`. So where reading stops at such a
word, the word is quoted and the text is read again. If it cannot be a name there either, the first
refusal stands. -/
partial def readFormat (env : Environment) (category : Name) (text source : String) : Except String (TSyntax category) :=
  read (stripBlockComments text) none
where
  tokens := formatTokens env
  read (input : String) (last : Option (String.Pos.Raw × String)) : Except String (TSyntax category) := do
    let context := Parser.mkInputContext input source
    let reader := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl category)
    let state := reader.run context { env, options := {} } tokens (Parser.mkParserState input)
    let complete := state.allErrors.isEmpty
    if complete && context.atEnd state.pos then return ⟨state.stxStack.back⟩
    let refusal := s!"{source}: {(if complete then state.mkError "end of input" else state).toErrorMsg context}"
    if let some (quoted, first) := last then
      if state.pos ≤ quoted then throw first
    let some name := reservedName? tokens input state.pos | throw refusal
    let after := state.pos + name
    read (String.Pos.Raw.extract input 0 state.pos ++ "«" ++ name ++ "»" ++
      String.Pos.Raw.extract input after input.rawEndPos) (some (state.pos, refusal))

end Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
