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

/-- Drop nested module comments and give Lean each bare identifier as one
token. Quote a name containing a mathematical prime, preserving its actual
spelling. Separate a following operator that Lean could read as a suffix.
Literals, comments and quoted labels are outside this tokenization step. -/
partial def stripBlockComments (text : String) : String :=
  let rec go (chars : List Char) (depth : Nat) (delimiter : Option Char) (out : List Char) : List Char :=
    match chars, delimiter with
    | [], _ => out.reverse
    | '\\' :: 'f' :: rest, some '"' => go rest 0 delimiter ('c' :: '0' :: 'x' :: '\\' :: out)
    | '\'' :: '\\' :: 'f' :: '\'' :: rest, none =>
        if depth == 0 then go rest 0 none ('\'' :: 'c' :: '0' :: 'x' :: '\\' :: '\'' :: out) else go rest depth none out
    | '\'' :: '\\' :: c :: '\'' :: rest, none =>
        if depth == 0 then go rest 0 none ('\'' :: c :: '\\' :: '\'' :: out) else go rest depth none out
    | '\'' :: c :: '\'' :: rest, none =>
        if depth == 0 then go rest 0 none ('\'' :: c :: '\'' :: out) else go rest depth none out
    | '\\' :: c :: rest, some '"' => go rest 0 delimiter (c :: '\\' :: out)
    | c :: rest, some last =>
        go rest 0 (if c == last then none else delimiter) (c :: out)
    | '{' :: '-' :: rest, none => go rest (depth + 1) none (if depth == 0 then ' ' :: out else out)
    | '-' :: '}' :: rest, none =>
        if depth > 0 then go rest (depth - 1) none out else go rest 0 none ('}' :: '-' :: out)
    | '-' :: '-' :: rest, none =>
        if depth == 0 then go rest 0 (some '\n') ('-' :: '-' :: out) else go ('-' :: rest) depth none out
    | c :: rest, none =>
        if depth > 0 then go rest depth none (if c == '\n' then c :: out else out)
        else if Identifier.initial c then
          let (name, tail) := Identifier.read c rest
          let token := if name.contains '′' then '«' :: name ++ ['»'] else name
          let emitted := token.reverseAux out
          let boundary := tail.head? == some '!' || tail.head? == some '?'
          go tail 0 none (if boundary then ' ' :: emitted else emitted)
        else go rest 0 (if c == '«' then some '»' else if c == '"' then some '"' else none) (c :: out)
  String.ofList (go text.toList 0 none [])

/-- The syntax categories of the format: its own, and those of the rows of `languageDef!` it uses. -/
def formatCategories : List Name :=
  [`moduleFile, `moduleStrategy, `localWordRow, `localWordItem, `localFieldVisit, `strategyHead, `strategySeq, `strategyContext, `strategyMark, `strategyWild, `moduleImport, `moduleEntry, `moduleTheory, `moduleParam, `moduleExpr, `moduleBlock,
    `judgmentDecl, `judgmentFormation, `judgmentSign, `judgmentCall, `judgmentPremise, `judgmentInference,
    `moduleSortRow, `moduleExport, `moduleReplacement, `moduleEquation, `moduleRewrite,
    `moduleRegexItem, `moduleTermRow, `moduleOperationRow, `moduleOperationParam, `moduleInductiveFamily, `moduleInductiveConstructor, `moduleInductiveBinder, `moduleInductiveTerm,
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

/-- Parse one category of the module grammar in an environment where its scopes are active. -/
def readFormat (env : Environment) (category : Name) (text source : String) : Except String (TSyntax category) := do
  let input := stripBlockComments text
  let context := Parser.mkInputContext input source
  let reader := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl category)
  let state := reader.run context { env, options := {} } (formatTokens env) (Parser.mkParserState input)
  if !state.allErrors.isEmpty then
    throw s!"{source}: {state.toErrorMsg context}"
  else if !context.atEnd state.pos then
    throw s!"{source}: {(state.mkError "end of input").toErrorMsg context}"
  else
    pure ⟨state.stxStack.back⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
