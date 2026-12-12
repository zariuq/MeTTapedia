module

meta import MeTTailCore.Tools.ReprMatchers
meta import MeTTailCore.MeTTaSyntax.CommandIR
meta import MeTTailCore.MeTTaSyntax.Spec
public import MeTTailCore

public section

namespace Algorithms.MeTTa.Simple.Parser

open MeTTailCore.MeTTaIL.Syntax
open MeTTailCore.MeTTaSyntax

inductive SExpr where
  | atom : String → SExpr
  | list : List SExpr → SExpr
derive_repr_matchers _root_.Algorithms.MeTTa.Simple.Parser.SExpr

mutual
  @[expose] def SExpr.decEq : (left right : SExpr) → Decidable (left = right)
    | .atom left, .atom right =>
        match (inferInstance : Decidable (left = right)) with
        | isTrue h => isTrue (by cases h; rfl)
        | isFalse h => isFalse (fun equality => h (SExpr.atom.inj equality))
    | .list left, .list right =>
        match SExpr.listDecEq left right with
        | isTrue h => isTrue (by cases h; rfl)
        | isFalse h => isFalse (fun equality => h (SExpr.list.inj equality))
    | .atom _, .list _ => isFalse (by intro h; cases h)
    | .list _, .atom _ => isFalse (by intro h; cases h)
  termination_by left => sizeOf left

  @[expose] def SExpr.listDecEq : (left right : List SExpr) → Decidable (left = right)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match SExpr.decEq x y with
        | isFalse h => isFalse (fun equality => h (List.cons.inj equality).1)
        | isTrue h =>
            match SExpr.listDecEq xs ys with
            | isFalse h' => isFalse (fun equality => h' (List.cons.inj equality).2)
            | isTrue h' => isTrue (by cases h; cases h'; rfl)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
  termination_by left => sizeOf left
end

instance : DecidableEq SExpr := SExpr.decEq

abbrev Stmt := SyntaxCommand

structure ParseError where
  message : String
  line : Option Nat := none
  column : Option Nat := none
  near : Option String := none
derive_repr_matchers _root_.Algorithms.MeTTa.Simple.Parser.ParseError
deriving instance @[expose] DecidableEq, Inhabited for _root_.Algorithms.MeTTa.Simple.Parser.ParseError

namespace ParseError

@[expose] def render (e : ParseError) : String :=
  let parts :=
    [ e.line.map (fun n => s!"line={n}")
    , e.column.map (fun n => s!"col={n}")
    , e.near.map (fun tok => s!"near={tok}")
    ].filterMap id
  if parts.isEmpty then
    e.message
  else
    s!"{e.message} ({String.intercalate ", " parts})"

end ParseError

instance : ToString ParseError where
  toString := ParseError.render

@[expose] def mkParseError (message : String)
    (line : Option Nat := none) (column : Option Nat := none)
    (near : Option String := none) : ParseError :=
  { message := message, line := line, column := column, near := near }

structure ParserDialect where
  syntaxSpec : SyntaxSpec
  grammarSpec : GrammarSpec
derive_exposed_repr ParserDialect

@[expose] def parserDialectOf (spec : SyntaxSpec) : ParserDialect :=
  { syntaxSpec := spec
    grammarSpec := spec.toGrammarSpec }

@[expose] def grammarLineCommentStartChar? (grammarSpec : GrammarSpec) : Option Char :=
  match grammarSpec.lineCommentStart with
  | none => none
  | some s =>
      match s.toList with
      | [c] => some c
      | _ => none

@[expose] def grammarSExprOpenChar (grammarSpec : GrammarSpec) : Char :=
  grammarSpec.sexprOpen.toList.getD 0 '('

@[expose] def grammarSExprCloseChar (grammarSpec : GrammarSpec) : Char :=
  grammarSpec.sexprClose.toList.getD 0 ')'

@[expose] def flushToken (currRev : List Char) (accRev : List String) : List String :=
  if currRev.isEmpty then
    accRev
  else
    String.ofList currRev.reverse :: accRev

@[expose] def isLineCommentStart (cfg : ParserDialect) (text : String) : Bool :=
  match cfg.grammarSpec.lineCommentStart with
  | none => false
  | some tok => text.startsWith tok

@[expose] def tokenizeAux (lineCommentStart? : Option Char)
    (sexprOpen : Char) (sexprClose : Char) (stringDelim : Char) (escapeChar : Char) :
    List Char → Bool → Bool → List Char → List String → List String
  | [], _inString, _escaped, currRev, accRev =>
      (flushToken currRev accRev).reverse
  | c :: cs, true, escaped, currRev, accRev =>
      let currRev' := c :: currRev
      if escaped then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs true false currRev' accRev
      else if c = escapeChar then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs true true currRev' accRev
      else if c = stringDelim then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs false false [] (flushToken currRev' accRev)
      else
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs true false currRev' accRev
  | c :: cs, false, _escaped, currRev, accRev =>
      if lineCommentStart? = some c then
        (flushToken currRev accRev).reverse
      else if c.isWhitespace then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs false false [] (flushToken currRev accRev)
      else if c = sexprOpen then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs false false [] ("(" :: flushToken currRev accRev)
      else if c = sexprClose then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs false false [] (")" :: flushToken currRev accRev)
      else if c = stringDelim then
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs true false [stringDelim] (flushToken currRev accRev)
      else
        tokenizeAux lineCommentStart? sexprOpen sexprClose stringDelim escapeChar cs false false (c :: currRev) accRev

@[expose] def tokenizeWith (cfg : ParserDialect) (input : String) : List String :=
  tokenizeAux
    (grammarLineCommentStartChar? cfg.grammarSpec)
    (grammarSExprOpenChar cfg.grammarSpec)
    (grammarSExprCloseChar cfg.grammarSpec)
    cfg.syntaxSpec.lexer.stringDelimiter
    cfg.syntaxSpec.lexer.escapeChar
    input.toList false false [] []

mutual
  /-- Parse one tokenized S-expression with structurally decreasing fuel.
  Public expression entry points supply more fuel than there are tokens, so
  the fuel-exhausted branch is unreachable for their input. -/
  @[expose] def parseSExprOneFuel : Nat → List String →
      Except ParseError (SExpr × List String)
    | 0, _ => .error (mkParseError "S-expression parser fuel exhausted")
    | _ + 1, [] =>
        .error (mkParseError "expected expression, found end of input")
    | fuel + 1, "(" :: rest => parseSExprListFuel [] fuel rest
    | _ + 1, ")" :: _ =>
        .error (mkParseError "unexpected closing parenthesis" (near := some ")"))
    | _ + 1, tok :: rest => .ok (.atom tok, rest)

  /-- Parse a tokenized list body with the same decreasing fuel. -/
  @[expose] def parseSExprListFuel (accRev : List SExpr) : Nat → List String →
      Except ParseError (SExpr × List String)
    | 0, _ => .error (mkParseError "S-expression parser fuel exhausted")
    | _ + 1, [] => .error (mkParseError "unclosed list expression")
    | _ + 1, ")" :: rest => .ok (.list accRev.reverse, rest)
    | fuel + 1, toks => do
        let (x, rest) ← parseSExprOneFuel fuel toks
        parseSExprListFuel (x :: accRev) fuel rest
end

theorem parseSExprOneFuel_atom (fuel : Nat) (token : String) (rest : List String)
    (notOpen : token ≠ "(") (notClose : token ≠ ")") :
    parseSExprOneFuel (fuel + 1) (token :: rest) = .ok (.atom token, rest) :=
  parseSExprOneFuel.eq_5 fuel token rest notOpen notClose

theorem parseSExprOneFuel_open (fuel : Nat) (rest : List String) :
    parseSExprOneFuel (fuel + 1) ("(" :: rest) = parseSExprListFuel [] fuel rest :=
  parseSExprOneFuel.eq_3 fuel rest

theorem parseSExprListFuel_close (accRev : List SExpr) (fuel : Nat) (rest : List String) :
    parseSExprListFuel accRev (fuel + 1) (")" :: rest) = .ok (.list accRev.reverse, rest) :=
  parseSExprListFuel.eq_3 accRev fuel rest

theorem parseSExprListFuel_next (accRev : List SExpr) (fuel : Nat) (tokens : List String)
    (nonempty : tokens ≠ []) (notClosing : ∀ rest, tokens ≠ ")" :: rest) :
    parseSExprListFuel accRev (fuel + 1) tokens = (do
      let (value, remaining) ← parseSExprOneFuel fuel tokens
      parseSExprListFuel (value :: accRev) fuel remaining) := by
  apply parseSExprListFuel.eq_4 <;> assumption

@[expose] def parseSExprOne (tokens : List String) :
    Except ParseError (SExpr × List String) :=
  parseSExprOneFuel (tokens.length + 1) tokens

@[expose] def parseSingleSExprWith (cfg : ParserDialect) (input : String) : Except ParseError SExpr := do
  let toks := tokenizeWith cfg input
  if toks.isEmpty then
    .error (mkParseError "empty input")
  else
    let (sexpr, rest) ← parseSExprOne toks
    if rest.isEmpty then
      .ok sexpr
    else
      .error (mkParseError s!"unexpected trailing tokens: {rest}" (near := rest.head?))

@[expose] def parseSingleSExpr (input : String) : Except ParseError SExpr :=
  parseSingleSExprWith (parserDialectOf MeTTailCore.MeTTaSyntax.petta) input

@[expose] def atomToPattern (tok : String) : Pattern :=
  if tok.startsWith "$" then
    let name := (tok.drop 1).toString
    if name.isEmpty then .fvar tok else .fvar name
  else
    .apply tok []

mutual
  @[expose] def sexprToPattern : SExpr → Except ParseError Pattern
    | .atom tok => .ok (atomToPattern tok)
    | .list [] => .ok (.apply "()" [])
    | .list (.atom ctor :: args) => do
        let args' ← sexprsToPatterns args
        .ok (.apply ctor args')
    | .list (.list nested :: args) => do
        let elems' ← sexprsToPatterns (.list nested :: args)
        .ok (.apply "Expr" elems')
  termination_by expression => sizeOf expression
  decreasing_by all_goals simp_wf <;> omega

  @[expose] def sexprsToPatterns : List SExpr → Except ParseError (List Pattern)
    | [] => .ok []
    | expression :: expressions => do
        let pattern ← sexprToPattern expression
        let patterns ← sexprsToPatterns expressions
        .ok (pattern :: patterns)
  termination_by expressions => sizeOf expressions
  decreasing_by all_goals simp_wf <;> omega
end

@[expose] def parseNatToken (tok : String) : Except ParseError Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error (mkParseError s!"expected Nat token, found: {tok}" (near := some tok))

@[expose] def arityAllowed (cmd : CommandHead) (n : Nat) : Bool :=
  n >= cmd.arityMin &&
    match cmd.arityMax with
    | some m => n <= m
    | none => true

@[expose] def commandForHead? (cfg : ParserDialect) (head : String) : Option CommandHead :=
  let canonical := cfg.syntaxSpec.canonicalHead head
  cfg.syntaxSpec.commandHeads.find? fun cmd => cmd.head == canonical

/-- A shared command classifier can target an existing command carrier
without forcing source expressions through a particular Pattern encoding. -/
structure CommandConstructors (Value Command : Type) where
  symbol : String → Value
  fact : Value → Command
  defineEq : Value → Value → Command
  defineRule : Value → Value → List Value → Command
  defineType : Value → Value → Command
  relationFact : String → List Value → Command
  builtinFact : String → List Value → Command
  setFuel : Nat → Command
  importModule : Value → Value → Command
  newSpace : String → Command
  addAtom : Value → Value → Command
  removeAtom : Value → Value → Command

@[expose] def syntaxCommandConstructors : CommandConstructors Pattern Stmt where
  symbol name := .apply name []
  fact := .fact
  defineEq := .defineEq
  defineRule := .defineRule
  defineType := .defineType
  relationFact := .relationFact
  builtinFact := .builtinFact
  setFuel := .setFuel
  importModule := .import
  newSpace := .newSpace
  addAtom := .addAtom
  removeAtom := .removeAtom

@[expose] def fallbackFactOrError {Value Command : Type}
    (read : SExpr → Except ParseError Value) (constructors : CommandConstructors Value Command)
    (sexpr : SExpr)
    (allowFallback : Bool) (errMsg : String) (near : Option String := none) : Except ParseError Command := do
  if allowFallback then
    let p ← read sexpr
    .ok (constructors.fact p)
  else
    .error (mkParseError errMsg (near := near))

@[expose] def lowerCommandSExpr {Value Command : Type} (cfg : ParserDialect)
    (read : SExpr → Except ParseError Value) (constructors : CommandConstructors Value Command)
    (sexpr : SExpr) : Except ParseError Command :=
  match sexpr with
  | .list (.atom head :: tail) =>
      let canonicalHead := cfg.syntaxSpec.canonicalHead head
      if canonicalHead == cfg.syntaxSpec.loweringHeads.relationFactHead then
        match tail with
        | .atom rel :: args => do
            let args' ← args.mapM read
            .ok (constructors.relationFact rel args')
        | _ =>
            fallbackFactOrError read constructors sexpr cfg.syntaxSpec.dispatchPolicy.fallbackUnsupportedCommandToFact
              s!"{head} expects relation name atom as first argument" (near := some head)
      else if canonicalHead == cfg.syntaxSpec.loweringHeads.builtinFactHead then
        match tail with
        | .atom rel :: args => do
            let args' ← args.mapM read
            .ok (constructors.builtinFact rel args')
        | _ =>
            fallbackFactOrError read constructors sexpr cfg.syntaxSpec.dispatchPolicy.fallbackUnsupportedCommandToFact
              s!"{head} expects relation name atom as first argument" (near := some head)
      else
        match commandForHead? cfg head with
        | none =>
            fallbackFactOrError read constructors sexpr cfg.syntaxSpec.dispatchPolicy.fallbackUnknownHeadToFact
              s!"unknown command head: {head}" (near := some head)
        | some cmd =>
            if !arityAllowed cmd tail.length then
              fallbackFactOrError read constructors sexpr cfg.syntaxSpec.dispatchPolicy.fallbackArityMismatchToFact
                s!"command {head} expects arity [{cmd.arityMin}, {cmd.arityMax}], got {tail.length}"
                (near := some head)
            else
              match cmd.command, tail with
              | "defineEq", [lhs, rhs] => do
                  let lhs' ← read lhs
                  let rhs' ← read rhs
                  .ok (constructors.defineEq lhs' rhs')
              | "defineRule", lhs :: rhs :: premises => do
                  let lhs' ← read lhs
                  let rhs' ← read rhs
                  let premises' ← premises.mapM read
                  .ok (constructors.defineRule lhs' rhs' premises')
              | "defineType", [lhs, rhs] => do
                  let lhs' ← read lhs
                  let rhs' ← read rhs
                  .ok (constructors.defineType lhs' rhs')
              | "setFuel", [.atom n] => do
                  let n' ← parseNatToken n
                  .ok (constructors.setFuel n')
              | "import", [path] => do
                  let path' ← read path
                  let defaultSpace := constructors.symbol cfg.syntaxSpec.programPolicy.defaultSpace
                  .ok (constructors.importModule defaultSpace path')
              | "import", [space, path] => do
                  let space' ← read space
                  let path' ← read path
                  .ok (constructors.importModule space' path')
              | "newSpace", [.atom name] =>
                  .ok (constructors.newSpace name)
              | "addAtom", [space, atom] => do
                  let space' ← read space
                  let atom' ← read atom
                  .ok (constructors.addAtom space' atom')
              | "removeAtom", [space, atom] => do
                  let space' ← read space
                  let atom' ← read atom
                  .ok (constructors.removeAtom space' atom')
              | _, _ =>
                  fallbackFactOrError read constructors sexpr cfg.syntaxSpec.dispatchPolicy.fallbackUnsupportedCommandToFact
                    s!"unsupported command lowering: {cmd.command}" (near := some head)
  | _ => do
      let p ← read sexpr
      .ok (constructors.fact p)

/-- Classify the intact source S-expression using the declared syntax policy.
The reader and constructors are the only representation-specific pieces. -/
@[expose] def lowerSExprWith {Value Command : Type} (spec : SyntaxSpec)
    (read : SExpr → Except ParseError Value) (constructors : CommandConstructors Value Command)
    (sexpr : SExpr) : Except ParseError Command :=
  lowerCommandSExpr (parserDialectOf spec) read constructors sexpr

@[expose] def stmtFromSExpr (cfg : ParserDialect) (sexpr : SExpr) : Except ParseError Stmt :=
  lowerCommandSExpr cfg sexprToPattern syntaxCommandConstructors sexpr

@[expose] def parseExprDetailed (input : String) : Except ParseError Pattern := do
  sexprToPattern (← parseSingleSExpr input)

@[expose] def parseExprWithDetailed (spec : SyntaxSpec) (input : String) : Except ParseError Pattern := do
  sexprToPattern (← parseSingleSExprWith (parserDialectOf spec) input)

@[expose] def shouldTreatBangPrefixedWordAsSymbol (cfg : ParserDialect) (trimmed : String) : Bool :=
  let openTok := cfg.grammarSpec.sexprOpen
  let stringTok := String.singleton cfg.syntaxSpec.lexer.stringDelimiter
  if !cfg.syntaxSpec.evalPrefix.bangPrefixedWordIsSymbol then
    false
  else if !trimmed.startsWith cfg.grammarSpec.evalPrefixToken then
    false
  else
    let tail := (trimmed.drop cfg.grammarSpec.evalPrefixToken.length).toString
    !tail.isEmpty &&
      !tail.contains ' ' &&
      !tail.contains '\t' &&
      !tail.startsWith openTok &&
      !tail.startsWith stringTok &&
      !tail.startsWith cfg.grammarSpec.evalPrefixToken

@[expose] def parseStmtWithDetailed (spec : SyntaxSpec) (line : String) : Except ParseError Stmt := do
  let cfg := parserDialectOf spec
  let trimmed := line.trimAscii.toString
  let openTok := cfg.grammarSpec.sexprOpen
  if trimmed.isEmpty then
    .ok .empty
  else if isLineCommentStart cfg trimmed then
    .ok .empty
  else if shouldTreatBangPrefixedWordAsSymbol cfg trimmed then
    .ok (.fact (atomToPattern trimmed))
  else if trimmed.startsWith cfg.grammarSpec.evalPrefixToken then
    let payload := ((trimmed.drop cfg.grammarSpec.evalPrefixToken.length).trimAscii).toString
    if payload.isEmpty then
      .error (mkParseError s!"query line requires an expression after '{cfg.grammarSpec.evalPrefixToken}'"
        (near := some cfg.grammarSpec.evalPrefixToken))
    else
      .ok (.eval (← parseExprWithDetailed spec payload))
  else if !trimmed.startsWith openTok then
    let plain := trimmed
    if plain.contains ' ' || plain.contains '\t' then
      .ok .empty
    else
      .ok (.fact (atomToPattern plain))
  else
    stmtFromSExpr cfg (← parseSingleSExprWith cfg trimmed)

@[expose] def parseStmtWith (spec : SyntaxSpec) (line : String) : Except String Stmt :=
  (parseStmtWithDetailed spec line).mapError ParseError.render

@[expose] def parseStmt (line : String) : Except String Stmt :=
  parseStmtWith MeTTailCore.MeTTaSyntax.petta line

@[expose] def parseLineWithDetailed (spec : SyntaxSpec) (line : String) : Except ParseError Stmt :=
  parseStmtWithDetailed spec line

@[expose] def parseLineWith (spec : SyntaxSpec) (line : String) : Except String Stmt :=
  parseStmtWith spec line

@[expose] def parseLine (line : String) : Except String Stmt :=
  parseStmtWith MeTTailCore.MeTTaSyntax.petta line

@[expose] def parseExpr (input : String) : Except String Pattern :=
  (parseExprDetailed input).mapError ParseError.render

@[expose] def parseExprWith (spec : SyntaxSpec) (input : String) : Except String Pattern :=
  (parseExprWithDetailed spec input).mapError ParseError.render

structure ProgramScanState where
  line : Nat := 1
  depth : Nat := 0
  inComment : Bool := false
  inString : Bool := false
  escaped : Bool := false
  started : Bool := false
  startLine : Nat := 1
  currRev : List Char := []
  formsRev : List (Nat × String) := []
  err : Option ParseError := none
derive_exposed_repr ProgramScanState

@[expose] def pushChar (st : ProgramScanState) (c : Char) : ProgramScanState :=
  { st with currRev := c :: st.currRev }

@[expose] def markStarted (st : ProgramScanState) : ProgramScanState :=
  if st.started then
    st
  else
    { st with started := true, startLine := st.line }

@[expose] def finalizeCurr (st : ProgramScanState) : ProgramScanState :=
  let txt := String.ofList st.currRev.reverse
  let trimmed := txt.trimAscii.toString
  if trimmed.isEmpty then
    { st with currRev := [], started := false, startLine := st.line }
  else
    { st with
      currRev := []
      started := false
      startLine := st.line
      formsRev := (st.startLine, trimmed) :: st.formsRev }

@[expose] def stepScan (cfg : ParserDialect) (st : ProgramScanState) (c : Char) : ProgramScanState :=
  let lineCommentStart? := grammarLineCommentStartChar? cfg.grammarSpec
  let stringDelim := cfg.syntaxSpec.lexer.stringDelimiter
  let escapeChar := cfg.syntaxSpec.lexer.escapeChar
  let sexprOpen := grammarSExprOpenChar cfg.grammarSpec
  let sexprClose := grammarSExprCloseChar cfg.grammarSpec
  if st.err.isSome then
    st
  else if st.inComment then
    if c = '\n' then
      let st1 := if st.depth = 0 then finalizeCurr st else st
      { st1 with inComment := false, line := st1.line + 1 }
    else
      st
  else if st.inString then
    let st1 := pushChar st c
    if st.escaped then
      if c = '\n' then
        { st1 with escaped := false, line := st1.line + 1 }
      else
        { st1 with escaped := false }
    else if c = escapeChar then
      { st1 with escaped := true }
    else if c = stringDelim then
      { st1 with inString := false }
    else if c = '\n' then
      { st1 with line := st1.line + 1 }
    else
      st1
  else if lineCommentStart? = some c then
    { pushChar st ' ' with inComment := true }
  else if c = '\n' then
    if st.depth = 0 then
      let st1 := finalizeCurr st
      { st1 with line := st1.line + 1, startLine := st1.line + 1 }
    else
      { pushChar st c with line := st.line + 1 }
  else if c = stringDelim then
    let st1 := markStarted st |> fun s => pushChar s c
    { st1 with inString := true, escaped := false }
  else if c = sexprOpen then
    let st1 := markStarted st |> fun s => pushChar s c
    { st1 with depth := st.depth + 1 }
  else if c = sexprClose then
    if st.depth = 0 then
      { st with err := some (mkParseError s!"unexpected '{sexprClose}'" (line := some st.line)
        (near := some (String.singleton sexprClose))) }
    else
      let st1 := pushChar st c
      let st2 := { st1 with depth := st.depth - 1 }
      if st2.depth = 0 then
        finalizeCurr st2
      else
        st2
  else
    let st1 := if c.isWhitespace then st else markStarted st
    pushChar st1 c

@[expose] def splitProgramForms (cfg : ParserDialect) (text : String) : Except ParseError (List (Nat × String)) :=
  let st := text.toList.foldl (stepScan cfg) {}
  match st.err with
  | some e => .error e
  | none =>
      if st.inString then
        .error (mkParseError "unterminated string" (line := some st.startLine))
      else if st.depth ≠ 0 then
        .error (mkParseError "unclosed parenthesis" (line := some st.startLine))
      else
        .ok (finalizeCurr st).formsRev.reverse

/-- Split source at form boundaries and keep each physical starting line. -/
@[expose] def sourceForms (spec : SyntaxSpec) : String → Except ParseError (List (Nat × String)) :=
  splitProgramForms (parserDialectOf spec)

/-- Read one isolated form with the lexical conventions of the source specification. -/
@[expose] def sourceForm (spec : SyntaxSpec) : String → Except ParseError SExpr :=
  parseSingleSExprWith (parserDialectOf spec)

/-- Read exactly one source S-expression using the existing program scanner
for comments, balanced parentheses, and strings, before lowering to `Pattern`.
Atoms and singleton lists remain distinct throughout this route. -/
@[expose] def parseSExprWithDetailed (spec : SyntaxSpec) (input : String) :
    Except ParseError SExpr := do
  let read := sourceForm spec
  match ← sourceForms spec input with
  | [(_, source)] => read source
  | _ => .error { message := "expected exactly one source S-expression" }

/-- Scanning one located form and reading that form suffice for single-form admission. -/
theorem parseSExprWithDetailed_of_sourceForm {spec : SyntaxSpec} {input form : String} {line : Nat} {result : SExpr}
    (scanned : sourceForms spec input = .ok [(line, form)])
    (read : sourceForm spec form = .ok result) : parseSExprWithDetailed spec input = .ok result := by
  unfold parseSExprWithDetailed
  dsimp only
  rw [scanned]
  exact read

/-- Read all source forms before statement/pattern lowering, retaining their
physical starting lines. This uses the same comment/string/balancing scanner
as `parseProgramWithDetailed`; it does not erase nullary list structure or
duplicate forms. Each form must be an S-expression, not an evaluation-prefix
command. -/
@[expose] def parseSExprProgramWithDetailed (spec : SyntaxSpec) (text : String) :
    Except ParseError (List (Nat × SExpr)) := do
  let read := sourceForm spec
  let forms ← sourceForms spec text
  forms.mapM fun (line, form) => do
    let expression ← (read form).mapError fun error =>
      if error.line.isNone then { error with line := some line } else error
    pure (line, expression)

/-- A singleton source program preserves the scanner's line and the reader's expression. -/
theorem parseSExprProgramWithDetailed_singleton {spec : SyntaxSpec} {input form : String} {line : Nat} {result : SExpr}
    (scanned : sourceForms spec input = .ok [(line, form)])
    (read : sourceForm spec form = .ok result) : parseSExprProgramWithDetailed spec input = .ok [(line, result)] := by
  unfold parseSExprProgramWithDetailed
  dsimp only
  rw [scanned]
  simp only [bind, Except.bind, List.mapM_cons, List.mapM_nil, read]
  rfl

@[expose] def coalesceEvalPrefixForms (cfg : ParserDialect) (forms : List (Nat × String)) :
    List (Nat × String) :=
  let tok := cfg.grammarSpec.evalPrefixToken
  let rec go (accRev : List (Nat × String)) (pending? : Option (Nat × String))
      (remaining : List (Nat × String)) : List (Nat × String) :=
    match pending?, remaining with
    | none, [] => accRev.reverse
    | some p, [] => (p :: accRev).reverse
    | none, x :: xs => go accRev (some x) xs
    | some (lineNo, text), (lineNo2, text2) :: xs =>
        if cfg.syntaxSpec.evalPrefix.allowNewlineAfterPrefix && text.trimAscii.toString = tok then
          go accRev (some (lineNo, tok ++ " " ++ text2)) xs
        else
          go ((lineNo, text) :: accRev) (some (lineNo2, text2)) xs
  go [] none forms

/-- Attach a standalone evaluation prefix to the following source form when the dialect permits it. -/
def commandForms (spec : SyntaxSpec) : List (Nat × String) → List (Nat × String) :=
  coalesceEvalPrefixForms (parserDialectOf spec)

@[expose] def parseProgramWithDetailed (spec : SyntaxSpec) (text : String) : Except ParseError (List (Nat × Stmt)) := do
  let merge := commandForms spec
  let forms ← sourceForms spec text
  let forms := merge forms
  forms.mapM fun (lineNo, formText) => do
    let stmt ←
      match parseStmtWithDetailed spec formText with
      | .ok s => .ok s
      | .error e =>
          if e.line.isNone then
            .error { e with line := some lineNo }
          else
            .error e
    pure (lineNo, stmt)

/-- Source-level commands before Pattern lowering. The Boolean records an
evaluation prefix separately from the intact S-expression; it never turns a
query into an asserted fact. Physical lines and duplicate forms are retained. -/
@[expose] def parseSExprCommandsWithDetailed (spec : SyntaxSpec) (text : String) :
    Except ParseError (List (Nat × Bool × SExpr)) := do
  let cfg := parserDialectOf spec
  let forms ← splitProgramForms cfg text
  let forms := coalesceEvalPrefixForms cfg forms
  forms.mapM fun (line, form) => do
    let prefixed := form.startsWith cfg.grammarSpec.evalPrefixToken &&
      !shouldTreatBangPrefixedWordAsSymbol cfg form
    let payload := if prefixed then
      ((form.drop cfg.grammarSpec.evalPrefixToken.length).trimAscii).toString else form
    let expression ← (parseSingleSExprWith cfg payload).mapError fun error =>
      if error.line.isNone then { error with line := some line } else error
    pure (line, prefixed, expression)

#guard match parseSExprCommandsWithDetailed MeTTailCore.MeTTaSyntax.petta
    "a\n!(f (x))\n(! (f (x)))\na\n" with
  | .ok rows => decide (rows = [(1, false, .atom "a"), (2, true, .list [.atom "f", .list [.atom "x"]]),
    (3, false, .list [.atom "!", .list [.atom "f", .list [.atom "x"]]]),
    (4, false, .atom "a")])
  | .error _ => false

#guard (parseSExprCommandsWithDetailed MeTTailCore.MeTTaSyntax.petta "!\n").isOk = false

#guard match parseSExprCommandsWithDetailed MeTTailCore.MeTTaSyntax.petta
    "!word\n(quote \"! (; data)\")\n" with
  | .ok rows => decide (rows = [(1, true, .atom "word"),
    (2, false, .list [.atom "quote", .atom "\"! (; data)\""])])
  | .error _ => false

#guard match parseSExprCommandsWithDetailed MeTTailCore.MeTTaSyntax.he "!word\n" with
  | .ok rows => decide (rows = [(1, false, .atom "!word")])
  | .error _ => false

#guard match parseSExprCommandsWithDetailed MeTTailCore.MeTTaSyntax.petta
    "!\n; between prefix and payload\n(f\n (x))\n" with
  | .ok rows => decide (rows = [(1, true, .list [.atom "f", .list [.atom "x"]])])
  | .error _ => false

@[expose] def parseProgramWith (spec : SyntaxSpec) (text : String) : Except String (List (Nat × Stmt)) :=
  (parseProgramWithDetailed spec text).mapError ParseError.render

@[expose] def parseProgram (text : String) : Except String (List (Nat × Stmt)) :=
  parseProgramWith MeTTailCore.MeTTaSyntax.petta text

-- ═══════════════════════════════════════════════════════════════════════
-- Parser conformance: PeTTa command heads
-- These runtime controls exercise the actual syntax-command boundary.
-- General reader correctness remains a separate correspondence obligation.
-- ═══════════════════════════════════════════════════════════════════════

section ParserConformance
open MeTTailCore.MeTTaIL.Syntax

private def assertParseOk (input : String) (expected : Stmt) : Bool :=
  match parseStmt input with
  | .ok cmd => cmd == expected
  | .error _ => false

#guard assertParseOk "(= (id $x) $x)"
  (.defineEq (.apply "id" [.fvar "x"]) (.fvar "x"))

#guard assertParseOk "(rule! (guarded $x) (hit $x) (permit $x))"
  (.defineRule (.apply "guarded" [.fvar "x"]) (.apply "hit" [.fvar "x"])
    [.apply "permit" [.fvar "x"]])

#guard assertParseOk "(rule! (guarded $x) (hit $x) (permit $x) (permit $x))"
  (.defineRule (.apply "guarded" [.fvar "x"]) (.apply "hit" [.fvar "x"])
    [.apply "permit" [.fvar "x"], .apply "permit" [.fvar "x"]])

#guard assertParseOk "(rule! (guarded $x) (hit $x) $unknown)"
  (.defineRule (.apply "guarded" [.fvar "x"]) (.apply "hit" [.fvar "x"])
    [.fvar "unknown"])

#guard assertParseOk "(rule! (guarded $x))"
  (.fact (.apply "rule!" [.apply "guarded" [.fvar "x"]]))

#guard assertParseOk "(: foo Type)"
  (.defineType (.apply "foo" []) (.apply "Type" []))

#guard assertParseOk "(set-fuel 100)"
  (.setFuel 100)

#guard assertParseOk "(new-space! &tmp)"
  (.newSpace "&tmp")

#guard assertParseOk "(add-atom! &self (foo bar))"
  (.addAtom (.apply "&self" []) (.apply "foo" [.apply "bar" []]))

#guard assertParseOk "(remove-atom! &self (foo bar))"
  (.removeAtom (.apply "&self" []) (.apply "foo" [.apply "bar" []]))

-- import! 1-arg form (fills default space from ProgramPolicy)
#guard assertParseOk "(import! lib)"
  (.import (.apply "&self" []) (.apply "lib" []))

-- import! 2-arg form (explicit target space)
#guard assertParseOk "(import! &tmp lib)"
  (.import (.apply "&tmp" []) (.apply "lib" []))

#guard assertParseOk "(foo bar baz)"
  (.fact (.apply "foo" [.apply "bar" [], .apply "baz" []]))

-- Eval form (! prefix → SyntaxCommand.eval)
#guard assertParseOk "! (+ 2 3)"
  (.eval (.apply "+" [.apply "2" [], .apply "3" []]))

end ParserConformance

end Algorithms.MeTTa.Simple.Parser
