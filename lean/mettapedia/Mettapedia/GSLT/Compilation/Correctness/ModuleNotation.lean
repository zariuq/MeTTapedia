module

public import Mettapedia.Data.ScopedString
public import Mettapedia.GSLT.Compilation.Correctness.ModuleCatalogue
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier

/-!
# The repository's labelled module grammar as a reader

The productions come from the same LBNF document as the module examples.
This reader handles the notation used by that document, with its one
entry point, comments and quoted identifier class. Structural literals
receive distinct input symbols. Five token classes retain the original
lexeme and its decoded payload. Tree spans count tokens.

This fixes a particular lexical reading. The correspondence of
`ModuleGrammar` does not assume that every external lexer selects it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation

open Mettapedia.GSLT.Parsing.ParserProfileSemantics
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax

inductive Part where
  | literal (s : String)
  | field (sort : String)
  deriving DecidableEq, Repr

structure Production where
  name : String
  sort : String
  rhs : List Part
  action : Action
  deriving DecidableEq, Repr

def Production.rule (p : Production) : GrammarRule where
  label := p.name
  category := p.sort
  params := p.rhs.zipIdx.filterMap fun
    | (.literal _,_) => none
    | (.field sort,i) => some (.simple (toString i) (.base sort))
  syntaxPattern := p.rhs.zipIdx.map fun
    | (.literal text,_) => .terminal text
    | (.field _,i) => .nonTerminal (toString i)

def tokenSorts := ["Ident","Integer","String","Char","QuotedName"]

def quotedLiteral (word : String) : Option String := do
  let chars := word.toList
  guard (chars.length ≥ 2 && chars.head? == some '"' && chars.getLast? == some '"')
  let contents := ((word.drop 1).dropEnd 1).toString
  return contents.replace "\\\\" "\\"

def part (s : String) : Option Part :=
  if s.toList.head? == some '"' then (quotedLiteral s).map Part.literal else some (.field s)

def listRules (separated nonempty : Bool) (name sep : String) : List Production :=
  let cat := "[" ++ name ++ "]"
  let token := if sep.isEmpty then [] else [Part.literal sep]
  let empty := if nonempty then [] else [Production.mk ("[]:" ++ name) cat [] (.emptyList cat)]
  let one := if separated || nonempty then
    [Production.mk ("(:[]):" ++ name) cat
      (.field name :: if separated then [] else token) (.singleton cat)]
    else []
  let more := Production.mk ("(:):" ++ name) cat
    (.field name :: token ++ [.field cat]) (.cons cat)
  empty ++ one ++ [more]

/-- Checked cases of the LBNF source notation. Unknown declarations
are refused. A transparent coercion discards only its surrounding
literal tokens, retaining its one grammatical child. -/
def production : List String → Option (List Production)
  | [kind,name,sep] =>
    if kind = "separator" ∨ kind = "terminator" then
      (quotedLiteral sep).map (listRules (kind == "separator") false name)
    else none
  | [kind,"nonempty",name,sep] =>
    if kind = "separator" ∨ kind = "terminator" then
      (quotedLiteral sep).map (listRules (kind == "separator") true name)
    else none
  | name :: "." :: cat :: "::=" :: fields => do
    let rhs ← fields.mapM part
    let action := if name = "_" then Action.pass else .constructor cat name
    return [⟨name,cat,rhs,action⟩]
  | _ => none

structure Format where
  start : String
  rules : List Production
  deriving Repr

/-- Only unquoted standalone semicolons separate grammar declarations. -/
def readFormat (source : String) : Option Format := do
  let fields := (source.toList.splitOn '\n').flatMap fun line =>
    let words := ((line.splitOnP Char.isWhitespace).filter (!·.isEmpty)).map String.ofList
    if words.head? == some "--" then [] else words
  guard (fields.getLast? = some ";")
  let (["entrypoints",root] :: ["comment","\"--\""] ::
       ["comment","\"{-\"","\"-}\""] ::
       ["token","QuotedName","'«'","(char","-","[\"»\"])*","'»'"] :: rows) :=
    (fields.splitOn ";").dropLast | none
  let groups ← rows.mapM production
  return ⟨root,groups.flatten⟩

def Format.literals (fmt : Format) : List String :=
  (fmt.rules.flatMap fun p => p.rhs.filterMap fun
    | .literal w => some w
    | .field _ => none).eraseDups

def code (words : List String) (s : String) := tokenSorts.length + words.idxOf s

/-- The parser works with declaration occurrences. The node action
still uses the author's production name, even if a different category
has a production with the same name. -/
def Format.occurrences (fmt : Format) : List GrammarRule :=
  fmt.rules.zipIdx.map fun (p,i) => {p.rule with label := ScopedString.encode i p.name}

def Format.interpret (fmt : Format) (label : String) : Option Action :=
  match ScopedString.scope? label with
  | some i => do
    let decl ← fmt.rules[i]?
    guard (ScopedString.encode i decl.name = label)
    return decl.action
  | none => if label.startsWith "$" then some (.token (label.drop 1).toString) else none

theorem Format.read_action (fmt : Format) (i : Fin fmt.rules.length) :
    (fmt.occurrences[i.val]?.bind fun r => fmt.interpret r.label) =
      some (fmt.rules.get i).action := by
  simp [occurrences,interpret,guard]

theorem Format.label_iff (fmt : Format) (i j : Fin fmt.rules.length) :
    fmt.occurrences[i.val]?.map GrammarRule.label = fmt.occurrences[j.val]?.map GrammarRule.label ↔
      i = j := by
  constructor
  · intro h
    apply Fin.ext
    simp [occurrences,ScopedString.encode_equal_iff] at h
    exact h.1
  · rintro rfl
    rfl

def Format.grammar (fmt : Format) : Grammar where
  syntaxRules := LanguageDef.Source.ofRows fmt.start [] fmt.occurrences [] []
  binding :=
    { literalRef := some
      lexicalSortRef := fun x => if tokenSorts.contains x then some x else none
      categoryRef := id
      ruleRef := id }
  literal := let terminals := fmt.literals
             fun x => if terminals.contains x then some [code terminals x] else none
  profile :=
    { name := fmt.start
      startSort := fmt.start
      classes := tokenSorts.zipIdx.map fun (name,i) => ⟨name,.points [i]⟩
      states := tokenSorts.map fun s => ⟨s,s,"$" ++ s⟩ }
  action := fmt.interpret


open Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler (compileRules_sourceRules
  compileRules_sourceSyntax StructuralAtom)

/-- The packed parser's source plan retains all the written syntax and
the action of each individual occurrence. -/
theorem Format.compiled_rules (fmt : Format) (p : Plan fmt.grammar) :
    p.rules.length = fmt.rules.length ∧
    p.rules.map (fun r => r.atoms.map StructuralAtom.sourceSyntax) =
      fmt.rules.map (fun r => r.rule.syntaxPattern) ∧
    ∀ i : Fin fmt.rules.length,
      (p.rules[i.val]?.bind fun r => fmt.grammar.action r.source.label) =
        some (fmt.rules.get i).action := by
  have sources := compileRules_sourceRules _ _ _ p.translate
  have syntaxList := compileRules_sourceSyntax _ _ _ p.translate
  change p.rules.map _ = fmt.occurrences at sources
  refine ⟨?_,?_,?_⟩
  · simpa [occurrences] using congrArg List.length sources
  · rw [syntaxList]
    change fmt.occurrences.map _ = _
    unfold occurrences
    rw [List.map_map]
    change fmt.rules.zipIdx.map ((fun r : Production => r.rule.syntaxPattern) ∘ Prod.fst) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  · intro i
    have read := fmt.read_action i
    rw [← sources,List.getElem?_map] at read
    cases h : p.rules[i.val]? with
    | none => simp [h] at read
    | some entry => rw [h] at read; exact read


/-- Escape forms of the string and character token classes. -/
def escaped : Char → Option Char
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | '\\' => some '\\'
  | '\'' => some '\''
  | '"' => some '"'
  | _ => none

def quoted (delim : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '\\' :: c :: rest => do
    let ch ← escaped c
    let (tail,xs) ← quoted delim rest
    return (ch :: tail,xs)
  | c :: rest => do
    if c = delim then return ([],rest)
    guard (c ≠ '\n' ∧ c ≠ '\r')
    let (tail,xs) ← quoted delim rest
    return (c :: tail,xs)

def block : Nat → List Char → Option (List Char)
  | _, [] => none
  | n, '{' :: '-' :: rest => block (n+1) rest
  | 0, '-' :: '}' :: rest => some rest
  | n+1, '-' :: '}' :: rest => block n rest
  | n, _ :: rest => block n rest

def longest (words : List String) (cs : List Char) : List Char :=
  words.foldl (fun found s =>
    if s.length > found.length && s.toList.isPrefixOf cs then s.toList else found) []

def scalar (category value raw : String) : Token :=
  ⟨tokenSorts.idxOf category,category,value,raw⟩

def literal (words : List String) (value : String) : Token :=
  ⟨code words value,"literal",value,value⟩

def next (words : List String) (c : Char) (cs : List Char) : Option (Token × List Char) := do
  if c = '"' ∨ c = '\'' then
    let (value,rest) ← quoted c cs
    guard (c ≠ '\'' ∨ value.length = 1)
    let name := if c = '"' then "String" else "Char"
    return (scalar name (String.ofList value)
      (String.ofList (c :: cs.take (cs.length - rest.length))),rest)
  if c = '«' then
    let inside := cs.takeWhile (· != '»')
    let '»' :: rest := cs.drop inside.length | none
    let value := String.ofList ('«' :: inside ++ ['»'])
    return (scalar "QuotedName" value value,rest)
  if Identifier.initial c then
    let (name, rest) := Identifier.read c cs
    let value := String.ofList name
    let token := if words.contains value then literal words value else scalar "Ident" value value
    return (token,rest)
  if c.isDigit then
    let digits := cs.takeWhile Char.isDigit
    let value := String.ofList (c :: digits)
    return (scalar "Integer" value value,cs.drop digits.length)
  let mark := longest words (c :: cs)
  guard (!mark.isEmpty)
  return (literal words (String.ofList mark),(c :: cs).drop mark.length)

/-- Whitespace and comments occur only between tokens. Every
successful transition advances by at least one source character. -/
def scan (words : List String) (cs : List Char) : Option Input :=
  match cs with
  | [] => some []
  | '-' :: '-' :: rest =>
    scan words (rest.dropWhile (· != '\n'))
  | '{' :: '-' :: rest => do
    let tail ← block 0 rest
    if _h : tail.length ≤ rest.length then scan words tail else none
  | c :: rest => do
    if c.isWhitespace then scan words rest else
      let (t,tail) ← next words c rest
      if _h : tail.length ≤ rest.length then return t :: (← scan words tail) else none
termination_by cs.length
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact (List.dropWhile_suffix _).length_le.trans (Nat.le_succ _)

def reader? (fmt : Format) : Option Reader :=
  let words := fmt.literals
  (build fmt.grammar).map fun plan => ⟨fmt.grammar,plan,fun s => scan words s.toList⟩

/-- The project grammar, including the judgment notation productions, is
read as data when compiling this module. The reader fixture compares the
embedded text to the grammar supplied to the external parser. -/
def source := include_str "../../../../../../metta/gslt/module/module_v1.cf"

def moduleReader : Option Reader := (readFormat source).bind reader?

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation
