module

public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

/-!
# Canonical Higher-Order Single-Theory `.module` Printer, Parser & Stratified Complement Equivalence

This module formalizes two foundational components for native higher-order `.module` processing
and Operational Semantics in Logical Form (OSLF):

1. **Resolved Single-Theory Higher-Order Canonical `.module` Core (`CanonicalHOModule`)**:
   Represents a single module-algebra-resolved theory directly over the real
   `Mettapedia.OSLF.MeTTaIL.Syntax` and `Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments`
   structures (`TypeDecl`, `GrammarRule`, `LogicRelationDecl`, `Equation`, `RewriteRule`,
   `Premise`, `Judgments.Declaration` with all four `Judgments.Observation` polarities
   `ordinary`/`step`/`path`/`equation`, `Judgments.Call`, plus stratified negative premises
   `CanonicalPremise.negQuery` on the resolved OSLF/Horn inference layer, complementary to
   surface `Judgments.Premise` blocks). All higher-order binders (`^x.body`, `^.body`,
   `^[x,y].body`), binder display names, abstraction parameters (`^r.body:[A -> B]`),
   higher-order continuation applications (`?k[args]`, `(subst body, arg)`), explicit
   substitutions (`[arg/#0]body`), collections (`HashBag`, `HashSet`, `Vec` with rests),
   and typed contexts stay 100% native higher-order.

   We define a total computable canonical printer `printCanonical`, a total computable lexer and
   recursive-descent parser `parseCanonical`, and prove:
   - `parseCanonical_printCanonical`: exact universal round-trip for every well-formed module;
   - `parseCanonical_wf`: every parsed module satisfies `WellFormedCanonical`;
   - `printCanonical_parseCanonical_roundtrip`: exact canonical idempotence on parsed modules;
   - `toModuleSource` embedding theorems into `ModuleSource.Module`.

2. **Stratified `not p(x)` Premise Semantics & Finite-Ground Complement Equivalence**:
   Formalizes closed-signature ground terms (`GroundTerm`), acyclic finite-ground sorts
   (`FiniteGroundSort`, module-checked `FiniteGroundSortInModule` enforcing `.ast` carriers on
   all reachable sorts so builtin infinite carriers such as `String`/`Int` are rejected, and
   computable `groundCarrier`), two-stratum ground Horn derivation (`StratifiedDerives`) with
   unary negative premises `not targetRel(x)` over finite-ground sorts, exact sound-and-complete
   complement expansion (`finite_ground_not_iff_complement` and
   `stratified_neg_elim_iff_positive`), and three separating obstructions:
   - `nat_finitely_many_ctors_infinite_ground`: finitely many constructors do not imply a finite
     ground carrier;
   - `open_theory_extension_breaks_complement`: expanding negation before closing theory joins
     breaks soundness under later sort extensions;
   - `unstratified_not_no_consistent_model`: cyclic negation admits no valid stratification and
     no consistent two-valued model.

3. **Concrete Higher-Order & Semantic Controls**:
   Includes the authentic resolved higher-order `Iter.Loop` theory (with higher-order `Ask` and
   `Execute`, `AskModel`, `Answered`, `RunCalls`, `EndTurn`, and exact `Signal` complement matching
   `noTask`), rich nested multi-binder/substitution/collection round-trip controls, and negative
   malformed-input and semantic-obstruction controls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.CanonicalHOPrint

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

/-! ## Section 1: Resolved Single-Theory Higher-Order Core -/

/-- A premise in a resolved canonical higher-order inference: either any standard
`OSLF.MeTTaIL.Syntax.Premise` (`freshness`, `congruence`, `scopedStep`, `relationQuery`,
`forAll`) or a stratified negative query `not "rel"(args...)`. -/
inductive CanonicalPremise where
  | base (premise : Premise)
  | negQuery (relation : String) (args : List Pattern)
  deriving DecidableEq, Repr

/-- Lower a `CanonicalPremise` into a positive `OSLF.MeTTaIL.Syntax.Premise` by routing each
`negQuery rel args` to its generated positive complement relation `negRelName rel`. -/
def CanonicalPremise.lowerPositive (negRelName : String → String) : CanonicalPremise → Premise
  | .base p => p
  | .negQuery rel args => .relationQuery (negRelName rel) args

/-- One inference rule in a resolved canonical higher-order module at the resolved OSLF/Horn
premise layer (`OSLF.MeTTaIL.Syntax.Premise` plus stratified negative queries `negQuery`),
distinct from surface `ModuleSource.Judgments.Premise` (`fresh`/`with`/`proving`) blocks. -/
structure CanonicalInference where
  name : String
  context : List (String × TypeExpr)
  premises : List CanonicalPremise
  conclusion : Judgments.Call
  deriving DecidableEq, Repr

/-- A single module-algebra-resolved higher-order theory over the real `OSLF.MeTTaIL.Syntax`
and `ModuleSource.Judgments` AST types (including all four `Judgments.Observation` polarities:
`ordinary` / `->`, `step` / `~>`, `path` / `~>*`, and `equation` / `==`). All theory joins,
applications, and short forms are already expanded while every higher-order binder, binder display
name, continuation application, explicit substitution, collection, and typed context remains native. -/
structure CanonicalHOModule where
  moduleName : String
  theoryName : String
  types : List TypeDecl
  terms : List GrammarRule
  relations : List LogicRelationDecl := []
  judgments : List Judgments.Declaration := []
  inferences : List CanonicalInference := []
  equations : List Equation := []
  rewrites : List RewriteRule := []
  deriving DecidableEq, Repr

/-- Project a resolved canonical higher-order module to its five-field `LanguageDef.Source`. -/
def CanonicalHOModule.toSource (m : CanonicalHOModule) : LanguageDef.Source where
  name := m.theoryName
  types := m.types
  terms := m.terms
  equations := m.equations
  rewrites := m.rewrites

/-- Embed a resolved canonical higher-order module as a single-theory `ModuleSource.Module`
with no imports and entry `theory <theoryName>()`. -/
def CanonicalHOModule.toModuleSource (m : CanonicalHOModule) : ModuleSource.Module :=
  let blocks : List ModuleSource.Block :=
    (if m.types.isEmpty then [] else [.types m.types]) ++
    (if m.terms.isEmpty then [] else [.terms m.terms]) ++
    (if m.equations.isEmpty then [] else [.equations m.equations]) ++
    (if m.rewrites.isEmpty then [] else [.rewrites m.rewrites])
  { imports := []
    name := m.moduleName
    theories := [{ name := m.theoryName, params := [], body := .extend none blocks }]
    entry := some ([m.theoryName], []) }

/-- Extract all `TypeDecl` rows from a `ModuleSource.Block` list. -/
def extractBlockTypes (bs : List ModuleSource.Block) : List TypeDecl :=
  bs.flatMap fun
    | .types ds => ds
    | _ => []

/-- Extract all `GrammarRule` rows from a `ModuleSource.Block` list. -/
def extractBlockTerms (bs : List ModuleSource.Block) : List GrammarRule :=
  bs.flatMap fun
    | .terms rs _ _ => rs
    | _ => []

/-- Extract all `Equation` rows from a `ModuleSource.Block` list. -/
def extractBlockEquations (bs : List ModuleSource.Block) : List Equation :=
  bs.flatMap fun
    | .equations es => es
    | _ => []

/-- Extract all `RewriteRule` rows from a `ModuleSource.Block` list. -/
def extractBlockRewrites (bs : List ModuleSource.Block) : List RewriteRule :=
  bs.flatMap fun
    | .rewrites rs => rs
    | _ => []

theorem toModuleSource_imports (m : CanonicalHOModule) :
    m.toModuleSource.imports = [] := rfl

theorem toModuleSource_name (m : CanonicalHOModule) :
    m.toModuleSource.name = m.moduleName := rfl

theorem toModuleSource_entry (m : CanonicalHOModule) :
    m.toModuleSource.entry = some ([m.theoryName], []) := rfl

theorem toModuleSource_single_theory (m : CanonicalHOModule) :
    m.toModuleSource.theories.length = 1 := rfl

theorem toModuleSource_preserves_rows (m : CanonicalHOModule) :
    ∃ bs : List ModuleSource.Block,
      m.toModuleSource.theories = [{ name := m.theoryName, params := [], body := .extend none bs }] ∧
      extractBlockTypes bs = m.types ∧
      extractBlockTerms bs = m.terms ∧
      extractBlockEquations bs = m.equations ∧
      extractBlockRewrites bs = m.rewrites := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · cases h : m.types <;> cases m.terms <;> cases m.equations <;> cases m.rewrites <;>
      simp [extractBlockTypes]
  · cases m.types <;> cases h : m.terms <;> cases m.equations <;> cases m.rewrites <;>
      simp [extractBlockTerms]
  · cases m.types <;> cases m.terms <;> cases h : m.equations <;> cases m.rewrites <;>
      simp [extractBlockEquations]
  · cases m.types <;> cases m.terms <;> cases m.equations <;> cases h : m.rewrites <;>
      simp [extractBlockRewrites]

/-! ## Section 2: Lexical Primitives, String Escaping, Decimal Naturals & Tokenizer -/

def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\t' || c == '\r'

def isDecDigit (c : Char) : Bool :=
  48 ≤ c.toNat && c.toNat ≤ 57

def isAsciiAlpha (c : Char) : Bool :=
  (97 ≤ c.toNat && c.toNat ≤ 122) || (65 ≤ c.toNat && c.toNat ≤ 90)

def isIdentStart (c : Char) : Bool :=
  isAsciiAlpha c || c == '_'

def isIdentCont (c : Char) : Bool :=
  isAsciiAlpha c || isDecDigit c || c == '_' || c == '\'' || c == '′'

/-- Minimal canonical identifier invariant: non-empty ASCII letter/underscore start followed by
alphanumeric, underscore, apostrophe, or prime characters. Zero reserved keywords are excluded. -/
def isCanonIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentCont

def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def parseHexDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3
  | '4' => some 4 | '5' => some 5 | '6' => some 6 | '7' => some 7
  | '8' => some 8 | '9' => some 9
  | 'a' | 'A' => some 10 | 'b' | 'B' => some 11
  | 'c' | 'C' => some 12 | 'd' | 'D' => some 13
  | 'e' | 'E' => some 14 | 'f' | 'F' => some 15
  | _ => none

theorem parseHexDigit_hexDigit (n : Nat) (h : n < 16) :
    parseHexDigit (hexDigit n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => omega

def quoteChar (c : Char) : List Char :=
  if c = '\n' then ['\\', 'n']
  else if c = '\t' then ['\\', 't']
  else if c = '\r' then ['\\', 'r']
  else if c = '\\' then ['\\', '\\']
  else if c = '"' then ['\\', '"']
  else if c.toNat ≤ 31 ∨ c.toNat = 127 then
    ['\\', 'x', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def renderStringLit (s : String) : String :=
  String.ofList ('"' :: s.toList.flatMap quoteChar ++ ['"'])

def lexStringBody : List Char → Except String (List Char × List Char)
  | [] => .error "unterminated string literal"
  | '"' :: rest => .ok ([], rest)
  | '\\' :: 'n' :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure ('\n' :: cs, rem)
  | '\\' :: 't' :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure ('\t' :: cs, rem)
  | '\\' :: 'r' :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure ('\r' :: cs, rem)
  | '\\' :: '\\' :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure ('\\' :: cs, rem)
  | '\\' :: '"' :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure ('"' :: cs, rem)
  | '\\' :: 'x' :: h1 :: h2 :: rest =>
      match parseHexDigit h1, parseHexDigit h2 with
      | some d1, some d2 => do
          let (cs, rem) ← lexStringBody rest
          pure (Char.ofNat (d1 * 16 + d2) :: cs, rem)
      | _, _ => .error "invalid hex escape in string literal"
  | '\\' :: _ => .error "invalid escape sequence in string literal"
  | c :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure (c :: cs, rem)

theorem lexStringBody_quoteChars (cs rest : List Char) :
    lexStringBody (cs.flatMap quoteChar ++ '"' :: rest) = .ok (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    generalize hq : quoteChar c = qc
    unfold quoteChar at hq
    split_ifs at hq with h1 h2 h3 h4 h5 h6
    · subst h1; subst hq; simp [lexStringBody, ih]
    · subst h2; subst hq; simp [lexStringBody, ih]
    · subst h3; subst hq; simp [lexStringBody, ih]
    · subst h4; subst hq; simp [lexStringBody, ih]
    · subst h5; subst hq; simp [lexStringBody, ih]
    · subst hq
      have hdiv : c.toNat / 16 < 16 := by omega
      have hmod : c.toNat % 16 < 16 := by omega
      have hrec : (c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by omega
      simp only [List.cons_append, List.nil_append, lexStringBody,
        parseHexDigit_hexDigit _ hdiv, parseHexDigit_hexDigit _ hmod, hrec, Char.ofNat_toNat]
      simp [ih]
    · subst hq
      simp only [List.cons_append, List.nil_append]
      rw [lexStringBody.eq_def]
      split
      · rename_i heq; cases heq
      · rename_i r heq; exact False.elim (h5 (List.cons.inj heq).1)
      · rename_i r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i h1' h2' r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i r heq; exact False.elim (h4 (List.cons.inj heq).1)
      · rename_i c' r heq
        have ⟨hc', hr⟩ := List.cons.inj heq
        subst hc'; subst hr
        simp [ih]

def parseDecDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3
  | '4' => some 4 | '5' => some 5 | '6' => some 6 | '7' => some 7
  | '8' => some 8 | '9' => some 9
  | _ => none

theorem parseDecDigit_hexDigit (n : Nat) (h : n < 10) :
    parseDecDigit (hexDigit n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

theorem isDecDigit_hexDigit (n : Nat) (h : n < 10) :
    isDecDigit (hexDigit n) = true := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

def renderNatChars (n : Nat) : List Char :=
  if n < 10 then [hexDigit n]
  else renderNatChars (n / 10) ++ [hexDigit (n % 10)]
termination_by n
decreasing_by omega

def parseDecDigitsAcc (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
      match parseDecDigit c with
      | some d => parseDecDigitsAcc (acc * 10 + d) cs
      | none => none

theorem parseDecDigitsAcc_append (acc : Nat) (ds : List Char) (d : Nat) (hd : d < 10) :
    parseDecDigitsAcc acc (ds ++ [hexDigit d]) =
      (parseDecDigitsAcc acc ds).map (· * 10 + d) := by
  induction ds generalizing acc with
  | nil => simp [parseDecDigitsAcc, parseDecDigit_hexDigit d hd]
  | cons c cs ih =>
    simp only [List.cons_append, parseDecDigitsAcc]
    cases parseDecDigit c with
    | none => rfl
    | some v => exact ih (acc * 10 + v)

theorem renderNatChars_nonempty (n : Nat) : renderNatChars n ≠ [] := by
  unfold renderNatChars
  split <;> simp

theorem renderNatChars_all_digit (n : Nat) :
    ∀ c ∈ renderNatChars n, isDecDigit c = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold renderNatChars
    split
    · rename_i hlt
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact isDecDigit_hexDigit n hlt
    · rename_i hge
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      cases hc with
      | inl hmem => exact ih (n / 10) (by omega) c hmem
      | inr heq => subst heq; exact isDecDigit_hexDigit (n % 10) (by omega)

theorem parseDecDigitsAcc_renderNatChars (n : Nat) :
    parseDecDigitsAcc 0 (renderNatChars n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold renderNatChars
    split
    · rename_i hlt
      simp [parseDecDigitsAcc, parseDecDigit_hexDigit n hlt]
    · rename_i hge
      rw [parseDecDigitsAcc_append 0 _ (n % 10) (by omega), ih (n / 10) (by omega)]
      simp only [Option.map_some]
      congr 1
      omega

/-- Canonical token vocabulary for resolved higher-order `.module` files.
No reserved keywords exist in the lexer; every identifier lexes uniformly as `.ident`. -/
inductive Tok where
  | ident (s : String)
  | str (s : String)
  | nat (n : Nat)
  | bvar (n : Nat)
  | starVar
  | starSep
  | starZip
  | starMap
  | starOpt
  | dollarEval
  | lparen
  | rparen
  | lbrace
  | rbrace
  | lbracket
  | rbracket
  | hashLbrace
  | bangLbracket
  | comma
  | semi
  | colon
  | dot
  | ellipsis
  | caret
  | qmark
  | hash
  | pipe
  | turnstile
  | arrow
  | tildeArrow
  | tildeArrowStar
  | eq
  | eqEq
  | star
  | substSlash
  deriving DecidableEq, Repr

/-- Token validity predicate: identifier tokens carry canonical identifiers. -/
def ValidTok : Tok → Bool
  | .ident s => isCanonIdent s
  | _ => true

def renderTok : Tok → String
  | .ident s => s
  | .str s => renderStringLit s
  | .nat n => String.ofList (renderNatChars n)
  | .bvar n => String.ofList ('#' :: renderNatChars n)
  | .starVar => "*var"
  | .starSep => "*sep"
  | .starZip => "*zip"
  | .starMap => "*map"
  | .starOpt => "*opt"
  | .dollarEval => "$eval"
  | .lparen => "("
  | .rparen => ")"
  | .lbrace => "{"
  | .rbrace => "}"
  | .lbracket => "["
  | .rbracket => "]"
  | .hashLbrace => "#{"
  | .bangLbracket => "!["
  | .comma => ","
  | .semi => ";"
  | .colon => ":"
  | .dot => "."
  | .ellipsis => "..."
  | .caret => "^"
  | .qmark => "?"
  | .hash => "#"
  | .pipe => "|"
  | .turnstile => "|-"
  | .arrow => "->"
  | .tildeArrow => "~>"
  | .tildeArrowStar => "~>*"
  | .eq => "="
  | .eqEq => "=="
  | .star => "*"
  | .substSlash => "/#0"

/-- Choose a readable, guaranteed non-empty whitespace separator between adjacent tokens. -/
def tokSep (prev next : Tok) : String :=
  match prev, next with
  | .semi, _ => "\n  "
  | .lbrace, .rbrace => " "
  | .rbrace, _ => "\n"
  | _, _ => " "

def renderTokensAux : List Tok → String
  | [] => ""
  | [t] => renderTok t
  | t₁ :: t₂ :: rest => renderTok t₁ ++ tokSep t₁ t₂ ++ renderTokensAux (t₂ :: rest)

/-- Render a canonical token stream into readable `.module` text with trailing newline. -/
def renderTokens (ts : List Tok) : String :=
  if ts.isEmpty then "" else renderTokensAux ts ++ "\n"

private theorem length_dropWhile_le {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.dropWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.dropWhile]
    split
    · exact Nat.le_trans (length_dropWhile_le p xs) (Nat.le_succ _)
    · exact Nat.le_refl _

private theorem of_mem_takeWhile {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → p x = true
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.takeWhile] at h
    split at h
    · rename_i hy
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact hy
      · exact of_mem_takeWhile hmem
    · cases h

/-- Single-character-step state machine for skipping whitespace and `-- ...` line comments
(pure structural recursion on `List Char`, zero `brecOn`). -/
def skipWsState : Bool → Bool → List Char → List Char
  | true, _, [] => []
  | false, true, [] => ['-']
  | false, false, [] => []
  | true, _, c :: rest => if c == '\n' then skipWsState false false rest else skipWsState true false rest
  | false, true, c :: rest => if c == '-' then skipWsState true false rest else '-' :: c :: rest
  | false, false, c :: rest =>
      if c == '-' then skipWsState false true rest
      else if isWsChar c then skipWsState false false rest
      else c :: rest

/-- Skip spaces, tabs, newlines, carriage returns, and `-- ...` line comments. -/
def skipWs (cs : List Char) : List Char :=
  skipWsState false false cs

theorem skipWs_nil : skipWs [] = [] := rfl

theorem skipWs_append_ws (ws rest : List Char)
    (hws : ∀ c ∈ ws, isWsChar c = true) :
    skipWs (ws ++ rest) = skipWs rest := by
  induction ws with
  | nil => rfl
  | cons c cs ih =>
    have hc : isWsChar c = true := hws c (by simp)
    have hcs : ∀ x ∈ cs, isWsChar x = true := fun x hx => hws x (by simp [hx])
    have hne : c ≠ '-' := by
      intro heq; subst heq; simp [isWsChar] at hc
    simp only [List.cons_append, skipWs, skipWsState, beq_false_of_ne hne, Bool.false_eq_true,
      ↓reduceIte, hc] at ih ⊢
    exact ih hcs

def startsWithIdentCont : List Char → Bool
  | c :: _ => isIdentCont c
  | [] => false

/-- Lex a `#`-prefixed token (`#{`, `#n`, or `#`). -/
def lexHash : List Char → Except String (Tok × List Char)
  | '{' :: rest => .ok (.hashLbrace, rest)
  | c :: rest =>
      if isDecDigit c then
        let ds := c :: rest.takeWhile isDecDigit
        let rem := rest.dropWhile isDecDigit
        match parseDecDigitsAcc 0 ds with
        | some n => .ok (.bvar n, rem)
        | none => .error "invalid bound variable index"
      else .ok (.hash, c :: rest)
  | [] => .ok (.hash, [])

/-- Lex one token from a non-empty, whitespace-trimmed character stream. -/
def lexOne : List Char → Except String (Tok × List Char)
  | [] => .error "unexpected end of input"
  | '"' :: rest => do
      let (cs, rem) ← lexStringBody rest
      pure (.str (String.ofList cs), rem)
  | '#' :: rest => lexHash rest
  | '*' :: 'v' :: 'a' :: 'r' :: rest =>
      if !startsWithIdentCont rest then .ok (.starVar, rest) else .error "invalid * operator"
  | '*' :: 's' :: 'e' :: 'p' :: rest =>
      if !startsWithIdentCont rest then .ok (.starSep, rest) else .error "invalid * operator"
  | '*' :: 'z' :: 'i' :: 'p' :: rest =>
      if !startsWithIdentCont rest then .ok (.starZip, rest) else .error "invalid * operator"
  | '*' :: 'm' :: 'a' :: 'p' :: rest =>
      if !startsWithIdentCont rest then .ok (.starMap, rest) else .error "invalid * operator"
  | '*' :: 'o' :: 'p' :: 't' :: rest =>
      if !startsWithIdentCont rest then .ok (.starOpt, rest) else .error "invalid * operator"
  | '*' :: rest => .ok (.star, rest)
  | '$' :: 'e' :: 'v' :: 'a' :: 'l' :: rest =>
      if !startsWithIdentCont rest then .ok (.dollarEval, rest) else .error "invalid $ operator"
  | '!' :: '[' :: rest => .ok (.bangLbracket, rest)
  | '.' :: '.' :: '.' :: rest => .ok (.ellipsis, rest)
  | '.' :: rest => .ok (.dot, rest)
  | '|' :: '-' :: rest => .ok (.turnstile, rest)
  | '|' :: rest => .ok (.pipe, rest)
  | '-' :: '>' :: rest => .ok (.arrow, rest)
  | '~' :: '>' :: '*' :: rest => .ok (.tildeArrowStar, rest)
  | '~' :: '>' :: rest => .ok (.tildeArrow, rest)
  | '=' :: '=' :: rest => .ok (.eqEq, rest)
  | '=' :: rest => .ok (.eq, rest)
  | '/' :: '#' :: '0' :: rest => .ok (.substSlash, rest)
  | '(' :: rest => .ok (.lparen, rest)
  | ')' :: rest => .ok (.rparen, rest)
  | '{' :: rest => .ok (.lbrace, rest)
  | '}' :: rest => .ok (.rbrace, rest)
  | '[' :: rest => .ok (.lbracket, rest)
  | ']' :: rest => .ok (.rbracket, rest)
  | ',' :: rest => .ok (.comma, rest)
  | ';' :: rest => .ok (.semi, rest)
  | ':' :: rest => .ok (.colon, rest)
  | '^' :: rest => .ok (.caret, rest)
  | '?' :: rest => .ok (.qmark, rest)
  | c :: rest =>
      if isDecDigit c then
        let ds := c :: rest.takeWhile isDecDigit
        let rem := rest.dropWhile isDecDigit
        match parseDecDigitsAcc 0 ds with
        | some n => .ok (.nat n, rem)
        | none => .error "invalid natural number literal"
      else if isIdentStart c then
        let chars := c :: rest.takeWhile isIdentCont
        let rem := rest.dropWhile isIdentCont
        .ok (.ident (String.ofList chars), rem)
      else
        .error s!"unexpected character '{c}'"

/-- Fuel-bounded total lexer; at top level `cs.length + 1` always suffices since every token
consumes at least one character. -/
def lexGo : Nat → List Char → Except String (List Tok)
  | 0, cs =>
      match skipWs cs with
      | [] => .ok []
      | _ => .error "lexer fuel exhausted"
  | fuel + 1, cs =>
      match skipWs cs with
      | [] => .ok []
      | nonEmpty => do
          let (tok, rest) ← lexOne nonEmpty
          let toks ← lexGo fuel rest
          pure (tok :: toks)

/-- Total computable lexer from canonical `.module` text to a token list. -/
def lex (s : String) : Except String (List Tok) :=
  let cs := s.toList
  lexGo (cs.length + 1) cs

/-! ### Lexer Round-Trip & Validity Proofs -/

private theorem ws_not_identCont {c : Char} (h : isWsChar c = true) : isIdentCont c = false := by
  simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl

private theorem ws_not_decDigit {c : Char} (h : isWsChar c = true) : isDecDigit c = false := by
  simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl

private theorem ws_startsWithIdentCont {rest : List Char}
    (h : rest = [] ∨ ∃ c cs, rest = c :: cs ∧ isWsChar c = true) :
    startsWithIdentCont rest = false := by
  rcases h with rfl | ⟨c, cs, rfl, hc⟩
  · rfl
  · exact ws_not_identCont hc

private theorem takeWhile_dropWhile_ws {p : Char → Bool} {xs rest : List Char}
    (hxs : ∀ c ∈ xs, p c = true)
    (hrest : rest = [] ∨ ∃ c cs, rest = c :: cs ∧ p c = false) :
    (xs ++ rest).takeWhile p = xs ∧ (xs ++ rest).dropWhile p = rest := by
  induction xs with
  | nil =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · simp
    · simp [hc]
  | cons a as ih =>
    have ha : p a = true := hxs a (by simp)
    have has : ∀ c ∈ as, p c = true := fun c hc => hxs c (by simp [hc])
    obtain ⟨h1, h2⟩ := ih has
    simp [ha, h1, h2]

private theorem identStart_ne_punct {c : Char} (h : isIdentStart c = true) :
    c ≠ '"' ∧ c ≠ '#' ∧ c ≠ '*' ∧ c ≠ '$' ∧ c ≠ '!' ∧ c ≠ '.' ∧ c ≠ '|' ∧ c ≠ '-' ∧
    c ≠ '~' ∧ c ≠ '=' ∧ c ≠ '/' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '{' ∧ c ≠ '}' ∧ c ≠ '[' ∧
    c ≠ ']' ∧ c ≠ ',' ∧ c ≠ ';' ∧ c ≠ ':' ∧ c ≠ '^' ∧ c ≠ '?' ∧ isDecDigit c = false := by
  have hle : (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ c.toNat = 95 := by
    simp only [isIdentStart, isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · subst h3; exact Or.inr (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (intro heq; subst heq; exact absurd h (by decide))
    | (simp only [isDecDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)

private theorem decDigit_ne_punct {c : Char} (h : isDecDigit c = true) :
    c ≠ '"' ∧ c ≠ '#' ∧ c ≠ '*' ∧ c ≠ '$' ∧ c ≠ '!' ∧ c ≠ '.' ∧ c ≠ '|' ∧ c ≠ '-' ∧
    c ≠ '~' ∧ c ≠ '=' ∧ c ≠ '/' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '{' ∧ c ≠ '}' ∧ c ≠ '[' ∧
    c ≠ ']' ∧ c ≠ ',' ∧ c ≠ ';' ∧ c ≠ ':' ∧ c ≠ '^' ∧ c ≠ '?' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (intro heq; subst heq; exact absurd h (by decide))

private theorem lexOne_ident (c : Char) (cs rest : List Char)
    (hc : isIdentStart c = true) (hcs : ∀ x ∈ cs, isIdentCont x = true)
    (hrest : rest = [] ∨ ∃ w ws, rest = w :: ws ∧ isWsChar w = true) :
    lexOne (c :: cs ++ rest) = .ok (.ident (String.ofList (c :: cs)), rest) := by
  have hp := identStart_ne_punct hc
  have htw := takeWhile_dropWhile_ws (p := isIdentCont) (xs := cs) (rest := rest) hcs
    (by
      rcases hrest with rfl | ⟨w, ws, rfl, hw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, ws, rfl, ws_not_identCont hw⟩)
  rw [lexOne.eq_def]
  split
  · rename_i heq; cases heq
  all_goals
    first
    | (rename_i _ heq; exact absurd (List.cons.inj heq).1 (by simp [hp]))
    | (rename_i c' r heq
       have ⟨hc', hr⟩ := List.cons.inj heq
       subst hc'; subst hr
       simp [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc, htw.1, htw.2])

private theorem lexOne_nat (n : Nat) (rest : List Char)
    (hrest : rest = [] ∨ ∃ w ws, rest = w :: ws ∧ isWsChar w = true) :
    lexOne (renderNatChars n ++ rest) = .ok (.nat n, rest) := by
  have hne := renderNatChars_nonempty n
  have hall := renderNatChars_all_digit n
  cases hd : renderNatChars n with
  | nil => exact False.elim (hne hd)
  | cons c cs =>
    have hc : isDecDigit c = true := hall c (by simp [hd])
    have hcs : ∀ x ∈ cs, isDecDigit x = true := fun x hx => hall x (by simp [hd, hx])
    have hp := decDigit_ne_punct hc
    have htw := takeWhile_dropWhile_ws (p := isDecDigit) (xs := cs) (rest := rest) hcs
      (by
        rcases hrest with rfl | ⟨w, ws, rfl, hw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w, ws, rfl, ws_not_decDigit hw⟩)
    have hparse : parseDecDigitsAcc 0 (c :: cs) = some n := by
      rw [← hd]; exact parseDecDigitsAcc_renderNatChars n
    simp only [List.cons_append]
    rw [lexOne.eq_def]
    split
    · rename_i heq; cases heq
    all_goals
      first
      | (rename_i _ heq; exact absurd (List.cons.inj heq).1 (by simp [hp]))
      | (rename_i c' r heq
         have ⟨hc', hr⟩ := List.cons.inj heq
         subst hc'; subst hr
         simp [hc, htw.1, htw.2, hparse])

private theorem lexOne_bvar (n : Nat) (rest : List Char)
    (hrest : rest = [] ∨ ∃ w ws, rest = w :: ws ∧ isWsChar w = true) :
    lexOne ('#' :: renderNatChars n ++ rest) = .ok (.bvar n, rest) := by
  have hne := renderNatChars_nonempty n
  have hall := renderNatChars_all_digit n
  cases hd : renderNatChars n with
  | nil => exact False.elim (hne hd)
  | cons c cs =>
    have hc : isDecDigit c = true := hall c (by simp [hd])
    have hcs : ∀ x ∈ cs, isDecDigit x = true := fun x hx => hall x (by simp [hd, hx])
    have hcne : c ≠ '{' := (decDigit_ne_punct hc).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htw := takeWhile_dropWhile_ws (p := isDecDigit) (xs := cs) (rest := rest) hcs
      (by
        rcases hrest with rfl | ⟨w, ws, rfl, hw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w, ws, rfl, ws_not_decDigit hw⟩)
    have hparse : parseDecDigitsAcc 0 (c :: cs) = some n := by
      rw [← hd]; exact parseDecDigitsAcc_renderNatChars n
    simp only [List.cons_append, lexOne]
    rw [lexHash.eq_def]
    split
    · rename_i r heq; exact False.elim (hcne (List.cons.inj heq).1)
    · rename_i c' r heq
      have ⟨hc', hr⟩ := List.cons.inj heq
      subst hc'; subst hr
      simp [hc, htw.1, htw.2, hparse]
    · rename_i heq; cases heq

/-- Every valid token rendered into characters followed by whitespace or EOF lexes back to itself. -/
theorem lexOne_renderTok (t : Tok) (ht : ValidTok t = true) (rest : List Char)
    (hrest : rest = [] ∨ ∃ c cs, rest = c :: cs ∧ isWsChar c = true) :
    lexOne ((renderTok t).toList ++ rest) = .ok (t, rest) := by
  cases t with
  | ident s =>
    simp only [ValidTok, isCanonIdent] at ht
    cases hs : s.toList with
    | nil => simp [hs] at ht
    | cons c cs =>
      simp only [hs, Bool.and_eq_true, List.all_eq_true] at ht
      have h1 : (renderTok (.ident s)).toList = c :: cs := hs
      rw [h1]
      have h2 := lexOne_ident c cs rest ht.1 ht.2 hrest
      have hs' : String.ofList (c :: cs) = s := by rw [← hs, String.ofList_toList]
      rw [hs'] at h2
      exact h2
  | str s =>
    simp only [renderTok, renderStringLit, String.toList_ofList, List.cons_append, List.append_assoc,
      List.nil_append]
    simp only [lexOne, lexStringBody_quoteChars, bind, Except.bind, pure, Except.pure,
      String.ofList_toList]
  | nat n =>
    simp only [renderTok, String.toList_ofList]
    exact lexOne_nat n rest hrest
  | bvar n =>
    simp only [renderTok, String.toList_ofList]
    exact lexOne_bvar n rest hrest
  | starVar =>
    have hsw := ws_startsWithIdentCont hrest
    change lexOne ('*' :: 'v' :: 'a' :: 'r' :: rest) = .ok (.starVar, rest)
    simp [lexOne, hsw]
  | starSep =>
    have hsw := ws_startsWithIdentCont hrest
    change lexOne ('*' :: 's' :: 'e' :: 'p' :: rest) = .ok (.starSep, rest)
    simp [lexOne, hsw]
  | starZip =>
    have hsw := ws_startsWithIdentCont hrest
    change lexOne ('*' :: 'z' :: 'i' :: 'p' :: rest) = .ok (.starZip, rest)
    simp [lexOne, hsw]
  | starMap =>
    have hsw := ws_startsWithIdentCont hrest
    change lexOne ('*' :: 'm' :: 'a' :: 'p' :: rest) = .ok (.starMap, rest)
    simp [lexOne, hsw]
  | starOpt =>
    have hsw := ws_startsWithIdentCont hrest
    change lexOne ('*' :: 'o' :: 'p' :: 't' :: rest) = .ok (.starOpt, rest)
    simp [lexOne, hsw]
  | dollarEval =>
    have hsw := ws_startsWithIdentCont hrest
    change lexOne ('$' :: 'e' :: 'v' :: 'a' :: 'l' :: rest) = .ok (.dollarEval, rest)
    simp [lexOne, hsw]
  | lparen => rfl
  | rparen => rfl
  | lbrace => rfl
  | rbrace => rfl
  | lbracket => rfl
  | rbracket => rfl
  | hashLbrace => rfl
  | bangLbracket => rfl
  | comma => rfl
  | semi => rfl
  | colon => rfl
  | ellipsis => rfl
  | caret => rfl
  | qmark => rfl
  | turnstile => rfl
  | arrow => rfl
  | tildeArrowStar => rfl
  | tildeArrow =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · rfl
    · simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl
  | eqEq => rfl
  | substSlash => rfl
  | dot =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · rfl
    · simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl
  | hash =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · rfl
    · simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl
  | pipe =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · rfl
    · simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl
  | eq =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · rfl
    · simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl
  | star =>
    rcases hrest with rfl | ⟨c, cs, rfl, hc⟩
    · rfl
    · simp only [isWsChar, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl

private theorem renderTok_head_not_ws (t : Tok) (ht : ValidTok t = true) :
    (∃ c cs, (renderTok t).toList = c :: cs ∧ isWsChar c = false ∧ c ≠ '-') ∨
      (t = .arrow ∧ (renderTok t).toList = ['-', '>']) := by
  cases t with
  | ident s =>
    simp only [ValidTok, isCanonIdent] at ht
    cases hs : s.toList with
    | nil => simp [hs] at ht
    | cons c cs =>
      simp only [hs, Bool.and_eq_true] at ht
      have hne : c ≠ '-' := (identStart_ne_punct ht.1).2.2.2.2.2.2.2.1
      have hnw : isWsChar c = false := by
        simp only [isWsChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (intro heq; subst heq; exact absurd ht.1 (by decide))
      exact Or.inl ⟨c, cs, hs, hnw, hne⟩
  | str s =>
    exact Or.inl ⟨'"', s.toList.flatMap quoteChar ++ ['"'], by simp [renderTok, renderStringLit], rfl, by decide⟩
  | nat n =>
    have hne := renderNatChars_nonempty n
    have hall := renderNatChars_all_digit n
    cases hd : renderNatChars n with
    | nil => exact False.elim (hne hd)
    | cons c cs =>
      have hc : isDecDigit c = true := hall c (by simp [hd])
      have hnw : isWsChar c = false := by
        simp only [isWsChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (intro heq; subst heq; exact absurd hc (by decide))
      exact Or.inl ⟨c, cs, by simp [renderTok, hd], hnw, (decDigit_ne_punct hc).2.2.2.2.2.2.2.1⟩
  | bvar n =>
    exact Or.inl ⟨'#', renderNatChars n, by simp [renderTok], rfl, by decide⟩
  | arrow => exact Or.inr ⟨rfl, rfl⟩
  | starVar => exact Or.inl ⟨'*', ['v', 'a', 'r'], rfl, rfl, by decide⟩
  | starSep => exact Or.inl ⟨'*', ['s', 'e', 'p'], rfl, rfl, by decide⟩
  | starZip => exact Or.inl ⟨'*', ['z', 'i', 'p'], rfl, rfl, by decide⟩
  | starMap => exact Or.inl ⟨'*', ['m', 'a', 'p'], rfl, rfl, by decide⟩
  | starOpt => exact Or.inl ⟨'*', ['o', 'p', 't'], rfl, rfl, by decide⟩
  | dollarEval => exact Or.inl ⟨'$', ['e', 'v', 'a', 'l'], rfl, rfl, by decide⟩
  | lparen => exact Or.inl ⟨'(', [], rfl, rfl, by decide⟩
  | rparen => exact Or.inl ⟨')', [], rfl, rfl, by decide⟩
  | lbrace => exact Or.inl ⟨'{', [], rfl, rfl, by decide⟩
  | rbrace => exact Or.inl ⟨'}', [], rfl, rfl, by decide⟩
  | lbracket => exact Or.inl ⟨'[', [], rfl, rfl, by decide⟩
  | rbracket => exact Or.inl ⟨']', [], rfl, rfl, by decide⟩
  | hashLbrace => exact Or.inl ⟨'#', ['{'], rfl, rfl, by decide⟩
  | bangLbracket => exact Or.inl ⟨'!', ['['], rfl, rfl, by decide⟩
  | comma => exact Or.inl ⟨',', [], rfl, rfl, by decide⟩
  | semi => exact Or.inl ⟨';', [], rfl, rfl, by decide⟩
  | colon => exact Or.inl ⟨':', [], rfl, rfl, by decide⟩
  | dot => exact Or.inl ⟨'.', [], rfl, rfl, by decide⟩
  | ellipsis => exact Or.inl ⟨'.', ['.', '.'], rfl, rfl, by decide⟩
  | caret => exact Or.inl ⟨'^', [], rfl, rfl, by decide⟩
  | qmark => exact Or.inl ⟨'?', [], rfl, rfl, by decide⟩
  | hash => exact Or.inl ⟨'#', [], rfl, rfl, by decide⟩
  | pipe => exact Or.inl ⟨'|', [], rfl, rfl, by decide⟩
  | turnstile => exact Or.inl ⟨'|', ['-'], rfl, rfl, by decide⟩
  | tildeArrow => exact Or.inl ⟨'~', ['>'], rfl, rfl, by decide⟩
  | tildeArrowStar => exact Or.inl ⟨'~', ['>', '*'], rfl, rfl, by decide⟩
  | eq => exact Or.inl ⟨'=', [], rfl, rfl, by decide⟩
  | eqEq => exact Or.inl ⟨'=', ['='], rfl, rfl, by decide⟩
  | star => exact Or.inl ⟨'*', [], rfl, rfl, by decide⟩
  | substSlash => exact Or.inl ⟨'/', ['#', '0'], rfl, rfl, by decide⟩

private theorem skipWs_renderTok_append (t : Tok) (ht : ValidTok t = true) (rest : List Char) :
    skipWs ((renderTok t).toList ++ rest) = (renderTok t).toList ++ rest := by
  rcases renderTok_head_not_ws t ht with ⟨c, cs, hlist, hnw, hne⟩ | ⟨rfl, hlist⟩
  · rw [hlist, List.cons_append]
    simp only [skipWs, skipWsState, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hnw]
  · rw [hlist]; rfl

private theorem tokSep_nonempty_ws (a b : Tok) :
    (∃ c cs, (tokSep a b).toList = c :: cs ∧ isWsChar c = true) ∧
      ∀ c ∈ (tokSep a b).toList, isWsChar c = true := by
  unfold tokSep
  split
  · refine ⟨⟨'\n', [' ', ' '], rfl, rfl⟩, fun c hc => ?_⟩
    change c ∈ ['\n', ' ', ' '] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  · refine ⟨⟨' ', [], rfl, rfl⟩, fun c hc => ?_⟩
    change c ∈ [' '] at hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  · refine ⟨⟨'\n', [], rfl, rfl⟩, fun c hc => ?_⟩
    change c ∈ ['\n'] at hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  · refine ⟨⟨' ', [], rfl, rfl⟩, fun c hc => ?_⟩
    change c ∈ [' '] at hc
    simp only [List.mem_singleton] at hc; subst hc; rfl

private theorem renderTok_len_pos (t : Tok) (ht : ValidTok t = true) :
    0 < (renderTok t).toList.length := by
  rcases renderTok_head_not_ws t ht with ⟨c, cs, hlist, _, _⟩ | ⟨_, hlist⟩ <;>
    simp [hlist]

private theorem renderTokensAux_len_ge (ts : List Tok) (hvalid : ∀ t ∈ ts, ValidTok t = true) :
    ts.length ≤ (renderTokensAux ts).toList.length := by
  induction ts with
  | nil => simp [renderTokensAux]
  | cons t rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, renderTokensAux]
      exact renderTok_len_pos t (hvalid t (by simp))
    | cons t₂ ts' =>
      have h1 := renderTok_len_pos t (hvalid t (by simp))
      have h2 := ih (fun x hx => hvalid x (by simp [hx]))
      simp only [renderTokensAux, String.toList_append, List.length_append, List.length_cons] at h2 ⊢
      omega

private theorem lexGo_renderTokensAux (ts : List Tok) (hvalid : ∀ t ∈ ts, ValidTok t = true)
    (fuel : Nat) (hfuel : ts.length ≤ fuel) :
    lexGo fuel ((renderTokensAux ts).toList ++ ['\n']) = .ok ts := by
  induction ts generalizing fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ f => rfl
  | cons t rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have ht : ValidTok t = true := hvalid t (by simp)
      cases rest with
      | nil =>
        simp only [renderTokensAux]
        have hskip := skipWs_renderTok_append t ht ['\n']
        have hne : (renderTok t).toList ++ ['\n'] ≠ [] := by simp
        cases hcs : (renderTok t).toList ++ ['\n'] with
        | nil => exact False.elim (hne hcs)
        | cons c0 cs0 =>
          rw [lexGo, ← hcs, hskip, hcs]
          simp only
          rw [← hcs, lexOne_renderTok t ht ['\n'] (Or.inr ⟨'\n', [], rfl, rfl⟩)]
          simp only [bind, Except.bind]
          cases f <;> simp [lexGo, skipWs, skipWsState, isWsChar, pure, Except.pure]
      | cons t₂ ts' =>
        have hsep := tokSep_nonempty_ws t t₂
        simp only [renderTokensAux, String.toList_append, List.append_assoc]
        have hskip := skipWs_renderTok_append t ht
          ((tokSep t t₂).toList ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n']))
        have hne : (renderTok t).toList ++
            ((tokSep t t₂).toList ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n'])) ≠ [] := by
          have hpos := renderTok_len_pos t ht
          intro heq
          have hlen := congrArg List.length heq
          simp only [List.length_append, List.length_nil] at hlen
          omega
        cases hcs : (renderTok t).toList ++
            ((tokSep t t₂).toList ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n'])) with
        | nil => exact False.elim (hne hcs)
        | cons c0 cs0 =>
          rw [lexGo, ← hcs, hskip, hcs]
          simp only
          have hsepStart : (tokSep t t₂).toList ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n']) = [] ∨
              ∃ c cs, (tokSep t t₂).toList ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n']) = c :: cs ∧
                isWsChar c = true := by
            rcases hsep.1 with ⟨c, cs, hce, hcws⟩
            exact Or.inr ⟨c, cs ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n']),
              by simp [hce], hcws⟩
          rw [← hcs, lexOne_renderTok t ht _ hsepStart]
          simp only [bind, Except.bind]
          have hws : skipWs ((tokSep t t₂).toList ++ ((renderTokensAux (t₂ :: ts')).toList ++ ['\n'])) =
              skipWs ((renderTokensAux (t₂ :: ts')).toList ++ ['\n']) :=
            skipWs_append_ws _ _ hsep.2
          have hf' : (t₂ :: ts').length ≤ f := by simp at hfuel; omega
          have hih := ih (fun x hx => hvalid x (by simp [hx])) f hf'
          cases f with
          | zero => simp at hf'
          | succ f' =>
            rw [lexGo, hws, ← lexGo]
            rw [hih]
            rfl

/-- Exact lexer round-trip: lexing rendered valid tokens always recovers the exact token list. -/
theorem lex_renderTokens (ts : List Tok) (hvalid : ∀ t ∈ ts, ValidTok t = true) :
    lex (renderTokens ts) = .ok ts := by
  unfold lex renderTokens
  cases ts with
  | nil => rfl
  | cons t rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.toList_append]
    have hlen : (t :: rest).length ≤ ((renderTokensAux (t :: rest)).toList ++ ['\n']).length + 1 := by
      have := renderTokensAux_len_ge (t :: rest) hvalid
      simp only [List.length_append, List.length_singleton]
      omega
    exact lexGo_renderTokensAux (t :: rest) hvalid _ hlen

private theorem lexHash_valid {cs rest : List Char} {t : Tok} (h : lexHash cs = .ok (t, rest)) :
    ValidTok t = true := by
  unfold lexHash at h
  split at h
  · cases h; rfl
  · split at h
    · dsimp only at h
      split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  · cases h; rfl

/-- Every token returned by `lexOne` is valid. -/
theorem lexOne_valid {cs rest : List Char} {t : Tok} (h : lexOne cs = .ok (t, rest)) :
    ValidTok t = true := by
  rw [lexOne.eq_def] at h
  split at h
  · cases h
  · rename_i r
    simp only [bind, Except.bind] at h
    cases hl : lexStringBody r with
    | error e => rw [hl] at h; cases h
    | ok p => rw [hl] at h; cases h; rfl
  · exact lexHash_valid h
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · rename_i c r
    split at h
    · dsimp only at h
      split at h
      · cases h; rfl
      · cases h
    · split at h
      · rename_i hstart
        cases h
        simp only [ValidTok, isCanonIdent, String.toList_ofList, hstart, Bool.true_and,
          List.all_eq_true]
        intro x hx
        exact of_mem_takeWhile hx
      · cases h

theorem lexGo_valid {fuel : Nat} {cs : List Char} {ts : List Tok}
    (h : lexGo fuel cs = .ok ts) : ∀ t ∈ ts, ValidTok t = true := by
  induction fuel generalizing cs ts with
  | zero =>
    unfold lexGo at h
    split at h
    · cases h; intro t ht; cases ht
    · cases h
  | succ f ih =>
    unfold lexGo at h
    cases hskip : skipWs cs with
    | nil => simp [hskip] at h; cases h; intro t ht; cases ht
    | cons c r =>
      simp only [hskip, bind, Except.bind] at h
      cases h1 : lexOne (c :: r) with
      | error e => simp [h1] at h
      | ok p =>
        simp only [h1] at h
        cases h2 : lexGo f p.2 with
        | error e => simp [h2] at h
        | ok ts' =>
          simp only [h2, pure, Except.pure, Except.ok.injEq] at h
          subst ts
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | hmem
          · exact lexOne_valid h1
          · exact ih h2 t hmem

/-- Every token produced by `lex` satisfies `ValidTok`. -/
theorem lex_valid {s : String} {ts : List Tok} (h : lex s = .ok ts) :
    ∀ t ∈ ts, ValidTok t = true :=
  lexGo_valid h

/-! ## Section 3: Minimal Honest Well-Formedness (`WellFormedCanonical`) -/

def wfTypeExpr : TypeExpr → Bool
  | .base name => isCanonIdent name
  | .arrow dom cod => wfTypeExpr dom && wfTypeExpr cod
  | .multiBinder elem => wfTypeExpr elem
  | .collection _ elem => wfTypeExpr elem

def wfPattern : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ args => wfPatternList args
  | .lambda binder? body =>
      (match binder? with | none => true | some b => isCanonIdent b) && wfPattern body
  | .multiLambda count binders body =>
      (binders.isEmpty || binders.length == count) &&
      binders.all isCanonIdent && wfPattern body
  | .subst body repl => wfPattern body && wfPattern repl
  | .collection _ elems rest? =>
      wfPatternList elems && (match rest? with | none => true | some r => isCanonIdent r)
where
  wfPatternList : List Pattern → Bool
    | [] => true
    | p :: ps => wfPattern p && wfPatternList ps

theorem wfPatternList_eq_all (ps : List Pattern) :
    wfPattern.wfPatternList ps = ps.all wfPattern := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [wfPattern.wfPatternList, ih]

def wfTermParam : TermParam → Bool
  | .simple name sort => isCanonIdent name && wfTypeExpr sort
  | .abstractionNamed binder? name sort =>
      (match binder? with | none => true | some b => isCanonIdent b) &&
      isCanonIdent name && wfTypeExpr sort
  | .multiAbstractionNamed binders name sort =>
      binders.all isCanonIdent && isCanonIdent name && wfTypeExpr sort

mutual
  def wfSyntaxOp : SyntaxPatternOp → Bool
    | .var name => isCanonIdent name
    | .sep _ _ none => true
    | .sep _ _ (some src) => wfSyntaxOp src
    | .zip l r => isCanonIdent l && isCanonIdent r
    | .map src params body =>
        wfSyntaxOp src && params.all isCanonIdent && wfSyntaxItems body
    | .opt inner => wfSyntaxItems inner

  def wfSyntaxItem : SyntaxItem → Bool
    | .terminal _ => true
    | .nonTerminal name => isCanonIdent name
    | .separator _ => true
    | .delimiter _ _ => true
    | .op op => wfSyntaxOp op

  def wfSyntaxItems : List SyntaxItem → Bool
    | [] => true
    | i :: is => wfSyntaxItem i && wfSyntaxItems is
end

theorem wfSyntaxItems_eq_all (items : List SyntaxItem) :
    wfSyntaxItems items = items.all wfSyntaxItem := by
  induction items with
  | nil => rfl
  | cons i is ih => simp [wfSyntaxItems, ih]

def wfTypeDecl (d : TypeDecl) : Bool :=
  isCanonIdent d.name

def wfGrammarRule (r : GrammarRule) : Bool :=
  isCanonIdent r.category &&
  r.params.all wfTermParam &&
  r.syntaxPattern.all wfSyntaxItem

def wfLogicRelationDecl (d : LogicRelationDecl) : Bool :=
  d.argTypes.all wfTypeExpr

def wfJudgmentDecl (d : Judgments.Declaration) : Bool :=
  isCanonIdent d.name &&
  d.inputs.all wfTypeExpr &&
  d.outputs.all wfTypeExpr

def wfJudgmentCall (c : Judgments.Call) : Bool :=
  isCanonIdent c.head && c.args.all wfPattern

def wfPremise : Premise → Bool
  | .freshness fc => isCanonIdent fc.varName && wfPattern fc.term
  | .congruence l r => wfPattern l && wfPattern r
  | .scopedStep s =>
      s.binders.all wfTypeExpr && wfTypeExpr s.resultType &&
      wfPattern s.source && wfPattern s.target
  | .relationQuery _ args => args.all wfPattern
  | .forAll coll param body => isCanonIdent coll && isCanonIdent param && wfPremise body

def wfCanonicalPremise : CanonicalPremise → Bool
  | .base p => wfPremise p
  | .negQuery _ args => args.all wfPattern

def wfContext (ctx : List (String × TypeExpr)) : Bool :=
  ctx.all fun (n, t) => isCanonIdent n && wfTypeExpr t

def wfOccurrence (o : MetavariableOccurrence) : Bool :=
  o.arguments.all wfPattern

def wfBindingSpec (b : RuleBindingSpec) : Bool :=
  b.dependencies.all (fun (_, ts) => ts.all wfTypeExpr) &&
  b.occurrences.all wfOccurrence

def wfEquation (e : Equation) : Bool :=
  wfContext e.typeContext &&
  e.premises.all wfPremise &&
  wfPattern e.left &&
  wfPattern e.right &&
  (match e.bindings with | none => true | some b => wfBindingSpec b)

def wfRewriteRule (r : RewriteRule) : Bool :=
  wfContext r.typeContext &&
  r.premises.all wfPremise &&
  wfPattern r.left &&
  wfPattern r.right &&
  (match r.bindings with | none => true | some b => wfBindingSpec b)

def wfCanonicalInference (i : CanonicalInference) : Bool :=
  wfContext i.context &&
  i.premises.all wfCanonicalPremise &&
  wfJudgmentCall i.conclusion

/-- Minimal honest well-formedness predicate for `CanonicalHOModule`: identifier-position names
are canonical identifiers and multi-binder name lists are either empty or match their arity. -/
def WellFormedCanonical (m : CanonicalHOModule) : Bool :=
  isCanonIdent m.moduleName &&
  isCanonIdent m.theoryName &&
  m.types.all wfTypeDecl &&
  m.terms.all wfGrammarRule &&
  m.relations.all wfLogicRelationDecl &&
  m.judgments.all wfJudgmentDecl &&
  m.inferences.all wfCanonicalInference &&
  m.equations.all wfEquation &&
  m.rewrites.all wfRewriteRule

/-! ## Section 4: Canonical Higher-Order Token Emitter & Printer -/

def emitCommaSep {α : Type} (f : α → List Tok) : List α → List Tok
  | [] => []
  | [x] => f x
  | x :: y :: rest => f x ++ [.comma] ++ emitCommaSep f (y :: rest)

def emitType : TypeExpr → List Tok
  | .base name => [.ident name]
  | .arrow dom cod =>
      let domToks := match dom with
        | .arrow _ _ => [.lparen] ++ emitType dom ++ [.rparen]
        | _ => emitType dom
      domToks ++ [.arrow] ++ emitType cod
  | .multiBinder elem =>
      match elem with
      | .arrow _ _ => [.lparen] ++ emitType elem ++ [.rparen, .star]
      | _ => emitType elem ++ [.star]
  | .collection kind elem =>
      let kw := match kind with
        | .vec => "Vec"
        | .hashBag => "HashBag"
        | .hashSet => "HashSet"
      [.ident kw, .lparen] ++ emitType elem ++ [.rparen]

def joinCommaToks : List (List Tok) → List Tok
  | [] => []
  | [xs] => xs
  | xs :: ys :: rest => xs ++ [.comma] ++ joinCommaToks (ys :: rest)

theorem joinCommaToks_map {α : Type} (f : α → List Tok) (xs : List α) :
    joinCommaToks (xs.map f) = emitCommaSep f xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    rw [List.map_cons, List.map_cons, joinCommaToks, emitCommaSep, ← List.map_cons,
      joinCommaToks_map f (y :: rest)]

def emitPattern (env : List (Option String)) : Pattern → List Tok
  | .bvar index =>
      match env[index]? with
      | some (some name) =>
          if isCanonIdent name && env.findIdx? (· == some name) == some index then [.ident name]
          else [.bvar index]
      | _ => [.bvar index]
  | .fvar name => [.qmark, .str name]
  | .apply label args =>
      let rendered := args.map (emitPattern env)
      if label == Pattern.evalHead then
        match args, rendered with
        | .fvar k :: _, _ :: restToks =>
            let headTok := if isCanonIdent k then Tok.ident k else Tok.str k
            [.qmark, headTok, .lbracket] ++ joinCommaToks restToks ++ [.rbracket]
        | [_, _], [bodyToks, argToks] =>
            [.lparen, .ident "subst"] ++ bodyToks ++ [.comma] ++ argToks ++ [.rparen]
        | _, _ =>
            [.dollarEval, .lparen] ++ joinCommaToks rendered ++ [.rparen]
      else
        match args with
        | [] => [.str label]
        | _ :: _ => [.str label, .lparen] ++ joinCommaToks rendered ++ [.rparen]
  | .lambda binder? body =>
      let head := match binder? with
        | none => [.caret, .dot]
        | some b => [.caret, .ident b, .dot]
      head ++ emitPattern (binder? :: env) body
  | .multiLambda count binders body =>
      let (head, scope) :=
        match binders with
        | [] =>
            if count == 0 then ([.caret, .lbracket, .rbracket, .dot], [])
            else ([.caret, .lbracket, .nat count, .rbracket, .dot], List.replicate count none)
        | _ :: _ =>
            ([.caret, .lbracket] ++ emitCommaSep (fun b => [.ident b]) binders ++ [.rbracket, .dot],
              binders.reverse.map some)
      head ++ emitPattern (scope ++ env) body
  | .subst body repl =>
      [.lbracket] ++ emitPattern env repl ++ [.substSlash, .rbracket] ++
        emitPattern (none :: env) body
  | .collection kind elems rest? =>
      let (op, cl) := match kind with
        | .vec => (Tok.lbracket, Tok.rbracket)
        | .hashBag => (Tok.lbrace, Tok.rbrace)
        | .hashSet => (Tok.hashLbrace, Tok.rbrace)
      let elemToks := joinCommaToks (elems.map (emitPattern env))
      let restToks := match rest? with
        | none => []
        | some r => (if elems.isEmpty then [] else [.comma]) ++ [.ellipsis, .ident r]
      [op] ++ elemToks ++ restToks ++ [cl]
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem emitPattern_bvar (env : List (Option String)) (index : Nat) :
    emitPattern env (.bvar index) =
      match env[index]? with
      | some (some name) =>
          if isCanonIdent name && env.findIdx? (· == some name) == some index then [.ident name]
          else [.bvar index]
      | _ => [.bvar index] := by
  rw [emitPattern.eq_def]

theorem emitPattern_fvar (env : List (Option String)) (name : String) :
    emitPattern env (.fvar name) = [.qmark, .str name] := by
  rw [emitPattern.eq_def]

theorem emitPattern_apply (env : List (Option String)) (label : String) (args : List Pattern) :
    emitPattern env (.apply label args) =
      let rendered := args.map (emitPattern env)
      if label == Pattern.evalHead then
        match args, rendered with
        | .fvar k :: _, _ :: restToks =>
            let headTok := if isCanonIdent k then Tok.ident k else Tok.str k
            [.qmark, headTok, .lbracket] ++ joinCommaToks restToks ++ [.rbracket]
        | [_, _], [bodyToks, argToks] =>
            [.lparen, .ident "subst"] ++ bodyToks ++ [.comma] ++ argToks ++ [.rparen]
        | _, _ =>
            [.dollarEval, .lparen] ++ joinCommaToks rendered ++ [.rparen]
      else
        match args with
        | [] => [.str label]
        | _ :: _ => [.str label, .lparen] ++ joinCommaToks rendered ++ [.rparen] := by
  rw [emitPattern.eq_def]

theorem emitPattern_lambda (env : List (Option String)) (binder? : Option String) (body : Pattern) :
    emitPattern env (.lambda binder? body) =
      (match binder? with | none => [.caret, .dot] | some b => [.caret, .ident b, .dot]) ++
        emitPattern (binder? :: env) body := by
  rw [emitPattern.eq_def]

theorem emitPattern_multiLambda (env : List (Option String)) (count : Nat) (binders : List String)
    (body : Pattern) :
    emitPattern env (.multiLambda count binders body) =
      let (head, scope) :=
        match binders with
        | [] =>
            if count == 0 then ([.caret, .lbracket, .rbracket, .dot], [])
            else ([.caret, .lbracket, .nat count, .rbracket, .dot], List.replicate count none)
        | _ :: _ =>
            ([.caret, .lbracket] ++ emitCommaSep (fun b => [.ident b]) binders ++ [.rbracket, .dot],
              binders.reverse.map some)
      head ++ emitPattern (scope ++ env) body := by
  rw [emitPattern.eq_def]

theorem emitPattern_subst (env : List (Option String)) (body repl : Pattern) :
    emitPattern env (.subst body repl) =
      [.lbracket] ++ emitPattern env repl ++ [.substSlash, .rbracket] ++
        emitPattern (none :: env) body := by
  rw [emitPattern.eq_def]

theorem emitPattern_collection (env : List (Option String)) (kind : CollType)
    (elems : List Pattern) (rest? : Option String) :
    emitPattern env (.collection kind elems rest?) =
      let (op, cl) := match kind with
        | .vec => (Tok.lbracket, Tok.rbracket)
        | .hashBag => (Tok.lbrace, Tok.rbrace)
        | .hashSet => (Tok.hashLbrace, Tok.rbrace)
      let elemToks := joinCommaToks (elems.map (emitPattern env))
      let restToks := match rest? with
        | none => []
        | some r => (if elems.isEmpty then [] else [.comma]) ++ [.ellipsis, .ident r]
      [op] ++ elemToks ++ restToks ++ [cl] := by
  rw [emitPattern.eq_def]

def emitTermParam : TermParam → List Tok
  | .simple name sort => [.ident name, .colon] ++ emitType sort
  | .abstractionNamed none name sort =>
      [.caret, .ident name, .colon, .lbracket] ++ emitType sort ++ [.rbracket]
  | .abstractionNamed (some b) name sort =>
      [.caret, .ident b, .dot, .ident name, .colon, .lbracket] ++ emitType sort ++ [.rbracket]
  | .multiAbstractionNamed bs name sort =>
      [.caret, .lbracket] ++ emitCommaSep (fun b => [.ident b]) bs ++
        [.rbracket, .dot, .ident name, .colon, .lbracket] ++ emitType sort ++ [.rbracket]

mutual
  def emitSyntaxOp : SyntaxPatternOp → List Tok
    | .var name => [.starVar, .lparen, .ident name, .rparen]
    | .sep coll sep none => [.starSep, .lparen, .str coll, .comma, .str sep, .rparen]
    | .sep coll sep (some src) =>
        [.starSep, .lparen, .str coll, .comma, .str sep, .comma] ++ emitSyntaxOp src ++ [.rparen]
    | .zip l r => [.starZip, .lparen, .ident l, .comma, .ident r, .rparen]
    | .map src params body =>
        [.starMap, .lparen] ++ emitSyntaxOp src ++ [.comma, .pipe] ++
          emitCommaSep (fun p => [.ident p]) params ++ [.pipe, .comma, .lbracket] ++
          emitSyntaxItems body ++ [.rbracket, .rparen]
    | .opt inner => [.starOpt, .lparen, .lbracket] ++ emitSyntaxItems inner ++ [.rbracket, .rparen]

  def emitSyntaxItem : SyntaxItem → List Tok
    | .terminal s => [.str s]
    | .nonTerminal name => [.ident name]
    | .separator s => [.ident "sep", .lparen, .str s, .rparen]
    | .delimiter l r => [.ident "delim", .lparen, .str l, .comma, .str r, .rparen]
    | .op op => emitSyntaxOp op

  def emitSyntaxItems : List SyntaxItem → List Tok
    | [] => []
    | i :: is => emitSyntaxItem i ++ emitSyntaxItems is
end

def emitTypeDecl (d : TypeDecl) : List Tok :=
  match d.carrier with
  | .ast => [.ident d.name, .semi]
  | .builtinString => [.ident d.name, .eq, .ident "String", .semi]
  | .builtinInt => [.ident d.name, .eq, .ident "Int", .semi]
  | .builtinBool => [.ident d.name, .eq, .ident "Bool", .semi]
  | .tokenLabel => [.ident d.name, .eq, .ident "label", .semi]
  | .tokenRaw => [.ident d.name, .eq, .ident "raw", .semi]
  | .tokenProof => [.ident d.name, .eq, .ident "proofTok", .semi]
  | .tokenPath => [.ident d.name, .eq, .ident "path", .semi]

def emitEvalPolicy : Option TermEvalPolicy → List Tok
  | none => []
  | some .rewrite => [.bangLbracket, .ident "rewrite", .rbracket]
  | some .fold => [.bangLbracket, .ident "fold", .rbracket]
  | some .oracle => [.bangLbracket, .ident "oracle", .rbracket]

def emitCollRep : CollectionRepresentation → List Tok
  | .bare => []
  | .wrapped => [.bangLbracket, .ident "wrapped", .rbracket]

def emitAlgebra : Option CollectionAlgebra → List Tok
  | none => []
  | some { flatten := true, unit := none } => [.bangLbracket, .ident "flatten", .rbracket]
  | some { flatten := true, unit := some u } =>
      [.bangLbracket, .ident "flatten", .comma, .ident "unit", .str u, .rbracket]
  | some { flatten := false, unit := none } => [.bangLbracket, .rbracket]
  | some { flatten := false, unit := some u } =>
      [.bangLbracket, .ident "unit", .str u, .rbracket]

def emitGrammarRule (r : GrammarRule) : List Tok :=
  [.str r.label, .dot] ++
  emitCommaSep emitTermParam r.params ++
  [.turnstile] ++
  emitSyntaxItems r.syntaxPattern ++
  [.colon, .ident r.category] ++
  emitEvalPolicy r.evalPolicy? ++
  emitCollRep r.collectionRepresentation ++
  emitAlgebra r.algebra? ++
  [.semi]

def emitLogicRelationDecl (d : LogicRelationDecl) : List Tok :=
  [.str d.name, .lparen] ++ emitCommaSep emitType d.argTypes ++ [.rparen, .semi]

def emitJudgmentDecl (d : Judgments.Declaration) : List Tok :=
  let head := [.ident d.name, .lparen] ++ emitCommaSep emitType d.inputs ++ [.rparen]
  match d.observation, d.outputs with
  | .ordinary, [] => head ++ [.semi]
  | .ordinary, _ :: _ => head ++ [.arrow, .lparen] ++ emitCommaSep emitType d.outputs ++ [.rparen, .semi]
  | .step, _ => head ++ [.tildeArrow, .lparen] ++ emitCommaSep emitType d.outputs ++ [.rparen, .semi]
  | .path, _ => head ++ [.tildeArrowStar, .lparen] ++ emitCommaSep emitType d.outputs ++ [.rparen, .semi]
  | .equation, _ => head ++ [.eqEq, .lparen] ++ emitCommaSep emitType d.outputs ++ [.rparen, .semi]

def emitPremise : Premise → List Tok
  | .freshness fc => [.ident fc.varName, .hash] ++ emitPattern [] fc.term
  | .congruence l r => emitPattern [] l ++ [.tildeArrow] ++ emitPattern [] r
  | .scopedStep s =>
      [.ident "scopedStep", .lparen, .lbracket] ++ emitCommaSep emitType s.binders ++
      [.rbracket, .comma] ++ emitType s.resultType ++ [.comma] ++
      emitPattern [] s.source ++ [.comma] ++ emitPattern [] s.target ++ [.rparen]
  | .relationQuery rel args =>
      [.str rel, .lparen] ++ emitCommaSep (emitPattern []) args ++ [.rparen]
  | .forAll coll param body =>
      [.ident "forAll", .lparen, .ident coll, .comma, .ident param, .comma] ++
      emitPremise body ++ [.rparen]

def emitCanonicalPremise : CanonicalPremise → List Tok
  | .base p => emitPremise p
  | .negQuery rel args =>
      [.ident "not", .str rel, .lparen] ++ emitCommaSep (emitPattern []) args ++ [.rparen]

def emitContext (ctx : List (String × TypeExpr)) : List Tok :=
  emitCommaSep (fun (n, t) => [.ident n, .colon] ++ emitType t) ctx

def emitRulePatternSite : RulePatternSite → List Tok
  | .left => [.ident "left"]
  | .right => [.ident "right"]
  | .premise i q a =>
      [.ident "premise", .lparen, .nat i, .comma, .nat q, .comma, .nat a, .rparen]

def emitBindingSpec : Option RuleBindingSpec → List Tok
  | none => []
  | some spec =>
      let depToks := emitCommaSep
        (fun (n, ts) => [.lparen, .str n, .colon, .lbracket] ++ emitCommaSep emitType ts ++ [.rbracket, .rparen])
        spec.dependencies
      let occToks := emitCommaSep
        (fun o =>
          [.lparen, .str o.name, .comma] ++ emitRulePatternSite o.site ++
          [.comma, .lbracket] ++ emitCommaSep (fun n => [.nat n]) o.path ++
          [.rbracket, .comma, .lparen] ++ emitCommaSep (emitPattern []) o.arguments ++
          [.rparen, .rparen])
        spec.occurrences
      [.ident "withBindings", .lbrace, .ident "deps", .lbracket] ++ depToks ++
      [.rbracket, .semi, .ident "occs", .lbracket] ++ occToks ++ [.rbracket, .rbrace]

def emitEquation (e : Equation) : List Tok :=
  let premToks := if e.premises.isEmpty then [] else [.pipe] ++ emitCommaSep emitPremise e.premises
  [.str e.name, .dot] ++ emitContext e.typeContext ++ premToks ++ [.turnstile] ++
  emitPattern [] e.left ++ [.eq] ++ emitPattern [] e.right ++
  emitBindingSpec e.bindings ++ [.semi]

def emitRewriteRule (r : RewriteRule) : List Tok :=
  let premToks := if r.premises.isEmpty then [] else [.pipe] ++ emitCommaSep emitPremise r.premises
  [.str r.name, .dot] ++ emitContext r.typeContext ++ premToks ++ [.turnstile] ++
  emitPattern [] r.left ++ [.tildeArrow] ++ emitPattern [] r.right ++
  emitBindingSpec r.bindings ++ [.semi]

def emitCanonicalInference (i : CanonicalInference) : List Tok :=
  let premToks := if i.premises.isEmpty then [] else [.pipe] ++ emitCommaSep emitCanonicalPremise i.premises
  [.str i.name, .dot] ++ emitContext i.context ++ premToks ++ [.turnstile,
    .ident i.conclusion.head, .lparen] ++
  emitCommaSep (emitPattern []) i.conclusion.args ++ [.rparen, .semi]

def emitBlock {α : Type} (title : String) (f : α → List Tok) (rows : List α) : List Tok :=
  if rows.isEmpty then []
  else [.ident title, .lbrace] ++ rows.flatMap f ++ [.rbrace]

def emitCanonical (m : CanonicalHOModule) : List Tok :=
  [.ident "Module", .ident m.moduleName, .lbrace,
   .ident "Theory", .ident m.theoryName, .lparen, .rparen, .lbrace] ++
  emitBlock "Types" emitTypeDecl m.types ++
  emitBlock "Terms" emitGrammarRule m.terms ++
  emitBlock "Relations" emitLogicRelationDecl m.relations ++
  emitBlock "Judgments" emitJudgmentDecl m.judgments ++
  emitBlock "Inferences" emitCanonicalInference m.inferences ++
  emitBlock "Equations" emitEquation m.equations ++
  emitBlock "Rewrites" emitRewriteRule m.rewrites ++
  [.rbrace, .ident "theory", .ident m.theoryName, .lparen, .rparen, .rbrace]

/-- Total computable canonical printer for a resolved higher-order `.module`. -/
def printCanonical (m : CanonicalHOModule) : String :=
  renderTokens (emitCanonical m)

/-! ### Token Validity of `emitCanonical` -/

private theorem emitCommaSep_valid {α : Type} {f : α → List Tok} {xs : List α}
    (hf : ∀ x ∈ xs, ∀ t ∈ f x, ValidTok t = true) :
    ∀ t ∈ emitCommaSep f xs, ValidTok t = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons x rest ih =>
    cases rest with
    | nil => exact hf x (by simp)
    | cons y ys =>
      intro t ht
      simp only [emitCommaSep, List.mem_append, List.mem_singleton] at ht
      rcases ht with (h1 | rfl) | h2
      · exact hf x (by simp) t h1
      · rfl
      · exact ih (fun z hz => hf z (by simp [hz])) t h2

private theorem emitType_valid {ty : TypeExpr} (hwf : wfTypeExpr ty = true) :
    ∀ t ∈ emitType ty, ValidTok t = true := by
  induction ty with
  | base n =>
    intro t ht; simp only [emitType, List.mem_singleton] at ht; subst ht; exact hwf
  | arrow d c ihd ihc =>
    simp only [wfTypeExpr, Bool.and_eq_true] at hwf
    intro t ht
    simp only [emitType, List.mem_append, List.mem_singleton] at ht
    rcases ht with (hd | rfl) | hc
    · cases d with
      | arrow _ _ =>
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with (rfl | hdm) | rfl
        · rfl
        · exact ihd hwf.1 t hdm
        · rfl
      | _ => exact ihd hwf.1 t hd
    · rfl
    · exact ihc hwf.2 t hc
  | multiBinder e ihe =>
    intro t ht
    simp only [emitType] at ht
    cases e with
    | arrow _ _ =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | hem) | (rfl | rfl)
      · rfl
      · exact ihe hwf t hem
      · rfl
      · rfl
    | _ =>
      simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with hem | rfl
      · exact ihe hwf t hem
      · rfl
  | collection k e ihe =>
    intro t ht
    simp only [emitType, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | rfl) | hem) | rfl
    · cases k <;> decide
    · rfl
    · exact ihe hwf t hem
    · rfl

private theorem emitPattern_valid (env : List (Option String)) {p : Pattern} (hwf : wfPattern p = true) :
    ∀ t ∈ emitPattern env p, ValidTok t = true := by
  induction p using Pattern.inductionOn generalizing env with
  | hbvar n =>
    intro t ht
    simp only [emitPattern] at ht
    split at ht
    · split at ht
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        simp only [List.mem_singleton] at ht; subst ht; exact hcond.1
      · simp only [List.mem_singleton] at ht; subst ht; rfl
    · simp only [List.mem_singleton] at ht; subst ht; rfl
  | hfvar x =>
    intro t ht; simp only [emitPattern, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  | happly label args ih =>
    simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true] at hwf
    intro t ht
    rw [emitPattern_apply] at ht
    dsimp only at ht
    split at ht
    · split at ht
      · rename_i k rest firstTok restToks heq
        have hmap : restToks = rest.map (emitPattern env) := by
          rw [List.map_cons] at heq
          exact (List.cons.inj heq).2.symm
        subst hmap
        simp only [joinCommaToks_map, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with ((rfl | rfl | rfl) | hargs) | rfl
        · rfl
        · split
          · rename_i hid; exact hid
          · rfl
        · rfl
        · exact emitCommaSep_valid (fun a ha => ih a (by simp [ha]) env (hwf a (by simp [ha]))) t hargs
        · rfl
      · rename_i pbody parg bToks aToks _ heq
        have hmap : bToks = emitPattern env pbody ∧ aToks = emitPattern env parg := by
          rw [List.map_cons, List.map_cons, List.map_nil] at heq
          exact ⟨(List.cons.inj heq).1.symm, (List.cons.inj (List.cons.inj heq).2).1.symm⟩
        rcases hmap with ⟨rfl, rfl⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with (((((rfl | rfl) | hb) | rfl) | ha) | rfl)
        · rfl
        · rfl
        · exact ih pbody (by simp) env (hwf pbody (by simp)) t hb
        · rfl
        · exact ih parg (by simp) env (hwf parg (by simp)) t ha
        · rfl
      · simp only [joinCommaToks_map, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with ((rfl | rfl) | hargs) | rfl
        · rfl
        · rfl
        · exact emitCommaSep_valid (fun a ha => ih a ha env (hwf a ha)) t hargs
        · rfl
    · cases args with
      | nil =>
        simp only [List.mem_singleton] at ht; subst ht; rfl
      | cons a as =>
        simp only [joinCommaToks_map, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with ((rfl | rfl) | hargs) | rfl
        · rfl
        · rfl
        · exact emitCommaSep_valid (fun x hx => ih x hx env (hwf x hx)) t hargs
        · rfl
  | hlambda binder? body ih =>
    simp only [wfPattern, Bool.and_eq_true] at hwf
    intro t ht
    rw [emitPattern_lambda] at ht
    simp only [List.mem_append] at ht
    rcases ht with hhead | hbody
    · cases binder? with
      | none =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl <;> rfl
      | some b =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl
        · rfl
        · exact hwf.1
        · rfl
    · exact ih _ hwf.2 t hbody
  | hmultiLambda count binders body ih =>
    simp only [wfPattern, Bool.and_eq_true, List.all_eq_true] at hwf
    intro t ht
    rw [emitPattern_multiLambda] at ht
    cases binders with
    | nil =>
      dsimp only at ht
      split at ht <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      · rcases ht with (rfl | rfl | rfl | rfl) | hbody
        · rfl
        · rfl
        · rfl
        · rfl
        · exact ih _ hwf.2 t hbody
      · rcases ht with (rfl | rfl | rfl | rfl | rfl) | hbody
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact ih _ hwf.2 t hbody
    | cons b bs =>
      dsimp only at ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (((rfl | rfl) | hbs) | (rfl | rfl)) | hbody
      · rfl
      · rfl
      · exact emitCommaSep_valid (fun x hx => by
          intro t' ht'; simp only [List.mem_singleton] at ht'; subst ht'; exact hwf.1.2 x hx) t hbs
      · rfl
      · rfl
      · exact ih _ hwf.2 t hbody
  | hsubst body repl ihb ihr =>
    simp only [wfPattern, Bool.and_eq_true] at hwf
    intro t ht
    rw [emitPattern_subst] at ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | hr) | (rfl | rfl)) | hb
    · rfl
    · exact ihr env hwf.2 t hr
    · rfl
    · rfl
    · exact ihb (none :: env) hwf.1 t hb
  | hcollection kind elems rest? ih =>
    simp only [wfPattern, wfPatternList_eq_all, Bool.and_eq_true, List.all_eq_true] at hwf
    intro t ht
    rw [emitPattern_collection] at ht
    dsimp only at ht
    simp only [joinCommaToks_map, List.mem_append, List.mem_singleton] at ht
    rcases ht with ((rfl | hel) | hrest) | rfl
    · cases kind <;> rfl
    · exact emitCommaSep_valid (fun e he => ih e he env (hwf.1 e he)) t hel
    · cases rest? with
      | none => simp at hrest
      | some r =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrest
        rcases hrest with hcom | (rfl | rfl)
        · split at hcom <;> simp at hcom
          subst hcom; rfl
        · rfl
        · exact hwf.2
    · cases kind <;> rfl

private theorem emitSyntax_valid :
    (∀ op, wfSyntaxOp op = true → ∀ t ∈ emitSyntaxOp op, ValidTok t = true) ∧
    (∀ item, wfSyntaxItem item = true → ∀ t ∈ emitSyntaxItem item, ValidTok t = true) ∧
    (∀ items, wfSyntaxItems items = true → ∀ t ∈ emitSyntaxItems items, ValidTok t = true) := by
  have hmut : ∀ n,
      (∀ op, sizeOf op ≤ n → wfSyntaxOp op = true → ∀ t ∈ emitSyntaxOp op, ValidTok t = true) ∧
      (∀ item, sizeOf item ≤ n → wfSyntaxItem item = true → ∀ t ∈ emitSyntaxItem item, ValidTok t = true) ∧
      (∀ items, sizeOf items ≤ n → wfSyntaxItems items = true → ∀ t ∈ emitSyntaxItems items, ValidTok t = true) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro op h; cases op <;> simp at h
      · intro item h; cases item <;> simp at h
      · intro items h; cases items with
        | nil => intro _ t ht; cases ht
        | cons _ _ => simp at h
    | succ k ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro op hsz hwf t ht
        cases op with
        | var name =>
          simp only [emitSyntaxOp, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> first | rfl | exact hwf
        | sep coll s src? =>
          cases src? with
          | none =>
            simp only [emitSyntaxOp, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          | some src =>
            simp only [emitSyntaxOp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl) | hs) | rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · exact ih.1 src (by simp at hsz; omega) hwf t hs
            · rfl
        | zip l r =>
          simp only [wfSyntaxOp, Bool.and_eq_true] at hwf
          simp only [emitSyntaxOp, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hwf.1 | exact hwf.2
        | map src params body =>
          simp only [wfSyntaxOp, Bool.and_eq_true, List.all_eq_true] at hwf
          simp only [emitSyntaxOp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with ((((((rfl | rfl) | hs) | (rfl | rfl)) | hp) | (rfl | rfl | rfl)) | hb) | (rfl | rfl)
          · rfl
          · rfl
          · exact ih.1 src (by simp at hsz; omega) hwf.1.1 t hs
          · rfl
          · rfl
          · exact emitCommaSep_valid (fun p hp' => by
              intro t' ht'; simp only [List.mem_singleton] at ht'; subst ht'; exact hwf.1.2 p hp') t hp
          · rfl
          · rfl
          · rfl
          · exact ih.2.2 body (by simp at hsz; omega) hwf.2 t hb
          · rfl
          · rfl
        | opt inner =>
          simp only [emitSyntaxOp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with ((rfl | rfl | rfl) | hi) | (rfl | rfl)
          · rfl
          · rfl
          · rfl
          · exact ih.2.2 inner (by simp at hsz; omega) hwf t hi
          · rfl
          · rfl
      · intro item hsz hwf t ht
        cases item with
        | terminal s => simp only [emitSyntaxItem, List.mem_singleton] at ht; subst ht; rfl
        | nonTerminal name => simp only [emitSyntaxItem, List.mem_singleton] at ht; subst ht; exact hwf
        | separator s =>
          simp only [emitSyntaxItem, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> rfl
        | delimiter l r =>
          simp only [emitSyntaxItem, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        | op op => exact ih.1 op (by simp at hsz; omega) hwf t ht
      · intro items hsz hwf t ht
        cases items with
        | nil => cases ht
        | cons i is =>
          simp only [wfSyntaxItems, Bool.and_eq_true] at hwf
          simp only [emitSyntaxItems, List.mem_append] at ht
          rcases ht with hi | his
          · exact ih.2.1 i (by simp at hsz; omega) hwf.1 t hi
          · exact ih.2.2 is (by simp at hsz; omega) hwf.2 t his
  exact ⟨fun op => (hmut (sizeOf op)).1 op (Nat.le_refl _),
         fun item => (hmut (sizeOf item)).2.1 item (Nat.le_refl _),
         fun items => (hmut (sizeOf items)).2.2 items (Nat.le_refl _)⟩

private theorem emitPremise_valid {p : Premise} (hwf : wfPremise p = true) :
    ∀ t ∈ emitPremise p, ValidTok t = true := by
  induction p with
  | freshness fc =>
    simp only [wfPremise, Bool.and_eq_true] at hwf
    intro t ht; simp only [emitPremise, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl) | hp
    · exact hwf.1
    · rfl
    · exact emitPattern_valid [] hwf.2 t hp
  | congruence l r =>
    simp only [wfPremise, Bool.and_eq_true] at hwf
    intro t ht; simp only [emitPremise, List.mem_append, List.mem_singleton] at ht
    rcases ht with (hl | rfl) | hr
    · exact emitPattern_valid [] hwf.1 t hl
    · rfl
    · exact emitPattern_valid [] hwf.2 t hr
  | scopedStep s =>
    simp only [wfPremise, Bool.and_eq_true, List.all_eq_true] at hwf
    intro t ht; simp only [emitPremise, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((((((((rfl | rfl | rfl) | hbs) | (rfl | rfl)) | hrt) | rfl) | hsrc) | rfl) | htgt) | rfl
    · decide
    · rfl
    · rfl
    · exact emitCommaSep_valid (fun b hb => emitType_valid (hwf.1.1.1 b hb)) t hbs
    · rfl
    · rfl
    · exact emitType_valid hwf.1.1.2 t hrt
    · rfl
    · exact emitPattern_valid [] hwf.1.2 t hsrc
    · rfl
    · exact emitPattern_valid [] hwf.2 t htgt
    · rfl
  | relationQuery rel args =>
    simp only [wfPremise, List.all_eq_true] at hwf
    intro t ht; simp only [emitPremise, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | rfl) | hargs) | rfl
    · rfl
    · rfl
    · exact emitCommaSep_valid (fun a ha => emitPattern_valid [] (hwf a ha)) t hargs
    · rfl
  | forAll coll param body ih =>
    simp only [wfPremise, Bool.and_eq_true] at hwf
    intro t ht; simp only [emitPremise, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl) | hb) | rfl
    · decide
    · rfl
    · exact hwf.1.1
    · rfl
    · exact hwf.1.2
    · rfl
    · exact ih hwf.2 t hb
    · rfl

private theorem emitCanonicalPremise_valid {p : CanonicalPremise} (hwf : wfCanonicalPremise p = true) :
    ∀ t ∈ emitCanonicalPremise p, ValidTok t = true := by
  cases p with
  | base pr => exact emitPremise_valid hwf
  | negQuery rel args =>
    simp only [wfCanonicalPremise, List.all_eq_true] at hwf
    intro t ht; simp only [emitCanonicalPremise, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((rfl | rfl | rfl) | hargs) | rfl
    · decide
    · rfl
    · rfl
    · exact emitCommaSep_valid (fun a ha => emitPattern_valid [] (hwf a ha)) t hargs
    · rfl

private theorem emitContext_valid {ctx : List (String × TypeExpr)} (hwf : wfContext ctx = true) :
    ∀ t ∈ emitContext ctx, ValidTok t = true := by
  simp only [wfContext, List.all_eq_true] at hwf
  exact emitCommaSep_valid fun entry hentry t ht => by
    have h := hwf entry hentry
    simp only [Bool.and_eq_true] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl) | hty
    · exact h.1
    · rfl
    · exact emitType_valid h.2 t hty

private theorem emitRulePatternSite_valid (site : RulePatternSite) :
    ∀ t ∈ emitRulePatternSite site, ValidTok t = true := by
  cases site with
  | left =>
    intro t ht; simp only [emitRulePatternSite, List.mem_singleton] at ht; subst ht; rfl
  | right =>
    intro t ht; simp only [emitRulePatternSite, List.mem_singleton] at ht; subst ht; rfl
  | premise i q a =>
    intro t ht
    simp only [emitRulePatternSite, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem emitBindingSpec_valid {ob : Option RuleBindingSpec}
    (hwf : (match ob with | none => true | some b => wfBindingSpec b) = true) :
    ∀ t ∈ emitBindingSpec ob, ValidTok t = true := by
  cases ob with
  | none => intro t ht; cases ht
  | some spec =>
    simp only [wfBindingSpec, Bool.and_eq_true, List.all_eq_true] at hwf
    intro t ht
    simp only [emitBindingSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((((rfl | rfl | rfl | rfl) | hd) | (rfl | rfl | rfl | rfl)) | ho) | (rfl | rfl))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact emitCommaSep_valid (fun entry hentry t' ht' => by
        rcases entry with ⟨nm, ts⟩
        have h := hwf.1 (nm, ts) hentry
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with ((rfl | rfl | rfl | rfl) | hts) | (rfl | rfl) <;> first | rfl |
          exact emitCommaSep_valid (fun ty hty => emitType_valid (h ty hty)) t' hts) t hd
    · rfl
    · rfl
    · rfl
    · rfl
    · exact emitCommaSep_valid (fun o ho' t' ht' => by
        have h := hwf.2 o ho'
        simp only [wfOccurrence, List.all_eq_true] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with (((((((rfl | rfl | rfl) | hsite) | (rfl | rfl)) | hpath) | (rfl | rfl | rfl)) | hargs) | (rfl | rfl))
        · rfl
        · rfl
        · rfl
        · exact emitRulePatternSite_valid o.site t' hsite
        · rfl
        · rfl
        · exact emitCommaSep_valid (fun _ _ t'' ht'' => by
            simp only [List.mem_singleton] at ht''; subst ht''; rfl) t' hpath
        · rfl
        · rfl
        · rfl
        · exact emitCommaSep_valid (fun p hp => emitPattern_valid [] (h p hp)) t' hargs
        · rfl
        · rfl) t ho
    · rfl
    · rfl

private theorem emitTypeDecl_valid {d : TypeDecl} (hwf : wfTypeDecl d = true) :
    ∀ t ∈ emitTypeDecl d, ValidTok t = true := by
  rcases d with ⟨nm, car⟩
  cases car <;> intro t ht <;> simp only [emitTypeDecl, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl <;> first | rfl | exact hwf

private theorem emitEvalPolicy_valid (ep : Option TermEvalPolicy) :
    ∀ t ∈ emitEvalPolicy ep, ValidTok t = true := by
  cases ep with
  | none => intro t ht; cases ht
  | some p =>
    cases p <;> intro t ht <;> simp only [emitEvalPolicy, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl <;> rfl

private theorem emitCollRep_valid (cr : CollectionRepresentation) :
    ∀ t ∈ emitCollRep cr, ValidTok t = true := by
  cases cr with
  | bare => intro t ht; cases ht
  | wrapped =>
    intro t ht; simp only [emitCollRep, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl

private theorem emitAlgebra_valid (alg : Option CollectionAlgebra) :
    ∀ t ∈ emitAlgebra alg, ValidTok t = true := by
  cases alg with
  | none => intro t ht; cases ht
  | some a =>
    rcases a with ⟨fl, un⟩
    cases fl <;> cases un <;> intro t ht <;> simp only [emitAlgebra, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem emitJudgmentDecl_valid {d : Judgments.Declaration} (hwf : wfJudgmentDecl d = true) :
    ∀ t ∈ emitJudgmentDecl d, ValidTok t = true := by
  rcases d with ⟨nm, ins, outs, obs⟩
  simp only [wfJudgmentDecl, Bool.and_eq_true, List.all_eq_true] at hwf
  intro t ht
  cases obs <;> cases outs with
  | nil =>
    simp only [emitJudgmentDecl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    first
    | (rcases ht with (((rfl | rfl) | hin) | rfl) | rfl <;>
        first | rfl | exact hwf.1.1 |
          exact emitCommaSep_valid (fun ty hty => emitType_valid (hwf.1.2 ty hty)) t hin)
    | (rcases ht with (((((rfl | rfl) | hin) | rfl) | (rfl | rfl)) | hout) | (rfl | rfl) <;>
        first | rfl | exact hwf.1.1 |
          exact emitCommaSep_valid (fun ty hty => emitType_valid (hwf.1.2 ty hty)) t hin |
          cases hout)
  | cons o os =>
    simp only [emitJudgmentDecl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((((rfl | rfl) | hin) | rfl) | (rfl | rfl)) | hout) | (rfl | rfl) <;>
      first | rfl | exact hwf.1.1 |
        exact emitCommaSep_valid (fun ty hty => emitType_valid (hwf.1.2 ty hty)) t hin |
        exact emitCommaSep_valid (fun ty hty => emitType_valid (hwf.2 ty hty)) t hout

private theorem emitBlock_valid {α : Type} {title : String} (htitle : isCanonIdent title = true)
    {f : α → List Tok} {rows : List α} (hf : ∀ r ∈ rows, ∀ t ∈ f r, ValidTok t = true) :
    ∀ t ∈ emitBlock title f rows, ValidTok t = true := by
  unfold emitBlock
  split
  · intro t ht; cases ht
  · intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
    rcases ht with ((rfl | rfl) | ⟨r, hr, htr⟩) | rfl
    · exact htitle
    · rfl
    · exact hf r hr t htr
    · rfl

/-- Every token emitted by `emitCanonical` on a well-formed module is lexically valid. -/
theorem emitCanonical_valid {m : CanonicalHOModule} (hwf : WellFormedCanonical m = true) :
    ∀ t ∈ emitCanonical m, ValidTok t = true := by
  simp only [WellFormedCanonical, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmod, hthy⟩, htypes⟩, hterms⟩, hrels⟩, hjudgs⟩, hinfs⟩, heqs⟩, hrws⟩ := hwf
  intro t ht
  simp only [emitCanonical, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact hmod | exact hthy
  · exact emitBlock_valid (by decide) (fun d hd => emitTypeDecl_valid (htypes d hd)) t h1
  · exact emitBlock_valid (by decide) (fun r hr t' ht' => by
      have hgr := hterms r hr
      simp only [wfGrammarRule, Bool.and_eq_true, List.all_eq_true] at hgr
      simp only [emitGrammarRule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with (((((((((rfl | rfl) | hp) | rfl) | hs) | (rfl | rfl)) | hev) | hcr) | halg) | rfl)
      · rfl
      · rfl
      · exact emitCommaSep_valid (fun tp htp t'' ht'' => by
          have := hgr.1.2 tp htp
          cases tp with
          | simple n ty =>
            simp only [wfTermParam, Bool.and_eq_true] at this
            simp only [emitTermParam, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht''
            rcases ht'' with (rfl | rfl) | hty <;> first | rfl | exact this.1 | exact emitType_valid this.2 t'' hty
          | abstractionNamed b? n ty =>
            simp only [wfTermParam, Bool.and_eq_true] at this
            cases b? with
            | none =>
              simp only [emitTermParam, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht''
              rcases ht'' with ((rfl | rfl | rfl | rfl) | hty) | rfl <;>
                first | rfl | exact this.1.2 | exact emitType_valid this.2 t'' hty
            | some b =>
              simp only [emitTermParam, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht''
              rcases ht'' with ((rfl | rfl | rfl | rfl | rfl | rfl) | hty) | rfl <;>
                first | rfl | exact this.1.1 | exact this.1.2 | exact emitType_valid this.2 t'' hty
          | multiAbstractionNamed bs n ty =>
            simp only [wfTermParam, Bool.and_eq_true, List.all_eq_true] at this
            simp only [emitTermParam, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht''
            rcases ht'' with ((((rfl | rfl) | hbs) | (rfl | rfl | rfl | rfl | rfl)) | hty) | rfl <;>
              first | rfl | exact this.1.2 | exact emitType_valid this.2 t'' hty |
              exact emitCommaSep_valid (fun b hb t''' ht''' => by
                simp only [List.mem_singleton] at ht'''; subst ht'''; exact this.1.1 b hb) t'' hbs) t' hp
      · rfl
      · exact emitSyntax_valid.2.2 r.syntaxPattern (by rw [wfSyntaxItems_eq_all, List.all_eq_true]; exact hgr.2) t' hs
      · rfl
      · exact hgr.1.1
      · exact emitEvalPolicy_valid r.evalPolicy? t' hev
      · exact emitCollRep_valid r.collectionRepresentation t' hcr
      · exact emitAlgebra_valid r.algebra? t' halg
      · rfl) t h2
  · exact emitBlock_valid (by decide) (fun d hd t' ht' => by
      have hlr := hrels d hd
      simp only [wfLogicRelationDecl, List.all_eq_true] at hlr
      simp only [emitLogicRelationDecl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with ((rfl | rfl) | hargs) | (rfl | rfl) <;> first | rfl |
        exact emitCommaSep_valid (fun ty hty => emitType_valid (hlr ty hty)) t' hargs) t h3
  · exact emitBlock_valid (by decide) (fun d hd => emitJudgmentDecl_valid (hjudgs d hd)) t h4
  · exact emitBlock_valid (by decide) (fun i hi t' ht' => by
      have hci := hinfs i hi
      simp only [wfCanonicalInference, wfJudgmentCall, Bool.and_eq_true, List.all_eq_true] at hci
      simp only [emitCanonicalInference, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with (((((rfl | rfl) | hctx) | hprem) | (rfl | rfl | rfl)) | hargs) | (rfl | rfl)
      · rfl
      · rfl
      · exact emitContext_valid hci.1.1 t' hctx
      · split at hprem
        · cases hprem
        · simp only [List.mem_append, List.mem_singleton] at hprem
          rcases hprem with rfl | hp
          · rfl
          · exact emitCommaSep_valid (fun p hp' => emitCanonicalPremise_valid (hci.1.2 p hp')) t' hp
      · rfl
      · exact hci.2.1
      · rfl
      · exact emitCommaSep_valid (fun a ha => emitPattern_valid [] (hci.2.2 a ha)) t' hargs
      · rfl
      · rfl) t h5
  · exact emitBlock_valid (by decide) (fun e he t' ht' => by
      have heq := heqs e he
      simp only [wfEquation, Bool.and_eq_true, List.all_eq_true] at heq
      simp only [emitEquation, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with ((((((((rfl | rfl) | hctx) | hprem) | rfl) | hl) | rfl) | hr) | hb) | rfl
      · rfl
      · rfl
      · exact emitContext_valid heq.1.1.1.1 t' hctx
      · split at hprem
        · cases hprem
        · simp only [List.mem_append, List.mem_singleton] at hprem
          rcases hprem with rfl | hp
          · rfl
          · exact emitCommaSep_valid (fun p hp' => emitPremise_valid (heq.1.1.1.2 p hp')) t' hp
      · rfl
      · exact emitPattern_valid [] heq.1.1.2 t' hl
      · rfl
      · exact emitPattern_valid [] heq.1.2 t' hr
      · exact emitBindingSpec_valid heq.2 t' hb
      · rfl) t h6
  · exact emitBlock_valid (by decide) (fun r hr t' ht' => by
      have hrw := hrws r hr
      simp only [wfRewriteRule, Bool.and_eq_true, List.all_eq_true] at hrw
      simp only [emitRewriteRule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with ((((((((rfl | rfl) | hctx) | hprem) | rfl) | hl) | rfl) | hr') | hb) | rfl
      · rfl
      · rfl
      · exact emitContext_valid hrw.1.1.1.1 t' hctx
      · split at hprem
        · cases hprem
        · simp only [List.mem_append, List.mem_singleton] at hprem
          rcases hprem with rfl | hp
          · rfl
          · exact emitCommaSep_valid (fun p hp' => emitPremise_valid (hrw.1.1.1.2 p hp')) t' hp
      · rfl
      · exact emitPattern_valid [] hrw.1.1.2 t' hl
      · rfl
      · exact emitPattern_valid [] hrw.1.2 t' hr'
      · exact emitBindingSpec_valid hrw.2 t' hb
      · rfl) t h7
  · rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hthy

/-! ## Section 5: Total Recursive-Descent Token Parser (`parseCanonical`) -/

/-- Parse one or more comma-separated items (fuel-bounded). -/
def parseCommaSepGo {α : Type} (item : List Tok → Except String (α × List Tok)) :
    Nat → List Tok → Except String (List α × List Tok)
  | 0, _ => .error "comma-list parser fuel exhausted"
  | fuel + 1, ts => do
      let (x, rest) ← item ts
      match rest with
      | .comma :: rest' => do
          let (xs, rem) ← parseCommaSepGo item fuel rest'
          pure (x :: xs, rem)
      | _ => pure ([x], rest)

/-- Parse zero or more comma-separated items, stopping immediately if the next token satisfies `isStop`. -/
def parseCommaSep {α : Type} (item : List Tok → Except String (α × List Tok))
    (isStop : Tok → Bool) (ts : List Tok) : Except String (List α × List Tok) :=
  match ts with
  | t :: _ =>
      if isStop t then .ok ([], ts)
      else parseCommaSepGo item (ts.length + 1) ts
  | [] => .ok ([], [])

/-- Parse repeated rows until encountering `stop` (leaving `stop` unconsumed). -/
def parseRepeatUntilGo {α : Type} (item : List Tok → Except String (α × List Tok))
    (stop : Tok) : Nat → List Tok → Except String (List α × List Tok)
  | 0, _ => .error "repeat-until parser fuel exhausted"
  | fuel + 1, ts =>
      match ts with
      | t :: _ =>
          if t == stop then .ok ([], ts)
          else do
            let (x, rest) ← item ts
            let (xs, rem) ← parseRepeatUntilGo item stop fuel rest
            pure (x :: xs, rem)
      | [] => .error "unexpected end of tokens before closing delimiter"

def parseRepeatUntil {α : Type} (item : List Tok → Except String (α × List Tok))
    (stop : Tok) (ts : List Tok) : Except String (List α × List Tok) :=
  parseRepeatUntilGo item stop (ts.length + 1) ts

def parseIdentTok : List Tok → Except String (String × List Tok)
  | .ident s :: rest => .ok (s, rest)
  | _ => .error "expected identifier"

def parseNatTok : List Tok → Except String (Nat × List Tok)
  | .nat n :: rest => .ok (n, rest)
  | _ => .error "expected natural number"

/-! ### Type Expression Parser -/

def parseStars : Nat → TypeExpr → List Tok → TypeExpr × List Tok
  | 0, acc, ts => (acc, ts)
  | fuel + 1, acc, .star :: rest => parseStars fuel (.multiBinder acc) rest
  | _ + 1, acc, ts => (acc, ts)

mutual
  def parsePrimaryType : Nat → List Tok → Except String (TypeExpr × List Tok)
    | 0, _ => .error "type parser fuel exhausted"
    | fuel + 1, .ident name :: rest =>
        match rest with
        | .lparen :: rest' =>
            if name == "Vec" then do
              let (elem, rem) ← parseTypeFuel fuel rest'
              match rem with
              | .rparen :: rem' => pure (.collection .vec elem, rem')
              | _ => .error "expected ')' after Vec element type"
            else if name == "HashBag" then do
              let (elem, rem) ← parseTypeFuel fuel rest'
              match rem with
              | .rparen :: rem' => pure (.collection .hashBag elem, rem')
              | _ => .error "expected ')' after HashBag element type"
            else if name == "HashSet" then do
              let (elem, rem) ← parseTypeFuel fuel rest'
              match rem with
              | .rparen :: rem' => pure (.collection .hashSet elem, rem')
              | _ => .error "expected ')' after HashSet element type"
            else
              pure (.base name, .lparen :: rest')
        | _ => pure (.base name, rest)
    | fuel + 1, .lparen :: rest => do
        let (inner, rem) ← parseTypeFuel fuel rest
        match rem with
        | .rparen :: rem' => pure (inner, rem')
        | _ => .error "expected ')' after parenthesized type"
    | _ + 1, _ => .error "expected type expression"

  def parseTypeFuel : Nat → List Tok → Except String (TypeExpr × List Tok)
    | 0, _ => .error "type parser fuel exhausted"
    | fuel + 1, ts => do
        let (prim, rem1) ← parsePrimaryType fuel ts
        let (lhs, rem2) := parseStars (rem1.length + 1) prim rem1
        match rem2 with
        | .arrow :: rest => do
            let (rhs, rem3) ← parseTypeFuel fuel rest
            pure (.arrow lhs rhs, rem3)
        | _ => pure (lhs, rem2)
end

def parseTypeTop (ts : List Tok) : Except String (TypeExpr × List Tok) :=
  parseTypeFuel (2 * ts.length + 1) ts

/-! ### Higher-Order Pattern Parser -/

mutual
  def parsePatternFuel : Nat → List (Option String) → List Tok → Except String (Pattern × List Tok)
    | 0, _, _ => .error "pattern parser fuel exhausted"
    | _ + 1, _, .bvar n :: rest => .ok (.bvar n, rest)
    | _ + 1, env, .ident name :: rest =>
        match env.findIdx? (· == some name) with
        | some idx => .ok (.bvar idx, rest)
        | none => .error s!"unbound variable '{name}'"
    | fuel + 1, env, .qmark :: .ident k :: .lbracket :: rest => do
        let (args, rem) ← parsePatternListFuel fuel env .rbracket rest
        pure (.apply Pattern.evalHead (.fvar k :: args), rem)
    | fuel + 1, env, .qmark :: .str s :: .lbracket :: rest => do
        let (args, rem) ← parsePatternListFuel fuel env .rbracket rest
        pure (.apply Pattern.evalHead (.fvar s :: args), rem)
    | _ + 1, _, .qmark :: .str s :: rest => .ok (.fvar s, rest)
    | fuel + 1, env, .lparen :: .ident "subst" :: rest => do
        let (body, rem1) ← parsePatternFuel fuel env rest
        match rem1 with
        | .comma :: rem2 => do
            let (arg, rem3) ← parsePatternFuel fuel env rem2
            match rem3 with
            | .rparen :: rem4 => pure (.apply Pattern.evalHead [body, arg], rem4)
            | _ => .error "expected ')' after subst application"
        | _ => .error "expected ',' in subst application"
    | fuel + 1, env, .dollarEval :: .lparen :: rest => do
        let (args, rem) ← parsePatternListFuel fuel env .rparen rest
        pure (.apply Pattern.evalHead args, rem)
    | fuel + 1, env, .str label :: .lparen :: rest => do
        let (args, rem) ← parsePatternListFuel fuel env .rparen rest
        if args.isEmpty then .error "nullary constructor cannot have empty parentheses"
        else pure (.apply label args, rem)
    | _ + 1, _, .str label :: rest => .ok (.apply label [], rest)
    | fuel + 1, env, .caret :: .dot :: rest => do
        let (body, rem) ← parsePatternFuel fuel (none :: env) rest
        pure (.lambda none body, rem)
    | fuel + 1, env, .caret :: .ident b :: .dot :: rest => do
        let (body, rem) ← parsePatternFuel fuel (some b :: env) rest
        pure (.lambda (some b) body, rem)
    | fuel + 1, env, .caret :: .lbracket :: .rbracket :: .dot :: rest => do
        let (body, rem) ← parsePatternFuel fuel env rest
        pure (.multiLambda 0 [] body, rem)
    | fuel + 1, env, .caret :: .lbracket :: .nat n :: .rbracket :: .dot :: rest => do
        let (body, rem) ← parsePatternFuel fuel (List.replicate n none ++ env) rest
        pure (.multiLambda n [] body, rem)
    | fuel + 1, env, .caret :: .lbracket :: rest => do
        let (bs, rem1) ← parseCommaSep parseIdentTok (· == .rbracket) rest
        if bs.isEmpty then .error "empty binder list in multi-lambda"
        else
          match rem1 with
          | .rbracket :: .dot :: rem2 => do
              let (body, rem3) ← parsePatternFuel fuel (bs.reverse.map some ++ env) rem2
              pure (.multiLambda bs.length bs body, rem3)
          | _ => .error "expected '].' after multi-lambda binders"
    | fuel + 1, env, .lbrace :: rest => do
        let (elems, rest?, rem) ← parseCollBodyFuel fuel env .rbrace rest
        pure (.collection .hashBag elems rest?, rem)
    | fuel + 1, env, .hashLbrace :: rest => do
        let (elems, rest?, rem) ← parseCollBodyFuel fuel env .rbrace rest
        pure (.collection .hashSet elems rest?, rem)
    | _ + 1, _, .lbracket :: .rbracket :: rest =>
        .ok (.collection .vec [] none, rest)
    | _ + 1, _, .lbracket :: .ellipsis :: .ident r :: .rbracket :: rest =>
        .ok (.collection .vec [] (some r), rest)
    | fuel + 1, env, .lbracket :: rest => do
        let (first, rem1) ← parsePatternFuel fuel env rest
        match rem1 with
        | .substSlash :: .rbracket :: rem2 => do
            let (body, rem3) ← parsePatternFuel fuel (none :: env) rem2
            pure (.subst body first, rem3)
        | _ => do
            let (more, rest?, rem2) ← parseCollTailFuel fuel env .rbracket rem1
            pure (.collection .vec (first :: more) rest?, rem2)
    | _ + 1, _, _ => .error "expected pattern"

  /-- Parse comma-separated patterns terminated by `close` (consuming `close`). -/
  def parsePatternListFuel : Nat → List (Option String) → Tok → List Tok →
      Except String (List Pattern × List Tok)
    | 0, _, _, _ => .error "pattern list parser fuel exhausted"
    | fuel + 1, env, close, ts =>
        match ts with
        | t :: rest =>
            if t == close then .ok ([], rest)
            else do
              let (p, rem1) ← parsePatternFuel fuel env (t :: rest)
              let (ps, rem2) ← parsePatternListTailFuel fuel env close rem1
              pure (p :: ps, rem2)
        | [] => .error "unexpected end of pattern list"

  def parsePatternListTailFuel : Nat → List (Option String) → Tok → List Tok →
      Except String (List Pattern × List Tok)
    | 0, _, _, _ => .error "pattern list tail fuel exhausted"
    | fuel + 1, env, close, ts =>
        match ts with
        | .comma :: rest => do
            let (p, rem1) ← parsePatternFuel fuel env rest
            let (ps, rem2) ← parsePatternListTailFuel fuel env close rem1
            pure (p :: ps, rem2)
        | t :: rest =>
            if t == close then .ok ([], rest)
            else .error "expected ',' or closing delimiter in pattern list"
        | [] => .error "unexpected end of pattern list"

  /-- Parse collection body (`elems`, optional `...r`, and closing delimiter `close`). -/
  def parseCollBodyFuel : Nat → List (Option String) → Tok → List Tok →
      Except String (List Pattern × Option String × List Tok)
    | 0, _, _, _ => .error "collection body fuel exhausted"
    | fuel + 1, env, close, ts =>
        match ts with
        | .ellipsis :: .ident r :: t :: rest =>
            if t == close then .ok ([], some r, rest)
            else .error "expected closing delimiter after collection rest"
        | t :: rest =>
            if t == close then .ok ([], none, rest)
            else do
              let (p, rem1) ← parsePatternFuel fuel env (t :: rest)
              let (ps, rest?, rem2) ← parseCollTailFuel fuel env close rem1
              pure (p :: ps, rest?, rem2)
        | [] => .error "unexpected end of collection"

  def parseCollTailFuel : Nat → List (Option String) → Tok → List Tok →
      Except String (List Pattern × Option String × List Tok)
    | 0, _, _, _ => .error "collection tail fuel exhausted"
    | fuel + 1, env, close, ts =>
        match ts with
        | .comma :: .ellipsis :: .ident r :: t :: rest =>
            if t == close then .ok ([], some r, rest)
            else .error "expected closing delimiter after collection rest"
        | .comma :: rest => do
            let (p, rem1) ← parsePatternFuel fuel env rest
            let (ps, rest?, rem2) ← parseCollTailFuel fuel env close rem1
            pure (p :: ps, rest?, rem2)
        | t :: rest =>
            if t == close then .ok ([], none, rest)
            else .error "expected ',' or closing delimiter in collection"
        | [] => .error "unexpected end of collection"
end

def parsePatternTop (env : List (Option String)) (ts : List Tok) :
    Except String (Pattern × List Tok) :=
  parsePatternFuel (3 * ts.length + 2) env ts

/-! ### Term Parameter, Syntax Pattern & Grammar Rule Parsers -/

def parseTermParam (ts : List Tok) : Except String (TermParam × List Tok) :=
  match ts with
  | .ident name :: .colon :: rest => do
      let (ty, rem) ← parseTypeTop rest
      pure (.simple name ty, rem)
  | .caret :: .ident name :: .colon :: .lbracket :: rest => do
      let (ty, rem) ← parseTypeTop rest
      match rem with
      | .rbracket :: rem' => pure (.abstractionNamed none name ty, rem')
      | _ => .error "expected ']' after abstraction parameter type"
  | .caret :: .ident b :: .dot :: .ident name :: .colon :: .lbracket :: rest => do
      let (ty, rem) ← parseTypeTop rest
      match rem with
      | .rbracket :: rem' => pure (.abstractionNamed (some b) name ty, rem')
      | _ => .error "expected ']' after named abstraction parameter type"
  | .caret :: .lbracket :: rest => do
      let (bs, rem1) ← parseCommaSep parseIdentTok (· == .rbracket) rest
      match rem1 with
      | .rbracket :: .dot :: .ident name :: .colon :: .lbracket :: rem2 => do
          let (ty, rem3) ← parseTypeTop rem2
          match rem3 with
          | .rbracket :: rem4 => pure (.multiAbstractionNamed bs name ty, rem4)
          | _ => .error "expected ']' after multi-abstraction parameter type"
      | _ => .error "expected '].name:[type]' in multi-abstraction parameter"
  | _ => .error "expected term parameter"

mutual
  def parseSyntaxOpFuel : Nat → List Tok → Except String (SyntaxPatternOp × List Tok)
    | 0, _ => .error "syntax op parser fuel exhausted"
    | _ + 1, .starVar :: .lparen :: .ident name :: .rparen :: rest =>
        .ok (.var name, rest)
    | _ + 1, .starSep :: .lparen :: .str coll :: .comma :: .str sep :: .rparen :: rest =>
        .ok (.sep coll sep none, rest)
    | fuel + 1, .starSep :: .lparen :: .str coll :: .comma :: .str sep :: .comma :: rest => do
        let (src, rem) ← parseSyntaxOpFuel fuel rest
        match rem with
        | .rparen :: rem' => pure (.sep coll sep (some src), rem')
        | _ => .error "expected ')' after *sep source"
    | _ + 1, .starZip :: .lparen :: .ident l :: .comma :: .ident r :: .rparen :: rest =>
        .ok (.zip l r, rest)
    | fuel + 1, .starMap :: .lparen :: rest => do
        let (src, rem1) ← parseSyntaxOpFuel fuel rest
        match rem1 with
        | .comma :: .pipe :: rem2 => do
            let (params, rem3) ← parseCommaSep parseIdentTok (· == .pipe) rem2
            match rem3 with
            | .pipe :: .comma :: .lbracket :: rem4 => do
                let (body, rem5) ← parseSyntaxItemsFuel fuel .rbracket rem4
                match rem5 with
                | .rbracket :: .rparen :: rem6 => pure (.map src params body, rem6)
                | _ => .error "expected '])' after *map body"
            | _ => .error "expected '|, [' in *map"
        | _ => .error "expected ', |' in *map"
    | fuel + 1, .starOpt :: .lparen :: .lbracket :: rest => do
        let (inner, rem) ← parseSyntaxItemsFuel fuel .rbracket rest
        match rem with
        | .rbracket :: .rparen :: rem' => pure (.opt inner, rem')
        | _ => .error "expected '])' after *opt"
    | _ + 1, _ => .error "expected syntax pattern operator"

  def parseSyntaxItemFuel : Nat → List Tok → Except String (SyntaxItem × List Tok)
    | 0, _ => .error "syntax item parser fuel exhausted"
    | _ + 1, .str s :: rest => .ok (.terminal s, rest)
    | _ + 1, .ident name :: rest =>
        match rest with
        | .lparen :: .str s :: .rparen :: rest' =>
            if name == "sep" then .ok (.separator s, rest')
            else .ok (.nonTerminal name, rest)
        | .lparen :: .str l :: .comma :: .str r :: .rparen :: rest' =>
            if name == "delim" then .ok (.delimiter l r, rest')
            else .ok (.nonTerminal name, rest)
        | _ => .ok (.nonTerminal name, rest)
    | fuel + 1, ts => do
        let (op, rem) ← parseSyntaxOpFuel fuel ts
        pure (.op op, rem)

  def parseSyntaxItemsFuel : Nat → Tok → List Tok → Except String (List SyntaxItem × List Tok)
    | 0, _, _ => .error "syntax items parser fuel exhausted"
    | fuel + 1, stop, ts =>
        match ts with
        | t :: _ =>
            if t == stop then .ok ([], ts)
            else do
              let (i, rem1) ← parseSyntaxItemFuel fuel ts
              let (is, rem2) ← parseSyntaxItemsFuel fuel stop rem1
              pure (i :: is, rem2)
        | [] => .error "unexpected end of syntax items"
end

def parseSyntaxItemsTop (stop : Tok) (ts : List Tok) : Except String (List SyntaxItem × List Tok) :=
  parseSyntaxItemsFuel (2 * ts.length + 1) stop ts

def parseTypeDecl : List Tok → Except String (TypeDecl × List Tok)
  | .ident name :: .semi :: rest => .ok ({ name, carrier := .ast }, rest)
  | .ident name :: .eq :: .ident "String" :: .semi :: rest => .ok ({ name, carrier := .builtinString }, rest)
  | .ident name :: .eq :: .ident "Int" :: .semi :: rest => .ok ({ name, carrier := .builtinInt }, rest)
  | .ident name :: .eq :: .ident "Bool" :: .semi :: rest => .ok ({ name, carrier := .builtinBool }, rest)
  | .ident name :: .eq :: .ident "label" :: .semi :: rest => .ok ({ name, carrier := .tokenLabel }, rest)
  | .ident name :: .eq :: .ident "raw" :: .semi :: rest => .ok ({ name, carrier := .tokenRaw }, rest)
  | .ident name :: .eq :: .ident "proofTok" :: .semi :: rest => .ok ({ name, carrier := .tokenProof }, rest)
  | .ident name :: .eq :: .ident "path" :: .semi :: rest => .ok ({ name, carrier := .tokenPath }, rest)
  | _ => .error "expected type declaration"

def parseEvalPolicy : List Tok → Option TermEvalPolicy × List Tok
  | .bangLbracket :: .ident "rewrite" :: .rbracket :: rest => (some .rewrite, rest)
  | .bangLbracket :: .ident "fold" :: .rbracket :: rest => (some .fold, rest)
  | .bangLbracket :: .ident "oracle" :: .rbracket :: rest => (some .oracle, rest)
  | ts => (none, ts)

def parseCollRep : List Tok → CollectionRepresentation × List Tok
  | .bangLbracket :: .ident "wrapped" :: .rbracket :: rest => (.wrapped, rest)
  | ts => (.bare, ts)

def parseAlgebra : List Tok → Option CollectionAlgebra × List Tok
  | .bangLbracket :: .ident "flatten" :: .rbracket :: rest => (some { flatten := true, unit := none }, rest)
  | .bangLbracket :: .ident "flatten" :: .comma :: .ident "unit" :: .str u :: .rbracket :: rest =>
      (some { flatten := true, unit := some u }, rest)
  | .bangLbracket :: .rbracket :: rest => (some { flatten := false, unit := none }, rest)
  | .bangLbracket :: .ident "unit" :: .str u :: .rbracket :: rest =>
      (some { flatten := false, unit := some u }, rest)
  | ts => (none, ts)

def parseGrammarRule : List Tok → Except String (GrammarRule × List Tok)
  | .str label :: .dot :: rest => do
      let (params, rem1) ← parseCommaSep parseTermParam (· == .turnstile) rest
      match rem1 with
      | .turnstile :: rem2 => do
          let (items, rem3) ← parseSyntaxItemsTop .colon rem2
          match rem3 with
          | .colon :: .ident category :: rem4 =>
              let (evalPolicy?, rem5) := parseEvalPolicy rem4
              let (collRep, rem6) := parseCollRep rem5
              let (alg?, rem7) := parseAlgebra rem6
              match rem7 with
              | .semi :: rem8 =>
                  pure ({ label, category, params, syntaxPattern := items,
                          evalPolicy?, algebra? := alg?, collectionRepresentation := collRep }, rem8)
              | _ => .error "expected ';' after grammar rule"
          | _ => .error "expected ': Category' in grammar rule"
      | _ => .error "expected '|-' in grammar rule"
  | _ => .error "expected grammar rule"

def parseLogicRelationDecl : List Tok → Except String (LogicRelationDecl × List Tok)
  | .str name :: .lparen :: rest => do
      let (argTypes, rem) ← parseCommaSep parseTypeTop (· == .rparen) rest
      match rem with
      | .rparen :: .semi :: rem' => pure ({ name, argTypes }, rem')
      | _ => .error "expected ');' after logic relation declaration"
  | _ => .error "expected logic relation declaration"

def parseJudgmentDecl : List Tok → Except String (Judgments.Declaration × List Tok)
  | .ident name :: .lparen :: rest => do
      let (inputs, rem) ← parseCommaSep parseTypeTop (· == .rparen) rest
      match rem with
      | .rparen :: .semi :: rem' =>
          pure ({ name, inputs, outputs := [], observation := .ordinary }, rem')
      | .rparen :: .arrow :: .lparen :: rem1 => do
          let (outputs, rem2) ← parseCommaSep parseTypeTop (· == .rparen) rem1
          match rem2 with
          | .rparen :: .semi :: rem3 =>
              pure ({ name, inputs, outputs, observation := .ordinary }, rem3)
          | _ => .error "expected ');' after judgment outputs"
      | .rparen :: .tildeArrow :: .lparen :: rem1 => do
          let (outputs, rem2) ← parseCommaSep parseTypeTop (· == .rparen) rem1
          match rem2 with
          | .rparen :: .semi :: rem3 =>
              pure ({ name, inputs, outputs, observation := .step }, rem3)
          | _ => .error "expected ');' after step judgment outputs"
      | .rparen :: .tildeArrowStar :: .lparen :: rem1 => do
          let (outputs, rem2) ← parseCommaSep parseTypeTop (· == .rparen) rem1
          match rem2 with
          | .rparen :: .semi :: rem3 =>
              pure ({ name, inputs, outputs, observation := .path }, rem3)
          | _ => .error "expected ');' after path judgment outputs"
      | .rparen :: .eqEq :: .lparen :: rem1 => do
          let (outputs, rem2) ← parseCommaSep parseTypeTop (· == .rparen) rem1
          match rem2 with
          | .rparen :: .semi :: rem3 =>
              pure ({ name, inputs, outputs, observation := .equation }, rem3)
          | _ => .error "expected ');' after equation judgment outputs"
      | _ => .error "expected ';', '->', '~>', '~>*', or '==' after judgment inputs"
  | _ => .error "expected judgment declaration"

/-! ### Premise, Context, BindingSpec, Equation, Rewrite & Inference Parsers -/

def parsePremiseFuel : Nat → List Tok → Except String (Premise × List Tok)
  | 0, _ => .error "premise parser fuel exhausted"
  | fuel + 1, .ident head :: rest =>
      match rest with
      | .hash :: rest' => do
          let (term, rem) ← parsePatternTop [] rest'
          pure (.freshness { varName := head, term }, rem)
      | .lparen :: .lbracket :: rest' =>
          if head == "scopedStep" then do
            let (binders, rem1) ← parseCommaSep parseTypeTop (· == .rbracket) rest'
            match rem1 with
            | .rbracket :: .comma :: rem2 => do
                let (resultType, rem3) ← parseTypeTop rem2
                match rem3 with
                | .comma :: rem4 => do
                    let (source, rem5) ← parsePatternTop [] rem4
                    match rem5 with
                    | .comma :: rem6 => do
                        let (target, rem7) ← parsePatternTop [] rem6
                        match rem7 with
                        | .rparen :: rem8 =>
                            pure (.scopedStep { binders, resultType, source, target }, rem8)
                        | _ => .error "expected ')' after scopedStep target"
                    | _ => .error "expected ',' after scopedStep source"
                | _ => .error "expected ',' after scopedStep result type"
            | _ => .error "expected '],' after scopedStep binders"
          else .error "expected premise"
      | .lparen :: .ident coll :: .comma :: .ident param :: .comma :: rest' =>
          if head == "forAll" then do
            let (body, rem) ← parsePremiseFuel fuel rest'
            match rem with
            | .rparen :: rem' => pure (.forAll coll param body, rem')
            | _ => .error "expected ')' after forAll body"
          else .error "expected premise"
      | _ => .error "expected premise"
  | _ + 1, .str head :: .lparen :: rest => do
      let (args, rem1) ← parseCommaSep (parsePatternTop []) (· == .rparen) rest
      match rem1 with
      | .rparen :: .tildeArrow :: rem2 =>
          if args.isEmpty || head == Pattern.evalHead then
            .error "invalid constructor application on congruence lhs"
          else do
            let (rhs, rem3) ← parsePatternTop [] rem2
            pure (.congruence (.apply head args) rhs, rem3)
      | .rparen :: rem2 => pure (.relationQuery head args, rem2)
      | _ => .error "expected ')' after relation or constructor arguments in premise"
  | _ + 1, ts => do
      let (lhs, rem1) ← parsePatternTop [] ts
      match rem1 with
      | .tildeArrow :: rem2 => do
          let (rhs, rem3) ← parsePatternTop [] rem2
          pure (.congruence lhs rhs, rem3)
      | _ => .error "expected '~>' in congruence premise"

def parsePremiseTop (ts : List Tok) : Except String (Premise × List Tok) :=
  parsePremiseFuel (2 * ts.length + 1) ts

def parseCanonicalPremiseTop : List Tok → Except String (CanonicalPremise × List Tok)
  | .ident kw :: .str rel :: .lparen :: rest =>
      if kw == "not" then do
        let (args, rem) ← parseCommaSep (parsePatternTop []) (· == .rparen) rest
        match rem with
        | .rparen :: rem' => pure (.negQuery rel args, rem')
        | _ => .error "expected ')' after negated relation query"
      else do
        let (p, rem) ← parsePremiseTop (.ident kw :: .str rel :: .lparen :: rest)
        pure (.base p, rem)
  | ts => do
      let (p, rem) ← parsePremiseTop ts
      pure (.base p, rem)

def parseContextEntry : List Tok → Except String ((String × TypeExpr) × List Tok)
  | .ident name :: .colon :: rest => do
      let (ty, rem) ← parseTypeTop rest
      pure ((name, ty), rem)
  | _ => .error "expected typed context entry"

def parseContext (ts : List Tok) : Except String (List (String × TypeExpr) × List Tok) :=
  parseCommaSep parseContextEntry (fun t => t == .pipe || t == .turnstile) ts

def parseRulePatternSite : List Tok → Except String (RulePatternSite × List Tok)
  | .ident "left" :: rest => .ok (.left, rest)
  | .ident "right" :: rest => .ok (.right, rest)
  | .ident "premise" :: .lparen :: .nat i :: .comma :: .nat q :: .comma :: .nat a :: .rparen :: rest =>
      .ok (.premise i q a, rest)
  | _ => .error "expected rule pattern site"

def parseDepEntry : List Tok → Except String ((String × List TypeExpr) × List Tok)
  | .lparen :: .str n :: .colon :: .lbracket :: rest => do
      let (ts, rem) ← parseCommaSep parseTypeTop (· == .rbracket) rest
      match rem with
      | .rbracket :: .rparen :: rem' => pure ((n, ts), rem')
      | _ => .error "expected '])' after dependency entry"
  | _ => .error "expected dependency entry"

def parseOccEntry : List Tok → Except String (MetavariableOccurrence × List Tok)
  | .lparen :: .str name :: .comma :: rest => do
      let (site, rem1) ← parseRulePatternSite rest
      match rem1 with
      | .comma :: .lbracket :: rem2 => do
          let (path, rem3) ← parseCommaSep parseNatTok (· == .rbracket) rem2
          match rem3 with
          | .rbracket :: .comma :: .lparen :: rem4 => do
              let (args, rem5) ← parseCommaSep (parsePatternTop []) (· == .rparen) rem4
              match rem5 with
              | .rparen :: .rparen :: rem6 =>
                  pure ({ name, site, path, arguments := args }, rem6)
              | _ => .error "expected '))' after occurrence entry"
          | _ => .error "expected '], (' in occurrence entry"
      | _ => .error "expected ', [' after occurrence site"
  | _ => .error "expected occurrence entry"

def parseBindingSpec : List Tok → Except String (Option RuleBindingSpec × List Tok)
  | .ident "withBindings" :: .lbrace :: .ident "deps" :: .lbracket :: rest => do
      let (deps, rem1) ← parseCommaSep parseDepEntry (· == .rbracket) rest
      match rem1 with
      | .rbracket :: .semi :: .ident "occs" :: .lbracket :: rem2 => do
          let (occs, rem3) ← parseCommaSep parseOccEntry (· == .rbracket) rem2
          match rem3 with
          | .rbracket :: .rbrace :: rem4 =>
              pure (some { dependencies := deps, occurrences := occs }, rem4)
          | _ => .error "expected ']}' after binding occurrences"
      | _ => .error "expected ']; occs [' in binding specification"
  | ts => .ok (none, ts)

def parseEquation : List Tok → Except String (Equation × List Tok)
  | .str name :: .dot :: rest => do
      let (typeContext, rem1) ← parseContext rest
      let (premises, rem2) ←
        match rem1 with
        | .pipe :: r => parseCommaSep parsePremiseTop (· == .turnstile) r
        | _ => pure ([], rem1)
      match rem2 with
      | .turnstile :: rem3 => do
          let (left, rem4) ← parsePatternTop [] rem3
          match rem4 with
          | .eq :: rem5 => do
              let (right, rem6) ← parsePatternTop [] rem5
              let (bindings, rem7) ← parseBindingSpec rem6
              match rem7 with
              | .semi :: rem8 =>
                  pure ({ name, typeContext, premises, left, right, bindings }, rem8)
              | _ => .error "expected ';' after equation"
          | _ => .error "expected '=' in equation"
      | _ => .error "expected '|-' in equation"
  | _ => .error "expected equation"

def parseRewriteRule : List Tok → Except String (RewriteRule × List Tok)
  | .str name :: .dot :: rest => do
      let (typeContext, rem1) ← parseContext rest
      let (premises, rem2) ←
        match rem1 with
        | .pipe :: r => parseCommaSep parsePremiseTop (· == .turnstile) r
        | _ => pure ([], rem1)
      match rem2 with
      | .turnstile :: rem3 => do
          let (left, rem4) ← parsePatternTop [] rem3
          match rem4 with
          | .tildeArrow :: rem5 => do
              let (right, rem6) ← parsePatternTop [] rem5
              let (bindings, rem7) ← parseBindingSpec rem6
              match rem7 with
              | .semi :: rem8 =>
                  pure ({ name, typeContext, premises, left, right, bindings }, rem8)
              | _ => .error "expected ';' after rewrite rule"
          | _ => .error "expected '~>' in rewrite rule"
      | _ => .error "expected '|-' in rewrite rule"
  | _ => .error "expected rewrite rule"

def parseCanonicalInference : List Tok → Except String (CanonicalInference × List Tok)
  | .str name :: .dot :: rest => do
      let (context, rem1) ← parseContext rest
      let (premises, rem2) ←
        match rem1 with
        | .pipe :: r => parseCommaSep parseCanonicalPremiseTop (· == .turnstile) r
        | _ => pure ([], rem1)
      match rem2 with
      | .turnstile :: .ident head :: .lparen :: rem3 => do
          let (args, rem4) ← parseCommaSep (parsePatternTop []) (· == .rparen) rem3
          match rem4 with
          | .rparen :: .semi :: rem5 =>
              pure ({ name, context, premises, conclusion := { head, args } }, rem5)
          | _ => .error "expected ');' after inference conclusion"
      | _ => .error "expected '|- head(...)' in inference"
  | _ => .error "expected inference"

def parseOptionalBlock {α : Type} (title : String)
    (parseRow : List Tok → Except String (α × List Tok))
    (ts : List Tok) : Except String (List α × List Tok) :=
  match ts with
  | .ident name :: .lbrace :: rest =>
      if name == title then do
        let (rows, rem) ← parseRepeatUntil parseRow .rbrace rest
        match rem with
        | .rbrace :: rem' => pure (rows, rem')
        | _ => .error s!"expected closing brace for {title} block"
      else .ok ([], ts)
  | _ => .ok ([], ts)

/-- Parse a complete canonical higher-order single-theory token stream. -/
def parseModule : List Tok → Except String (CanonicalHOModule × List Tok)
  | .ident "Module" :: .ident moduleName :: .lbrace ::
    .ident "Theory" :: .ident theoryName :: .lparen :: .rparen :: .lbrace :: rest => do
      let (types, r1) ← parseOptionalBlock "Types" parseTypeDecl rest
      let (terms, r2) ← parseOptionalBlock "Terms" parseGrammarRule r1
      let (relations, r3) ← parseOptionalBlock "Relations" parseLogicRelationDecl r2
      let (judgments, r4) ← parseOptionalBlock "Judgments" parseJudgmentDecl r3
      let (inferences, r5) ← parseOptionalBlock "Inferences" parseCanonicalInference r4
      let (equations, r6) ← parseOptionalBlock "Equations" parseEquation r5
      let (rewrites, r7) ← parseOptionalBlock "Rewrites" parseRewriteRule r6
      match r7 with
      | .rbrace :: .ident "theory" :: .ident entryName :: .lparen :: .rparen :: .rbrace :: rem =>
          if entryName == theoryName then
            pure ({ moduleName, theoryName, types, terms, relations, judgments,
                    inferences, equations, rewrites }, rem)
          else
            .error s!"entry theory '{entryName}' does not match declared theory '{theoryName}'"
      | _ => .error "expected closing theory footer '} theory <Name>() }'"
  | _ => .error "expected canonical module header 'Module <Name> { Theory <Name>() {'"

/-- Total computable parser from canonical higher-order `.module` text to `CanonicalHOModule`. -/
def parseCanonical (s : String) : Except String CanonicalHOModule := do
  let toks ← lex s
  let (m, rem) ← parseModule toks
  if rem.isEmpty then pure m
  else .error "unexpected trailing tokens after canonical module"

/-! ## Section 6: Exact Universal Round-Trip, Well-Formedness & Canonical Idempotence Proofs -/

abbrev ValidToks (ts : List Tok) : Prop := ∀ t ∈ ts, ValidTok t = true

private theorem validToks_tail {t : Tok} {ts : List Tok} (h : ValidToks (t :: ts)) :
    ValidToks ts := fun x hx => h x (List.mem_cons_of_mem t hx)

private theorem validToks_head {t : Tok} {ts : List Tok} (h : ValidToks (t :: ts)) :
    ValidTok t = true := h t (by simp)

/-! ### 6A. Generic Combinator Round-Trip & Validity Lemmas -/

private theorem emitCommaSep_len_ge {α : Type} {f : α → List Tok} (xs : List α)
    (hpos : ∀ x ∈ xs, 1 ≤ (f x).length) : xs.length ≤ (emitCommaSep f xs).length := by
  induction xs with
  | nil => simp [emitCommaSep]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [emitCommaSep, List.length_singleton]
      exact hpos x (by simp)
    | cons y ys =>
      have h1 := hpos x (by simp)
      have h2 := ih (fun z hz => hpos z (by simp [hz]))
      simp only [emitCommaSep, List.length_append, List.length_cons] at h2 ⊢
      omega

private theorem parseCommaSepGo_emitCommaSep {α : Type}
    (item : List Tok → Except String (α × List Tok)) (emit : α → List Tok)
    (xs : List α) (hne : xs ≠ []) (rest : List Tok) (fuel : Nat)
    (hfuel : xs.length ≤ fuel)
    (hrest : rest.head? ≠ some .comma)
    (hitem : ∀ x ∈ xs, ∀ r, (r = rest ∨ r.head? = some .comma) →
      item (emit x ++ r) = .ok (x, r)) :
    parseCommaSepGo item fuel (emitCommaSep emit xs ++ rest) = .ok (xs, rest) := by
  induction xs generalizing fuel with
  | nil => exact False.elim (hne rfl)
  | cons x tail ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      cases tail with
      | nil =>
        simp only [emitCommaSep, parseCommaSepGo, hitem x (by simp) rest (Or.inl rfl)]
        cases rest with
        | nil => rfl
        | cons t ts =>
          have ht : t ≠ .comma := by intro heq; subst heq; exact hrest rfl
          cases t <;> first | exact False.elim (ht rfl) | rfl
      | cons y ys =>
        have hf' : (y :: ys).length ≤ f := by simp at hfuel; omega
        have h1 := hitem x (by simp) (.comma :: (emitCommaSep emit (y :: ys) ++ rest)) (Or.inr rfl)
        have h2 := ih (by simp) f hf' (fun z hz r hr => hitem z (by simp [hz]) r hr)
        simp only [emitCommaSep, List.append_assoc, List.cons_append, List.nil_append,
          parseCommaSepGo, bind, Except.bind, pure, Except.pure, h1, h2]

private theorem parseCommaSep_emitCommaSep {α : Type}
    (item : List Tok → Except String (α × List Tok)) (emit : α → List Tok)
    (isStop : Tok → Bool) (xs : List α) (rest : List Tok)
    (hstopComma : isStop .comma = false)
    (hhead : ∀ x ∈ xs, ∃ t ts, emit x = t :: ts ∧ isStop t = false)
    (hrest : ∀ t, rest.head? = some t → isStop t = true)
    (hitem : ∀ x ∈ xs, ∀ r, (r = rest ∨ r.head? = some .comma) →
      item (emit x ++ r) = .ok (x, r)) :
    parseCommaSep item isStop (emitCommaSep emit xs ++ rest) = .ok (xs, rest) := by
  cases xs with
  | nil =>
    simp only [emitCommaSep, List.nil_append, parseCommaSep]
    cases rest with
    | nil => rfl
    | cons t ts =>
      simp [hrest t rfl]
  | cons x tail =>
    have ⟨t0, ts0, ht0, hns⟩ := hhead x (by simp)
    have hrestNotComma : rest.head? ≠ some .comma := by
      intro heq
      have := hrest .comma heq
      rw [hstopComma] at this
      cases this
    have hlen : (x :: tail).length ≤ (emitCommaSep emit (x :: tail)).length :=
      emitCommaSep_len_ge (x :: tail) fun z hz => by
        obtain ⟨tz, tsz, hze, _⟩ := hhead z hz
        simp [hze]
    have hfirst : ∃ ts', emitCommaSep emit (x :: tail) ++ rest = t0 :: ts' := by
      cases tail with
      | nil => exact ⟨ts0 ++ rest, by simp [emitCommaSep, ht0]⟩
      | cons y ys => exact ⟨ts0 ++ (.comma :: emitCommaSep emit (y :: ys) ++ rest),
          by simp [emitCommaSep, ht0]⟩
    obtain ⟨ts', hts'⟩ := hfirst
    unfold parseCommaSep
    rw [hts']
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
    rw [← hts']
    apply parseCommaSepGo_emitCommaSep item emit (x :: tail) (by simp) rest
      ((emitCommaSep emit (x :: tail) ++ rest).length + 1)
    · simp only [List.length_append]; omega
    · exact hrestNotComma
    · exact hitem

private theorem parseCommaSepGo_valid {α : Type} {P : α → Prop}
    {item : List Tok → Except String (α × List Tok)}
    (hitem : ∀ ts x rem, ValidToks ts → item ts = .ok (x, rem) → P x ∧ ValidToks rem) :
    ∀ fuel ts xs rem, ValidToks ts → parseCommaSepGo item fuel ts = .ok (xs, rem) →
      (∀ x ∈ xs, P x) ∧ ValidToks rem
  | 0, _, _, _, _, h => by simp [parseCommaSepGo] at h
  | fuel + 1, ts, xs, rem, hv, h => by
    unfold parseCommaSepGo at h
    cases hi : item ts with
    | error e => simp [hi, bind, Except.bind] at h
    | ok p =>
      simp only [hi, bind, Except.bind] at h
      have ⟨hpx, hvr⟩ := hitem ts p.1 p.2 hv hi
      cases hr : p.2 with
      | nil =>
        simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun x hx => by simp at hx; subst hx; exact hpx, hr ▸ hvr⟩
      | cons t rest' =>
        simp only [hr] at h
        cases t with
        | comma =>
          cases hrec : parseCommaSepGo item fuel rest' with
          | error e => simp [hrec] at h
          | ok q =>
            simp only [hrec, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hv' : ValidToks rest' := validToks_tail (hr ▸ hvr)
            have ⟨hq, hvq⟩ := parseCommaSepGo_valid hitem fuel rest' q.1 q.2 hv' hrec
            refine ⟨fun x hx => ?_, hvq⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · exact hpx
            · exact hq x hmem
        | _ =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fun x hx => by simp at hx; subst hx; exact hpx, hr ▸ hvr⟩

private theorem parseCommaSep_valid {α : Type} {P : α → Prop}
    {item : List Tok → Except String (α × List Tok)} {isStop : Tok → Bool}
    (hitem : ∀ ts x rem, ValidToks ts → item ts = .ok (x, rem) → P x ∧ ValidToks rem)
    {ts : List Tok} {xs : List α} {rem : List Tok} (hv : ValidToks ts)
    (h : parseCommaSep item isStop ts = .ok (xs, rem)) :
    (∀ x ∈ xs, P x) ∧ ValidToks rem := by
  unfold parseCommaSep at h
  cases ts with
  | nil => cases h; exact ⟨fun _ hx => (by cases hx), hv⟩
  | cons t rest =>
    dsimp only at h
    split at h
    · cases h; exact ⟨fun _ hx => (by cases hx), hv⟩
    · exact parseCommaSepGo_valid hitem _ (t :: rest) xs rem hv h

private theorem flatMap_len_ge {α : Type} (emit : α → List Tok) (xs : List α)
    (hpos : ∀ x ∈ xs, 1 ≤ (emit x).length) : xs.length ≤ (xs.flatMap emit).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have h1 := hpos x (by simp)
    have h2 := ih (fun z hz => hpos z (by simp [hz]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem parseRepeatUntilGo_flatMap {α : Type}
    (item : List Tok → Except String (α × List Tok)) (emit : α → List Tok)
    (stop : Tok) (xs : List α) (rest : List Tok) (fuel : Nat)
    (hfuel : xs.length + 1 ≤ fuel)
    (hhead : ∀ x ∈ xs, ∃ t ts, emit x = t :: ts ∧ t ≠ stop)
    (hitem : ∀ x ∈ xs, ∀ r, item (emit x ++ r) = .ok (x, r)) :
    parseRepeatUntilGo item stop fuel (xs.flatMap emit ++ stop :: rest) = .ok (xs, stop :: rest) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => simp [parseRepeatUntilGo]
  | cons x tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨t0, ts0, ht0, hne⟩ := hhead x (by simp)
      have hbeq : (t0 == stop) = false := beq_false_of_ne hne
      have hf' : tail.length + 1 ≤ f := by simp at hfuel; omega
      have h1 := hitem x (by simp) (tail.flatMap emit ++ stop :: rest)
      have h2 := ih f hf' (fun z hz => hhead z (by simp [hz])) (fun z hz => hitem z (by simp [hz]))
      simp only [List.flatMap_cons, List.append_assoc]
      unfold parseRepeatUntilGo
      rw [ht0, List.cons_append]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [← List.cons_append, ← ht0]
      simp only [h1, h2, bind, Except.bind, pure, Except.pure]

private theorem parseRepeatUntil_flatMap {α : Type}
    (item : List Tok → Except String (α × List Tok)) (emit : α → List Tok)
    (stop : Tok) (xs : List α) (rest : List Tok)
    (hhead : ∀ x ∈ xs, ∃ t ts, emit x = t :: ts ∧ t ≠ stop)
    (hitem : ∀ x ∈ xs, ∀ r, item (emit x ++ r) = .ok (x, r)) :
    parseRepeatUntil item stop (xs.flatMap emit ++ stop :: rest) = .ok (xs, stop :: rest) := by
  unfold parseRepeatUntil
  apply parseRepeatUntilGo_flatMap item emit stop xs rest _ _ hhead hitem
  have hlen : xs.length ≤ (xs.flatMap emit).length :=
    flatMap_len_ge emit xs fun x hx => by obtain ⟨t, ts, he, _⟩ := hhead x hx; simp [he]
  simp only [List.length_append, List.length_cons]
  omega

private theorem parseRepeatUntilGo_valid {α : Type} {P : α → Prop}
    {item : List Tok → Except String (α × List Tok)} {stop : Tok}
    (hitem : ∀ ts x rem, ValidToks ts → item ts = .ok (x, rem) → P x ∧ ValidToks rem) :
    ∀ fuel ts xs rem, ValidToks ts → parseRepeatUntilGo item stop fuel ts = .ok (xs, rem) →
      (∀ x ∈ xs, P x) ∧ ValidToks rem
  | 0, _, _, _, _, h => by simp [parseRepeatUntilGo] at h
  | fuel + 1, ts, xs, rem, hv, h => by
    unfold parseRepeatUntilGo at h
    cases ts with
    | nil => cases h
    | cons t rest =>
      dsimp only at h
      split at h
      · cases h; exact ⟨fun _ hx => (by cases hx), hv⟩
      · cases hi : item (t :: rest) with
        | error e => simp [hi, bind, Except.bind] at h
        | ok p =>
          simp only [hi, bind, Except.bind] at h
          have ⟨hpx, hvr⟩ := hitem (t :: rest) p.1 p.2 hv hi
          cases hrec : parseRepeatUntilGo item stop fuel p.2 with
          | error e => simp [hrec] at h
          | ok q =>
            simp only [hrec, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ⟨hq, hvq⟩ := parseRepeatUntilGo_valid hitem fuel p.2 q.1 q.2 hvr hrec
            refine ⟨fun x hx => ?_, hvq⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · exact hpx
            · exact hq x hmem

private theorem parseRepeatUntil_valid {α : Type} {P : α → Prop}
    {item : List Tok → Except String (α × List Tok)} {stop : Tok}
    (hitem : ∀ ts x rem, ValidToks ts → item ts = .ok (x, rem) → P x ∧ ValidToks rem)
    {ts : List Tok} {xs : List α} {rem : List Tok} (hv : ValidToks ts)
    (h : parseRepeatUntil item stop ts = .ok (xs, rem)) :
    (∀ x ∈ xs, P x) ∧ ValidToks rem :=
  parseRepeatUntilGo_valid hitem _ ts xs rem hv h

private theorem parseIdentTok_valid {ts rem : List Tok} {s : String}
    (hv : ValidToks ts) (h : parseIdentTok ts = .ok (s, rem)) :
    isCanonIdent s = true ∧ ValidToks rem := by
  cases ts with
  | nil => cases h
  | cons t rest =>
    cases t with
    | ident n =>
      cases h
      exact ⟨validToks_head hv, validToks_tail hv⟩
    | _ => cases h

private theorem parseNatTok_valid {ts rem : List Tok} {n : Nat}
    (hv : ValidToks ts) (h : parseNatTok ts = .ok (n, rem)) :
    ValidToks rem := by
  cases ts with
  | nil => cases h
  | cons t rest =>
    cases t with
    | nat k => cases h; exact validToks_tail hv
    | _ => cases h

/-! ### 6B. `TypeExpr` Exact Round-Trip & Validity -/

private def typeNeed : TypeExpr → Nat
  | .base _ => 2
  | .collection _ e => typeNeed e + 2
  | .multiBinder e => typeNeed e + 2
  | .arrow d c => max (typeNeed d) (typeNeed c) + 2

private theorem emitType_head_not_stop (ty : TypeExpr) :
    ∃ t ts, emitType ty = t :: ts ∧
      (t = .lparen ∨ ∃ s, t = .ident s) := by
  induction ty with
  | base n => exact ⟨.ident n, [], rfl, Or.inr ⟨n, rfl⟩⟩
  | collection k e _ =>
    cases k <;> exact ⟨.ident _, _, rfl, Or.inr ⟨_, rfl⟩⟩
  | multiBinder e ih =>
    cases e with
    | arrow _ _ => exact ⟨.lparen, _, rfl, Or.inl rfl⟩
    | base _ =>
      obtain ⟨t, ts, he, hkind⟩ := ih
      exact ⟨t, ts ++ [.star], by change emitType (TypeExpr.base _) ++ [.star] = _; rw [he]; rfl, hkind⟩
    | multiBinder _ =>
      obtain ⟨t, ts, he, hkind⟩ := ih
      exact ⟨t, ts ++ [.star], by change emitType (TypeExpr.multiBinder _) ++ [.star] = _; rw [he]; rfl, hkind⟩
    | collection _ _ =>
      obtain ⟨t, ts, he, hkind⟩ := ih
      exact ⟨t, ts ++ [.star], by change emitType (TypeExpr.collection _ _) ++ [.star] = _; rw [he]; rfl, hkind⟩
  | arrow d c ihd _ =>
    cases d with
    | arrow _ _ => exact ⟨.lparen, _, rfl, Or.inl rfl⟩
    | base _ =>
      obtain ⟨t, ts, he, hkind⟩ := ihd
      refine ⟨t, ts ++ (.arrow :: emitType c), ?_, hkind⟩
      change emitType (TypeExpr.base _) ++ [.arrow] ++ emitType c = _
      rw [he]; simp [List.append_assoc]
    | multiBinder _ =>
      obtain ⟨t, ts, he, hkind⟩ := ihd
      refine ⟨t, ts ++ (.arrow :: emitType c), ?_, hkind⟩
      change emitType (TypeExpr.multiBinder _) ++ [.arrow] ++ emitType c = _
      rw [he]; simp [List.append_assoc]
    | collection _ _ =>
      obtain ⟨t, ts, he, hkind⟩ := ihd
      refine ⟨t, ts ++ (.arrow :: emitType c), ?_, hkind⟩
      change emitType (TypeExpr.collection _ _) ++ [.arrow] ++ emitType c = _
      rw [he]; simp [List.append_assoc]

private theorem typeNeed_le_emitType (ty : TypeExpr) :
    typeNeed ty ≤ 2 * (emitType ty).length := by
  induction ty with
  | base n => simp [typeNeed, emitType]
  | collection k e ih =>
    simp only [typeNeed, emitType, List.length_append, List.length_cons, List.length_nil]
    omega
  | multiBinder e ih =>
    cases e <;> simp only [typeNeed, emitType, List.length_append, List.length_cons, List.length_nil] at ih ⊢ <;> omega
  | arrow d c ihd ihc =>
    cases d <;> simp only [typeNeed, emitType, List.length_append, List.length_cons, List.length_nil] at ihd ihc ⊢
    all_goals
      have h1 : 1 ≤ (emitType c).length := by obtain ⟨_, _, h, _⟩ := emitType_head_not_stop c; simp [h]
      omega

private def wrapMulti : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | n + 1, t => .multiBinder (wrapMulti n t)

private theorem parseStars_replicate (n : Nat) (acc : TypeExpr) (rest : List Tok) (fuel : Nat)
    (hfuel : n + 1 ≤ fuel) (hrest : rest.head? ≠ some .star) :
    parseStars fuel acc (List.replicate n .star ++ rest) = (wrapMulti n acc, rest) := by
  induction n generalizing acc fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases rest with
      | nil => rfl
      | cons t ts =>
        have hne : t ≠ .star := by intro heq; subst heq; exact hrest rfl
        cases t <;> first | exact False.elim (hne rfl) | rfl
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.replicate_succ, List.cons_append, parseStars]
      rw [ih (.multiBinder acc) f (by omega)]
      have hwrap : ∀ m x, wrapMulti m (.multiBinder x) = .multiBinder (wrapMulti m x) := by
        intro m
        induction m with
        | zero => intro x; rfl
        | succ m' ihm => intro x; simp [wrapMulti, ihm]
      rw [hwrap]
      rfl

private theorem parseStars_valid (fuel : Nat) (acc : TypeExpr) (ts : List Tok)
    (hacc : wfTypeExpr acc = true) (hv : ValidToks ts) :
    wfTypeExpr (parseStars fuel acc ts).1 = true ∧ ValidToks (parseStars fuel acc ts).2 := by
  induction fuel generalizing acc ts with
  | zero => exact ⟨hacc, hv⟩
  | succ f ih =>
    cases ts with
    | nil => exact ⟨hacc, hv⟩
    | cons t rest =>
      cases t with
      | star => exact ih (.multiBinder acc) rest hacc (validToks_tail hv)
      | _ => exact ⟨hacc, hv⟩

private def stripMulti : TypeExpr → TypeExpr × Nat
  | .multiBinder (.arrow a b) => (.arrow a b, 1)
  | .multiBinder e => let (c, n) := stripMulti e; (c, n + 1)
  | t => (t, 0)

private theorem wrapMulti_stripMulti (t : TypeExpr) :
    wrapMulti (stripMulti t).2 (stripMulti t).1 = t := by
  induction t with
  | base _ => rfl
  | collection _ _ => rfl
  | arrow _ _ => rfl
  | multiBinder e ih =>
    cases e with
    | arrow _ _ => rfl
    | _ => simp only [stripMulti, wrapMulti, ih]

private theorem emitType_stripMulti (t : TypeExpr) (hnotArrow : ∀ a b, t ≠ .arrow a b) :
    let (core, n) := stripMulti t
    emitType t =
      (match core with
       | .arrow _ _ => [.lparen] ++ emitType core ++ [.rparen]
       | _ => emitType core) ++ List.replicate n .star := by
  induction t with
  | base n => simp [stripMulti, emitType]
  | collection k e _ => simp [stripMulti, emitType]
  | arrow a b _ _ => exact False.elim (hnotArrow a b rfl)
  | multiBinder e ih =>
    cases e with
    | arrow a b => simp [stripMulti, emitType]
    | base n => simp [stripMulti, emitType]
    | collection k elem => simp [stripMulti, emitType]
    | multiBinder inner =>
      have hsub := ih (fun _ _ heq => by cases heq)
      have hrep : ∀ k, List.replicate k Tok.star ++ [Tok.star] = List.replicate (k + 1) Tok.star := by
        intro k; induction k with | zero => rfl | succ k' ihk => simp [List.replicate_succ, ihk]
      have hemit : emitType (TypeExpr.multiBinder (TypeExpr.multiBinder inner)) =
          emitType (TypeExpr.multiBinder inner) ++ [.star] := rfl
      rw [hemit]
      simp only [stripMulti] at hsub ⊢
      rw [hsub, List.append_assoc, hrep]

private theorem typeNeed_stripMulti_le (t : TypeExpr) :
    typeNeed (stripMulti t).1 ≤ typeNeed t := by
  induction t with
  | base _ | collection _ _ | arrow _ _ => exact Nat.le_refl _
  | multiBinder e ih =>
    cases e with
    | arrow _ _ => simp [stripMulti, typeNeed]
    | base _ => simp [stripMulti, typeNeed]
    | collection _ _ => simp [stripMulti, typeNeed]
    | multiBinder inner =>
      have h1 : typeNeed (stripMulti (TypeExpr.multiBinder inner)).1 ≤
          typeNeed (TypeExpr.multiBinder inner) := ih
      change typeNeed (stripMulti (TypeExpr.multiBinder inner)).1 ≤
          typeNeed (TypeExpr.multiBinder inner) + 2
      omega

private theorem typeNeed_stripMulti_arrow (t : TypeExpr) (hna : ∀ a b, t ≠ .arrow a b) :
    ∀ a b, (stripMulti t).1 = .arrow a b → typeNeed (.arrow a b) + 2 ≤ typeNeed t := by
  induction t with
  | base _ | collection _ _ => intro _ _ h; simp [stripMulti] at h
  | arrow _ _ => exact False.elim (hna _ _ rfl)
  | multiBinder e ih =>
    intro a b h
    cases e with
    | arrow x y =>
      simp only [stripMulti] at h; cases h; simp [typeNeed]
    | base _ => simp [stripMulti] at h
    | collection _ _ => simp [stripMulti] at h
    | multiBinder inner =>
      have h1 := ih (fun _ _ heq => by cases heq) a b h
      change typeNeed (.arrow a b) + 2 ≤ typeNeed (TypeExpr.multiBinder inner) + 2
      omega

private theorem sizeOf_stripMulti_le (t : TypeExpr) : sizeOf (stripMulti t).1 ≤ sizeOf t := by
  induction t with
  | base _ | collection _ _ | arrow _ _ => exact Nat.le_refl _
  | multiBinder e ih =>
    cases e with
    | arrow a b => simp only [stripMulti, TypeExpr.multiBinder.sizeOf_spec]; omega
    | base _ => simp only [stripMulti, TypeExpr.multiBinder.sizeOf_spec]; omega
    | collection _ _ => simp only [stripMulti, TypeExpr.multiBinder.sizeOf_spec]; omega
    | multiBinder inner =>
      have h1 : sizeOf (stripMulti (TypeExpr.multiBinder inner)).1 ≤ sizeOf (TypeExpr.multiBinder inner) := ih
      have h2 : sizeOf (TypeExpr.multiBinder (TypeExpr.multiBinder inner)) =
          1 + sizeOf (TypeExpr.multiBinder inner) := by simp
      change sizeOf (stripMulti (TypeExpr.multiBinder inner)).1 ≤
          sizeOf (TypeExpr.multiBinder (TypeExpr.multiBinder inner))
      omega

private theorem stripMulti_not_multiBinder (t : TypeExpr) :
    ∀ e, (stripMulti t).1 ≠ .multiBinder e := by
  induction t with
  | base _ | collection _ _ | arrow _ _ => intro e h; cases h
  | multiBinder inner ih =>
    cases inner with
    | arrow _ _ => intro e h; cases h
    | _ => exact ih

private theorem parsePrimaryType_base (f : Nat) (nm : String) (r : List Tok)
    (hrlp : r.head? ≠ some .lparen) :
    parsePrimaryType (f + 1) (.ident nm :: r) = .ok (.base nm, r) := by
  cases r with
  | nil => rfl
  | cons rt rts =>
    have hne : rt ≠ .lparen := by intro heq; subst heq; exact hrlp rfl
    cases rt <;> first | exact False.elim (hne rfl) | rfl

private theorem parseTypeFuel_emitType_aux :
    ∀ (sz : Nat) (ty : TypeExpr), sizeOf ty ≤ sz →
      ∀ (fuel : Nat) (rest : List Tok),
        typeNeed ty ≤ fuel →
        rest.head? ≠ some .lparen →
        rest.head? ≠ some .star →
        rest.head? ≠ some .arrow →
        parseTypeFuel fuel (emitType ty ++ rest) = .ok (ty, rest) := by
  intro sz
  induction sz with
  | zero =>
    intro ty hsz; cases ty <;> simp at hsz
  | succ k ih =>
    intro ty hsz fuel rest hfuel hlp hst har
    cases fuel with
    | zero => cases ty <;> simp [typeNeed] at hfuel
    | succ f =>
      have hprim : ∀ (core : TypeExpr) (r : List Tok) (f' : Nat),
          sizeOf core ≤ k →
          (match core with | .arrow _ _ => typeNeed core + 1 | _ => typeNeed core) ≤ f' →
          (∀ e, core ≠ .multiBinder e) →
          r.head? ≠ some .lparen →
          parsePrimaryType f'
            ((match core with
              | .arrow _ _ => [.lparen] ++ emitType core ++ [.rparen]
              | _ => emitType core) ++ r) = .ok (core, r) := by
        intro core r f' hcsz hcf hnm hrlp
        cases f' with
        | zero => cases core <;> simp [typeNeed] at hcf
        | succ f'' =>
          cases core with
          | base nm =>
            simp only [emitType, List.singleton_append]
            exact parsePrimaryType_base f'' nm r hrlp
          | collection kind elem =>
            simp only [emitType, List.append_assoc, List.cons_append, List.nil_append]
            have helem := ih elem (by simp at hcsz; omega) f'' (.rparen :: r)
              (by simp [typeNeed] at hcf; omega) (by simp) (by simp) (by simp)
            cases kind <;> simp [parsePrimaryType, helem, bind, Except.bind, pure, Except.pure]
          | multiBinder e => exact False.elim (hnm e rfl)
          | arrow a b =>
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            have hcf' : typeNeed (a.arrow b) ≤ f'' := by dsimp only at hcf; omega
            have hab := ih (.arrow a b) hcsz f'' (.rparen :: r)
              hcf' (by simp) (by simp) (by simp)
            simp [parsePrimaryType, hab, bind, Except.bind, pure, Except.pure]
      have hnotArrowEnd : ∀ (lhs : TypeExpr),
          (match rest with
           | Tok.arrow :: r' => do
               let (rhs, rem3) ← parseTypeFuel f r'
               pure (TypeExpr.arrow lhs rhs, rem3)
           | _ => pure (lhs, rest)) = .ok (lhs, rest) := by
        intro lhs
        cases rest with
        | nil => rfl
        | cons t ts =>
          have hne : t ≠ .arrow := by intro heq; subst heq; exact har rfl
          cases t <;> first | exact False.elim (hne rfl) | rfl
      cases ty with
      | base nm =>
        cases f with
        | zero => simp [typeNeed] at hfuel
        | succ f' =>
          have hbp := parsePrimaryType_base f' nm rest hlp
          have hst0 := parseStars_replicate 0 (.base nm) rest (rest.length + 1) (by omega) hst
          simp only [List.replicate_zero, List.nil_append, wrapMulti] at hst0
          simp only [emitType, List.singleton_append, parseTypeFuel, bind, Except.bind, hbp, hst0]
          exact hnotArrowEnd (.base nm)
      | collection kind elem =>
        cases f with
        | zero => simp [typeNeed] at hfuel
        | succ f' =>
          have helem := ih elem (by simp at hsz; omega) f' (.rparen :: rest)
            (by simp [typeNeed] at hfuel; omega) (by simp) (by simp) (by simp)
          have hcp : parsePrimaryType (f' + 1) (emitType (.collection kind elem) ++ rest) =
              .ok (.collection kind elem, rest) := by
            simp only [emitType, List.append_assoc, List.cons_append, List.nil_append]
            cases kind <;> simp [parsePrimaryType, helem, bind, Except.bind, pure, Except.pure]
          have hst0 := parseStars_replicate 0 (.collection kind elem) rest (rest.length + 1) (by omega) hst
          simp only [List.replicate_zero, List.nil_append, wrapMulti] at hst0
          simp only [parseTypeFuel, bind, Except.bind, hcp, hst0]
          exact hnotArrowEnd (.collection kind elem)
      | multiBinder elem =>
        have hsm := emitType_stripMulti (.multiBinder elem) (fun _ _ h => by cases h)
        have hcsz : sizeOf (stripMulti (.multiBinder elem)).1 ≤ k := by
          cases elem with
          | arrow _ _ => simp only [stripMulti, TypeExpr.multiBinder.sizeOf_spec] at hsz ⊢; omega
          | base _ => simp only [stripMulti, TypeExpr.multiBinder.sizeOf_spec] at hsz ⊢; omega
          | collection _ _ => simp only [stripMulti, TypeExpr.multiBinder.sizeOf_spec] at hsz ⊢; omega
          | multiBinder inner =>
            have h1 := sizeOf_stripMulti_le (TypeExpr.multiBinder inner)
            have h2 : (stripMulti (TypeExpr.multiBinder (TypeExpr.multiBinder inner))).1 =
                (stripMulti (TypeExpr.multiBinder inner)).1 := rfl
            rw [h2]
            simp only [TypeExpr.multiBinder.sizeOf_spec] at hsz h1
            omega
        have hcf : (match (stripMulti (.multiBinder elem)).1 with
            | .arrow _ _ => typeNeed (stripMulti (.multiBinder elem)).1 + 1
            | _ => typeNeed (stripMulti (.multiBinder elem)).1) ≤ f := by
          cases hc1 : (stripMulti (.multiBinder elem)).1 with
          | arrow a b =>
            have h2 := typeNeed_stripMulti_arrow (.multiBinder elem) (fun _ _ h => by cases h) a b hc1
            change typeNeed (TypeExpr.arrow a b) + 1 ≤ f
            omega
          | base _ | collection _ _ | multiBinder _ =>
            have hle : typeNeed (stripMulti (.multiBinder elem)).1 + 2 ≤
                typeNeed (.multiBinder elem) := by
              cases elem with
              | arrow _ _ => simp [stripMulti] at hc1
              | base _ => simp [stripMulti, typeNeed]
              | collection _ _ => simp [stripMulti, typeNeed]
              | multiBinder inner =>
                have h1 := typeNeed_stripMulti_le (TypeExpr.multiBinder inner)
                change typeNeed (stripMulti (TypeExpr.multiBinder inner)).1 + 2 ≤
                  typeNeed (TypeExpr.multiBinder inner) + 2
                omega
            rw [hc1] at hle
            dsimp only
            omega
        have hr_head : (List.replicate (stripMulti (.multiBinder elem)).2 Tok.star ++ rest).head? ≠ some .lparen := by
          cases heq : (stripMulti (.multiBinder elem)).2 with
          | zero => cases elem <;> simp [stripMulti] at heq
          | succ m => simp [List.replicate_succ]
        rw [hsm, List.append_assoc]
        have hp := hprim (stripMulti (.multiBinder elem)).1 _ f hcsz hcf
          (stripMulti_not_multiBinder _) hr_head
        have hst_n := parseStars_replicate (stripMulti (.multiBinder elem)).2
          (stripMulti (.multiBinder elem)).1 rest
          ((List.replicate (stripMulti (.multiBinder elem)).2 Tok.star ++ rest).length + 1)
          (by simp) hst
        simp only [parseTypeFuel, bind, Except.bind, hp, hst_n, wrapMulti_stripMulti (.multiBinder elem)]
        exact hnotArrowEnd (.multiBinder elem)
      | arrow d c =>
        have hc := ih c (by simp at hsz; omega) f rest
          (by simp [typeNeed] at hfuel; omega) hlp hst har
        by_cases hda : ∃ d1 d2, d = .arrow d1 d2
        · rcases hda with ⟨d1, d2, rfl⟩
          have hdsz : sizeOf (TypeExpr.arrow d1 d2) ≤ k := by
            simp only [TypeExpr.arrow.sizeOf_spec] at hsz ⊢; omega
          have hdf : typeNeed (TypeExpr.arrow d1 d2) + 1 ≤ f := by
            have htd : typeNeed ((d1.arrow d2).arrow c) = max (typeNeed (d1.arrow d2)) (typeNeed c) + 2 := rfl
            omega
          have hp := hprim (.arrow d1 d2) (.arrow :: (emitType c ++ rest)) f
            hdsz hdf (fun _ h => by cases h) (by simp)
          have hst0 := parseStars_replicate 0 (.arrow d1 d2) (.arrow :: (emitType c ++ rest))
            ((.arrow :: (emitType c ++ rest)).length + 1) (by omega) (by simp)
          simp only [List.replicate_zero, List.nil_append, wrapMulti] at hst0
          have htoks : emitType ((TypeExpr.arrow d1 d2).arrow c) ++ rest =
              ([Tok.lparen] ++ emitType (TypeExpr.arrow d1 d2) ++ [Tok.rparen]) ++
              (Tok.arrow :: (emitType c ++ rest)) := by
            simp [emitType, List.append_assoc]
          rw [htoks]
          unfold parseTypeFuel
          simp only [hp, hst0, bind, Except.bind, pure, Except.pure]
          rw [hc]
        · have hna : ∀ a b, d ≠ .arrow a b := fun a b heq => hda ⟨a, b, heq⟩
          have hsm := emitType_stripMulti d hna
          have hcsz : sizeOf (stripMulti d).1 ≤ k := by
            have h1 := sizeOf_stripMulti_le d
            simp only [TypeExpr.arrow.sizeOf_spec] at hsz; omega
          have hcf : (match (stripMulti d).1 with
              | .arrow _ _ => typeNeed (stripMulti d).1 + 1
              | _ => typeNeed (stripMulti d).1) ≤ f := by
            have htd : typeNeed (d.arrow c) = max (typeNeed d) (typeNeed c) + 2 := rfl
            cases hc1 : (stripMulti d).1 with
            | arrow a b =>
              have h2 := typeNeed_stripMulti_arrow d hna a b hc1
              change typeNeed (TypeExpr.arrow a b) + 1 ≤ f
              omega
            | base _ | collection _ _ | multiBinder _ =>
              have h1 := typeNeed_stripMulti_le d
              rw [hc1] at h1
              dsimp only; omega
          have hr_head : (List.replicate (stripMulti d).2 Tok.star ++ (.arrow :: (emitType c ++ rest))).head? ≠ some .lparen := by
            cases (stripMulti d).2 with
            | zero => simp
            | succ m => simp [List.replicate_succ]
          have htoks : emitType (.arrow d c) ++ rest =
              ((match (stripMulti d).1 with
                | .arrow _ _ => [.lparen] ++ emitType (stripMulti d).1 ++ [.rparen]
                | _ => emitType (stripMulti d).1) ++
                (List.replicate (stripMulti d).2 Tok.star ++ (.arrow :: (emitType c ++ rest)))) := by
            have hrew : emitType (.arrow d c) = emitType d ++ [.arrow] ++ emitType c := by
              cases d with
              | arrow a b => exact False.elim (hna a b rfl)
              | _ => rfl
            rw [hrew, hsm]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hp := hprim (stripMulti d).1 _ f hcsz hcf (stripMulti_not_multiBinder d) hr_head
          have hst_n := parseStars_replicate (stripMulti d).2 (stripMulti d).1
            (.arrow :: (emitType c ++ rest))
            ((List.replicate (stripMulti d).2 Tok.star ++ (.arrow :: (emitType c ++ rest))).length + 1)
            (by simp) (by simp)
          rw [htoks]
          unfold parseTypeFuel
          simp only [hp, hst_n, wrapMulti_stripMulti d, bind, Except.bind, pure, Except.pure]
          rw [hc]

theorem parseTypeTop_emitType (ty : TypeExpr) (rest : List Tok)
    (hlp : rest.head? ≠ some .lparen)
    (hst : rest.head? ≠ some .star)
    (har : rest.head? ≠ some .arrow) :
    parseTypeTop (emitType ty ++ rest) = .ok (ty, rest) := by
  unfold parseTypeTop
  apply parseTypeFuel_emitType_aux (sizeOf ty) ty (Nat.le_refl _) _ rest _ hlp hst har
  have h1 := typeNeed_le_emitType ty
  simp only [List.length_append]; omega

private theorem parseType_valid_aux :
    ∀ (fuel : Nat),
      (∀ ts ty rem, ValidToks ts → parsePrimaryType fuel ts = .ok (ty, rem) →
        wfTypeExpr ty = true ∧ ValidToks rem) ∧
      (∀ ts ty rem, ValidToks ts → parseTypeFuel fuel ts = .ok (ty, rem) →
        wfTypeExpr ty = true ∧ ValidToks rem) := by
  intro fuel
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ _ h => by simp [parsePrimaryType] at h,
           fun _ _ _ _ h => by simp [parseTypeFuel] at h⟩
  | succ f ih =>
    refine ⟨?_, ?_⟩
    · intro ts ty rem hv h
      cases ts with
      | nil => simp [parsePrimaryType] at h
      | cons t rest =>
        cases t with
        | lparen =>
          simp only [parsePrimaryType] at h
          cases hr : parseTypeFuel f rest with
          | error e => simp [hr, bind, Except.bind] at h
          | ok p =>
            simp only [hr, bind, Except.bind] at h
            have ⟨hwt, hvr⟩ := ih.2 rest p.1 p.2 (validToks_tail hv) hr
            cases hp2 : p.2 with
            | nil => simp [hp2] at h
            | cons t' rem' =>
              simp only [hp2] at h
              cases t' with
              | rparen =>
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨hwt, validToks_tail (hp2 ▸ hvr)⟩
              | _ => cases h
        | ident name =>
          unfold parsePrimaryType at h
          cases hrest : rest with
          | nil =>
            subst hrest
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨validToks_head hv, validToks_tail hv⟩
          | cons t2 r2 =>
            subst hrest
            by_cases hlp : t2 = .lparen
            · subst hlp
              dsimp only at h
              split at h
              · cases hr : parseTypeFuel f r2 with
                | error e => simp [hr, bind, Except.bind] at h
                | ok p =>
                  simp only [hr, bind, Except.bind] at h
                  have ⟨hwt, hvr⟩ := ih.2 r2 p.1 p.2 (validToks_tail (validToks_tail hv)) hr
                  cases hp2 : p.2 with
                  | nil => simp [hp2] at h
                  | cons t' rem' =>
                    simp only [hp2] at h
                    cases t' with
                    | rparen =>
                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      exact ⟨hwt, validToks_tail (hp2 ▸ hvr)⟩
                    | _ => cases h
              · split at h
                · cases hr : parseTypeFuel f r2 with
                  | error e => simp [hr, bind, Except.bind] at h
                  | ok p =>
                    simp only [hr, bind, Except.bind] at h
                    have ⟨hwt, hvr⟩ := ih.2 r2 p.1 p.2 (validToks_tail (validToks_tail hv)) hr
                    cases hp2 : p.2 with
                    | nil => simp [hp2] at h
                    | cons t' rem' =>
                      simp only [hp2] at h
                      cases t' with
                      | rparen =>
                        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        exact ⟨hwt, validToks_tail (hp2 ▸ hvr)⟩
                      | _ => cases h
                · split at h
                  · cases hr : parseTypeFuel f r2 with
                    | error e => simp [hr, bind, Except.bind] at h
                    | ok p =>
                      simp only [hr, bind, Except.bind] at h
                      have ⟨hwt, hvr⟩ := ih.2 r2 p.1 p.2 (validToks_tail (validToks_tail hv)) hr
                      cases hp2 : p.2 with
                      | nil => simp [hp2] at h
                      | cons t' rem' =>
                        simp only [hp2] at h
                        cases t' with
                        | rparen =>
                          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl⟩ := h
                          exact ⟨hwt, validToks_tail (hp2 ▸ hvr)⟩
                        | _ => cases h
                  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨validToks_head hv, validToks_tail hv⟩
            · have hbp := parsePrimaryType_base f name (t2 :: r2) (by simp [hlp])
              unfold parsePrimaryType at hbp
              rw [hbp] at h; cases h
              exact ⟨validToks_head hv, validToks_tail hv⟩
        | _ => simp [parsePrimaryType] at h
    · intro ts ty rem hv h
      unfold parseTypeFuel at h
      cases hp : parsePrimaryType f ts with
      | error e => simp [hp, bind, Except.bind] at h
      | ok p =>
        simp only [hp, bind, Except.bind] at h
        have ⟨hwp, hvp⟩ := ih.1 ts p.1 p.2 hv hp
        have ⟨hwl, hvl⟩ := parseStars_valid (p.2.length + 1) p.1 p.2 hwp hvp
        cases hst : (parseStars (p.2.length + 1) p.1 p.2).2 with
        | nil =>
          simp only [hst, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hwl, hst ▸ hvl⟩
        | cons t' r' =>
          simp only [hst] at h
          cases t' with
          | arrow =>
            cases hr : parseTypeFuel f r' with
            | error e => simp [hr] at h
            | ok q =>
              simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have ⟨hwq, hvq⟩ := ih.2 r' q.1 q.2 (validToks_tail (hst ▸ hvl)) hr
              exact ⟨by simp [wfTypeExpr, hwl, hwq], hvq⟩
          | _ =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hwl, hst ▸ hvl⟩

theorem parseTypeTop_valid {ts rem : List Tok} {ty : TypeExpr}
    (hv : ValidToks ts) (h : parseTypeTop ts = .ok (ty, rem)) :
    wfTypeExpr ty = true ∧ ValidToks rem :=
  (parseType_valid_aux (2 * ts.length + 1)).2 ts ty rem hv h

/-! ### 6C. Higher-Order `Pattern` Exact Round-Trip & Validity -/

private def isPatStartTok : Tok → Bool
  | .bvar _ | .ident _ | .qmark | .lparen | .dollarEval | .str _
  | .caret | .lbracket | .lbrace | .hashLbrace => true
  | _ => false

private theorem emitPattern_head (env : List (Option String)) (p : Pattern) :
    ∃ t ts, emitPattern env p = t :: ts ∧ isPatStartTok t = true ∧
      (env = [] → ∀ s, t ≠ .ident s) := by
  cases p with
  | bvar n =>
    rw [emitPattern_bvar]
    cases h : env[n]? with
    | none => exact ⟨.bvar n, [], rfl, rfl, fun _ _ h => by cases h⟩
    | some o =>
      cases o with
      | none => exact ⟨.bvar n, [], rfl, rfl, fun _ _ h => by cases h⟩
      | some nm =>
        by_cases hcond : (isCanonIdent nm && env.findIdx? (· == some nm) == some n) = true
        · refine ⟨.ident nm, [], by simp [hcond], rfl, fun henv _ _ => ?_⟩
          subst henv; simp at h
        · exact ⟨.bvar n, [], by simp [hcond], rfl, fun _ _ h => by cases h⟩
  | fvar x =>
    rw [emitPattern_fvar]
    exact ⟨.qmark, [.str x], rfl, rfl, fun _ _ h => by cases h⟩
  | apply label args =>
    rw [emitPattern_apply]
    dsimp only
    split
    · split
      · exact ⟨.qmark, _, rfl, rfl, fun _ _ h => by cases h⟩
      · exact ⟨.lparen, _, rfl, rfl, fun _ _ h => by cases h⟩
      · exact ⟨.dollarEval, _, rfl, rfl, fun _ _ h => by cases h⟩
    · cases args with
      | nil => exact ⟨.str label, [], rfl, rfl, fun _ _ h => by cases h⟩
      | cons _ _ => exact ⟨.str label, _, rfl, rfl, fun _ _ h => by cases h⟩
  | lambda b? body =>
    rw [emitPattern_lambda]
    cases b? <;> exact ⟨.caret, _, rfl, rfl, fun _ _ h => by cases h⟩
  | multiLambda c bs body =>
    rw [emitPattern_multiLambda]
    cases bs with
    | nil =>
      dsimp only
      split <;> exact ⟨.caret, _, rfl, rfl, fun _ _ h => by cases h⟩
    | cons _ _ => exact ⟨.caret, _, rfl, rfl, fun _ _ h => by cases h⟩
  | subst body repl =>
    rw [emitPattern_subst]
    exact ⟨.lbracket, _, rfl, rfl, fun _ _ h => by cases h⟩
  | collection kind elems rest? =>
    rw [emitPattern_collection]
    cases kind <;> exact ⟨_, _, rfl, rfl, fun _ _ h => by cases h⟩

private def patNeed : Pattern → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .apply _ args => patNeedList args + 2
  | .lambda _ body => patNeed body + 1
  | .multiLambda _ _ body => patNeed body + 1
  | .subst body repl => patNeed body + patNeed repl + 1
  | .collection _ elems _ => patNeedList elems + 2
where
  patNeedList : List Pattern → Nat
    | [] => 0
    | p :: ps => patNeed p + patNeedList ps + 1
decreasing_by all_goals sizeOf_pattern_dec

private theorem patNeedList_le_emitCommaSep (env : List (Option String)) (ps : List Pattern)
    (ih : ∀ p ∈ ps, patNeed p + 1 ≤ 3 * (emitPattern env p).length) :
    patNeed.patNeedList ps ≤ 3 * (emitCommaSep (emitPattern env) ps).length := by
  induction ps with
  | nil => simp [patNeed.patNeedList, emitCommaSep]
  | cons p rest ihr =>
    cases rest with
    | nil =>
      have hp := ih p (by simp)
      simp only [patNeed.patNeedList, emitCommaSep]
      omega
    | cons q qs =>
      have hp := ih p (by simp)
      have hrest := ihr (fun x hx => ih x (by simp [hx]))
      simp only [patNeed.patNeedList, emitCommaSep, List.length_append, List.length_cons,
        List.length_nil] at hrest ⊢
      omega

private theorem patNeed_le_emitPattern (env : List (Option String)) (p : Pattern) :
    patNeed p + 1 ≤ 3 * (emitPattern env p).length := by
  induction p using Pattern.inductionOn generalizing env with
  | hbvar n =>
    have ⟨t, ts, he, _, _⟩ := emitPattern_head env (.bvar n)
    rw [he]; simp [patNeed]; omega
  | hfvar x =>
    rw [emitPattern_fvar]; simp [patNeed]
  | happly label args ih =>
    have hlist := patNeedList_le_emitCommaSep env args (fun a ha => ih a ha env)
    rw [emitPattern_apply]
    dsimp only
    split
    · split
      · rename_i k rest firstTok restToks heq
        have hmap : restToks = rest.map (emitPattern env) := by
          rw [List.map_cons] at heq; exact (List.cons.inj heq).2.symm
        subst hmap
        have hr := patNeedList_le_emitCommaSep env rest (fun a ha => ih a (by simp [ha]) env)
        simp only [patNeed, patNeed.patNeedList, joinCommaToks_map, List.length_append,
          List.length_cons, List.length_nil]
        omega
      · rename_i pbody parg bToks aToks _ heq
        have hmap : bToks = emitPattern env pbody ∧ aToks = emitPattern env parg := by
          rw [List.map_cons, List.map_cons, List.map_nil] at heq
          exact ⟨(List.cons.inj heq).1.symm, (List.cons.inj (List.cons.inj heq).2).1.symm⟩
        rcases hmap with ⟨rfl, rfl⟩
        have hb := ih pbody (by simp) env
        have ha := ih parg (by simp) env
        simp only [patNeed, patNeed.patNeedList, List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [patNeed, joinCommaToks_map, List.length_append, List.length_cons, List.length_nil]
        omega
    · cases args with
      | nil =>
        simp [patNeed, patNeed.patNeedList]
      | cons a as =>
        simp only [patNeed, joinCommaToks_map, List.length_append, List.length_cons, List.length_nil]
        omega
  | hlambda b? body ih =>
    have hb := ih (b? :: env)
    rw [emitPattern_lambda]
    cases b? <;> simp only [patNeed, List.length_append, List.length_cons, List.length_nil] <;> omega
  | hmultiLambda c bs body ih =>
    rw [emitPattern_multiLambda]
    cases bs with
    | nil =>
      dsimp only
      split
      · have hb := ih ([] ++ env)
        simp only [patNeed, List.length_append, List.length_cons, List.length_nil]
        omega
      · have hb := ih (List.replicate c none ++ env)
        simp only [patNeed, List.length_append, List.length_cons, List.length_nil]
        omega
    | cons b bs' =>
      have hb := ih ((b :: bs').reverse.map some ++ env)
      simp only [patNeed, List.length_append, List.length_cons, List.length_nil]
      omega
  | hsubst body repl ihb ihr =>
    have hb := ihb (none :: env)
    have hr := ihr env
    rw [emitPattern_subst]
    simp only [patNeed, List.length_append, List.length_cons, List.length_nil]
    omega
  | hcollection kind elems rest? ih =>
    have hlist := patNeedList_le_emitCommaSep env elems (fun e he => ih e he env)
    rw [emitPattern_collection]
    dsimp only
    simp only [patNeed, joinCommaToks_map, List.length_append, List.length_cons, List.length_nil]
    omega

private def collRestTailToks : Option String → List Tok
  | none => []
  | some nm => [.comma, .ellipsis, .ident nm]

private theorem parsePatternFuel_emitPattern_aux :
    ∀ (sz : Nat) (p : Pattern), sizeOf p ≤ sz →
      ∀ (env : List (Option String)) (fuel : Nat) (rest : List Tok),
        wfPattern p = true →
        patNeed p ≤ fuel →
        rest.head? ≠ some .lparen →
        rest.head? ≠ some .lbracket →
        parsePatternFuel fuel env (emitPattern env p ++ rest) = .ok (p, rest) := by
  intro sz
  induction sz with
  | zero =>
    intro p hsz; cases p <;> simp at hsz
  | succ k ih =>
    intro p hsz env fuel rest hwf hfuel hlp hlb
    have hlistTail : ∀ (close : Tok) (hcloseNotPat : isPatStartTok close = false)
        (hcloseNotComma : close ≠ .comma)
        (ps : List Pattern) (r : List Tok) (f' : Nat),
        (∀ q ∈ ps, sizeOf q ≤ k ∧ wfPattern q = true) →
        patNeed.patNeedList ps + 1 ≤ f' →
        parsePatternListTailFuel f' env close
          ((ps.flatMap fun q => .comma :: emitPattern env q) ++ close :: r) = .ok (ps, r) := by
      intro close hcloseNotPat hcloseNotComma ps r f'
      induction ps generalizing f' with
      | nil =>
        intro _ hf'
        cases f' with
        | zero => omega
        | succ f'' =>
          simp only [List.flatMap_nil, List.nil_append]
          unfold parsePatternListTailFuel
          cases close with
          | comma => exact False.elim (hcloseNotComma rfl)
          | _ => simp
      | cons q qs ihqs =>
        intro hsub hf'
        cases f' with
        | zero => omega
        | succ f'' =>
          have hq := hsub q (by simp)
          have hqs : ∀ x ∈ qs, sizeOf x ≤ k ∧ wfPattern x = true := fun x hx => hsub x (by simp [hx])
          have hqparse := ih q hq.1 env f''
            ((qs.flatMap fun z => .comma :: emitPattern env z) ++ close :: r)
            hq.2 (by simp [patNeed.patNeedList] at hf'; omega)
            (by cases qs with
                | nil => intro heq; simp at heq; subst heq; cases hcloseNotPat
                | cons _ _ => simp)
            (by cases qs with
                | nil => intro heq; simp at heq; subst heq; cases hcloseNotPat
                | cons _ _ => simp)
          have hqsparse := ihqs f'' hqs (by simp [patNeed.patNeedList] at hf'; omega)
          simp only [List.flatMap_cons, List.cons_append, List.append_assoc,
            parsePatternListTailFuel, bind, Except.bind, pure, Except.pure, hqparse, hqsparse]
    have hcommaFlat : ∀ (ps : List Pattern),
        emitCommaSep (emitPattern env) ps =
          match ps with
          | [] => []
          | q :: qs => emitPattern env q ++ qs.flatMap (fun z => .comma :: emitPattern env z) := by
      intro ps
      induction ps with
      | nil => rfl
      | cons q qs ihq =>
        cases qs with
        | nil => simp [emitCommaSep]
        | cons q2 qs2 =>
          simp only [emitCommaSep, ihq, List.flatMap_cons, List.cons_append, List.append_assoc,
            List.nil_append]
    have hlistFull : ∀ (close : Tok) (hcloseNotPat : isPatStartTok close = false)
        (hcloseNotComma : close ≠ .comma)
        (ps : List Pattern) (r : List Tok) (f' : Nat),
        (∀ q ∈ ps, sizeOf q ≤ k ∧ wfPattern q = true) →
        patNeed.patNeedList ps + 1 ≤ f' →
        parsePatternListFuel f' env close
          (emitCommaSep (emitPattern env) ps ++ close :: r) = .ok (ps, r) := by
      intro close hcloseNotPat hcloseNotComma ps r f' hsub hf'
      cases f' with
      | zero => omega
      | succ f'' =>
        cases ps with
        | nil => simp [emitCommaSep, parsePatternListFuel]
        | cons q qs =>
          have hq := hsub q (by simp)
          have hqs : ∀ x ∈ qs, sizeOf x ≤ k ∧ wfPattern x = true := fun x hx => hsub x (by simp [hx])
          obtain ⟨t0, ts0, ht0, hpat0, _⟩ := emitPattern_head env q
          have htne : t0 ≠ close := by intro heq; subst heq; rw [hcloseNotPat] at hpat0; cases hpat0
          have hqparse := ih q hq.1 env f''
            ((qs.flatMap fun z => .comma :: emitPattern env z) ++ close :: r)
            hq.2 (by simp [patNeed.patNeedList] at hf'; omega)
            (by cases qs with
                | nil => intro heq; simp at heq; subst heq; cases hcloseNotPat
                | cons _ _ => simp)
            (by cases qs with
                | nil => intro heq; simp at heq; subst heq; cases hcloseNotPat
                | cons _ _ => simp)
          have htail := hlistTail close hcloseNotPat hcloseNotComma qs r f'' hqs
            (by simp [patNeed.patNeedList] at hf'; omega)
          rw [hcommaFlat (q :: qs), List.append_assoc]
          unfold parsePatternListFuel
          rw [ht0, List.cons_append]
          simp only [beq_false_of_ne htne, Bool.false_eq_true, ↓reduceIte]
          rw [← List.cons_append, ← ht0]
          simp only [hqparse, htail, bind, Except.bind, pure, Except.pure]
    have hcollTail : ∀ (close : Tok) (hcloseNotPat : isPatStartTok close = false)
        (hcloseNotComma : close ≠ .comma)
        (ps : List Pattern) (rest? : Option String) (r : List Tok) (f' : Nat),
        (∀ q ∈ ps, sizeOf q ≤ k ∧ wfPattern q = true) →
        patNeed.patNeedList ps + 1 ≤ f' →
        parseCollTailFuel f' env close
          ((ps.flatMap fun q => .comma :: emitPattern env q) ++
           collRestTailToks rest? ++ close :: r) = .ok (ps, rest?, r) := by
      intro close hcloseNotPat hcloseNotComma ps rest? r f'
      induction ps generalizing f' with
      | nil =>
        intro _ hf'
        cases f' with
        | zero => omega
        | succ f'' =>
          cases rest? with
          | none =>
            simp only [List.flatMap_nil, collRestTailToks, List.nil_append]
            unfold parseCollTailFuel
            cases close with
            | comma => exact False.elim (hcloseNotComma rfl)
            | _ => simp
          | some nm =>
            simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.cons_append,
              parseCollTailFuel, beq_self_eq_true, ↓reduceIte]
      | cons q qs ihqs =>
        intro hsub hf'
        cases f' with
        | zero => omega
        | succ f'' =>
          have hq := hsub q (by simp)
          have hqs : ∀ x ∈ qs, sizeOf x ≤ k ∧ wfPattern x = true := fun x hx => hsub x (by simp [hx])
          obtain ⟨t0, ts0, ht0, hpat0, _⟩ := emitPattern_head env q
          have htnotEll : t0 ≠ .ellipsis := by intro heq; subst heq; cases hpat0
          have hremHead : ∀ (t : Tok),
              ((qs.flatMap fun z => .comma :: emitPattern env z) ++
               collRestTailToks rest? ++ close :: r).head? = some t → t ≠ .lparen ∧ t ≠ .lbracket := by
            intro t ht
            cases qs with
            | nil =>
              cases rest? with
              | none =>
                simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.head?_cons,
                  Option.some.injEq] at ht
                subst ht
                exact ⟨(fun h => by subst h; cases hcloseNotPat), (fun h => by subst h; cases hcloseNotPat)⟩
              | some _ =>
                simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.cons_append,
                  List.head?_cons, Option.some.injEq] at ht
                subst ht; exact ⟨by decide, by decide⟩
            | cons _ _ =>
              simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.some.injEq] at ht
              subst ht; exact ⟨by decide, by decide⟩
          have hqparse := ih q hq.1 env f''
            ((qs.flatMap fun z => .comma :: emitPattern env z) ++ collRestTailToks rest? ++ close :: r)
            hq.2 (by simp [patNeed.patNeedList] at hf'; omega)
            (fun heq => (hremHead .lparen heq).1 rfl)
            (fun heq => (hremHead .lbracket heq).2 rfl)
          have hqsparse := ihqs f'' hqs (by simp [patNeed.patNeedList] at hf'; omega)
          simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at hqparse ⊢
          have hstep : parseCollTailFuel (f'' + 1) env close
              (.comma :: (emitPattern env q ++
                (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                  (collRestTailToks rest? ++ close :: r)))) =
              (do
                let (p', rem1) ← parsePatternFuel f'' env (emitPattern env q ++
                  (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                    (collRestTailToks rest? ++ close :: r)))
                let (ps', r'?, rem2) ← parseCollTailFuel f'' env close rem1
                pure (p' :: ps', r'?, rem2)) := by
            rw [ht0, List.cons_append]
            cases t0 with
            | ellipsis => exact False.elim (htnotEll rfl)
            | _ => rfl
          rw [hstep, hqparse]
          simp only [List.append_assoc] at hqsparse
          simp only [hqsparse, bind, Except.bind, pure, Except.pure]
    have hcollBody : ∀ (close : Tok) (hcloseNotPat : isPatStartTok close = false)
        (hcloseNotComma : close ≠ .comma) (hcloseNotEll : close ≠ .ellipsis)
        (elems : List Pattern) (rest? : Option String) (r : List Tok) (f' : Nat),
        (∀ q ∈ elems, sizeOf q ≤ k ∧ wfPattern q = true) →
        patNeed.patNeedList elems + 1 ≤ f' →
        parseCollBodyFuel f' env close
          (emitCommaSep (emitPattern env) elems ++
           (match rest? with | none => [] | some nm => (if elems.isEmpty then [] else [.comma]) ++ [.ellipsis, .ident nm]) ++
           close :: r) = .ok (elems, rest?, r) := by
      intro close hcloseNotPat hcloseNotComma hcloseNotEll elems rest? r f' hsub hf'
      cases f' with
      | zero => omega
      | succ f'' =>
        cases elems with
        | nil =>
          cases rest? with
          | none =>
            simp only [emitCommaSep, List.nil_append]
            unfold parseCollBodyFuel
            cases close with
            | ellipsis => exact False.elim (hcloseNotEll rfl)
            | _ => simp
          | some nm =>
            simp only [emitCommaSep, List.isEmpty_nil, ↓reduceIte, List.nil_append,
              List.cons_append, parseCollBodyFuel, beq_self_eq_true]
        | cons q qs =>
          have hq := hsub q (by simp)
          have hqs : ∀ x ∈ qs, sizeOf x ≤ k ∧ wfPattern x = true := fun x hx => hsub x (by simp [hx])
          obtain ⟨t0, ts0, ht0, hpat0, _⟩ := emitPattern_head env q
          have htne : t0 ≠ close := by intro heq; subst heq; rw [hcloseNotPat] at hpat0; cases hpat0
          have htnotEll : t0 ≠ .ellipsis := by intro heq; subst heq; cases hpat0
          have hremHead : ∀ (t : Tok),
              ((qs.flatMap fun z => .comma :: emitPattern env z) ++
               collRestTailToks rest? ++ close :: r).head? = some t → t ≠ .lparen ∧ t ≠ .lbracket := by
            intro t ht
            cases qs with
            | nil =>
              cases rest? with
              | none =>
                simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.head?_cons,
                  Option.some.injEq] at ht
                subst ht
                exact ⟨(fun h => by subst h; cases hcloseNotPat), (fun h => by subst h; cases hcloseNotPat)⟩
              | some _ =>
                simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.cons_append,
                  List.head?_cons, Option.some.injEq] at ht
                subst ht; exact ⟨by decide, by decide⟩
            | cons _ _ =>
              simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.some.injEq] at ht
              subst ht; exact ⟨by decide, by decide⟩
          have hqparse := ih q hq.1 env f''
            ((qs.flatMap fun z => .comma :: emitPattern env z) ++ collRestTailToks rest? ++ close :: r)
            hq.2 (by simp [patNeed.patNeedList] at hf'; omega)
            (fun heq => (hremHead .lparen heq).1 rfl)
            (fun heq => (hremHead .lbracket heq).2 rfl)
          have htail := hcollTail close hcloseNotPat hcloseNotComma qs rest? r f'' hqs
            (by simp [patNeed.patNeedList] at hf'; omega)
          have hstep : parseCollBodyFuel (f'' + 1) env close
              (emitPattern env q ++
                (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                  (collRestTailToks rest? ++ close :: r))) =
              (do
                let (p', rem1) ← parsePatternFuel f'' env (emitPattern env q ++
                  (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                    (collRestTailToks rest? ++ close :: r)))
                let (ps', r'?, rem2) ← parseCollTailFuel f'' env close rem1
                pure (p' :: ps', r'?, rem2)) := by
            rw [ht0, List.cons_append]
            cases t0 with
            | ellipsis => exact False.elim (htnotEll rfl)
            | _ =>
              unfold parseCollBodyFuel
              simp only [beq_false_of_ne htne, Bool.false_eq_true, ↓reduceIte]
          have htarget :
              (emitCommaSep (emitPattern env) (q :: qs) ++
                (match rest? with | none => [] | some nm => (if (q :: qs).isEmpty then [] else [.comma]) ++ [.ellipsis, .ident nm]) ++
                close :: r) =
              emitPattern env q ++
                (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                  (collRestTailToks rest? ++ close :: r)) := by
            rw [hcommaFlat (q :: qs)]
            cases rest? <;> simp [collRestTailToks, List.append_assoc]
          simp only [List.append_assoc] at hqparse htail
          calc parseCollBodyFuel (f'' + 1) env close _
              = parseCollBodyFuel (f'' + 1) env close
                  (emitPattern env q ++
                    (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                      (collRestTailToks rest? ++ close :: r))) := by rw [htarget]
            _ = _ := by rw [hstep, hqparse]; simp only [htail, bind, Except.bind, pure, Except.pure]
    cases fuel with
    | zero => cases p <;> simp [patNeed] at hfuel
    | succ f =>
      cases p with
      | bvar index =>
        rw [emitPattern_bvar]
        cases hget : env[index]? with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some nm =>
            dsimp only
            by_cases hcond : (isCanonIdent nm && env.findIdx? (· == some nm) == some index) = true
            · simp only [hcond, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              simp [parsePatternFuel, hcond.2]
            · simp only [hcond]; rfl
      | fvar name =>
        rw [emitPattern_fvar]
        simp only [List.cons_append, List.nil_append]
        cases rest with
        | nil => rfl
        | cons t ts =>
          have hne : t ≠ .lbracket := by intro heq; subst heq; exact hlb rfl
          cases t <;> first | exact False.elim (hne rfl) | rfl
      | apply label args =>
        simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true] at hwf
        have hsub : ∀ q ∈ args, sizeOf q ≤ k ∧ wfPattern q = true := fun q hq =>
          ⟨by have := List.sizeOf_lt_of_mem hq; simp only [Pattern.apply.sizeOf_spec] at hsz; omega,
           hwf q hq⟩
        rw [emitPattern_apply]
        dsimp only
        by_cases heval : label = Pattern.evalHead
        · subst heval
          simp only [beq_self_eq_true, ↓reduceIte]
          cases args with
          | nil =>
            cases f with
            | zero => simp [patNeed] at hfuel
            | succ f' => simp [joinCommaToks, parsePatternFuel, parsePatternListFuel, bind, Except.bind, pure, Except.pure]
          | cons a1 rest1 =>
            by_cases hf1 : ∃ nm, a1 = .fvar nm
            · rcases hf1 with ⟨nm, rfl⟩
              have hsubTail : ∀ q ∈ rest1, sizeOf q ≤ k ∧ wfPattern q = true :=
                fun q hq => hsub q (by simp [hq])
              have hlt := hlistFull .rbracket rfl (by decide) rest1 rest f hsubTail
                (by simp [patNeed, patNeed.patNeedList] at hfuel; omega)
              simp only [List.map_cons, joinCommaToks_map, List.cons_append, List.nil_append, List.append_assoc]
              split <;> simp [parsePatternFuel, hlt, bind, Except.bind, pure, Except.pure]
            · have hnotFvar : ∀ nm, a1 ≠ .fvar nm := fun nm heq => hf1 ⟨nm, heq⟩
              cases rest1 with
              | cons a2 rest2 =>
                cases rest2 with
                | nil =>
                  have hb := ih a1 (hsub a1 (by simp)).1 env f (.comma :: emitPattern env a2 ++ .rparen :: rest)
                    (hsub a1 (by simp)).2 (by simp [patNeed, patNeed.patNeedList] at hfuel; omega)
                    (by simp) (by simp)
                  have ha := ih a2 (hsub a2 (by simp)).1 env f (.rparen :: rest)
                    (hsub a2 (by simp)).2 (by simp [patNeed, patNeed.patNeedList] at hfuel; omega)
                    (by simp) (by simp)
                  cases a1 with
                  | fvar nm => exact False.elim (hnotFvar nm rfl)
                  | _ =>
                    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc] at hb ⊢
                    simp only [parsePatternFuel, hb, ha, bind, Except.bind, pure, Except.pure]
                | cons a3 rest3 =>
                  have hlt := hlistFull .rparen rfl (by decide) (a1 :: a2 :: a3 :: rest3) rest f hsub
                    (by simp [patNeed] at hfuel; omega)
                  cases a1 with
                  | fvar nm => exact False.elim (hnotFvar nm rfl)
                  | _ =>
                    simp only [joinCommaToks_map, List.cons_append, List.nil_append, List.append_assoc]
                    simp only [parsePatternFuel, hlt, bind, Except.bind, pure, Except.pure]
              | nil =>
                have hlt := hlistFull .rparen rfl (by decide) [a1] rest f hsub
                  (by simp [patNeed] at hfuel; omega)
                cases a1 with
                | fvar nm => exact False.elim (hnotFvar nm rfl)
                | _ =>
                  simp only [joinCommaToks_map, List.cons_append, List.nil_append, List.append_assoc]
                  simp only [parsePatternFuel, hlt, bind, Except.bind, pure, Except.pure]
        · have hbeq : (label == Pattern.evalHead) = false := beq_false_of_ne heval
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          cases args with
          | nil =>
            simp only [List.singleton_append]
            cases rest with
            | nil => rfl
            | cons t ts =>
              have hne : t ≠ .lparen := by intro heq; subst heq; exact hlp rfl
              cases t <;> first | exact False.elim (hne rfl) | rfl
          | cons a as =>
            have hlt := hlistFull .rparen rfl (by decide) (a :: as) rest f hsub
              (by simp [patNeed] at hfuel; omega)
            simp only [joinCommaToks_map, List.cons_append, List.nil_append, List.append_assoc]
            simp only [parsePatternFuel, hlt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              bind, Except.bind, pure, Except.pure]
      | lambda binder? body =>
        simp only [wfPattern, Bool.and_eq_true] at hwf
        have hb := ih body (by simp only [Pattern.lambda.sizeOf_spec] at hsz; omega)
          (binder? :: env) f rest hwf.2 (by simp [patNeed] at hfuel; omega) hlp hlb
        rw [emitPattern_lambda]
        cases binder? <;> simp [parsePatternFuel, hb, bind, Except.bind, pure, Except.pure]
      | multiLambda count binders body =>
        simp only [wfPattern, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwf
        rw [emitPattern_multiLambda]
        cases binders with
        | nil =>
          dsimp only
          by_cases hc0 : count = 0
          · subst hc0
            have hb := ih body (by simp only [Pattern.multiLambda.sizeOf_spec] at hsz; omega)
              env f rest hwf.2 (by simp [patNeed] at hfuel; omega) hlp hlb
            simp [parsePatternFuel, hb, bind, Except.bind, pure, Except.pure]
          · have hbeq : (count == 0) = false := beq_false_of_ne hc0
            have hb := ih body (by simp only [Pattern.multiLambda.sizeOf_spec] at hsz; omega)
              (List.replicate count none ++ env) f rest hwf.2
              (by simp [patNeed] at hfuel; omega) hlp hlb
            simp [hbeq, parsePatternFuel, hb, bind, Except.bind, pure, Except.pure]
        | cons b bs =>
          have hlen : (b :: bs).length = count := by
            rcases hwf.1.1 with hnil | hl
            · simp at hnil
            · exact hl
          have hbs := parseCommaSep_emitCommaSep parseIdentTok (fun nm => [Tok.ident nm])
            (· == .rbracket) (b :: bs) (.rbracket :: .dot :: (emitPattern ((b :: bs).reverse.map some ++ env) body ++ rest))
            (by decide)
            (fun nm _ => ⟨.ident nm, [], rfl, rfl⟩)
            (fun t ht => by simp at ht; subst ht; rfl)
            (fun _ _ _ _ => rfl)
          have hb := ih body (by simp only [Pattern.multiLambda.sizeOf_spec] at hsz; omega)
            ((b :: bs).reverse.map some ++ env) f rest hwf.2
            (by simp [patNeed] at hfuel; omega) hlp hlb
          dsimp only
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          have hfirst : ∃ ts', emitCommaSep (fun b => [Tok.ident b]) (b :: bs) ++
              (.rbracket :: .dot :: (emitPattern ((b :: bs).reverse.map some ++ env) body ++ rest)) =
              .ident b :: ts' := by
            cases bs <;> simp [emitCommaSep]
          obtain ⟨ts', hts'⟩ := hfirst
          have hstep : parsePatternFuel (f + 1) env
              (.caret :: .lbracket ::
                (emitCommaSep (fun b => [Tok.ident b]) (b :: bs) ++
                  (.rbracket :: .dot :: (emitPattern ((b :: bs).reverse.map some ++ env) body ++ rest)))) =
              (do
                let (bs', rem1) ← parseCommaSep parseIdentTok (· == .rbracket)
                  (emitCommaSep (fun b => [Tok.ident b]) (b :: bs) ++
                    (.rbracket :: .dot :: (emitPattern ((b :: bs).reverse.map some ++ env) body ++ rest)))
                if bs'.isEmpty then .error "empty binder list in multi-lambda"
                else
                  match rem1 with
                  | .rbracket :: .dot :: rem2 => do
                      let (body', rem3) ← parsePatternFuel f (bs'.reverse.map some ++ env) rem2
                      pure (.multiLambda bs'.length bs' body', rem3)
                  | _ => .error "expected '].' after multi-lambda binders") := by
            rw [hts']; rfl
          rw [hstep, hbs]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hb, hlen,
            bind, Except.bind, pure, Except.pure]
      | subst body repl =>
        simp only [wfPattern, Bool.and_eq_true] at hwf
        have hr := ih repl (by simp only [Pattern.subst.sizeOf_spec] at hsz; omega)
          env f (.substSlash :: .rbracket :: emitPattern (none :: env) body ++ rest)
          hwf.2 (by simp [patNeed] at hfuel; omega) (by simp) (by simp)
        have hb := ih body (by simp only [Pattern.subst.sizeOf_spec] at hsz; omega)
          (none :: env) f rest hwf.1 (by simp [patNeed] at hfuel; omega) hlp hlb
        obtain ⟨t0, ts0, ht0, hpat0, _⟩ := emitPattern_head env repl
        have htnotRb : t0 ≠ .rbracket := by intro heq; subst heq; cases hpat0
        have htnotEll : t0 ≠ .ellipsis := by intro heq; subst heq; cases hpat0
        rw [emitPattern_subst]
        simp only [List.cons_append, List.nil_append, List.append_assoc] at hr ⊢
        have hstep : parsePatternFuel (f + 1) env
            (.lbracket :: (emitPattern env repl ++ (.substSlash :: .rbracket :: (emitPattern (none :: env) body ++ rest)))) =
            (do
              let (first, rem1) ← parsePatternFuel f env
                (emitPattern env repl ++ (.substSlash :: .rbracket :: (emitPattern (none :: env) body ++ rest)))
              match rem1 with
              | .substSlash :: .rbracket :: rem2 => do
                  let (body', rem3) ← parsePatternFuel f (none :: env) rem2
                  pure (.subst body' first, rem3)
              | _ => do
                  let (more, rest'?, rem2) ← parseCollTailFuel f env .rbracket rem1
                  pure (.collection .vec (first :: more) rest'?, rem2)) := by
          rw [ht0, List.cons_append]
          cases t0 with
          | rbracket => exact False.elim (htnotRb rfl)
          | ellipsis => exact False.elim (htnotEll rfl)
          | _ => rfl
        rw [hstep, hr]
        simp only [hb, bind, Except.bind, pure, Except.pure]
      | collection kind elems rest? =>
        simp only [wfPattern, wfPatternList_eq_all, Bool.and_eq_true, List.all_eq_true] at hwf
        have hsub : ∀ q ∈ elems, sizeOf q ≤ k ∧ wfPattern q = true := fun q hq =>
          ⟨by have := List.sizeOf_lt_of_mem hq; simp only [Pattern.collection.sizeOf_spec] at hsz; omega,
           hwf.1 q hq⟩
        rw [emitPattern_collection]
        dsimp only
        cases kind with
        | hashBag =>
          have hb := hcollBody .rbrace rfl (by decide) (by decide) elems rest? rest f hsub
            (by simp [patNeed] at hfuel; omega)
          simp only [joinCommaToks_map, List.cons_append, List.nil_append, List.append_assoc] at hb ⊢
          simp only [parsePatternFuel, hb, bind, Except.bind, pure, Except.pure]
        | hashSet =>
          have hb := hcollBody .rbrace rfl (by decide) (by decide) elems rest? rest f hsub
            (by simp [patNeed] at hfuel; omega)
          simp only [joinCommaToks_map, List.cons_append, List.nil_append, List.append_assoc] at hb ⊢
          simp only [parsePatternFuel, hb, bind, Except.bind, pure, Except.pure]
        | vec =>
          cases elems with
          | nil =>
            cases rest? with
            | none => simp [joinCommaToks, parsePatternFuel]
            | some nm => simp [joinCommaToks, parsePatternFuel]
          | cons q qs =>
            have hq := hsub q (by simp)
            have hqs : ∀ x ∈ qs, sizeOf x ≤ k ∧ wfPattern x = true := fun x hx => hsub x (by simp [hx])
            obtain ⟨t0, ts0, ht0, hpat0, _⟩ := emitPattern_head env q
            have htnotRb : t0 ≠ .rbracket := by intro heq; subst heq; cases hpat0
            have htnotEll : t0 ≠ .ellipsis := by intro heq; subst heq; cases hpat0
            have hremHead : ∀ (t : Tok),
                ((qs.flatMap fun z => .comma :: emitPattern env z) ++
                 collRestTailToks rest? ++ .rbracket :: rest).head? = some t →
                t ≠ .lparen ∧ t ≠ .lbracket ∧ t ≠ .substSlash := by
              intro t ht
              cases qs with
              | nil =>
                cases rest? with
                | none =>
                  simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.head?_cons,
                    Option.some.injEq] at ht
                  subst ht; exact ⟨by decide, by decide, by decide⟩
                | some _ =>
                  simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.cons_append,
                    List.head?_cons, Option.some.injEq] at ht
                  subst ht; exact ⟨by decide, by decide, by decide⟩
              | cons _ _ =>
                simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.some.injEq] at ht
                subst ht; exact ⟨by decide, by decide, by decide⟩
            have hqparse := ih q hq.1 env f
              ((qs.flatMap fun z => .comma :: emitPattern env z) ++ collRestTailToks rest? ++ .rbracket :: rest)
              hq.2 (by simp [patNeed, patNeed.patNeedList] at hfuel; omega)
              (fun heq => (hremHead .lparen heq).1 rfl)
              (fun heq => (hremHead .lbracket heq).2.1 rfl)
            have htail := hcollTail .rbracket rfl (by decide) qs rest? rest f hqs
              (by simp [patNeed, patNeed.patNeedList] at hfuel; omega)
            have hvecTarget :
                ([Tok.lbracket] ++ joinCommaToks (List.map (emitPattern env) (q :: qs)) ++
                  (match rest? with | none => [] | some r => (if (q :: qs).isEmpty then [] else [Tok.comma]) ++ [Tok.ellipsis, Tok.ident r]) ++
                  [Tok.rbracket]) ++ rest =
                Tok.lbracket :: (emitPattern env q ++
                  (qs.flatMap (fun z => Tok.comma :: emitPattern env z) ++
                    (collRestTailToks rest? ++ Tok.rbracket :: rest))) := by
              rw [joinCommaToks_map, hcommaFlat (q :: qs)]
              cases rest? <;> simp [collRestTailToks, List.append_assoc]
            simp only [List.append_assoc] at hqparse htail
            have hstep : parsePatternFuel (f + 1) env
                (.lbracket :: (emitPattern env q ++
                  (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                    (collRestTailToks rest? ++ .rbracket :: rest)))) =
                (do
                  let (first, rem1) ← parsePatternFuel f env
                    (emitPattern env q ++
                      (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                        (collRestTailToks rest? ++ .rbracket :: rest)))
                  match rem1 with
                  | .substSlash :: .rbracket :: rem2 => do
                      let (body', rem3) ← parsePatternFuel f (none :: env) rem2
                      pure (.subst body' first, rem3)
                  | _ => do
                      let (more, rest'?, rem2) ← parseCollTailFuel f env .rbracket rem1
                      pure (.collection .vec (first :: more) rest'?, rem2)) := by
              rw [ht0, List.cons_append]
              cases t0 with
              | rbracket => exact False.elim (htnotRb rfl)
              | ellipsis => exact False.elim (htnotEll rfl)
              | _ => rfl
            calc parsePatternFuel (f + 1) env _
                = parsePatternFuel (f + 1) env
                    (.lbracket :: (emitPattern env q ++
                      (qs.flatMap (fun z => .comma :: emitPattern env z) ++
                        (collRestTailToks rest? ++ .rbracket :: rest)))) := by rw [hvecTarget]
              _ = _ := by
                rw [hstep, hqparse]
                simp only [bind, Except.bind]
                cases qs with
                | nil =>
                  cases rest? with
                  | none =>
                    simp only [List.flatMap_nil, collRestTailToks, List.nil_append] at htail ⊢
                    simp [htail, pure, Except.pure]
                  | some nm =>
                    simp only [List.flatMap_nil, collRestTailToks, List.nil_append, List.cons_append] at htail ⊢
                    simp [htail, pure, Except.pure]
                | cons z zs =>
                  simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at htail ⊢
                  simp [htail, pure, Except.pure]

theorem parsePatternTop_emitPattern (env : List (Option String)) (p : Pattern) (rest : List Tok)
    (hwf : wfPattern p = true)
    (hlp : rest.head? ≠ some .lparen)
    (hlb : rest.head? ≠ some .lbracket) :
    parsePatternTop env (emitPattern env p ++ rest) = .ok (p, rest) := by
  unfold parsePatternTop
  apply parsePatternFuel_emitPattern_aux (sizeOf p) p (Nat.le_refl _) env _ rest hwf _ hlp hlb
  have h1 := patNeed_le_emitPattern env p
  simp only [List.length_append]; omega

private theorem parsePatternFuel_caret_lbracket_split (f : Nat) (env : List (Option String))
    (r2 : List Tok) :
    (∃ r4, r2 = .rbracket :: .dot :: r4 ∧
      parsePatternFuel (f + 1) env (.caret :: .lbracket :: r2) =
        do let (body, rem) ← parsePatternFuel f env r4; pure (.multiLambda 0 [] body, rem)) ∨
    (∃ n r5, r2 = .nat n :: .rbracket :: .dot :: r5 ∧
      parsePatternFuel (f + 1) env (.caret :: .lbracket :: r2) =
        do let (body, rem) ← parsePatternFuel f (List.replicate n none ++ env) r5; pure (.multiLambda n [] body, rem)) ∨
    (parsePatternFuel (f + 1) env (.caret :: .lbracket :: r2) =
      do let (bs, rem1) ← parseCommaSep parseIdentTok (· == .rbracket) r2
         if bs.isEmpty then .error "empty binder list in multi-lambda"
         else match rem1 with
              | .rbracket :: .dot :: rem2 => do
                  let (body, rem3) ← parsePatternFuel f (bs.reverse.map some ++ env) rem2
                  pure (.multiLambda bs.length bs body, rem3)
              | _ => .error "expected '].' after multi-lambda binders") := by
  cases r2 with
  | nil => exact Or.inr (Or.inr rfl)
  | cons t3 r3 =>
    cases t3 with
    | rbracket =>
      cases r3 with
      | nil => exact Or.inr (Or.inr rfl)
      | cons t4 r4 =>
        cases t4 with
        | dot => exact Or.inl ⟨r4, rfl, rfl⟩
        | _ => exact Or.inr (Or.inr rfl)
    | nat n =>
      cases r3 with
      | nil => exact Or.inr (Or.inr rfl)
      | cons t4 r4 =>
        cases t4 with
        | rbracket =>
          cases r4 with
          | nil => exact Or.inr (Or.inr rfl)
          | cons t5 r5 =>
            cases t5 with
            | dot => exact Or.inr (Or.inl ⟨n, r5, rfl, rfl⟩)
            | _ => exact Or.inr (Or.inr rfl)
        | _ => exact Or.inr (Or.inr rfl)
    | _ => exact Or.inr (Or.inr rfl)

private theorem parsePatternFuel_lbracket_split (f : Nat) (env : List (Option String))
    (rest : List Tok) :
    (∃ r2, rest = .rbracket :: r2 ∧
      parsePatternFuel (f + 1) env (.lbracket :: rest) = .ok (.collection .vec [] none, r2)) ∨
    (∃ rnm r4, rest = .ellipsis :: .ident rnm :: .rbracket :: r4 ∧
      parsePatternFuel (f + 1) env (.lbracket :: rest) = .ok (.collection .vec [] (some rnm), r4)) ∨
    (parsePatternFuel (f + 1) env (.lbracket :: rest) =
      do let (first, rem1) ← parsePatternFuel f env rest
         match rem1 with
         | .substSlash :: .rbracket :: rem2 => do
             let (body, rem3) ← parsePatternFuel f (none :: env) rem2
             pure (.subst body first, rem3)
         | _ => do
             let (more, rest?, rem2) ← parseCollTailFuel f env .rbracket rem1
             pure (.collection .vec (first :: more) rest?, rem2)) := by
  cases rest with
  | nil => exact Or.inr (Or.inr rfl)
  | cons t2 r2 =>
    cases t2 with
    | rbracket => exact Or.inl ⟨r2, rfl, rfl⟩
    | ellipsis =>
      cases r2 with
      | nil => exact Or.inr (Or.inr rfl)
      | cons t3 r3 =>
        cases t3 with
        | ident rnm =>
          cases r3 with
          | nil => exact Or.inr (Or.inr rfl)
          | cons t4 r4 =>
            cases t4 with
            | rbracket => exact Or.inr (Or.inl ⟨rnm, r4, rfl, rfl⟩)
            | _ => exact Or.inr (Or.inr rfl)
        | _ => exact Or.inr (Or.inr rfl)
    | _ => exact Or.inr (Or.inr rfl)

private theorem parseCollBodyFuel_split (f : Nat) (env : List (Option String)) (close : Tok)
    (ts : List Tok) :
    (∃ rnm t r, ts = .ellipsis :: .ident rnm :: t :: r ∧
      parseCollBodyFuel (f + 1) env close ts =
        if t == close then .ok ([], some rnm, r) else .error "expected closing delimiter after collection rest") ∨
    (∃ t rest, ts = t :: rest ∧
      parseCollBodyFuel (f + 1) env close ts =
        if t == close then .ok ([], none, rest)
        else do
          let (p, rem1) ← parsePatternFuel f env (t :: rest)
          let (ps, rest?, rem2) ← parseCollTailFuel f env close rem1
          pure (p :: ps, rest?, rem2)) ∨
    (ts = [] ∧ parseCollBodyFuel (f + 1) env close ts = .error "unexpected end of collection") := by
  cases ts with
  | nil => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | cons t rest =>
    cases t with
    | ellipsis =>
      cases rest with
      | nil => exact Or.inr (Or.inl ⟨.ellipsis, [], rfl, rfl⟩)
      | cons t2 r2 =>
        cases t2 with
        | ident rnm =>
          cases r2 with
          | nil => exact Or.inr (Or.inl ⟨.ellipsis, [.ident rnm], rfl, rfl⟩)
          | cons t3 r3 => exact Or.inl ⟨rnm, t3, r3, rfl, rfl⟩
        | _ => exact Or.inr (Or.inl ⟨.ellipsis, _ :: r2, rfl, rfl⟩)
    | _ => exact Or.inr (Or.inl ⟨_, rest, rfl, rfl⟩)

private theorem parseCollTailFuel_split (f : Nat) (env : List (Option String)) (close : Tok)
    (ts : List Tok) :
    (∃ rnm t r, ts = .comma :: .ellipsis :: .ident rnm :: t :: r ∧
      parseCollTailFuel (f + 1) env close ts =
        if t == close then .ok ([], some rnm, r) else .error "expected closing delimiter after collection rest") ∨
    (∃ rest, ts = .comma :: rest ∧
      parseCollTailFuel (f + 1) env close ts =
        do let (p, rem1) ← parsePatternFuel f env rest
           let (ps, rest?, rem2) ← parseCollTailFuel f env close rem1
           pure (p :: ps, rest?, rem2)) ∨
    (∃ t rest, ts = t :: rest ∧
      parseCollTailFuel (f + 1) env close ts =
        if t == close then .ok ([], none, rest) else .error "expected ',' or closing delimiter in collection") ∨
    (ts = [] ∧ parseCollTailFuel (f + 1) env close ts = .error "unexpected end of collection") := by
  cases ts with
  | nil => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | cons t rest =>
    cases t with
    | comma =>
      cases rest with
      | nil => exact Or.inr (Or.inl ⟨[], rfl, rfl⟩)
      | cons t2 r2 =>
        cases t2 with
        | ellipsis =>
          cases r2 with
          | nil => exact Or.inr (Or.inl ⟨[.ellipsis], rfl, rfl⟩)
          | cons t3 r3 =>
            cases t3 with
            | ident rnm =>
              cases r3 with
              | nil => exact Or.inr (Or.inl ⟨[.ellipsis, .ident rnm], rfl, rfl⟩)
              | cons t4 r4 => exact Or.inl ⟨rnm, t4, r4, rfl, rfl⟩
            | _ => exact Or.inr (Or.inl ⟨.ellipsis :: _ :: r3, rfl, rfl⟩)
        | _ => exact Or.inr (Or.inl ⟨_ :: r2, rfl, rfl⟩)
    | _ => exact Or.inr (Or.inr (Or.inl ⟨_, rest, rfl, rfl⟩))

private theorem parsePattern_valid_aux :
    ∀ (fuel : Nat),
      (∀ env ts p rem, ValidToks ts → parsePatternFuel fuel env ts = .ok (p, rem) →
        wfPattern p = true ∧ ValidToks rem) ∧
      (∀ env close ts ps rem, ValidToks ts → parsePatternListFuel fuel env close ts = .ok (ps, rem) →
        (∀ p ∈ ps, wfPattern p = true) ∧ ValidToks rem) ∧
      (∀ env close ts ps rem, ValidToks ts → parsePatternListTailFuel fuel env close ts = .ok (ps, rem) →
        (∀ p ∈ ps, wfPattern p = true) ∧ ValidToks rem) ∧
      (∀ env close ts elems rest? rem, ValidToks ts → parseCollBodyFuel fuel env close ts = .ok (elems, rest?, rem) →
        (∀ p ∈ elems, wfPattern p = true) ∧
        (match rest? with | none => true | some r => isCanonIdent r) = true ∧ ValidToks rem) ∧
      (∀ env close ts elems rest? rem, ValidToks ts → parseCollTailFuel fuel env close ts = .ok (elems, rest?, rem) →
        (∀ p ∈ elems, wfPattern p = true) ∧
        (match rest? with | none => true | some r => isCanonIdent r) = true ∧ ValidToks rem) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ h; simp [parsePatternFuel] at h
    · intro _ _ _ _ _ _ h; simp [parsePatternListFuel] at h
    · intro _ _ _ _ _ _ h; simp [parsePatternListTailFuel] at h
    · intro _ _ _ _ _ _ _ h; simp [parseCollBodyFuel] at h
    · intro _ _ _ _ _ _ _ h; simp [parseCollTailFuel] at h
  | succ f ih =>
    obtain ⟨ihP, ihPL, ihPLT, ihCB, ihCT⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro env ts p rem hv h
      cases ts with
      | nil => simp [parsePatternFuel] at h
      | cons t rest =>
        cases t with
        | bvar n => cases h; exact ⟨rfl, validToks_tail hv⟩
        | ident name =>
          simp only [parsePatternFuel] at h
          cases hm : env.findIdx? (· == some name) with
          | none => simp [hm] at h
          | some idx => simp [hm] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, validToks_tail hv⟩
        | qmark =>
          cases rest with
          | nil => simp [parsePatternFuel] at h
          | cons t2 r2 =>
            cases t2 with
            | ident k =>
              cases r2 with
              | nil => simp [parsePatternFuel] at h
              | cons t3 r3 =>
                cases t3 with
                | lbracket =>
                  simp only [parsePatternFuel] at h
                  cases hl : parsePatternListFuel f env .rbracket r3 with
                  | error e => simp [hl, bind, Except.bind] at h
                  | ok q =>
                    simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have ⟨hargs, hvr⟩ := ihPL env .rbracket r3 q.1 q.2 (validToks_tail (validToks_tail (validToks_tail hv))) hl
                    refine ⟨?_, hvr⟩
                    simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true]
                    intro x hx; simp only [List.mem_cons] at hx
                    rcases hx with rfl | hm
                    · rfl
                    · exact hargs x hm
                | _ => simp [parsePatternFuel] at h
            | str s =>
              cases r2 with
              | nil =>
                cases h; exact ⟨rfl, validToks_tail (validToks_tail hv)⟩
              | cons t3 r3 =>
                cases t3 with
                | lbracket =>
                  simp only [parsePatternFuel] at h
                  cases hl : parsePatternListFuel f env .rbracket r3 with
                  | error e => simp [hl, bind, Except.bind] at h
                  | ok q =>
                    simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have ⟨hargs, hvr⟩ := ihPL env .rbracket r3 q.1 q.2 (validToks_tail (validToks_tail (validToks_tail hv))) hl
                    refine ⟨?_, hvr⟩
                    simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true]
                    intro x hx; simp only [List.mem_cons] at hx
                    rcases hx with rfl | hm
                    · rfl
                    · exact hargs x hm
                | _ =>
                  cases h; exact ⟨rfl, validToks_tail (validToks_tail hv)⟩
            | _ => simp [parsePatternFuel] at h
        | lparen =>
          cases rest with
          | nil => simp [parsePatternFuel] at h
          | cons t2 r2 =>
            cases t2 with
            | ident nm =>
              by_cases hsub : nm = "subst"
              · subst hsub
                simp only [parsePatternFuel] at h
                cases h1 : parsePatternFuel f env r2 with
                | error e => simp [h1, bind, Except.bind] at h
                | ok q1 =>
                  simp only [h1, bind, Except.bind] at h
                  have ⟨hw1, hv1⟩ := ihP env r2 q1.1 q1.2 (validToks_tail (validToks_tail hv)) h1
                  cases hq1 : q1.2 with
                  | nil => simp [hq1] at h
                  | cons t3 r3 =>
                    simp only [hq1] at h
                    cases t3 with
                    | comma =>
                      cases h2 : parsePatternFuel f env r3 with
                      | error e => simp [h2] at h
                      | ok q2 =>
                        simp only [h2] at h
                        have ⟨hw2, hv2⟩ := ihP env r3 q2.1 q2.2 (validToks_tail (hq1 ▸ hv1)) h2
                        cases hq2 : q2.2 with
                        | nil => simp [hq2] at h
                        | cons t4 r4 =>
                          simp only [hq2] at h
                          cases t4 with
                          | rparen =>
                            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            exact ⟨by simp [wfPattern, wfPatternList_eq_all, hw1, hw2], validToks_tail (hq2 ▸ hv2)⟩
                          | _ => cases h
                    | _ => cases h
              · have hne : parsePatternFuel (f + 1) env (.lparen :: .ident nm :: r2) = .error "expected pattern" := by
                  unfold parsePatternFuel; simp [hsub]
                rw [hne] at h; cases h
            | _ => simp [parsePatternFuel] at h
        | dollarEval =>
          cases rest with
          | nil => simp [parsePatternFuel] at h
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              simp only [parsePatternFuel] at h
              cases hl : parsePatternListFuel f env .rparen r2 with
              | error e => simp [hl, bind, Except.bind] at h
              | ok q =>
                simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ⟨hargs, hvr⟩ := ihPL env .rparen r2 q.1 q.2 (validToks_tail (validToks_tail hv)) hl
                refine ⟨?_, hvr⟩
                simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true]
                exact hargs
            | _ => simp [parsePatternFuel] at h
        | str label =>
          cases rest with
          | nil => cases h; exact ⟨by simp [wfPattern, wfPattern.wfPatternList], validToks_tail hv⟩
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              simp only [parsePatternFuel] at h
              cases hl : parsePatternListFuel f env .rparen r2 with
              | error e => simp [hl, bind, Except.bind] at h
              | ok q =>
                simp only [hl, bind, Except.bind] at h
                split at h
                · cases h
                · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ⟨hargs, hvr⟩ := ihPL env .rparen r2 q.1 q.2 (validToks_tail (validToks_tail hv)) hl
                  refine ⟨?_, hvr⟩
                  simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true]
                  exact hargs
            | _ => cases h; exact ⟨by simp [wfPattern, wfPattern.wfPatternList], validToks_tail hv⟩
        | caret =>
          cases rest with
          | nil => simp [parsePatternFuel] at h
          | cons t2 r2 =>
            cases t2 with
            | dot =>
              simp only [parsePatternFuel] at h
              cases hb : parsePatternFuel f (none :: env) r2 with
              | error e => simp [hb, bind, Except.bind] at h
              | ok q =>
                simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ⟨hwb, hvb⟩ := ihP (none :: env) r2 q.1 q.2 (validToks_tail (validToks_tail hv)) hb
                exact ⟨by simp [wfPattern, hwb], hvb⟩
            | ident b =>
              cases r2 with
              | nil => simp [parsePatternFuel] at h
              | cons t3 r3 =>
                cases t3 with
                | dot =>
                  simp only [parsePatternFuel] at h
                  cases hb : parsePatternFuel f (some b :: env) r3 with
                  | error e => simp [hb, bind, Except.bind] at h
                  | ok q =>
                    simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hbvalid : isCanonIdent b = true := validToks_head (validToks_tail hv)
                    have ⟨hwb, hvb⟩ := ihP (some b :: env) r3 q.1 q.2 (validToks_tail (validToks_tail (validToks_tail hv))) hb
                    exact ⟨by simp [wfPattern, hbvalid, hwb], hvb⟩
                | _ => simp [parsePatternFuel] at h
            | lbracket =>
              rcases parsePatternFuel_caret_lbracket_split f env r2 with
                ⟨r4, rfl, hsp⟩ | ⟨n, r5, rfl, hsp⟩ | hsp
              · rw [hsp] at h
                cases hb : parsePatternFuel f env r4 with
                | error e => simp [hb, bind, Except.bind] at h
                | ok q =>
                  simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ⟨hwb, hvb⟩ := ihP env r4 q.1 q.2 (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))) hb
                  exact ⟨by simp [wfPattern, hwb], hvb⟩
              · rw [hsp] at h
                cases hb : parsePatternFuel f (List.replicate n none ++ env) r5 with
                | error e => simp [hb, bind, Except.bind] at h
                | ok q =>
                  simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ⟨hwb, hvb⟩ := ihP _ r5 q.1 q.2
                    (validToks_tail (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv))))) hb
                  exact ⟨by simp [wfPattern, hwb], hvb⟩
              · rw [hsp] at h
                cases hcs : parseCommaSep parseIdentTok (· == .rbracket) r2 with
                | error e => simp [hcs, bind, Except.bind] at h
                | ok q1 =>
                  simp only [hcs, bind, Except.bind] at h
                  have ⟨hbs, hv1⟩ := parseCommaSep_valid (fun ts x r hv' hi => parseIdentTok_valid hv' hi)
                    (validToks_tail (validToks_tail hv)) hcs
                  split at h
                  · cases h
                  · cases hq1 : q1.2 with
                    | nil => simp [hq1] at h
                    | cons u1 ru1 =>
                      simp only [hq1] at h
                      cases u1 with
                      | rbracket =>
                        cases ru1 with
                        | nil => cases h
                        | cons u2 ru2 =>
                          cases u2 with
                          | dot =>
                            simp only [List.map_reverse] at h
                            cases hb : parsePatternFuel f ((q1.1.map some).reverse ++ env) ru2 with
                            | error e => simp [hb] at h
                            | ok q2 =>
                              simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl⟩
                              have ⟨hwb, hvb'⟩ := ihP _ ru2 q2.1 q2.2 (validToks_tail (validToks_tail (hq1 ▸ hv1))) hb
                              refine ⟨?_, hvb'⟩
                              simp only [wfPattern, Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true,
                                or_true, true_and, List.all_eq_true]
                              exact ⟨hbs, hwb⟩
                          | _ => cases h
                      | _ => cases h
            | _ => simp [parsePatternFuel] at h
        | lbrace =>
          simp only [parsePatternFuel] at h
          cases hc : parseCollBodyFuel f env .rbrace rest with
          | error e => simp [hc, bind, Except.bind] at h
          | ok q =>
            simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨he, hr?, hvr⟩ := ihCB env .rbrace rest q.1 q.2.1 q.2.2 (validToks_tail hv) hc
            refine ⟨?_, hvr⟩
            simp only [wfPattern, wfPatternList_eq_all, Bool.and_eq_true, List.all_eq_true]
            exact ⟨he, hr?⟩
        | hashLbrace =>
          simp only [parsePatternFuel] at h
          cases hc : parseCollBodyFuel f env .rbrace rest with
          | error e => simp [hc, bind, Except.bind] at h
          | ok q =>
            simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨he, hr?, hvr⟩ := ihCB env .rbrace rest q.1 q.2.1 q.2.2 (validToks_tail hv) hc
            refine ⟨?_, hvr⟩
            simp only [wfPattern, wfPatternList_eq_all, Bool.and_eq_true, List.all_eq_true]
            exact ⟨he, hr?⟩
        | lbracket =>
          rcases parsePatternFuel_lbracket_split f env rest with
            ⟨r2, rfl, hsp⟩ | ⟨rnm, r4, rfl, hsp⟩ | hsp
          · rw [hsp] at h; cases h
            exact ⟨by simp [wfPattern, wfPattern.wfPatternList], validToks_tail (validToks_tail hv)⟩
          · rw [hsp] at h; cases h
            have hrnm : isCanonIdent rnm = true := validToks_head (validToks_tail (validToks_tail hv))
            exact ⟨by simp [wfPattern, wfPattern.wfPatternList, hrnm],
                   validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
          · rw [hsp] at h
            cases h1 : parsePatternFuel f env rest with
            | error e => simp [h1, bind, Except.bind] at h
            | ok q1 =>
              simp only [h1, bind, Except.bind] at h
              have ⟨hw1, hv1⟩ := ihP env rest q1.1 q1.2 (validToks_tail hv) h1
              have htailCase : ∀ (r_ts : List Tok), ValidToks r_ts →
                  (do
                    let (more, rest?, rem2) ← parseCollTailFuel f env .rbracket r_ts
                    pure (Pattern.collection CollType.vec (q1.1 :: more) rest?, rem2)) = .ok (p, rem) →
                  wfPattern p = true ∧ ValidToks rem := by
                intro r_ts hvr h''
                cases hct : parseCollTailFuel f env .rbracket r_ts with
                | error e => simp [hct, bind, Except.bind] at h''
                | ok q2 =>
                  simp only [hct, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h''
                  rcases h'' with ⟨rfl, rfl⟩
                  have ⟨hm, hr?, hv2⟩ := ihCT env .rbracket r_ts q2.1 q2.2.1 q2.2.2 hvr hct
                  refine ⟨?_, hv2⟩
                  simp only [wfPattern, wfPatternList_eq_all, Bool.and_eq_true, List.all_eq_true]
                  exact ⟨fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hxm; exact hw1; exact hm x hxm, hr?⟩
              split at h
              · rename_i rem2 hq1
                cases hb : parsePatternFuel f (none :: env) rem2 with
                | error e => simp [hb] at h
                | ok q2 =>
                  simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ⟨hwb, hvb'⟩ := ihP (none :: env) rem2 q2.1 q2.2
                    (validToks_tail (validToks_tail (hq1 ▸ hv1))) hb
                  exact ⟨by simp [wfPattern, hwb, hw1], hvb'⟩
              · exact htailCase q1.2 hv1 h
        | _ => simp [parsePatternFuel] at h
    · intro env close ts ps rem hv h
      unfold parsePatternListFuel at h
      cases ts with
      | nil => cases h
      | cons t rest =>
        dsimp only at h
        split at h
        · cases h; exact ⟨fun _ hp => (by cases hp), validToks_tail hv⟩
        · cases h1 : parsePatternFuel f env (t :: rest) with
          | error e => simp [h1, bind, Except.bind] at h
          | ok q1 =>
            simp only [h1, bind, Except.bind] at h
            have ⟨hw1, hv1⟩ := ihP env (t :: rest) q1.1 q1.2 hv h1
            cases h2 : parsePatternListTailFuel f env close q1.2 with
            | error e => simp [h2] at h
            | ok q2 =>
              simp only [h2, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hw2, hv2⟩ := ihPLT env close q1.2 q2.1 q2.2 hv1 h2
              exact ⟨fun p hp => by
                simp only [List.mem_cons] at hp; rcases hp with rfl | hm; exact hw1; exact hw2 p hm, hv2⟩
    · intro env close ts ps rem hv h
      unfold parsePatternListTailFuel at h
      cases ts with
      | nil => cases h
      | cons t rest =>
        cases t with
        | comma =>
          cases h1 : parsePatternFuel f env rest with
          | error e => simp [h1, bind, Except.bind] at h
          | ok q1 =>
            simp only [h1, bind, Except.bind] at h
            have ⟨hw1, hv1⟩ := ihP env rest q1.1 q1.2 (validToks_tail hv) h1
            cases h2 : parsePatternListTailFuel f env close q1.2 with
            | error e => simp [h2] at h
            | ok q2 =>
              simp only [h2, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hw2, hv2⟩ := ihPLT env close q1.2 q2.1 q2.2 hv1 h2
              exact ⟨fun p hp => by
                simp only [List.mem_cons] at hp; rcases hp with rfl | hm; exact hw1; exact hw2 p hm, hv2⟩
        | _ =>
          dsimp only at h
          split at h
          · cases h; exact ⟨fun _ hp => (by cases hp), validToks_tail hv⟩
          · cases h
    · intro env close ts elems rest? rem hv h
      rcases parseCollBodyFuel_split f env close ts with
        ⟨rnm, t3, r3, rfl, hsp⟩ | ⟨t, rest, rfl, hsp⟩ | ⟨rfl, hsp⟩
      · rw [hsp] at h
        split at h
        · cases h
          have hrnm : isCanonIdent rnm = true := validToks_head (validToks_tail hv)
          exact ⟨fun _ hp => (by cases hp), hrnm, validToks_tail (validToks_tail (validToks_tail hv))⟩
        · cases h
      · rw [hsp] at h
        split at h
        · cases h; exact ⟨fun _ hp => (by cases hp), rfl, validToks_tail hv⟩
        · cases h1 : parsePatternFuel f env (t :: rest) with
          | error e => simp [h1, bind, Except.bind] at h
          | ok q1 =>
            simp only [h1, bind, Except.bind] at h
            have ⟨hw1, hv1⟩ := ihP env (t :: rest) q1.1 q1.2 hv h1
            cases h2 : parseCollTailFuel f env close q1.2 with
            | error e => simp [h2] at h
            | ok q2 =>
              simp only [h2, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have ⟨hw2, hr2, hv2⟩ := ihCT env close q1.2 q2.1 q2.2.1 q2.2.2 hv1 h2
              exact ⟨fun p hp => by
                simp only [List.mem_cons] at hp; rcases hp with rfl | hm; exact hw1; exact hw2 p hm,
                hr2, hv2⟩
      · rw [hsp] at h; cases h
    · intro env close ts elems rest? rem hv h
      rcases parseCollTailFuel_split f env close ts with
        ⟨rnm, t4, r4, rfl, hsp⟩ | ⟨rest, rfl, hsp⟩ | ⟨t, rest, rfl, hsp⟩ | ⟨rfl, hsp⟩
      · rw [hsp] at h
        split at h
        · cases h
          have hrnm : isCanonIdent rnm = true := validToks_head (validToks_tail (validToks_tail hv))
          exact ⟨fun _ hp => (by cases hp), hrnm,
            validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
        · cases h
      · rw [hsp] at h
        cases h1 : parsePatternFuel f env rest with
        | error e => simp [h1, bind, Except.bind] at h
        | ok q1 =>
          simp only [h1, bind, Except.bind] at h
          have ⟨hw1, hv1⟩ := ihP env rest q1.1 q1.2 (validToks_tail hv) h1
          cases h2 : parseCollTailFuel f env close q1.2 with
          | error e => simp [h2] at h
          | ok q2 =>
            simp only [h2, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have ⟨hw2, hr2, hv2⟩ := ihCT env close q1.2 q2.1 q2.2.1 q2.2.2 hv1 h2
            exact ⟨fun p hp => by
              simp only [List.mem_cons] at hp; rcases hp with rfl | hm; exact hw1; exact hw2 p hm,
              hr2, hv2⟩
      · rw [hsp] at h
        split at h
        · cases h; exact ⟨fun _ hp => (by cases hp), rfl, validToks_tail hv⟩
        · cases h
      · rw [hsp] at h; cases h

theorem parsePatternTop_valid {env : List (Option String)} {ts rem : List Tok} {p : Pattern}
    (hv : ValidToks ts) (h : parsePatternTop env ts = .ok (p, rem)) :
    wfPattern p = true ∧ ValidToks rem :=
  (parsePattern_valid_aux (3 * ts.length + 2)).1 env ts p rem hv h

/-! ### 6D. Syntax Items, Term Parameters, Declarations, Premises, Rules & Full Module Round-Trip -/

def isSyntaxItemStart : Tok → Bool
  | .str _ | .ident _ | .starVar | .starSep | .starZip | .starMap | .starOpt => true
  | _ => false

private theorem emitSyntaxOp_head (op : SyntaxPatternOp) :
    ∃ t ts, emitSyntaxOp op = t :: ts ∧ isSyntaxItemStart t = true ∧ t ≠ .lparen := by
  cases op with
  | var _ => exact ⟨.starVar, _, rfl, rfl, by decide⟩
  | sep _ _ src? => cases src? <;> exact ⟨.starSep, _, rfl, rfl, by decide⟩
  | zip _ _ => exact ⟨.starZip, _, rfl, rfl, by decide⟩
  | map _ _ _ => exact ⟨.starMap, _, rfl, rfl, by decide⟩
  | opt _ => exact ⟨.starOpt, _, rfl, rfl, by decide⟩

private theorem emitSyntaxItem_head (item : SyntaxItem) :
    ∃ t ts, emitSyntaxItem item = t :: ts ∧ isSyntaxItemStart t = true ∧ t ≠ .lparen := by
  cases item with
  | terminal s => exact ⟨.str s, [], rfl, rfl, fun h => by cases h⟩
  | nonTerminal n => exact ⟨.ident n, [], rfl, rfl, fun h => by cases h⟩
  | separator _ => exact ⟨.ident "sep", _, rfl, rfl, fun h => by cases h⟩
  | delimiter _ _ => exact ⟨.ident "delim", _, rfl, rfl, fun h => by cases h⟩
  | op op => exact emitSyntaxOp_head op

mutual
  private def syntaxOpNeed : SyntaxPatternOp → Nat
    | .var _ => 1
    | .sep _ _ none => 1
    | .sep _ _ (some src) => syntaxOpNeed src + 1
    | .zip _ _ => 1
    | .map src _ body => max (syntaxOpNeed src) (syntaxItemsNeed body) + 1
    | .opt inner => syntaxItemsNeed inner + 1

  private def syntaxItemNeed : SyntaxItem → Nat
    | .op op => syntaxOpNeed op + 1
    | _ => 1

  private def syntaxItemsNeed : List SyntaxItem → Nat
    | [] => 1
    | i :: is => max (syntaxItemNeed i) (syntaxItemsNeed is) + 1
end

private theorem syntaxNeed_le_emit :
    ∀ n,
      (∀ op, sizeOf op ≤ n → syntaxOpNeed op + 1 ≤ 2 * (emitSyntaxOp op).length) ∧
      (∀ item, sizeOf item ≤ n →
        syntaxItemNeed item ≤ 2 * (emitSyntaxItem item).length ∧ 1 ≤ (emitSyntaxItem item).length) ∧
      (∀ items, sizeOf items ≤ n → syntaxItemsNeed items ≤ 2 * (emitSyntaxItems items).length + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro op h; cases op <;> simp at h
    · intro item h; cases item <;> simp at h
    · intro items h; cases items with
      | nil => simp [syntaxItemsNeed, emitSyntaxItems]
      | cons _ _ => simp at h
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro op hsz
      cases op with
      | var _ => simp [syntaxOpNeed, emitSyntaxOp]
      | sep _ _ src? =>
        cases src? with
        | none => simp [syntaxOpNeed, emitSyntaxOp]
        | some src =>
          have h1 := ih.1 src (by simp at hsz; omega)
          simp only [syntaxOpNeed, emitSyntaxOp, List.length_append, List.length_cons, List.length_nil]
          omega
      | zip _ _ => simp [syntaxOpNeed, emitSyntaxOp]
      | map src params body =>
        have h1 := ih.1 src (by simp at hsz; omega)
        have h2 := ih.2.2 body (by simp at hsz; omega)
        simp only [syntaxOpNeed, emitSyntaxOp, List.length_append, List.length_cons, List.length_nil]
        omega
      | opt inner =>
        have h1 := ih.2.2 inner (by simp at hsz; omega)
        simp only [syntaxOpNeed, emitSyntaxOp, List.length_append, List.length_cons, List.length_nil]
        omega
    · intro item hsz
      cases item with
      | terminal _ => simp [syntaxItemNeed, emitSyntaxItem]
      | nonTerminal _ => simp [syntaxItemNeed, emitSyntaxItem]
      | separator _ => simp [syntaxItemNeed, emitSyntaxItem]
      | delimiter _ _ => simp [syntaxItemNeed, emitSyntaxItem]
      | op op =>
        have h1 := ih.1 op (by simp at hsz; omega)
        have ⟨_, _, hhead, _, _⟩ := emitSyntaxOp_head op
        simp only [syntaxItemNeed, emitSyntaxItem]
        constructor
        · omega
        · rw [hhead]; simp
    · intro items hsz
      cases items with
      | nil => simp [syntaxItemsNeed, emitSyntaxItems]
      | cons i is =>
        have ⟨hi1, hi2⟩ := ih.2.1 i (by simp at hsz; omega)
        have his := ih.2.2 is (by simp at hsz; omega)
        simp only [syntaxItemsNeed, emitSyntaxItems, List.length_append]
        omega

private theorem parseSyntax_emitSyntax_aux :
    ∀ n,
      (∀ op, sizeOf op ≤ n → ∀ fuel rest,
        wfSyntaxOp op = true → syntaxOpNeed op ≤ fuel →
        parseSyntaxOpFuel fuel (emitSyntaxOp op ++ rest) = .ok (op, rest)) ∧
      (∀ item, sizeOf item ≤ n → ∀ fuel rest,
        wfSyntaxItem item = true → syntaxItemNeed item ≤ fuel →
        rest.head? ≠ some .lparen →
        parseSyntaxItemFuel fuel (emitSyntaxItem item ++ rest) = .ok (item, rest)) ∧
      (∀ items, sizeOf items ≤ n → ∀ fuel stop rest,
        wfSyntaxItems items = true → syntaxItemsNeed items ≤ fuel →
        isSyntaxItemStart stop = false → stop ≠ .lparen →
        parseSyntaxItemsFuel fuel stop (emitSyntaxItems items ++ stop :: rest) = .ok (items, stop :: rest)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro op h; cases op <;> simp at h
    · intro item h; cases item <;> simp at h
    · intro items h; cases items with
      | nil =>
        intro fuel stop rest _ hf _ _
        cases fuel with
        | zero => simp [syntaxItemsNeed] at hf
        | succ f => simp [emitSyntaxItems, parseSyntaxItemsFuel]
      | cons _ _ => simp at h
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro op hsz fuel rest hwf hf
      cases fuel with
      | zero =>
          cases op with
          | sep _ _ src? => cases src? <;> simp [syntaxOpNeed] at hf
          | _ => simp [syntaxOpNeed] at hf
      | succ f =>
        cases op with
        | var nm => rfl
        | sep coll s src? =>
          cases src? with
          | none => rfl
          | some src =>
            have hsrc := ih.1 src (by simp at hsz; omega) f (.rparen :: rest) hwf
              (by simp [syntaxOpNeed] at hf; omega)
            simp only [emitSyntaxOp, List.cons_append, List.nil_append, List.append_assoc,
              parseSyntaxOpFuel, hsrc, bind, Except.bind, pure, Except.pure]
        | zip l r => rfl
        | map src params body =>
          simp only [wfSyntaxOp, Bool.and_eq_true, List.all_eq_true] at hwf
          have hsrc := ih.1 src (by simp at hsz; omega) f
            (.comma :: .pipe :: emitCommaSep (fun p => [.ident p]) params ++
             .pipe :: .comma :: .lbracket :: emitSyntaxItems body ++ [.rbracket, .rparen] ++ rest)
            hwf.1.1 (by simp [syntaxOpNeed] at hf; omega)
          have hps : parseCommaSep parseIdentTok (· == .pipe)
              (emitCommaSep (fun p => [.ident p]) params ++
                (.pipe :: .comma :: .lbracket :: emitSyntaxItems body ++ [.rbracket, .rparen] ++ rest)) =
              .ok (params, .pipe :: .comma :: .lbracket :: emitSyntaxItems body ++ [.rbracket, .rparen] ++ rest) := by
            apply parseCommaSep_emitCommaSep parseIdentTok (fun p => [.ident p]) (· == .pipe) params _
              (by decide)
            · intro x _; exact ⟨.ident x, [], rfl, rfl⟩
            · intro t ht; simp at ht; subst ht; rfl
            · intro x _ r _; rfl
          have hbody := ih.2.2 body (by simp at hsz; omega) f .rbracket (.rparen :: rest)
            hwf.2 (by simp [syntaxOpNeed] at hf; omega) rfl (by decide)
          simp only [emitSyntaxOp, List.cons_append, List.nil_append, List.append_assoc] at hsrc hps hbody ⊢
          simp only [parseSyntaxOpFuel, hsrc, hps, hbody, bind, Except.bind, pure, Except.pure]
        | opt inner =>
          have hinner := ih.2.2 inner (by simp at hsz; omega) f .rbracket (.rparen :: rest)
            hwf (by simp [syntaxOpNeed] at hf; omega) rfl (by decide)
          simp only [emitSyntaxOp, List.cons_append, List.nil_append, List.append_assoc] at hinner ⊢
          simp only [parseSyntaxOpFuel, hinner, bind, Except.bind, pure, Except.pure]
    · intro item hsz fuel rest hwf hf hlp
      cases fuel with
      | zero => cases item <;> simp [syntaxItemNeed] at hf
      | succ f =>
        cases item with
        | terminal s => rfl
        | nonTerminal nm =>
          simp only [emitSyntaxItem, List.singleton_append]
          cases rest with
          | nil => rfl
          | cons t ts =>
            have hne : t ≠ .lparen := by intro heq; subst heq; exact hlp rfl
            cases t <;> first | exact False.elim (hne rfl) | rfl
        | separator s => rfl
        | delimiter l r => rfl
        | op op =>
          have hop := ih.1 op (by simp at hsz; omega) f rest hwf
            (by simp [syntaxItemNeed] at hf; omega)
          obtain ⟨t0, ts0, ht0, _, _⟩ := emitSyntaxOp_head op
          have hnotStr : ∀ s, t0 ≠ .str s := by
            cases op with
            | var _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
            | sep _ _ src? => cases src? <;> (simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h)
            | zip _ _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
            | map _ _ _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
            | opt _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
          have hnotIdent : ∀ s, t0 ≠ .ident s := by
            cases op with
            | var _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
            | sep _ _ src? => cases src? <;> (simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h)
            | zip _ _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
            | map _ _ _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
            | opt _ => simp [emitSyntaxOp] at ht0; cases ht0.1; intro _ h; cases h
          have hstep : parseSyntaxItemFuel (f + 1) (emitSyntaxOp op ++ rest) =
              (do let (op', rem) ← parseSyntaxOpFuel f (emitSyntaxOp op ++ rest); pure (.op op', rem)) := by
            rw [ht0, List.cons_append]
            cases t0 with
            | str s => exact False.elim (hnotStr s rfl)
            | ident s => exact False.elim (hnotIdent s rfl)
            | _ => rfl
          simp only [emitSyntaxItem]
          rw [hstep, hop]; rfl
    · intro items hsz fuel stop rest hwf hf hstopNot hstopLp
      cases fuel with
      | zero => cases items <;> simp [syntaxItemsNeed] at hf
      | succ f =>
        cases items with
        | nil => simp [emitSyntaxItems, parseSyntaxItemsFuel]
        | cons i is =>
          simp only [wfSyntaxItems, Bool.and_eq_true] at hwf
          obtain ⟨t0, ts0, ht0, hstart0, _⟩ := emitSyntaxItem_head i
          have htne : t0 ≠ stop := by intro heq; subst heq; rw [hstopNot] at hstart0; cases hstart0
          have hremLp : (emitSyntaxItems is ++ stop :: rest).head? ≠ some .lparen := by
            cases is with
            | nil => intro heq; simp [emitSyntaxItems] at heq; exact hstopLp heq
            | cons j js =>
              obtain ⟨tj, tsj, htj, _, hjl⟩ := emitSyntaxItem_head j
              simp only [emitSyntaxItems, htj, List.cons_append, List.append_assoc, List.head?_cons]
              exact fun heq => hjl (Option.some.inj heq)
          have hi := ih.2.1 i (by simp at hsz; omega) f (emitSyntaxItems is ++ stop :: rest)
            hwf.1 (by simp [syntaxItemsNeed] at hf; omega) hremLp
          have his := ih.2.2 is (by simp at hsz; omega) f stop rest
            hwf.2 (by simp [syntaxItemsNeed] at hf; omega) hstopNot hstopLp
          simp only [emitSyntaxItems, List.append_assoc]
          unfold parseSyntaxItemsFuel
          rw [ht0, List.cons_append]
          simp only [beq_false_of_ne htne, Bool.false_eq_true, ↓reduceIte]
          rw [← List.cons_append, ← ht0]
          simp only [hi, his, bind, Except.bind, pure, Except.pure]

theorem parseSyntaxItemsTop_emitSyntaxItems (stop : Tok) (items : List SyntaxItem) (rest : List Tok)
    (hwf : wfSyntaxItems items = true)
    (hstopNot : isSyntaxItemStart stop = false) (hstopLp : stop ≠ .lparen) :
    parseSyntaxItemsTop stop (emitSyntaxItems items ++ stop :: rest) = .ok (items, stop :: rest) := by
  unfold parseSyntaxItemsTop
  apply (parseSyntax_emitSyntax_aux (sizeOf items)).2.2 items (Nat.le_refl _) _ stop rest hwf _ hstopNot hstopLp
  have h1 := (syntaxNeed_le_emit (sizeOf items)).2.2 items (Nat.le_refl _)
  simp only [List.length_append, List.length_cons]; omega

private theorem parseSyntaxItemFuel_other (f : Nat) (t : Tok) (rest : List Tok)
    (h1 : ∀ s, t ≠ .str s) (h2 : ∀ s, t ≠ .ident s) :
    parseSyntaxItemFuel (f + 1) (t :: rest) =
      (do let (op, rem) ← parseSyntaxOpFuel f (t :: rest); pure (.op op, rem)) := by
  cases t with
  | str s => exact False.elim (h1 s rfl)
  | ident s => exact False.elim (h2 s rfl)
  | _ => rfl

private theorem parseSyntax_valid_aux :
    ∀ fuel,
      (∀ ts op rem, ValidToks ts → parseSyntaxOpFuel fuel ts = .ok (op, rem) →
        wfSyntaxOp op = true ∧ ValidToks rem) ∧
      (∀ ts item rem, ValidToks ts → parseSyntaxItemFuel fuel ts = .ok (item, rem) →
        wfSyntaxItem item = true ∧ ValidToks rem) ∧
      (∀ stop ts items rem, ValidToks ts → parseSyntaxItemsFuel fuel stop ts = .ok (items, rem) →
        wfSyntaxItems items = true ∧ ValidToks rem) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | succ f ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ts op rem hv h
      cases ts with
      | nil => simp [parseSyntaxOpFuel] at h
      | cons t1 r1 =>
        cases t1 with
        | starVar =>
          cases r1 with
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              cases r2 with
              | cons t3 r3 =>
                cases t3 with
                | ident nm =>
                  cases r3 with
                  | cons t4 r4 =>
                    cases t4 with
                    | rparen =>
                      cases h
                      exact ⟨validToks_head (validToks_tail (validToks_tail hv)),
                        validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
                    | _ => simp [parseSyntaxOpFuel] at h
                  | nil => simp [parseSyntaxOpFuel] at h
                | _ => simp [parseSyntaxOpFuel] at h
              | nil => simp [parseSyntaxOpFuel] at h
            | _ => simp [parseSyntaxOpFuel] at h
          | nil => simp [parseSyntaxOpFuel] at h
        | starSep =>
          cases r1 with
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              cases r2 with
              | cons t3 r3 =>
                cases t3 with
                | str coll =>
                  cases r3 with
                  | cons t4 r4 =>
                    cases t4 with
                    | comma =>
                      cases r4 with
                      | cons t5 r5 =>
                        cases t5 with
                        | str s =>
                          cases r5 with
                          | cons t6 r6 =>
                            cases t6 with
                            | rparen =>
                              cases h
                              exact ⟨rfl, validToks_tail (validToks_tail (validToks_tail
                                (validToks_tail (validToks_tail (validToks_tail hv)))))⟩
                            | comma =>
                              simp only [parseSyntaxOpFuel] at h
                              cases hs : parseSyntaxOpFuel f r6 with
                              | error e => simp [hs, bind, Except.bind] at h
                              | ok q =>
                                simp only [hs, bind, Except.bind] at h
                                have ⟨hws, hvs⟩ := ih.1 r6 q.1 q.2
                                  (validToks_tail (validToks_tail (validToks_tail
                                    (validToks_tail (validToks_tail (validToks_tail hv)))))) hs
                                cases hq : q.2 with
                                | nil => simp [hq] at h
                                | cons u ru =>
                                  simp only [hq] at h
                                  cases u with
                                  | rparen =>
                                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨rfl, rfl⟩
                                    exact ⟨hws, validToks_tail (hq ▸ hvs)⟩
                                  | _ => cases h
                            | _ => simp [parseSyntaxOpFuel] at h
                          | nil => simp [parseSyntaxOpFuel] at h
                        | _ => simp [parseSyntaxOpFuel] at h
                      | nil => simp [parseSyntaxOpFuel] at h
                    | _ => simp [parseSyntaxOpFuel] at h
                  | nil => simp [parseSyntaxOpFuel] at h
                | _ => simp [parseSyntaxOpFuel] at h
              | nil => simp [parseSyntaxOpFuel] at h
            | _ => simp [parseSyntaxOpFuel] at h
          | nil => simp [parseSyntaxOpFuel] at h
        | starZip =>
          cases r1 with
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              cases r2 with
              | cons t3 r3 =>
                cases t3 with
                | ident l =>
                  cases r3 with
                  | cons t4 r4 =>
                    cases t4 with
                    | comma =>
                      cases r4 with
                      | cons t5 r5 =>
                        cases t5 with
                        | ident r =>
                          cases r5 with
                          | cons t6 r6 =>
                            cases t6 with
                            | rparen =>
                              cases h
                              have hl : isCanonIdent l = true :=
                                validToks_head (validToks_tail (validToks_tail hv))
                              have hr : isCanonIdent r = true :=
                                validToks_head (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv))))
                              exact ⟨by simp [wfSyntaxOp, hl, hr],
                                validToks_tail (validToks_tail (validToks_tail
                                  (validToks_tail (validToks_tail (validToks_tail hv)))))⟩
                            | _ => simp [parseSyntaxOpFuel] at h
                          | nil => simp [parseSyntaxOpFuel] at h
                        | _ => simp [parseSyntaxOpFuel] at h
                      | nil => simp [parseSyntaxOpFuel] at h
                    | _ => simp [parseSyntaxOpFuel] at h
                  | nil => simp [parseSyntaxOpFuel] at h
                | _ => simp [parseSyntaxOpFuel] at h
              | nil => simp [parseSyntaxOpFuel] at h
            | _ => simp [parseSyntaxOpFuel] at h
          | nil => simp [parseSyntaxOpFuel] at h
        | starMap =>
          cases r1 with
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              simp only [parseSyntaxOpFuel] at h
              cases h1 : parseSyntaxOpFuel f r2 with
              | error e => simp [h1, bind, Except.bind] at h
              | ok q1 =>
                simp only [h1, bind, Except.bind] at h
                have ⟨hw1, hv1⟩ := ih.1 r2 q1.1 q1.2 (validToks_tail (validToks_tail hv)) h1
                cases hq1 : q1.2 with
                | nil => simp [hq1] at h
                | cons u1 ru1 =>
                  simp only [hq1] at h
                  cases u1 with
                  | comma =>
                    cases ru1 with
                    | nil => cases h
                    | cons u2 ru2 =>
                      cases u2 with
                      | pipe =>
                        cases h2 : parseCommaSep parseIdentTok (· == .pipe) ru2 with
                        | error e => simp [h2] at h
                        | ok q2 =>
                          simp only [h2] at h
                          have ⟨hps, hv2⟩ := parseCommaSep_valid
                            (fun _ _ _ hv' hi => parseIdentTok_valid hv' hi)
                            (validToks_tail (validToks_tail (hq1 ▸ hv1))) h2
                          cases hq2 : q2.2 with
                          | nil => simp [hq2] at h
                          | cons v1 rv1 =>
                            simp only [hq2] at h
                            cases v1 with
                            | pipe =>
                              cases rv1 with
                              | nil => cases h
                              | cons v2 rv2 =>
                                cases v2 with
                                | comma =>
                                  cases rv2 with
                                  | nil => cases h
                                  | cons v3 rv3 =>
                                    cases v3 with
                                    | lbracket =>
                                      cases h3 : parseSyntaxItemsFuel f .rbracket rv3 with
                                      | error e => simp [h3] at h
                                      | ok q3 =>
                                        simp only [h3] at h
                                        have ⟨hwb, hv3⟩ := ih.2.2 .rbracket rv3 q3.1 q3.2
                                          (validToks_tail (validToks_tail (validToks_tail (hq2 ▸ hv2)))) h3
                                        cases hq3 : q3.2 with
                                        | nil => simp [hq3] at h
                                        | cons w1 rw1 =>
                                          simp only [hq3] at h
                                          cases w1 with
                                          | rbracket =>
                                            cases rw1 with
                                            | nil => cases h
                                            | cons w2 rw2 =>
                                              cases w2 with
                                              | rparen =>
                                                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                                                rcases h with ⟨rfl, rfl⟩
                                                refine ⟨?_, validToks_tail (validToks_tail (hq3 ▸ hv3))⟩
                                                simp only [wfSyntaxOp, Bool.and_eq_true, List.all_eq_true]
                                                exact ⟨⟨hw1, hps⟩, hwb⟩
                                              | _ => cases h
                                          | _ => cases h
                                    | _ => cases h
                                | _ => cases h
                            | _ => cases h
                      | _ => cases h
                  | _ => cases h
            | _ => simp [parseSyntaxOpFuel] at h
          | nil => simp [parseSyntaxOpFuel] at h
        | starOpt =>
          cases r1 with
          | cons t2 r2 =>
            cases t2 with
            | lparen =>
              cases r2 with
              | cons t3 r3 =>
                cases t3 with
                | lbracket =>
                  simp only [parseSyntaxOpFuel] at h
                  cases h1 : parseSyntaxItemsFuel f .rbracket r3 with
                  | error e => simp [h1, bind, Except.bind] at h
                  | ok q1 =>
                    simp only [h1, bind, Except.bind] at h
                    have ⟨hwi, hv1⟩ := ih.2.2 .rbracket r3 q1.1 q1.2
                      (validToks_tail (validToks_tail (validToks_tail hv))) h1
                    cases hq1 : q1.2 with
                    | nil => simp [hq1] at h
                    | cons u1 ru1 =>
                      simp only [hq1] at h
                      cases u1 with
                      | rbracket =>
                        cases ru1 with
                        | nil => cases h
                        | cons u2 ru2 =>
                          cases u2 with
                          | rparen =>
                            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            exact ⟨hwi, validToks_tail (validToks_tail (hq1 ▸ hv1))⟩
                          | _ => cases h
                      | _ => cases h
                | _ => simp [parseSyntaxOpFuel] at h
              | nil => simp [parseSyntaxOpFuel] at h
            | _ => simp [parseSyntaxOpFuel] at h
          | nil => simp [parseSyntaxOpFuel] at h
        | _ => simp [parseSyntaxOpFuel] at h
    · intro ts item rem hv h
      cases ts with
      | nil =>
        simp only [parseSyntaxItemFuel] at h
        cases hop : parseSyntaxOpFuel f [] with
        | error e => simp [hop, bind, Except.bind] at h
        | ok q =>
          simp only [hop, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ih.1 [] q.1 q.2 hv hop
      | cons t rest =>
        by_cases hs : ∃ s, t = .str s
        · rcases hs with ⟨s, rfl⟩
          cases h; exact ⟨rfl, validToks_tail hv⟩
        · by_cases hi : ∃ nm, t = .ident nm
          · rcases hi with ⟨nm, rfl⟩
            have hnm : isCanonIdent nm = true := validToks_head hv
            have hvrest : ValidToks rest := validToks_tail hv
            unfold parseSyntaxItemFuel at h
            split at h
            · split at h
              · cases h; exact ⟨rfl, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
              · cases h; exact ⟨hnm, hvrest⟩
            · split at h
              · cases h
                exact ⟨rfl, validToks_tail (validToks_tail (validToks_tail
                  (validToks_tail (validToks_tail (validToks_tail hv)))))⟩
              · cases h; exact ⟨hnm, hvrest⟩
            · cases h; exact ⟨hnm, hvrest⟩
          · rw [parseSyntaxItemFuel_other f t rest (fun s heq => hs ⟨s, heq⟩) (fun nm heq => hi ⟨nm, heq⟩)] at h
            cases hop : parseSyntaxOpFuel f (t :: rest) with
            | error e => simp [hop, bind, Except.bind] at h
            | ok q =>
              simp only [hop, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ih.1 (t :: rest) q.1 q.2 hv hop
    · intro stop ts items rem hv h
      unfold parseSyntaxItemsFuel at h
      cases ts with
      | nil => cases h
      | cons t rest =>
        dsimp only at h
        split at h
        · cases h; exact ⟨rfl, hv⟩
        · cases h1 : parseSyntaxItemFuel f (t :: rest) with
          | error e => simp [h1, bind, Except.bind] at h
          | ok q1 =>
            simp only [h1, bind, Except.bind] at h
            have ⟨hw1, hv1⟩ := ih.2.1 (t :: rest) q1.1 q1.2 hv h1
            cases h2 : parseSyntaxItemsFuel f stop q1.2 with
            | error e => simp [h2] at h
            | ok q2 =>
              simp only [h2, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hw2, hv2⟩ := ih.2.2 stop q1.2 q2.1 q2.2 hv1 h2
              exact ⟨by simp [wfSyntaxItems, hw1, hw2], hv2⟩

theorem parseSyntaxItemsTop_valid {stop : Tok} {ts rem : List Tok} {items : List SyntaxItem}
    (hv : ValidToks ts) (h : parseSyntaxItemsTop stop ts = .ok (items, rem)) :
    wfSyntaxItems items = true ∧ ValidToks rem :=
  (parseSyntax_valid_aux (2 * ts.length + 1)).2.2 stop ts items rem hv h

/-! #### `TermParam`, `TypeDecl`, `GrammarRule`, `LogicRelationDecl`, `JudgmentDecl` -/

private theorem parseTermParam_emitTermParam (tp : TermParam) (rest : List Tok)
    (hlp : rest.head? ≠ some .lparen)
    (hst : rest.head? ≠ some .star)
    (har : rest.head? ≠ some .arrow) :
    parseTermParam (emitTermParam tp ++ rest) = .ok (tp, rest) := by
  cases tp with
  | simple nm ty =>
    have hty := parseTypeTop_emitType ty rest hlp hst har
    simp only [emitTermParam, List.cons_append, List.nil_append,
      parseTermParam, hty, bind, Except.bind, pure, Except.pure]
  | abstractionNamed b? nm ty =>
    have hty := parseTypeTop_emitType ty (.rbracket :: rest) (by simp) (by simp) (by simp)
    cases b? with
    | none =>
      simp only [emitTermParam, List.cons_append, List.nil_append, List.append_assoc,
        parseTermParam, hty, bind, Except.bind, pure, Except.pure]
    | some b =>
      simp only [emitTermParam, List.cons_append, List.nil_append, List.append_assoc,
        parseTermParam, hty, bind, Except.bind, pure, Except.pure]
  | multiAbstractionNamed bs nm ty =>
    have hbs : parseCommaSep parseIdentTok (· == .rbracket)
        (emitCommaSep (fun b => [.ident b]) bs ++
          (.rbracket :: .dot :: .ident nm :: .colon :: .lbracket :: emitType ty ++ [.rbracket] ++ rest)) =
        .ok (bs, .rbracket :: .dot :: .ident nm :: .colon :: .lbracket :: emitType ty ++ [.rbracket] ++ rest) := by
      apply parseCommaSep_emitCommaSep parseIdentTok (fun b => [.ident b]) (· == .rbracket) bs _
        (by decide)
      · intro b _; exact ⟨.ident b, [], rfl, rfl⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro b _ r _; rfl
    have hty := parseTypeTop_emitType ty (.rbracket :: rest) (by simp) (by simp) (by simp)
    simp only [emitTermParam, List.cons_append, List.nil_append, List.append_assoc] at hbs hty ⊢
    simp only [parseTermParam, hbs, hty, bind, Except.bind, pure, Except.pure]

private theorem parseTermParam_valid {ts rem : List Tok} {tp : TermParam}
    (hv : ValidToks ts) (h : parseTermParam ts = .ok (tp, rem)) :
    wfTermParam tp = true ∧ ValidToks rem := by
  unfold parseTermParam at h
  split at h
  · rename_i nm rest
    cases ht : parseTypeTop rest with
    | error e => simp [ht, bind, Except.bind] at h
    | ok q =>
      simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hnm : isCanonIdent nm = true := validToks_head hv
      have ⟨hwt, hvt⟩ := parseTypeTop_valid (validToks_tail (validToks_tail hv)) ht
      exact ⟨by simp [wfTermParam, hnm, hwt], hvt⟩
  · rename_i nm rest
    cases ht : parseTypeTop rest with
    | error e => simp [ht, bind, Except.bind] at h
    | ok q =>
      simp only [ht, bind, Except.bind] at h
      have hnm : isCanonIdent nm = true := validToks_head (validToks_tail hv)
      have ⟨hwt, hvt⟩ := parseTypeTop_valid
        (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))) ht
      cases hq : q.2 with
      | nil => simp [hq] at h
      | cons u ru =>
        simp only [hq] at h
        cases u with
        | rbracket =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨by simp [wfTermParam, hnm, hwt], validToks_tail (hq ▸ hvt)⟩
        | _ => cases h
  · rename_i b nm rest
    cases ht : parseTypeTop rest with
    | error e => simp [ht, bind, Except.bind] at h
    | ok q =>
      simp only [ht, bind, Except.bind] at h
      have ⟨hwt, hvt⟩ := parseTypeTop_valid
        (validToks_tail (validToks_tail (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))))) ht
      cases hq : q.2 with
      | nil => simp [hq] at h
      | cons u ru =>
        simp only [hq] at h
        cases u with
        | rbracket =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb : isCanonIdent b = true := validToks_head (validToks_tail hv)
          have hnm : isCanonIdent nm = true := validToks_head (validToks_tail (validToks_tail (validToks_tail hv)))
          exact ⟨by simp [wfTermParam, hb, hnm, hwt], validToks_tail (hq ▸ hvt)⟩
        | _ => cases h
  · rename_i rest
    cases hcs : parseCommaSep parseIdentTok (· == .rbracket) rest with
    | error e => simp [hcs, bind, Except.bind] at h
    | ok q1 =>
      simp only [hcs, bind, Except.bind] at h
      have ⟨hbs, hv1⟩ := parseCommaSep_valid (fun _ _ _ hv' hi => parseIdentTok_valid hv' hi)
        (validToks_tail (validToks_tail hv)) hcs
      cases hq1 : q1.2 with
      | nil => simp [hq1] at h
      | cons u1 ru1 =>
        simp only [hq1] at h
        cases u1 with
        | rbracket =>
          cases ru1 with
          | cons u2 ru2 =>
            cases u2 with
            | dot =>
              cases ru2 with
              | cons u3 ru3 =>
                cases u3 with
                | ident nm =>
                  cases ru3 with
                  | cons u4 ru4 =>
                    cases u4 with
                    | colon =>
                      cases ru4 with
                      | cons u5 ru5 =>
                        cases u5 with
                        | lbracket =>
                          cases ht : parseTypeTop ru5 with
                          | error e => simp [ht] at h
                          | ok q2 =>
                            simp only [ht] at h
                            have hhv1 : ValidToks (.rbracket :: .dot :: .ident nm :: .colon :: .lbracket :: ru5) :=
                              hq1 ▸ hv1
                            have hnm : isCanonIdent nm = true :=
                              validToks_head (validToks_tail (validToks_tail hhv1))
                            have ⟨hwt, hv2⟩ := parseTypeTop_valid
                              (validToks_tail (validToks_tail (validToks_tail (validToks_tail (validToks_tail hhv1))))) ht
                            cases hq2 : q2.2 with
                            | nil => simp [hq2] at h
                            | cons v rv =>
                              simp only [hq2] at h
                              cases v with
                              | rbracket =>
                                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨rfl, rfl⟩
                                refine ⟨?_, validToks_tail (hq2 ▸ hv2)⟩
                                simp only [wfTermParam, Bool.and_eq_true, List.all_eq_true]
                                exact ⟨⟨hbs, hnm⟩, hwt⟩
                              | _ => cases h
                        | _ => cases h
                      | nil => cases h
                    | _ => cases h
                  | nil => cases h
                | _ => cases h
              | nil => cases h
            | _ => cases h
          | nil => cases h
        | _ => cases h
  · cases h

private theorem parseTypeDecl_emitTypeDecl (d : TypeDecl) (rest : List Tok) :
    parseTypeDecl (emitTypeDecl d ++ rest) = .ok (d, rest) := by
  rcases d with ⟨nm, car⟩
  cases car <;> rfl

private theorem parseTypeDecl_valid {ts rem : List Tok} {d : TypeDecl}
    (hv : ValidToks ts) (h : parseTypeDecl ts = .ok (d, rem)) :
    wfTypeDecl d = true ∧ ValidToks rem := by
  unfold parseTypeDecl at h
  split at h
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail hv)⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h; exact ⟨validToks_head hv, validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))⟩
  · cases h

private theorem parseAlgebra_emit (alg : Option CollectionAlgebra) (rest : List Tok) :
    parseAlgebra (emitAlgebra alg ++ .semi :: rest) = (alg, .semi :: rest) := by
  cases alg with
  | none => rfl
  | some a => rcases a with ⟨fl, un⟩; cases fl <;> cases un <;> rfl

private theorem parseCollRep_emit (cr : CollectionRepresentation) (alg : Option CollectionAlgebra)
    (rest : List Tok) :
    parseCollRep (emitCollRep cr ++ emitAlgebra alg ++ .semi :: rest) =
      (cr, emitAlgebra alg ++ .semi :: rest) := by
  cases cr with
  | wrapped => rfl
  | bare =>
    cases alg with
    | none => rfl
    | some a => rcases a with ⟨fl, un⟩; cases fl <;> cases un <;> rfl

private theorem parseEvalPolicy_emit (ep : Option TermEvalPolicy) (cr : CollectionRepresentation)
    (alg : Option CollectionAlgebra) (rest : List Tok) :
    parseEvalPolicy (emitEvalPolicy ep ++ emitCollRep cr ++ emitAlgebra alg ++ .semi :: rest) =
      (ep, emitCollRep cr ++ emitAlgebra alg ++ .semi :: rest) := by
  cases ep with
  | some p => cases p <;> rfl
  | none =>
    cases cr with
    | wrapped => rfl
    | bare =>
      cases alg with
      | none => rfl
      | some a => rcases a with ⟨fl, un⟩; cases fl <;> cases un <;> rfl

private theorem parseEvalPolicy_valid {ts : List Tok} (hv : ValidToks ts) :
    ValidToks (parseEvalPolicy ts).2 := by
  unfold parseEvalPolicy
  split <;> first | exact hv | exact validToks_tail (validToks_tail (validToks_tail hv))

private theorem parseCollRep_valid {ts : List Tok} (hv : ValidToks ts) :
    ValidToks (parseCollRep ts).2 := by
  unfold parseCollRep
  split <;> first | exact hv | exact validToks_tail (validToks_tail (validToks_tail hv))

private theorem parseAlgebra_valid {ts : List Tok} (hv : ValidToks ts) :
    ValidToks (parseAlgebra ts).2 := by
  unfold parseAlgebra
  split
  · exact validToks_tail (validToks_tail (validToks_tail hv))
  · exact validToks_tail (validToks_tail (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))))
  · exact validToks_tail (validToks_tail hv)
  · exact validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))
  · exact hv

private theorem parseGrammarRule_emitGrammarRule (r : GrammarRule) (rest : List Tok)
    (hwf : wfGrammarRule r = true) :
    parseGrammarRule (emitGrammarRule r ++ rest) = .ok (r, rest) := by
  rcases r with ⟨label, category, params, syntaxPattern, evalPolicy?, algebra?, collectionRepresentation⟩
  simp only [wfGrammarRule, Bool.and_eq_true, List.all_eq_true] at hwf
  have hp : parseCommaSep parseTermParam (· == .turnstile)
      (emitCommaSep emitTermParam params ++
        (.turnstile :: emitSyntaxItems syntaxPattern ++
          [.colon, .ident category] ++ emitEvalPolicy evalPolicy? ++
          emitCollRep collectionRepresentation ++ emitAlgebra algebra? ++ [.semi] ++ rest)) =
      .ok (params, .turnstile :: emitSyntaxItems syntaxPattern ++
        [.colon, .ident category] ++ emitEvalPolicy evalPolicy? ++
        emitCollRep collectionRepresentation ++ emitAlgebra algebra? ++ [.semi] ++ rest) := by
    apply parseCommaSep_emitCommaSep parseTermParam emitTermParam (· == .turnstile) params _ (by decide)
    · intro tp _
      cases tp with
      | simple nm _ => exact ⟨.ident nm, _, rfl, rfl⟩
      | abstractionNamed b? _ _ => cases b? <;> exact ⟨.caret, _, rfl, rfl⟩
      | multiAbstractionNamed _ _ _ => exact ⟨.caret, _, rfl, rfl⟩
    · intro t ht; simp at ht; subst ht; rfl
    · intro tp _ r' hr'
      apply parseTermParam_emitTermParam tp r'
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
  have hs := parseSyntaxItemsTop_emitSyntaxItems .colon syntaxPattern
    (.ident category :: (emitEvalPolicy evalPolicy? ++ emitCollRep collectionRepresentation ++
      emitAlgebra algebra? ++ .semi :: rest))
    (by rw [wfSyntaxItems_eq_all, List.all_eq_true]; exact hwf.2) rfl (by decide)
  have hev := parseEvalPolicy_emit evalPolicy? collectionRepresentation algebra? rest
  have hcr := parseCollRep_emit collectionRepresentation algebra? rest
  have halg := parseAlgebra_emit algebra? rest
  simp only [emitGrammarRule, List.cons_append, List.nil_append, List.append_assoc] at hp hs hev hcr halg ⊢
  simp only [parseGrammarRule, hp, hs, hev, hcr, halg, bind, Except.bind, pure, Except.pure]

private theorem parseGrammarRule_valid {ts rem : List Tok} {r : GrammarRule}
    (hv : ValidToks ts) (h : parseGrammarRule ts = .ok (r, rem)) :
    wfGrammarRule r = true ∧ ValidToks rem := by
  unfold parseGrammarRule at h
  split at h
  · rename_i label rest
    cases hp : parseCommaSep parseTermParam (· == .turnstile) rest with
    | error e => simp [hp, bind, Except.bind] at h
    | ok q1 =>
      simp only [hp, bind, Except.bind] at h
      have ⟨hwp, hv1⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTermParam_valid hv' ht)
        (validToks_tail (validToks_tail hv)) hp
      cases hq1 : q1.2 with
      | nil => simp [hq1] at h
      | cons u1 ru1 =>
        simp only [hq1] at h
        cases u1 with
        | turnstile =>
          cases hs : parseSyntaxItemsTop .colon ru1 with
          | error e => simp [hs] at h
          | ok q2 =>
            simp only [hs] at h
            have ⟨hws, hv2⟩ := parseSyntaxItemsTop_valid (validToks_tail (hq1 ▸ hv1)) hs
            cases hq2 : q2.2 with
            | nil => simp [hq2] at h
            | cons v1 rv1 =>
              simp only [hq2] at h
              cases v1 with
              | colon =>
                cases rv1 with
                | nil => cases h
                | cons v2 rv2 =>
                  cases v2 with
                  | ident cat =>
                    rw [hq2] at hv2
                    have hcat : isCanonIdent cat = true := validToks_head (validToks_tail hv2)
                    have hv4 : ValidToks rv2 := validToks_tail (validToks_tail hv2)
                    have hv5 : ValidToks (parseEvalPolicy rv2).2 := parseEvalPolicy_valid hv4
                    have hv6 : ValidToks (parseCollRep (parseEvalPolicy rv2).2).2 := parseCollRep_valid hv5
                    have hv7 : ValidToks (parseAlgebra (parseCollRep (parseEvalPolicy rv2).2).2).2 :=
                      parseAlgebra_valid hv6
                    cases hrem7 : (parseAlgebra (parseCollRep (parseEvalPolicy rv2).2).2).2 with
                    | nil => simp [hrem7] at h
                    | cons w rw' =>
                      simp only [hrem7] at h
                      cases w with
                      | semi =>
                        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        refine ⟨?_, validToks_tail (hrem7 ▸ hv7)⟩
                        simp only [wfGrammarRule, Bool.and_eq_true, List.all_eq_true]
                        rw [wfSyntaxItems_eq_all, List.all_eq_true] at hws
                        exact ⟨⟨hcat, hwp⟩, hws⟩
                      | _ => cases h
                  | _ => cases h
              | _ => cases h
        | _ => cases h
  · cases h

private theorem parseLogicRelationDecl_emitLogicRelationDecl (d : LogicRelationDecl) (rest : List Tok) :
    parseLogicRelationDecl (emitLogicRelationDecl d ++ rest) = .ok (d, rest) := by
  rcases d with ⟨nm, argTypes⟩
  have hargs : parseCommaSep parseTypeTop (· == .rparen)
      (emitCommaSep emitType argTypes ++ (.rparen :: .semi :: rest)) =
      .ok (argTypes, .rparen :: .semi :: rest) := by
    apply parseCommaSep_emitCommaSep parseTypeTop emitType (· == .rparen) argTypes _ (by decide)
    · intro ty _
      obtain ⟨t, ts, he, hk⟩ := emitType_head_not_stop ty
      exact ⟨t, ts, he, by rcases hk with rfl | ⟨_, rfl⟩ <;> rfl⟩
    · intro t ht; simp at ht; subst ht; rfl
    · intro ty _ r' hr'
      apply parseTypeTop_emitType ty r'
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
  simp only [emitLogicRelationDecl, List.cons_append, List.nil_append, List.append_assoc,
    parseLogicRelationDecl, hargs, bind, Except.bind, pure, Except.pure]

private theorem parseLogicRelationDecl_valid {ts rem : List Tok} {d : LogicRelationDecl}
    (hv : ValidToks ts) (h : parseLogicRelationDecl ts = .ok (d, rem)) :
    wfLogicRelationDecl d = true ∧ ValidToks rem := by
  unfold parseLogicRelationDecl at h
  split at h
  · rename_i nm rest
    cases hcs : parseCommaSep parseTypeTop (· == .rparen) rest with
    | error e => simp [hcs, bind, Except.bind] at h
    | ok q =>
      simp only [hcs, bind, Except.bind] at h
      have ⟨hwt, hv1⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
        (validToks_tail (validToks_tail hv)) hcs
      cases hq : q.2 with
      | nil => simp [hq] at h
      | cons u1 ru1 =>
        simp only [hq] at h
        cases u1 with
        | rparen =>
          cases ru1 with
          | cons u2 ru2 =>
            cases u2 with
            | semi =>
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨by simp only [wfLogicRelationDecl, List.all_eq_true]; exact hwt,
                validToks_tail (validToks_tail (hq ▸ hv1))⟩
            | _ => cases h
          | nil => cases h
        | _ => cases h
  · cases h

private theorem parseJudgmentDecl_emitJudgmentDecl (d : Judgments.Declaration) (rest : List Tok) :
    parseJudgmentDecl (emitJudgmentDecl d ++ rest) = .ok (d, rest) := by
  rcases d with ⟨nm, ins, outs, obs⟩
  have hts : ∀ (xs : List TypeExpr) (r : List Tok),
      r.head? = some .rparen →
      parseCommaSep parseTypeTop (· == .rparen) (emitCommaSep emitType xs ++ r) = .ok (xs, r) := by
    intro xs r hr
    apply parseCommaSep_emitCommaSep parseTypeTop emitType (· == .rparen) xs r (by decide)
    · intro ty _
      obtain ⟨t, ts, he, hk⟩ := emitType_head_not_stop ty
      exact ⟨t, ts, he, by rcases hk with rfl | ⟨_, rfl⟩ <;> rfl⟩
    · intro t ht; rw [hr] at ht; cases ht; rfl
    · intro ty _ r' hr'
      apply parseTypeTop_emitType ty r'
      · rcases hr' with rfl | hcom <;> first | (simp [hr]; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp [hr]; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp [hr]; done) | simp [hcom]
  cases obs with
  | ordinary =>
    cases outs with
    | nil =>
      have hin := hts ins (.rparen :: .semi :: rest) rfl
      simp only [emitJudgmentDecl, List.cons_append, List.nil_append, List.append_assoc,
        parseJudgmentDecl, hin, bind, Except.bind, pure, Except.pure]
    | cons o os =>
      have hin := hts ins (.rparen :: .arrow :: .lparen :: emitCommaSep emitType (o :: os) ++ [.rparen, .semi] ++ rest) rfl
      have hout := hts (o :: os) (.rparen :: .semi :: rest) rfl
      simp only [emitJudgmentDecl, List.cons_append, List.nil_append, List.append_assoc] at hin hout ⊢
      simp only [parseJudgmentDecl, hin, hout, bind, Except.bind, pure, Except.pure]
  | step =>
    have hin := hts ins (.rparen :: .tildeArrow :: .lparen :: emitCommaSep emitType outs ++ [.rparen, .semi] ++ rest) rfl
    have hout := hts outs (.rparen :: .semi :: rest) rfl
    simp only [emitJudgmentDecl, List.cons_append, List.nil_append, List.append_assoc] at hin hout ⊢
    simp only [parseJudgmentDecl, hin, hout, bind, Except.bind, pure, Except.pure]
  | path =>
    have hin := hts ins (.rparen :: .tildeArrowStar :: .lparen :: emitCommaSep emitType outs ++ [.rparen, .semi] ++ rest) rfl
    have hout := hts outs (.rparen :: .semi :: rest) rfl
    simp only [emitJudgmentDecl, List.cons_append, List.nil_append, List.append_assoc] at hin hout ⊢
    simp only [parseJudgmentDecl, hin, hout, bind, Except.bind, pure, Except.pure]
  | equation =>
    have hin := hts ins (.rparen :: .eqEq :: .lparen :: emitCommaSep emitType outs ++ [.rparen, .semi] ++ rest) rfl
    have hout := hts outs (.rparen :: .semi :: rest) rfl
    simp only [emitJudgmentDecl, List.cons_append, List.nil_append, List.append_assoc] at hin hout ⊢
    simp only [parseJudgmentDecl, hin, hout, bind, Except.bind, pure, Except.pure]

private theorem parseJudgmentDecl_valid {ts rem : List Tok} {d : Judgments.Declaration}
    (hv : ValidToks ts) (h : parseJudgmentDecl ts = .ok (d, rem)) :
    wfJudgmentDecl d = true ∧ ValidToks rem := by
  unfold parseJudgmentDecl at h
  split at h
  · rename_i nm rest
    have hnm : isCanonIdent nm = true := validToks_head hv
    cases h1 : parseCommaSep parseTypeTop (· == .rparen) rest with
    | error e => simp [h1, bind, Except.bind] at h
    | ok q1 =>
      simp only [h1, bind, Except.bind] at h
      have ⟨hwin, hv1⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
        (validToks_tail (validToks_tail hv)) h1
      split at h
      · rename_i rem' hq1
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨?_, validToks_tail (validToks_tail (hq1 ▸ hv1))⟩
        simp only [wfJudgmentDecl, Bool.and_eq_true, List.all_eq_true, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨hnm, hwin⟩
      · rename_i rem1 hq1
        cases h2 : parseCommaSep parseTypeTop (· == .rparen) rem1 with
        | error e => simp [h2] at h
        | ok q2 =>
          simp only [h2] at h
          have ⟨hwout, hv2⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
            (validToks_tail (validToks_tail (validToks_tail (hq1 ▸ hv1)))) h2
          cases hq2 : q2.2 with
          | nil => simp [hq2] at h
          | cons u1 ru1 =>
            simp only [hq2] at h
            cases u1 with
            | rparen =>
              cases ru1 with
              | cons u2 ru2 =>
                cases u2 with
                | semi =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨?_, validToks_tail (validToks_tail (hq2 ▸ hv2))⟩
                  simp only [wfJudgmentDecl, Bool.and_eq_true, List.all_eq_true]
                  exact ⟨⟨hnm, hwin⟩, hwout⟩
                | _ => cases h
              | nil => cases h
            | _ => cases h
      · rename_i rem1 hq1
        cases h2 : parseCommaSep parseTypeTop (· == .rparen) rem1 with
        | error e => simp [h2] at h
        | ok q2 =>
          simp only [h2] at h
          have ⟨hwout, hv2⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
            (validToks_tail (validToks_tail (validToks_tail (hq1 ▸ hv1)))) h2
          cases hq2 : q2.2 with
          | nil => simp [hq2] at h
          | cons u1 ru1 =>
            simp only [hq2] at h
            cases u1 with
            | rparen =>
              cases ru1 with
              | cons u2 ru2 =>
                cases u2 with
                | semi =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨?_, validToks_tail (validToks_tail (hq2 ▸ hv2))⟩
                  simp only [wfJudgmentDecl, Bool.and_eq_true, List.all_eq_true]
                  exact ⟨⟨hnm, hwin⟩, hwout⟩
                | _ => cases h
              | nil => cases h
            | _ => cases h
      · rename_i rem1 hq1
        cases h2 : parseCommaSep parseTypeTop (· == .rparen) rem1 with
        | error e => simp [h2] at h
        | ok q2 =>
          simp only [h2] at h
          have ⟨hwout, hv2⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
            (validToks_tail (validToks_tail (validToks_tail (hq1 ▸ hv1)))) h2
          cases hq2 : q2.2 with
          | nil => simp [hq2] at h
          | cons u1 ru1 =>
            simp only [hq2] at h
            cases u1 with
            | rparen =>
              cases ru1 with
              | cons u2 ru2 =>
                cases u2 with
                | semi =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨?_, validToks_tail (validToks_tail (hq2 ▸ hv2))⟩
                  simp only [wfJudgmentDecl, Bool.and_eq_true, List.all_eq_true]
                  exact ⟨⟨hnm, hwin⟩, hwout⟩
                | _ => cases h
              | nil => cases h
            | _ => cases h
      · rename_i rem1 hq1
        cases h2 : parseCommaSep parseTypeTop (· == .rparen) rem1 with
        | error e => simp [h2] at h
        | ok q2 =>
          simp only [h2] at h
          have ⟨hwout, hv2⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
            (validToks_tail (validToks_tail (validToks_tail (hq1 ▸ hv1)))) h2
          cases hq2 : q2.2 with
          | nil => simp [hq2] at h
          | cons u1 ru1 =>
            simp only [hq2] at h
            cases u1 with
            | rparen =>
              cases ru1 with
              | cons u2 ru2 =>
                cases u2 with
                | semi =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨?_, validToks_tail (validToks_tail (hq2 ▸ hv2))⟩
                  simp only [wfJudgmentDecl, Bool.and_eq_true, List.all_eq_true]
                  exact ⟨⟨hnm, hwin⟩, hwout⟩
                | _ => cases h
              | nil => cases h
            | _ => cases h
      · cases h
  · cases h

/-! #### `Premise` & `CanonicalPremise` Round-Trip & Validity -/

private def premNeed : Premise → Nat
  | .forAll _ _ b => premNeed b + 1
  | _ => 1

private theorem premNeed_le_emitPremise (p : Premise) :
    premNeed p ≤ 2 * (emitPremise p).length + 1 := by
  induction p with
  | forAll coll param body ih =>
    simp only [premNeed, emitPremise, List.length_append, List.length_cons, List.length_nil]
    omega
  | _ => simp [premNeed]

private theorem emitPremise_head (p : Premise) :
    ∃ t ts, emitPremise p = t :: ts ∧ isPatStartTok t = true := by
  cases p with
  | freshness fc => exact ⟨.ident fc.varName, _, rfl, rfl⟩
  | congruence l r =>
    obtain ⟨t, ts, he, hst, _⟩ := emitPattern_head [] l
    exact ⟨t, ts ++ [.tildeArrow] ++ emitPattern [] r, by simp [emitPremise, he, List.append_assoc], hst⟩
  | scopedStep _ => exact ⟨.ident "scopedStep", _, rfl, rfl⟩
  | relationQuery rel _ => exact ⟨.str rel, _, rfl, rfl⟩
  | forAll _ _ _ => exact ⟨.ident "forAll", _, rfl, rfl⟩

private theorem parsePremiseFuel_emitPremise (p : Premise) :
    ∀ fuel rest, wfPremise p = true → premNeed p ≤ fuel →
      rest.head? ≠ some .lparen →
      rest.head? ≠ some .lbracket →
      rest.head? ≠ some .tildeArrow →
      parsePremiseFuel fuel (emitPremise p ++ rest) = .ok (p, rest) := by
  induction p with
  | freshness fc =>
    intro fuel rest hwf hf hlp hlb _
    cases fuel with
    | zero => simp [premNeed] at hf
    | succ f =>
      simp only [wfPremise, Bool.and_eq_true] at hwf
      have ht := parsePatternTop_emitPattern [] fc.term rest hwf.2 hlp hlb
      simp only [emitPremise, List.cons_append, List.nil_append,
        parsePremiseFuel, ht, bind, Except.bind, pure, Except.pure]
  | scopedStep s =>
    intro fuel rest hwf hf _ _ _
    cases fuel with
    | zero => simp [premNeed] at hf
    | succ f =>
      rcases s with ⟨binders, resultType, source, target⟩
      simp only [wfPremise, Bool.and_eq_true, List.all_eq_true] at hwf
      have hbs : parseCommaSep parseTypeTop (· == .rbracket)
          (emitCommaSep emitType binders ++
            (.rbracket :: .comma :: emitType resultType ++ .comma :: emitPattern [] source ++
              .comma :: emitPattern [] target ++ .rparen :: rest)) =
          .ok (binders, .rbracket :: .comma :: emitType resultType ++ .comma :: emitPattern [] source ++
            .comma :: emitPattern [] target ++ .rparen :: rest) := by
        apply parseCommaSep_emitCommaSep parseTypeTop emitType (· == .rbracket) binders _ (by decide)
        · intro ty _
          obtain ⟨t, ts, he, hk⟩ := emitType_head_not_stop ty
          exact ⟨t, ts, he, by rcases hk with rfl | ⟨_, rfl⟩ <;> rfl⟩
        · intro t ht; simp at ht; subst ht; rfl
        · intro ty _ r' hr'
          apply parseTypeTop_emitType ty r'
          · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
          · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
          · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      have hrt := parseTypeTop_emitType resultType
        (.comma :: emitPattern [] source ++ .comma :: emitPattern [] target ++ .rparen :: rest)
        (by simp) (by simp) (by simp)
      have hsrc := parsePatternTop_emitPattern [] source
        (.comma :: emitPattern [] target ++ .rparen :: rest) hwf.1.2 (by simp) (by simp)
      have htgt := parsePatternTop_emitPattern [] target (.rparen :: rest) hwf.2 (by simp) (by simp)
      simp only [emitPremise, List.cons_append, List.nil_append, List.append_assoc] at hbs hrt hsrc htgt ⊢
      simp only [parsePremiseFuel, beq_self_eq_true, ↓reduceIte, hbs, hrt, hsrc, htgt,
        bind, Except.bind, pure, Except.pure]
  | relationQuery rel args =>
    intro fuel rest hwf hf _ _ hta
    cases fuel with
    | zero => simp [premNeed] at hf
    | succ f =>
      simp only [wfPremise, List.all_eq_true] at hwf
      have hargs : parseCommaSep (parsePatternTop []) (· == .rparen)
          (emitCommaSep (emitPattern []) args ++ (.rparen :: rest)) =
          .ok (args, .rparen :: rest) := by
        apply parseCommaSep_emitCommaSep (parsePatternTop []) (emitPattern []) (· == .rparen) args _ (by decide)
        · intro a _
          obtain ⟨t, ts, he, hst, _⟩ := emitPattern_head [] a
          exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
        · intro t ht; simp at ht; subst ht; rfl
        · intro a ha r' hr'
          apply parsePatternTop_emitPattern [] a r' (hwf a ha)
          · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
          · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      simp only [emitPremise, List.cons_append, List.nil_append, List.append_assoc,
        parsePremiseFuel, hargs, bind, Except.bind]
      cases rest with
      | nil => rfl
      | cons t ts =>
        have hne : t ≠ .tildeArrow := by intro heq; subst heq; exact hta rfl
        cases t <;> first | exact False.elim (hne rfl) | rfl
  | forAll coll param body ih =>
    intro fuel rest hwf hf _ _ _
    cases fuel with
    | zero => simp [premNeed] at hf
    | succ f =>
      simp only [wfPremise, Bool.and_eq_true] at hwf
      have hb := ih f (.rparen :: rest) hwf.2 (by simp [premNeed] at hf; omega)
        (by simp) (by simp) (by simp)
      simp only [emitPremise, List.cons_append, List.nil_append, List.append_assoc,
        parsePremiseFuel, beq_self_eq_true, ↓reduceIte, hb, bind, Except.bind, pure, Except.pure]
  | congruence lhs rhs =>
    intro fuel rest hwf hf hlp hlb _
    cases fuel with
    | zero => simp [premNeed] at hf
    | succ f =>
      simp only [wfPremise, Bool.and_eq_true] at hwf
      have hr := parsePatternTop_emitPattern [] rhs rest hwf.2 hlp hlb
      have hgeneric : ∀ (l : Pattern) (hlwf : wfPattern l = true) (t0 : Tok) (ts0 : List Tok),
          emitPattern [] l ++ .tildeArrow :: emitPattern [] rhs ++ rest = t0 :: ts0 →
          (∀ s, t0 ≠ .ident s) →
          (∀ s r', t0 :: ts0 ≠ .str s :: .lparen :: r') →
          parsePremiseFuel (f + 1) (emitPremise (.congruence l rhs) ++ rest) =
            .ok (.congruence l rhs, rest) := by
        intro l hlwf t0 ts0 hlist hnotIdent hnotStrLp
        have hl := parsePatternTop_emitPattern [] l (.tildeArrow :: emitPattern [] rhs ++ rest)
          hlwf (by simp) (by simp)
        have hstep : parsePremiseFuel (f + 1) (t0 :: ts0) =
            (do
              let (l', rem1) ← parsePatternTop [] (t0 :: ts0)
              match rem1 with
              | .tildeArrow :: rem2 => do
                  let (r, rem3) ← parsePatternTop [] rem2
                  pure (.congruence l' r, rem3)
              | _ => .error "expected '~>' in congruence premise") := by
          cases t0 with
          | ident s => exact False.elim (hnotIdent s rfl)
          | str s =>
            cases ts0 with
            | nil => rfl
            | cons u ru =>
              cases u with
              | lparen => exact False.elim (hnotStrLp s ru rfl)
              | _ => rfl
          | _ => rfl
        simp only [emitPremise, List.append_assoc, List.cons_append, List.nil_append] at hlist hl ⊢
        rw [hlist, hstep, ← hlist, hl]
        simp only [bind, Except.bind, hr, pure, Except.pure]
      cases hcase : lhs with
      | apply head args =>
        by_cases hspecial : head ≠ Pattern.evalHead ∧ args ≠ []
        · rcases hspecial with ⟨hne, hargsNe⟩
          have hargsWf : ∀ a ∈ args, wfPattern a = true := by
            subst hcase
            simp only [wfPattern, wfPatternList_eq_all, List.all_eq_true] at hwf
            exact hwf.1
          cases args with
          | nil => exact False.elim (hargsNe rfl)
          | cons a as =>
            have hemitL : emitPattern [] (.apply head (a :: as)) =
                [.str head, .lparen] ++ emitCommaSep (emitPattern []) (a :: as) ++ [.rparen] := by
              rw [emitPattern_apply]
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, joinCommaToks_map]
            have hcs : parseCommaSep (parsePatternTop []) (· == .rparen)
                (emitCommaSep (emitPattern []) (a :: as) ++
                  (.rparen :: .tildeArrow :: emitPattern [] rhs ++ rest)) =
                .ok (a :: as, .rparen :: .tildeArrow :: emitPattern [] rhs ++ rest) := by
              apply parseCommaSep_emitCommaSep (parsePatternTop []) (emitPattern []) (· == .rparen) (a :: as) _
                (by decide)
              · intro x _
                obtain ⟨t, ts, he, hst, _⟩ := emitPattern_head [] x
                exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
              · intro t ht; simp at ht; subst ht; rfl
              · intro x hx r' hr'
                apply parsePatternTop_emitPattern [] x r' (hargsWf x hx)
                · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
                · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
            simp only [emitPremise, hemitL, List.cons_append, List.nil_append, List.append_assoc] at hcs ⊢
            simp only [parsePremiseFuel, hcs, bind, Except.bind, List.isEmpty_cons,
              beq_false_of_ne hne, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hr, pure, Except.pure]
        · obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.apply head args)
          apply hgeneric (.apply head args) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
          · simp [ht0, List.append_assoc]
          · exact hnotId rfl
          · intro s r' heq
            rw [emitPattern_apply] at ht0
            by_cases hev : head = Pattern.evalHead
            · subst hev
              simp only [beq_self_eq_true, ↓reduceIte] at ht0
              split at ht0 <;> (cases ht0; cases heq)
            · have hargsNil : args = [] := by
                cases args with
                | nil => rfl
                | cons _ _ => exact False.elim (hspecial ⟨hev, by simp⟩)
              subst hargsNil
              simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte] at ht0
              cases ht0; cases heq
      | bvar n =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.bvar n)
        apply hgeneric (.bvar n) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
        · simp [ht0, List.append_assoc]
        · exact hnotId rfl
        · intro s r' heq
          rw [emitPattern_bvar] at ht0; simp at ht0
          have h1 : Tok.bvar n = t0 := ht0.1
          rw [← h1] at heq
          exact absurd (List.cons.inj heq).1 (by intro h; cases h)
      | fvar x =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.fvar x)
        apply hgeneric (.fvar x) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
        · simp [ht0, List.append_assoc]
        · exact hnotId rfl
        · intro s r' heq
          rw [emitPattern_fvar] at ht0
          have h1 : Tok.qmark = t0 := (List.cons.inj ht0).1
          rw [← h1] at heq
          exact absurd (List.cons.inj heq).1 (by intro h; cases h)
      | lambda b? body =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.lambda b? body)
        apply hgeneric (.lambda b? body) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
        · simp [ht0, List.append_assoc]
        · exact hnotId rfl
        · intro s r' heq
          rw [emitPattern_lambda] at ht0
          cases b? <;> (have h1 : Tok.caret = t0 := (List.cons.inj ht0).1; rw [← h1] at heq; exact absurd (List.cons.inj heq).1 (by intro h; cases h))
      | multiLambda c bs body =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.multiLambda c bs body)
        apply hgeneric (.multiLambda c bs body) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
        · simp [ht0, List.append_assoc]
        · exact hnotId rfl
        · intro s r' heq
          rw [emitPattern_multiLambda] at ht0
          cases bs with
          | nil =>
            dsimp only at ht0
            split at ht0 <;> (have h1 : Tok.caret = t0 := (List.cons.inj ht0).1; rw [← h1] at heq; exact absurd (List.cons.inj heq).1 (by intro h; cases h))
          | cons _ _ =>
            have h1 : Tok.caret = t0 := (List.cons.inj ht0).1
            rw [← h1] at heq
            exact absurd (List.cons.inj heq).1 (by intro h; cases h)
      | subst body repl =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.subst body repl)
        apply hgeneric (.subst body repl) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
        · simp [ht0, List.append_assoc]
        · exact hnotId rfl
        · intro s r' heq
          rw [emitPattern_subst] at ht0
          have h1 : Tok.lbracket = t0 := (List.cons.inj ht0).1
          rw [← h1] at heq
          exact absurd (List.cons.inj heq).1 (by intro h; cases h)
      | collection kind elems rest? =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] (.collection kind elems rest?)
        apply hgeneric (.collection kind elems rest?) (hcase ▸ hwf.1) t0 (ts0 ++ .tildeArrow :: emitPattern [] rhs ++ rest)
        · simp [ht0, List.append_assoc]
        · exact hnotId rfl
        · intro s r' heq
          rw [emitPattern_collection] at ht0
          cases kind <;> (have h1 := (List.cons.inj ht0).1; rw [← h1] at heq; exact absurd (List.cons.inj heq).1 (by intro h; cases h))

theorem parsePremiseTop_emitPremise (p : Premise) (rest : List Tok)
    (hwf : wfPremise p = true)
    (hlp : rest.head? ≠ some .lparen)
    (hlb : rest.head? ≠ some .lbracket)
    (hta : rest.head? ≠ some .tildeArrow) :
    parsePremiseTop (emitPremise p ++ rest) = .ok (p, rest) := by
  unfold parsePremiseTop
  apply parsePremiseFuel_emitPremise p _ rest hwf _ hlp hlb hta
  have h1 := premNeed_le_emitPremise p
  simp only [List.length_append]; omega

private theorem parsePremiseFuel_other (f : Nat) (t : Tok) (rest : List Tok)
    (h1 : ∀ s, t ≠ .ident s) (h2 : ∀ s r, t :: rest ≠ .str s :: .lparen :: r) :
    parsePremiseFuel (f + 1) (t :: rest) =
      (do
        let (lhs, rem1) ← parsePatternTop [] (t :: rest)
        match rem1 with
        | .tildeArrow :: rem2 => do
            let (rhs, rem3) ← parsePatternTop [] rem2
            pure (.congruence lhs rhs, rem3)
        | _ => .error "expected '~>' in congruence premise") := by
  cases t with
  | ident s => exact False.elim (h1 s rfl)
  | str s =>
    cases rest with
    | nil => rfl
    | cons u ru =>
      cases u with
      | lparen => exact False.elim (h2 s ru rfl)
      | _ => rfl
  | _ => rfl

private theorem parsePremiseFuel_valid :
    ∀ fuel ts p rem, ValidToks ts → parsePremiseFuel fuel ts = .ok (p, rem) →
      wfPremise p = true ∧ ValidToks rem := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ f ih =>
    intro ts p rem hv h
    have hfallback : ∀ (ts' : List Tok), ValidToks ts' →
        (do
          let (lhs, rem1) ← parsePatternTop [] ts'
          match rem1 with
          | Tok.tildeArrow :: rem2 => do
              let (rhs, rem3) ← parsePatternTop [] rem2
              pure (Premise.congruence lhs rhs, rem3)
          | _ => .error "expected '~>' in congruence premise") = .ok (p, rem) →
        wfPremise p = true ∧ ValidToks rem := by
      intro ts' hv' h'
      cases hl : parsePatternTop [] ts' with
      | error e => simp [hl, bind, Except.bind] at h'
      | ok q1 =>
        simp only [hl, bind, Except.bind] at h'
        have ⟨hwl, hv1⟩ := parsePatternTop_valid hv' hl
        cases hq1 : q1.2 with
        | nil => simp [hq1] at h'
        | cons u ru =>
          simp only [hq1] at h'
          cases u with
          | tildeArrow =>
            cases hr : parsePatternTop [] ru with
            | error e => simp [hr] at h'
            | ok q2 =>
              simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
              rcases h' with ⟨rfl, rfl⟩
              have ⟨hwr, hv2⟩ := parsePatternTop_valid (validToks_tail (hq1 ▸ hv1)) hr
              exact ⟨by simp [wfPremise, hwl, hwr], hv2⟩
          | _ => cases h'
    cases ts with
    | nil => exact hfallback [] hv h
    | cons t rest =>
      by_cases hi : ∃ head, t = .ident head
      · rcases hi with ⟨head, rfl⟩
        have hhead : isCanonIdent head = true := validToks_head hv
        unfold parsePremiseFuel at h
        split at h
        · rename_i rest'
          cases ht : parsePatternTop [] rest' with
          | error e => simp [ht, bind, Except.bind] at h
          | ok q =>
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨hwt, hvt⟩ := parsePatternTop_valid (validToks_tail (validToks_tail hv)) ht
            exact ⟨by simp [wfPremise, hhead, hwt], hvt⟩
        · rename_i rest'
          split at h
          · cases h1 : parseCommaSep parseTypeTop (· == .rbracket) rest' with
            | error e => simp [h1, bind, Except.bind] at h
            | ok q1 =>
              simp only [h1, bind, Except.bind] at h
              have ⟨hwb, hv1⟩ := parseCommaSep_valid (fun _ _ _ hv' ht => parseTypeTop_valid hv' ht)
                (validToks_tail (validToks_tail (validToks_tail hv))) h1
              cases hq1 : q1.2 with
              | nil => simp [hq1] at h
              | cons u1 ru1 =>
                simp only [hq1] at h
                cases u1 with
                | rbracket =>
                  cases ru1 with
                  | cons u2 ru2 =>
                    cases u2 with
                    | comma =>
                      cases h2 : parseTypeTop ru2 with
                      | error e => simp [h2] at h
                      | ok q2 =>
                        simp only [h2] at h
                        have ⟨hwrt, hv2⟩ := parseTypeTop_valid
                          (validToks_tail (validToks_tail (hq1 ▸ hv1))) h2
                        cases hq2 : q2.2 with
                        | nil => simp [hq2] at h
                        | cons v1 rv1 =>
                          simp only [hq2] at h
                          cases v1 with
                          | comma =>
                            cases h3 : parsePatternTop [] rv1 with
                            | error e => simp [h3] at h
                            | ok q3 =>
                              simp only [h3] at h
                              have ⟨hwsrc, hv3⟩ := parsePatternTop_valid
                                (validToks_tail (hq2 ▸ hv2)) h3
                              cases hq3 : q3.2 with
                              | nil => simp [hq3] at h
                              | cons w1 rw1 =>
                                simp only [hq3] at h
                                cases w1 with
                                | comma =>
                                  cases h4 : parsePatternTop [] rw1 with
                                  | error e => simp [h4] at h
                                  | ok q4 =>
                                    simp only [h4] at h
                                    have ⟨hwtgt, hv4⟩ := parsePatternTop_valid
                                      (validToks_tail (hq3 ▸ hv3)) h4
                                    cases hq4 : q4.2 with
                                    | nil => simp [hq4] at h
                                    | cons z rz =>
                                      simp only [hq4] at h
                                      cases z with
                                      | rparen =>
                                        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                                        rcases h with ⟨rfl, rfl⟩
                                        refine ⟨?_, validToks_tail (hq4 ▸ hv4)⟩
                                        simp only [wfPremise, Bool.and_eq_true, List.all_eq_true]
                                        exact ⟨⟨⟨hwb, hwrt⟩, hwsrc⟩, hwtgt⟩
                                      | _ => cases h
                                | _ => cases h
                          | _ => cases h
                    | _ => cases h
                  | nil => cases h
                | _ => cases h
          · cases h
        · rename_i coll param rest'
          split at h
          · cases hb : parsePremiseFuel f rest' with
            | error e => simp [hb, bind, Except.bind] at h
            | ok q =>
              simp only [hb, bind, Except.bind] at h
              have hcoll : isCanonIdent coll = true := validToks_head (validToks_tail (validToks_tail hv))
              have hparam : isCanonIdent param = true :=
                validToks_head (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv))))
              have ⟨hwb, hvb⟩ := ih rest' q.1 q.2
                (validToks_tail (validToks_tail (validToks_tail
                  (validToks_tail (validToks_tail (validToks_tail hv)))))) hb
              cases hq : q.2 with
              | nil => simp [hq] at h
              | cons u ru =>
                simp only [hq] at h
                cases u with
                | rparen =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨by simp [wfPremise, hcoll, hparam, hwb], validToks_tail (hq ▸ hvb)⟩
                | _ => cases h
          · cases h
        · cases h
      · by_cases hstr : ∃ head r2, t :: rest = .str head :: .lparen :: r2
        · rcases hstr with ⟨head, r2, heq⟩
          have ⟨ht, hr⟩ := List.cons.inj heq
          subst ht; subst hr
          simp only [parsePremiseFuel] at h
          cases hcs : parseCommaSep (parsePatternTop []) (· == .rparen) r2 with
          | error e => simp [hcs, bind, Except.bind] at h
          | ok q1 =>
            simp only [hcs, bind, Except.bind] at h
            have ⟨hwargs, hv1⟩ := parseCommaSep_valid
              (fun _ _ _ hv' hp => parsePatternTop_valid hv' hp)
              (validToks_tail (validToks_tail hv)) hcs
            cases hq1 : q1.2 with
            | nil => simp [hq1] at h
            | cons u1 ru1 =>
              simp only [hq1] at h
              cases u1 with
              | rparen =>
                cases ru1 with
                | nil =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨by simp only [wfPremise, List.all_eq_true]; exact hwargs,
                    validToks_tail (hq1 ▸ hv1)⟩
                | cons u2 ru2 =>
                  cases u2 with
                  | tildeArrow =>
                    by_cases hbad : (q1.1.isEmpty || head == Pattern.evalHead) = true
                    · simp only [hbad, ↓reduceIte] at h; cases h
                    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                      cases hr : parsePatternTop [] ru2 with
                      | error e => simp [hr] at h
                      | ok q2 =>
                        simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        have ⟨hwr, hv2⟩ := parsePatternTop_valid
                          (validToks_tail (validToks_tail (hq1 ▸ hv1))) hr
                        refine ⟨?_, hv2⟩
                        simp only [wfPremise, wfPattern, wfPatternList_eq_all,
                          Bool.and_eq_true, List.all_eq_true]
                        exact ⟨hwargs, hwr⟩
                  | _ =>
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    exact ⟨by simp only [wfPremise, List.all_eq_true]; exact hwargs,
                      validToks_tail (hq1 ▸ hv1)⟩
              | _ => cases h
        · rw [parsePremiseFuel_other f t rest
            (fun s heq => hi ⟨s, heq⟩) (fun s r heq => hstr ⟨s, r, heq⟩)] at h
          exact hfallback (t :: rest) hv h

theorem parsePremiseTop_valid {ts rem : List Tok} {p : Premise}
    (hv : ValidToks ts) (h : parsePremiseTop ts = .ok (p, rem)) :
    wfPremise p = true ∧ ValidToks rem :=
  parsePremiseFuel_valid (2 * ts.length + 1) ts p rem hv h

private theorem parseCanonicalPremiseTop_emitCanonicalPremise (p : CanonicalPremise) (rest : List Tok)
    (hwf : wfCanonicalPremise p = true)
    (hlp : rest.head? ≠ some .lparen)
    (hlb : rest.head? ≠ some .lbracket)
    (hta : rest.head? ≠ some .tildeArrow) :
    parseCanonicalPremiseTop (emitCanonicalPremise p ++ rest) = .ok (p, rest) := by
  cases p with
  | negQuery rel args =>
    simp only [wfCanonicalPremise, List.all_eq_true] at hwf
    have hargs : parseCommaSep (parsePatternTop []) (· == .rparen)
        (emitCommaSep (emitPattern []) args ++ (.rparen :: rest)) =
        .ok (args, .rparen :: rest) := by
      apply parseCommaSep_emitCommaSep (parsePatternTop []) (emitPattern []) (· == .rparen) args _ (by decide)
      · intro a _
        obtain ⟨t, ts, he, hst, _⟩ := emitPattern_head [] a
        exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro a ha r' hr'
        apply parsePatternTop_emitPattern [] a r' (hwf a ha)
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
    simp only [emitCanonicalPremise, List.cons_append, List.nil_append, List.append_assoc,
      parseCanonicalPremiseTop, beq_self_eq_true, ↓reduceIte, hargs, bind, Except.bind, pure, Except.pure]
  | base pr =>
    have hpr := parsePremiseTop_emitPremise pr rest hwf hlp hlb hta
    have hnotNeg : ∀ rel r', emitPremise pr ++ rest ≠ .ident "not" :: .str rel :: .lparen :: r' := by
      intro rel r' heq
      cases pr with
      | freshness _ => simp [emitPremise] at heq
      | scopedStep _ => simp [emitPremise] at heq
      | relationQuery _ _ => simp [emitPremise] at heq
      | forAll _ _ _ => simp [emitPremise] at heq
      | congruence l _ =>
        obtain ⟨t0, ts0, ht0, _, hnotId⟩ := emitPattern_head [] l
        simp only [emitPremise, ht0, List.cons_append, List.append_assoc] at heq
        exact hnotId rfl "not" (List.cons.inj heq).1
    have hstep : parseCanonicalPremiseTop (emitPremise pr ++ rest) =
        (do let (q, rem) ← parsePremiseTop (emitPremise pr ++ rest); pure (.base q, rem)) := by
      cases hts : emitPremise pr ++ rest with
      | nil => rfl
      | cons t1 r1 =>
        cases t1 with
        | ident s =>
          cases r1 with
          | nil => rfl
          | cons t2 r2 =>
            cases t2 with
            | str rel =>
              cases r2 with
              | nil => rfl
              | cons t3 r3 =>
                cases t3 with
                | lparen =>
                  by_cases hs : s = "not"
                  · subst hs; exact False.elim (hnotNeg rel r3 hts)
                  · simp [parseCanonicalPremiseTop, beq_false_of_ne hs]
                | _ => rfl
            | _ => rfl
        | _ => rfl
    simp only [emitCanonicalPremise]
    rw [hstep, hpr]; rfl

private theorem parseCanonicalPremiseTop_valid {ts rem : List Tok} {p : CanonicalPremise}
    (hv : ValidToks ts) (h : parseCanonicalPremiseTop ts = .ok (p, rem)) :
    wfCanonicalPremise p = true ∧ ValidToks rem := by
  have hbaseCase : ∀ (ts' : List Tok), ValidToks ts' →
      (do let (q, r) ← parsePremiseTop ts'; pure (CanonicalPremise.base q, r)) = .ok (p, rem) →
      wfCanonicalPremise p = true ∧ ValidToks rem := by
    intro ts' hv' h'
    cases hp : parsePremiseTop ts' with
    | error e => simp [hp, bind, Except.bind] at h'
    | ok q =>
      simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      exact parsePremiseTop_valid hv' hp
  unfold parseCanonicalPremiseTop at h
  split at h
  · rename_i kw rel rest
    split at h
    · cases hcs : parseCommaSep (parsePatternTop []) (· == .rparen) rest with
      | error e => simp [hcs, bind, Except.bind] at h
      | ok q =>
        simp only [hcs, bind, Except.bind] at h
        have ⟨hwargs, hv1⟩ := parseCommaSep_valid
          (fun _ _ _ hv' hp => parsePatternTop_valid hv' hp)
          (validToks_tail (validToks_tail (validToks_tail hv))) hcs
        cases hq : q.2 with
        | nil => simp [hq] at h
        | cons u ru =>
          simp only [hq] at h
          cases u with
          | rparen =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨by simp only [wfCanonicalPremise, List.all_eq_true]; exact hwargs,
              validToks_tail (hq ▸ hv1)⟩
          | _ => cases h
    · exact hbaseCase (.ident kw :: .str rel :: .lparen :: rest) hv h
  · exact hbaseCase ts hv h

/-! #### `Context`, `BindingSpec`, `Equation`, `RewriteRule`, `CanonicalInference` -/

private theorem parseContext_emitContext (ctx : List (String × TypeExpr)) (rest : List Tok)
    (hrest : rest.head? = some .pipe ∨ rest.head? = some .turnstile) :
    parseContext (emitContext ctx ++ rest) = .ok (ctx, rest) := by
  unfold parseContext emitContext
  apply parseCommaSep_emitCommaSep parseContextEntry (fun (n, t) => [.ident n, .colon] ++ emitType t)
    (fun t => t == .pipe || t == .turnstile) ctx rest (by decide)
  · intro entry _; rcases entry with ⟨n, t⟩; exact ⟨.ident n, _, rfl, rfl⟩
  · intro t ht
    rcases hrest with h1 | h2
    · rw [h1] at ht; cases ht; rfl
    · rw [h2] at ht; cases ht; rfl
  · intro entry _ r' hr'
    rcases entry with ⟨n, ty⟩
    have hty := parseTypeTop_emitType ty r'
      (by rcases hr' with rfl | hcom
          · rcases hrest with h1 | h2
            · simp [h1]
            · simp [h2]
          · simp [hcom])
      (by rcases hr' with rfl | hcom
          · rcases hrest with h1 | h2
            · simp [h1]
            · simp [h2]
          · simp [hcom])
      (by rcases hr' with rfl | hcom
          · rcases hrest with h1 | h2
            · simp [h1]
            · simp [h2]
          · simp [hcom])
    simp only [List.cons_append, List.nil_append,
      parseContextEntry, hty, bind, Except.bind, pure, Except.pure]

private theorem parseContext_valid {ts rem : List Tok} {ctx : List (String × TypeExpr)}
    (hv : ValidToks ts) (h : parseContext ts = .ok (ctx, rem)) :
    wfContext ctx = true ∧ ValidToks rem := by
  have ⟨hall, hvr⟩ := parseCommaSep_valid
    (P := fun e : String × TypeExpr => (isCanonIdent e.1 && wfTypeExpr e.2) = true)
    (fun ts' x r hv' he => by
      unfold parseContextEntry at he
      split at he
      · rename_i nm rest
        cases ht : parseTypeTop rest with
        | error e => simp [ht, bind, Except.bind] at he
        | ok q =>
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          have hnm : isCanonIdent nm = true := validToks_head hv'
          have ⟨hwt, hvt⟩ := parseTypeTop_valid (validToks_tail (validToks_tail hv')) ht
          exact ⟨by simp [hnm, hwt], hvt⟩
      · cases he) hv h
  exact ⟨by simp only [wfContext, List.all_eq_true]; exact hall, hvr⟩

private theorem parseRulePatternSite_emit (site : RulePatternSite) (rest : List Tok) :
    parseRulePatternSite (emitRulePatternSite site ++ rest) = .ok (site, rest) := by
  cases site <;> rfl

private theorem parseRulePatternSite_valid {ts rem : List Tok} {site : RulePatternSite}
    (hv : ValidToks ts) (h : parseRulePatternSite ts = .ok (site, rem)) :
    ValidToks rem := by
  unfold parseRulePatternSite at h
  split at h
  · cases h; exact validToks_tail hv
  · cases h; exact validToks_tail hv
  · cases h
    exact validToks_tail (validToks_tail (validToks_tail (validToks_tail
      (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))))))
  · cases h

private theorem parseBindingSpec_emit (ob : Option RuleBindingSpec) (rest : List Tok)
    (hwf : (match ob with | none => true | some b => wfBindingSpec b) = true) :
    parseBindingSpec (emitBindingSpec ob ++ .semi :: rest) = .ok (ob, .semi :: rest) := by
  cases ob with
  | none => rfl
  | some spec =>
    rcases spec with ⟨deps, occs⟩
    simp only [wfBindingSpec, Bool.and_eq_true, List.all_eq_true] at hwf
    have hdeps : parseCommaSep parseDepEntry (· == .rbracket)
        (emitCommaSep (fun (n, ts) => [.lparen, .str n, .colon, .lbracket] ++
            emitCommaSep emitType ts ++ [.rbracket, .rparen]) deps ++
          (.rbracket :: .semi :: .ident "occs" :: .lbracket ::
            emitCommaSep (fun o => [.lparen, .str o.name, .comma] ++ emitRulePatternSite o.site ++
              [.comma, .lbracket] ++ emitCommaSep (fun n => [.nat n]) o.path ++
              [.rbracket, .comma, .lparen] ++ emitCommaSep (emitPattern []) o.arguments ++
              [.rparen, .rparen]) occs ++ [.rbracket, .rbrace, .semi] ++ rest)) =
        .ok (deps, .rbracket :: .semi :: .ident "occs" :: .lbracket ::
          emitCommaSep (fun o => [.lparen, .str o.name, .comma] ++ emitRulePatternSite o.site ++
            [.comma, .lbracket] ++ emitCommaSep (fun n => [.nat n]) o.path ++
            [.rbracket, .comma, .lparen] ++ emitCommaSep (emitPattern []) o.arguments ++
            [.rparen, .rparen]) occs ++ [.rbracket, .rbrace, .semi] ++ rest) := by
      apply parseCommaSep_emitCommaSep parseDepEntry _ (· == .rbracket) deps _ (by decide)
      · intro e _; rcases e with ⟨n, ts⟩; exact ⟨.lparen, _, rfl, by decide⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro e he r' _
        rcases e with ⟨n, ts⟩
        have hts : parseCommaSep parseTypeTop (· == .rbracket)
            (emitCommaSep emitType ts ++ (.rbracket :: .rparen :: r')) =
            .ok (ts, .rbracket :: .rparen :: r') := by
          apply parseCommaSep_emitCommaSep parseTypeTop emitType (· == .rbracket) ts _ (by decide)
          · intro ty _
            obtain ⟨t, ts', he', hk⟩ := emitType_head_not_stop ty
            exact ⟨t, ts', he', by rcases hk with rfl | ⟨_, rfl⟩ <;> rfl⟩
          · intro t ht; simp at ht; subst ht; rfl
          · intro ty _ r'' hr''
            apply parseTypeTop_emitType ty r''
            · rcases hr'' with rfl | hcom <;> first | (simp; done) | simp [hcom]
            · rcases hr'' with rfl | hcom <;> first | (simp; done) | simp [hcom]
            · rcases hr'' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        simp only [List.cons_append, List.nil_append, List.append_assoc,
          parseDepEntry, hts, bind, Except.bind, pure, Except.pure]
    have hoccs : parseCommaSep parseOccEntry (· == .rbracket)
        (emitCommaSep (fun o => [.lparen, .str o.name, .comma] ++ emitRulePatternSite o.site ++
            [.comma, .lbracket] ++ emitCommaSep (fun n => [.nat n]) o.path ++
            [.rbracket, .comma, .lparen] ++ emitCommaSep (emitPattern []) o.arguments ++
            [.rparen, .rparen]) occs ++
          (.rbracket :: .rbrace :: .semi :: rest)) =
        .ok (occs, .rbracket :: .rbrace :: .semi :: rest) := by
      apply parseCommaSep_emitCommaSep parseOccEntry _ (· == .rbracket) occs _ (by decide)
      · intro o _; exact ⟨.lparen, _, rfl, by decide⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro o ho r' _
        rcases o with ⟨onm, osite, opath, oargs⟩
        have hoWf : ∀ a ∈ oargs, wfPattern a = true := by
          have := hwf.2 ⟨onm, osite, opath, oargs⟩ ho
          simp only [wfOccurrence, List.all_eq_true] at this
          exact this
        have hsite := parseRulePatternSite_emit osite
          (.comma :: .lbracket :: emitCommaSep (fun n => [.nat n]) opath ++
            .rbracket :: .comma :: .lparen :: emitCommaSep (emitPattern []) oargs ++
            .rparen :: .rparen :: r')
        have hpath : parseCommaSep parseNatTok (· == .rbracket)
            (emitCommaSep (fun n => [.nat n]) opath ++
              (.rbracket :: .comma :: .lparen :: emitCommaSep (emitPattern []) oargs ++
                .rparen :: .rparen :: r')) =
            .ok (opath, .rbracket :: .comma :: .lparen :: emitCommaSep (emitPattern []) oargs ++
              .rparen :: .rparen :: r') := by
          apply parseCommaSep_emitCommaSep parseNatTok (fun n => [.nat n]) (· == .rbracket) opath _ (by decide)
          · intro n _; exact ⟨.nat n, [], rfl, rfl⟩
          · intro t ht; simp at ht; subst ht; rfl
          · intro n _ r'' _; rfl
        have hargs : parseCommaSep (parsePatternTop []) (· == .rparen)
            (emitCommaSep (emitPattern []) oargs ++ (.rparen :: .rparen :: r')) =
            .ok (oargs, .rparen :: .rparen :: r') := by
          apply parseCommaSep_emitCommaSep (parsePatternTop []) (emitPattern []) (· == .rparen) oargs _ (by decide)
          · intro a _
            obtain ⟨t, ts', he', hst, _⟩ := emitPattern_head [] a
            exact ⟨t, ts', he', by cases t <;> first | (cases hst; done) | rfl⟩
          · intro t ht; simp at ht; subst ht; rfl
          · intro a ha r'' hr''
            apply parsePatternTop_emitPattern [] a r'' (hoWf a ha)
            · rcases hr'' with rfl | hcom <;> first | (simp; done) | simp [hcom]
            · rcases hr'' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        simp only [List.cons_append, List.nil_append, List.append_assoc] at hsite hpath hargs ⊢
        simp only [parseOccEntry, hsite, hpath, hargs, bind, Except.bind, pure, Except.pure]
    simp only [emitBindingSpec, List.cons_append, List.nil_append, List.append_assoc] at hdeps hoccs ⊢
    simp only [parseBindingSpec, hdeps, hoccs, bind, Except.bind, pure, Except.pure]

private theorem parseBindingSpec_valid {ts rem : List Tok} {ob : Option RuleBindingSpec}
    (hv : ValidToks ts) (h : parseBindingSpec ts = .ok (ob, rem)) :
    (ob.all wfBindingSpec) = true ∧ ValidToks rem := by
  by_cases hwb : ∃ rest, ts = .ident "withBindings" :: .lbrace :: .ident "deps" :: .lbracket :: rest
  · rcases hwb with ⟨rest, rfl⟩
    simp only [parseBindingSpec] at h
    cases h1 : parseCommaSep parseDepEntry (· == .rbracket) rest with
    | error e => simp [h1, bind, Except.bind] at h
    | ok q1 =>
      simp only [h1, bind, Except.bind] at h
      have ⟨hwd, hv1⟩ := parseCommaSep_valid
        (P := fun e : String × List TypeExpr => e.2.all wfTypeExpr = true)
        (fun ts' x r hv' hd => by
          unfold parseDepEntry at hd
          split at hd
          · rename_i n r'
            cases hts : parseCommaSep parseTypeTop (· == .rbracket) r' with
            | error e => simp [hts, bind, Except.bind] at hd
            | ok q =>
              simp only [hts, bind, Except.bind] at hd
              have ⟨hwt, hvq⟩ := parseCommaSep_valid (fun _ _ _ hv'' ht => parseTypeTop_valid hv'' ht)
                (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv')))) hts
              cases hq : q.2 with
              | nil => simp [hq] at hd
              | cons u1 ru1 =>
                simp only [hq] at hd
                cases u1 with
                | rbracket =>
                  cases ru1 with
                  | cons u2 ru2 =>
                    cases u2 with
                    | rparen =>
                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hd
                      rcases hd with ⟨rfl, rfl⟩
                      exact ⟨by simp only [List.all_eq_true]; exact hwt,
                        validToks_tail (validToks_tail (hq ▸ hvq))⟩
                    | _ => cases hd
                  | nil => cases hd
                | _ => cases hd
          · cases hd)
        (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))) h1
      split at h
      · rename_i rem2 hq1
        cases h2 : parseCommaSep parseOccEntry (· == .rbracket) rem2 with
        | error e => simp [h2] at h
        | ok q2 =>
          simp only [h2] at h
          have ⟨hwo, hv2⟩ := parseCommaSep_valid
            (P := fun o : MetavariableOccurrence => wfOccurrence o = true)
            (fun ts' x r hv' ho => by
              unfold parseOccEntry at ho
              split at ho
              · rename_i nm r'
                cases hs : parseRulePatternSite r' with
                | error e => simp [hs, bind, Except.bind] at ho
                | ok q' =>
                  simp only [hs, bind, Except.bind] at ho
                  have hvs := parseRulePatternSite_valid
                    (validToks_tail (validToks_tail (validToks_tail hv'))) hs
                  cases hq' : q'.2 with
                  | nil => simp [hq'] at ho
                  | cons u1 ru1 =>
                    simp only [hq'] at ho
                    cases u1 with
                    | comma =>
                      cases ru1 with
                      | cons u2 ru2 =>
                        cases u2 with
                        | lbracket =>
                          cases hp : parseCommaSep parseNatTok (· == .rbracket) ru2 with
                          | error e => simp [hp] at ho
                          | ok q3 =>
                            simp only [hp] at ho
                            have ⟨_, hv3⟩ := parseCommaSep_valid (P := fun _ : Nat => True)
                              (fun _ _ _ hv'' hn => ⟨trivial, parseNatTok_valid hv'' hn⟩)
                              (validToks_tail (validToks_tail (hq' ▸ hvs))) hp
                            cases hq3 : q3.2 with
                            | nil => simp [hq3] at ho
                            | cons v1 rv1 =>
                              simp only [hq3] at ho
                              cases v1 with
                              | rbracket =>
                                cases rv1 with
                                | cons v2 rv2 =>
                                  cases v2 with
                                  | comma =>
                                    cases rv2 with
                                    | cons v3 rv3 =>
                                      cases v3 with
                                      | lparen =>
                                        cases ha : parseCommaSep (parsePatternTop []) (· == .rparen) rv3 with
                                        | error e => simp [ha] at ho
                                        | ok q4 =>
                                          simp only [ha] at ho
                                          have ⟨hwa, hv4⟩ := parseCommaSep_valid
                                            (fun _ _ _ hv'' hp' => parsePatternTop_valid hv'' hp')
                                            (validToks_tail (validToks_tail (validToks_tail (hq3 ▸ hv3)))) ha
                                          cases hq4 : q4.2 with
                                          | nil => simp [hq4] at ho
                                          | cons w1 rw1 =>
                                            simp only [hq4] at ho
                                            cases w1 with
                                            | rparen =>
                                              cases rw1 with
                                              | cons w2 rw2 =>
                                                cases w2 with
                                                | rparen =>
                                                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ho
                                                  rcases ho with ⟨rfl, rfl⟩
                                                  exact ⟨by simp only [wfOccurrence, List.all_eq_true]; exact hwa,
                                                    validToks_tail (validToks_tail (hq4 ▸ hv4))⟩
                                                | _ => cases ho
                                              | nil => cases ho
                                            | _ => cases ho
                                      | _ => cases ho
                                    | nil => cases ho
                                  | _ => cases ho
                                | nil => cases ho
                              | _ => cases ho
                        | _ => cases ho
                      | nil => cases ho
                    | _ => cases ho
              · cases ho)
            (validToks_tail (validToks_tail (validToks_tail (validToks_tail (hq1 ▸ hv1))))) h2
          cases hq2 : q2.2 with
          | nil => simp [hq2] at h
          | cons u1 ru1 =>
            simp only [hq2] at h
            cases u1 with
            | rbracket =>
              cases ru1 with
              | cons u2 ru2 =>
                cases u2 with
                | rbrace =>
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨?_, validToks_tail (validToks_tail (hq2 ▸ hv2))⟩
                  simp only [Option.all, wfBindingSpec, Bool.and_eq_true, List.all_eq_true]
                  exact ⟨fun e he => List.all_eq_true.mp (hwd e he), hwo⟩
                | _ => cases h
              | nil => cases h
            | _ => cases h
      · cases h
  · have hnone : parseBindingSpec ts = .ok (none, ts) := by
      cases hts : ts with
      | nil => rfl
      | cons t1 r1 =>
        cases t1 with
        | ident s1 =>
          by_cases hs1 : s1 = "withBindings"
          · subst hs1
            cases r1 with
            | nil => rfl
            | cons t2 r2 =>
              cases t2 with
              | lbrace =>
                cases r2 with
                | nil => rfl
                | cons t3 r3 =>
                  cases t3 with
                  | ident s3 =>
                    by_cases hs3 : s3 = "deps"
                    · subst hs3
                      cases r3 with
                      | nil => rfl
                      | cons t4 r4 =>
                        cases t4 with
                        | lbracket => exact False.elim (hwb ⟨r4, hts⟩)
                        | _ => rfl
                    · unfold parseBindingSpec; simp [hs3]
                  | _ => rfl
              | _ => rfl
          · unfold parseBindingSpec; simp [hs1]
        | _ => rfl
    rw [hnone] at h; cases h; exact ⟨rfl, hv⟩

private theorem parseEquation_emitEquation (e : Equation) (rest : List Tok)
    (hwf : wfEquation e = true) :
    parseEquation (emitEquation e ++ rest) = .ok (e, rest) := by
  rcases e with ⟨nm, ctx, prems, lhs, rhs, binds⟩
  simp only [wfEquation, Bool.and_eq_true, List.all_eq_true] at hwf
  have hl := parsePatternTop_emitPattern [] lhs
    (.eq :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)
    hwf.1.1.2 (by simp) (by simp)
  have hr := parsePatternTop_emitPattern [] rhs (emitBindingSpec binds ++ .semi :: rest) hwf.1.2
    (by cases binds <;> simp [emitBindingSpec])
    (by cases binds <;> simp [emitBindingSpec])
  have hb := parseBindingSpec_emit binds rest hwf.2
  cases prems with
  | nil =>
    have hctx := parseContext_emitContext ctx
      (.turnstile :: emitPattern [] lhs ++ .eq :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)
      (Or.inr rfl)
    simp only [emitEquation, List.isEmpty_nil, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_assoc] at hctx hl hr hb ⊢
    simp only [parseEquation, hctx, hl, hr, hb, bind, Except.bind, pure, Except.pure]
  | cons p ps =>
    have hctx := parseContext_emitContext ctx
      (.pipe :: emitCommaSep emitPremise (p :: ps) ++
        .turnstile :: emitPattern [] lhs ++ .eq :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)
      (Or.inl rfl)
    have hps : parseCommaSep parsePremiseTop (· == .turnstile)
        (emitCommaSep emitPremise (p :: ps) ++
          (.turnstile :: emitPattern [] lhs ++ .eq :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)) =
        .ok (p :: ps, .turnstile :: emitPattern [] lhs ++ .eq :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest) := by
      apply parseCommaSep_emitCommaSep parsePremiseTop emitPremise (· == .turnstile) (p :: ps) _ (by decide)
      · intro pr _
        obtain ⟨t, ts, he, hst⟩ := emitPremise_head pr
        exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro pr hpr r' hr'
        apply parsePremiseTop_emitPremise pr r' (hwf.1.1.1.2 pr hpr)
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
    simp only [emitEquation, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_assoc] at hctx hps hl hr hb ⊢
    simp only [parseEquation, hctx, hps, hl, hr, hb, bind, Except.bind, pure, Except.pure]

private theorem parseEquation_valid {ts rem : List Tok} {e : Equation}
    (hv : ValidToks ts) (h : parseEquation ts = .ok (e, rem)) :
    wfEquation e = true ∧ ValidToks rem := by
  unfold parseEquation at h
  split at h
  · rename_i nm rest
    cases hc : parseContext rest with
    | error err => simp [hc, bind, Except.bind] at h
    | ok q1 =>
      simp only [hc, bind, Except.bind] at h
      have ⟨hwc, hv1⟩ := parseContext_valid (validToks_tail (validToks_tail hv)) hc
      have hpremStep : ∀ (ps : List Premise) (rem2 : List Tok),
          (∀ p ∈ ps, wfPremise p = true) → ValidToks rem2 →
          (match rem2 with
           | .turnstile :: rem3 => do
               let (left, rem4) ← parsePatternTop [] rem3
               match rem4 with
               | .eq :: rem5 => do
                   let (right, rem6) ← parsePatternTop [] rem5
                   let (bindings, rem7) ← parseBindingSpec rem6
                   match rem7 with
                   | .semi :: rem8 =>
                       pure (({ name := nm, typeContext := q1.1, premises := ps, left, right, bindings } : Equation), rem8)
                   | _ => .error "expected ';' after equation"
               | _ => .error "expected '=' in equation"
           | _ => .error "expected '|-' in equation") = .ok (e, rem) →
          wfEquation e = true ∧ ValidToks rem := by
        intro ps rem2 hwps hv2 h'
        cases rem2 with
        | nil => cases h'
        | cons u ru =>
          cases u with
          | turnstile =>
            cases hl : parsePatternTop [] ru with
            | error err => simp [hl, bind, Except.bind] at h'
            | ok q3 =>
              simp only [hl, bind, Except.bind] at h'
              have ⟨hwl, hv3⟩ := parsePatternTop_valid (validToks_tail hv2) hl
              cases hq3 : q3.2 with
              | nil => simp [hq3] at h'
              | cons v rv =>
                simp only [hq3] at h'
                cases v with
                | eq =>
                  cases hr : parsePatternTop [] rv with
                  | error err => simp [hr] at h'
                  | ok q4 =>
                    simp only [hr] at h'
                    have ⟨hwr, hv4⟩ := parsePatternTop_valid (validToks_tail (hq3 ▸ hv3)) hr
                    cases hb : parseBindingSpec q4.2 with
                    | error err => simp [hb] at h'
                    | ok q5 =>
                      simp only [hb] at h'
                      have ⟨hwb, hv5⟩ := parseBindingSpec_valid hv4 hb
                      cases hq5 : q5.2 with
                      | nil => simp [hq5] at h'
                      | cons w rw' =>
                        simp only [hq5] at h'
                        cases w with
                        | semi =>
                          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
                          rcases h' with ⟨rfl, rfl⟩
                          refine ⟨?_, validToks_tail (hq5 ▸ hv5)⟩
                          simp only [wfEquation, Bool.and_eq_true, List.all_eq_true]
                          refine ⟨⟨⟨⟨hwc, hwps⟩, hwl⟩, hwr⟩, ?_⟩
                          cases hq : q5.1 with
                          | none => rfl
                          | some b => rw [hq] at hwb; exact hwb
                        | _ => cases h'
                | _ => cases h'
          | _ => cases h'
      split at h
      · rename_i ru hq1
        cases hp : parseCommaSep parsePremiseTop (· == .turnstile) ru with
        | error err => simp [hp] at h
        | ok q2 =>
          simp only [hp] at h
          have ⟨hwps, hv2⟩ := parseCommaSep_valid (fun _ _ _ hv' hp' => parsePremiseTop_valid hv' hp')
            (validToks_tail (hq1 ▸ hv1)) hp
          exact hpremStep q2.1 q2.2 hwps hv2 h
      · exact hpremStep [] q1.2 (fun _ hx => (by cases hx)) hv1 h
  · cases h

private theorem parseRewriteRule_emitRewriteRule (r : RewriteRule) (rest : List Tok)
    (hwf : wfRewriteRule r = true) :
    parseRewriteRule (emitRewriteRule r ++ rest) = .ok (r, rest) := by
  rcases r with ⟨nm, ctx, prems, lhs, rhs, binds⟩
  simp only [wfRewriteRule, Bool.and_eq_true, List.all_eq_true] at hwf
  have hl := parsePatternTop_emitPattern [] lhs
    (.tildeArrow :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)
    hwf.1.1.2 (by simp) (by simp)
  have hr := parsePatternTop_emitPattern [] rhs (emitBindingSpec binds ++ .semi :: rest) hwf.1.2
    (by cases binds <;> simp [emitBindingSpec])
    (by cases binds <;> simp [emitBindingSpec])
  have hb := parseBindingSpec_emit binds rest hwf.2
  cases prems with
  | nil =>
    have hctx := parseContext_emitContext ctx
      (.turnstile :: emitPattern [] lhs ++ .tildeArrow :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)
      (Or.inr rfl)
    simp only [emitRewriteRule, List.isEmpty_nil, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_assoc] at hctx hl hr hb ⊢
    simp only [parseRewriteRule, hctx, hl, hr, hb, bind, Except.bind, pure, Except.pure]
  | cons p ps =>
    have hctx := parseContext_emitContext ctx
      (.pipe :: emitCommaSep emitPremise (p :: ps) ++
        .turnstile :: emitPattern [] lhs ++ .tildeArrow :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)
      (Or.inl rfl)
    have hps : parseCommaSep parsePremiseTop (· == .turnstile)
        (emitCommaSep emitPremise (p :: ps) ++
          (.turnstile :: emitPattern [] lhs ++ .tildeArrow :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest)) =
        .ok (p :: ps, .turnstile :: emitPattern [] lhs ++ .tildeArrow :: emitPattern [] rhs ++ emitBindingSpec binds ++ .semi :: rest) := by
      apply parseCommaSep_emitCommaSep parsePremiseTop emitPremise (· == .turnstile) (p :: ps) _ (by decide)
      · intro pr _
        obtain ⟨t, ts, he, hst⟩ := emitPremise_head pr
        exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro pr hpr r' hr'
        apply parsePremiseTop_emitPremise pr r' (hwf.1.1.1.2 pr hpr)
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
    simp only [emitRewriteRule, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_assoc] at hctx hps hl hr hb ⊢
    simp only [parseRewriteRule, hctx, hps, hl, hr, hb, bind, Except.bind, pure, Except.pure]

private theorem parseRewriteRule_valid {ts rem : List Tok} {r : RewriteRule}
    (hv : ValidToks ts) (h : parseRewriteRule ts = .ok (r, rem)) :
    wfRewriteRule r = true ∧ ValidToks rem := by
  unfold parseRewriteRule at h
  split at h
  · rename_i nm rest
    cases hc : parseContext rest with
    | error err => simp [hc, bind, Except.bind] at h
    | ok q1 =>
      simp only [hc, bind, Except.bind] at h
      have ⟨hwc, hv1⟩ := parseContext_valid (validToks_tail (validToks_tail hv)) hc
      have hpremStep : ∀ (ps : List Premise) (rem2 : List Tok),
          (∀ p ∈ ps, wfPremise p = true) → ValidToks rem2 →
          (match rem2 with
           | .turnstile :: rem3 => do
               let (left, rem4) ← parsePatternTop [] rem3
               match rem4 with
               | .tildeArrow :: rem5 => do
                   let (right, rem6) ← parsePatternTop [] rem5
                   let (bindings, rem7) ← parseBindingSpec rem6
                   match rem7 with
                   | .semi :: rem8 =>
                       pure (({ name := nm, typeContext := q1.1, premises := ps, left, right, bindings } : RewriteRule), rem8)
                   | _ => .error "expected ';' after rewrite rule"
               | _ => .error "expected '~>' in rewrite rule"
           | _ => .error "expected '|-' in rewrite rule") = .ok (r, rem) →
          wfRewriteRule r = true ∧ ValidToks rem := by
        intro ps rem2 hwps hv2 h'
        cases rem2 with
        | nil => cases h'
        | cons u ru =>
          cases u with
          | turnstile =>
            cases hl : parsePatternTop [] ru with
            | error err => simp [hl, bind, Except.bind] at h'
            | ok q3 =>
              simp only [hl, bind, Except.bind] at h'
              have ⟨hwl, hv3⟩ := parsePatternTop_valid (validToks_tail hv2) hl
              cases hq3 : q3.2 with
              | nil => simp [hq3] at h'
              | cons v rv =>
                simp only [hq3] at h'
                cases v with
                | tildeArrow =>
                  cases hr : parsePatternTop [] rv with
                  | error err => simp [hr] at h'
                  | ok q4 =>
                    simp only [hr] at h'
                    have ⟨hwr, hv4⟩ := parsePatternTop_valid (validToks_tail (hq3 ▸ hv3)) hr
                    cases hb : parseBindingSpec q4.2 with
                    | error err => simp [hb] at h'
                    | ok q5 =>
                      simp only [hb] at h'
                      have ⟨hwb, hv5⟩ := parseBindingSpec_valid hv4 hb
                      cases hq5 : q5.2 with
                      | nil => simp [hq5] at h'
                      | cons w rw' =>
                        simp only [hq5] at h'
                        cases w with
                        | semi =>
                          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
                          rcases h' with ⟨rfl, rfl⟩
                          refine ⟨?_, validToks_tail (hq5 ▸ hv5)⟩
                          simp only [wfRewriteRule, Bool.and_eq_true, List.all_eq_true]
                          refine ⟨⟨⟨⟨hwc, hwps⟩, hwl⟩, hwr⟩, ?_⟩
                          cases hq : q5.1 with
                          | none => rfl
                          | some b => rw [hq] at hwb; exact hwb
                        | _ => cases h'
                | _ => cases h'
          | _ => cases h'
      split at h
      · rename_i ru hq1
        cases hp : parseCommaSep parsePremiseTop (· == .turnstile) ru with
        | error err => simp [hp] at h
        | ok q2 =>
          simp only [hp] at h
          have ⟨hwps, hv2⟩ := parseCommaSep_valid (fun _ _ _ hv' hp' => parsePremiseTop_valid hv' hp')
            (validToks_tail (hq1 ▸ hv1)) hp
          exact hpremStep q2.1 q2.2 hwps hv2 h
      · exact hpremStep [] q1.2 (fun _ hx => (by cases hx)) hv1 h
  · cases h

private theorem parseCanonicalInference_emit (i : CanonicalInference) (rest : List Tok)
    (hwf : wfCanonicalInference i = true) :
    parseCanonicalInference (emitCanonicalInference i ++ rest) = .ok (i, rest) := by
  rcases i with ⟨nm, ctx, prems, ⟨head, args⟩⟩
  simp only [wfCanonicalInference, wfJudgmentCall, Bool.and_eq_true, List.all_eq_true] at hwf
  have hargs : parseCommaSep (parsePatternTop []) (· == .rparen)
      (emitCommaSep (emitPattern []) args ++ (.rparen :: .semi :: rest)) =
      .ok (args, .rparen :: .semi :: rest) := by
    apply parseCommaSep_emitCommaSep (parsePatternTop []) (emitPattern []) (· == .rparen) args _ (by decide)
    · intro a _
      obtain ⟨t, ts, he, hst, _⟩ := emitPattern_head [] a
      exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
    · intro t ht; simp at ht; subst ht; rfl
    · intro a ha r' hr'
      apply parsePatternTop_emitPattern [] a r' (hwf.2.2 a ha)
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
      · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
  cases prems with
  | nil =>
    have hctx := parseContext_emitContext ctx
      (.turnstile :: .ident head :: .lparen :: emitCommaSep (emitPattern []) args ++ [.rparen, .semi] ++ rest)
      (Or.inr rfl)
    simp only [emitCanonicalInference, List.isEmpty_nil, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_assoc] at hctx hargs ⊢
    simp only [parseCanonicalInference, hctx, hargs, bind, Except.bind, pure, Except.pure]
  | cons p ps =>
    have hctx := parseContext_emitContext ctx
      (.pipe :: emitCommaSep emitCanonicalPremise (p :: ps) ++
        .turnstile :: .ident head :: .lparen :: emitCommaSep (emitPattern []) args ++ [.rparen, .semi] ++ rest)
      (Or.inl rfl)
    have hps : parseCommaSep parseCanonicalPremiseTop (· == .turnstile)
        (emitCommaSep emitCanonicalPremise (p :: ps) ++
          (.turnstile :: .ident head :: .lparen :: emitCommaSep (emitPattern []) args ++ [.rparen, .semi] ++ rest)) =
        .ok (p :: ps, .turnstile :: .ident head :: .lparen :: emitCommaSep (emitPattern []) args ++ [.rparen, .semi] ++ rest) := by
      apply parseCommaSep_emitCommaSep parseCanonicalPremiseTop emitCanonicalPremise (· == .turnstile) (p :: ps) _
        (by decide)
      · intro cp _
        cases cp with
        | negQuery _ _ => exact ⟨.ident "not", _, rfl, by decide⟩
        | base pr =>
          obtain ⟨t, ts, he, hst⟩ := emitPremise_head pr
          exact ⟨t, ts, he, by cases t <;> first | (cases hst; done) | rfl⟩
      · intro t ht; simp at ht; subst ht; rfl
      · intro cp hcp r' hr'
        apply parseCanonicalPremiseTop_emitCanonicalPremise cp r' (hwf.1.2 cp hcp)
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
        · rcases hr' with rfl | hcom <;> first | (simp; done) | simp [hcom]
    simp only [emitCanonicalInference, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_assoc] at hctx hps hargs ⊢
    simp only [parseCanonicalInference, hctx, hps, hargs, bind, Except.bind, pure, Except.pure]

private theorem parseCanonicalInference_valid {ts rem : List Tok} {i : CanonicalInference}
    (hv : ValidToks ts) (h : parseCanonicalInference ts = .ok (i, rem)) :
    wfCanonicalInference i = true ∧ ValidToks rem := by
  unfold parseCanonicalInference at h
  split at h
  · rename_i nm rest
    cases hc : parseContext rest with
    | error err => simp [hc, bind, Except.bind] at h
    | ok q1 =>
      simp only [hc, bind, Except.bind] at h
      have ⟨hwc, hv1⟩ := parseContext_valid (validToks_tail (validToks_tail hv)) hc
      have hpremStep : ∀ (ps : List CanonicalPremise) (rem2 : List Tok),
          (∀ p ∈ ps, wfCanonicalPremise p = true) → ValidToks rem2 →
          (match rem2 with
           | Tok.turnstile :: Tok.ident head :: Tok.lparen :: rem3 => do
               let (args, rem4) ← parseCommaSep (parsePatternTop []) (· == Tok.rparen) rem3
               match rem4 with
               | Tok.rparen :: Tok.semi :: rem5 =>
                   pure (({ name := nm, context := q1.1, premises := ps, conclusion := { head, args } } : CanonicalInference), rem5)
               | _ => .error "expected ');' after inference conclusion"
           | _ => .error "expected '|- head(...)' in inference") = .ok (i, rem) →
          wfCanonicalInference i = true ∧ ValidToks rem := by
        intro ps rem2 hwps hv2 h'
        split at h'
        · rename_i head rem3
          have hhead : isCanonIdent head = true := validToks_head (validToks_tail hv2)
          cases ha : parseCommaSep (parsePatternTop []) (· == Tok.rparen) rem3 with
          | error err => simp [ha, bind, Except.bind] at h'
          | ok q3 =>
            simp only [ha, bind, Except.bind] at h'
            have ⟨hwa, hv3⟩ := parseCommaSep_valid
              (fun _ _ _ hv' hp' => parsePatternTop_valid hv' hp')
              (validToks_tail (validToks_tail (validToks_tail hv2))) ha
            cases hq3 : q3.2 with
            | nil => simp [hq3] at h'
            | cons u1 ru1 =>
              simp only [hq3] at h'
              cases u1 with
              | rparen =>
                cases ru1 with
                | cons u2 ru2 =>
                  cases u2 with
                  | semi =>
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
                    rcases h' with ⟨rfl, rfl⟩
                    refine ⟨?_, validToks_tail (validToks_tail (hq3 ▸ hv3))⟩
                    simp only [wfCanonicalInference, wfJudgmentCall, Bool.and_eq_true, List.all_eq_true]
                    exact ⟨⟨hwc, hwps⟩, hhead, hwa⟩
                  | _ => cases h'
                | nil => cases h'
              | _ => cases h'
        · cases h'
      split at h
      · rename_i ru hq1
        cases hp : parseCommaSep parseCanonicalPremiseTop (· == .turnstile) ru with
        | error err => simp [hp] at h
        | ok q2 =>
          simp only [hp] at h
          have ⟨hwps, hv2⟩ := parseCommaSep_valid
            (fun _ _ _ hv' hp' => parseCanonicalPremiseTop_valid hv' hp')
            (validToks_tail (hq1 ▸ hv1)) hp
          exact hpremStep q2.1 q2.2 hwps hv2 h
      · exact hpremStep [] q1.2 (fun _ hx => (by cases hx)) hv1 h
  · cases h

/-! #### Optional Blocks, `parseModule` & Main Universal Pillar 1 Theorems -/

private theorem emitBlock_head_mem {α : Type} (title : String) (f : α → List Tok)
    (rows : List α) (rest : List Tok) (S : List Tok)
    (ht : Tok.ident title ∈ S) (hrest : ∀ t, rest.head? = some t → t ∈ S) :
    ∀ t, (emitBlock title f rows ++ rest).head? = some t → t ∈ S := by
  unfold emitBlock
  split
  · exact hrest
  · intro t ht'
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ht'
    subst ht'; exact ht

private theorem parseOptionalBlock_emitBlock {α : Type} (title : String)
    (parseRow : List Tok → Except String (α × List Tok))
    (emitRow : α → List Tok) (rows : List α) (rest : List Tok)
    (hrestNot : rest.head? ≠ some (.ident title))
    (hhead : ∀ r ∈ rows, ∃ t ts, emitRow r = t :: ts ∧ t ≠ .rbrace)
    (hrow : ∀ r ∈ rows, ∀ rem, parseRow (emitRow r ++ rem) = .ok (r, rem)) :
    parseOptionalBlock title parseRow (emitBlock title emitRow rows ++ rest) = .ok (rows, rest) := by
  cases rows with
  | nil =>
    simp only [emitBlock, List.isEmpty_nil, ↓reduceIte, List.nil_append]
    unfold parseOptionalBlock
    cases rest with
    | nil => rfl
    | cons t1 r1 =>
      cases t1 with
      | ident nm =>
        cases r1 with
        | nil => rfl
        | cons t2 r2 =>
          cases t2 with
          | lbrace =>
            have hne : nm ≠ title := by intro heq; subst heq; exact hrestNot rfl
            simp [beq_false_of_ne hne]
          | _ => rfl
      | _ => rfl
  | cons x xs =>
    have hrep := parseRepeatUntil_flatMap parseRow emitRow .rbrace (x :: xs) rest hhead hrow
    simp only [emitBlock, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_assoc,
      parseOptionalBlock, beq_self_eq_true, hrep, bind, Except.bind, pure, Except.pure]

private theorem parseOptionalBlock_valid {α : Type} {P : α → Prop} {title : String}
    {parseRow : List Tok → Except String (α × List Tok)}
    (hrow : ∀ ts r rem, ValidToks ts → parseRow ts = .ok (r, rem) → P r ∧ ValidToks rem)
    {ts rem : List Tok} {rows : List α} (hv : ValidToks ts)
    (h : parseOptionalBlock title parseRow ts = .ok (rows, rem)) :
    (∀ r ∈ rows, P r) ∧ ValidToks rem := by
  unfold parseOptionalBlock at h
  split at h
  · rename_i nm rest
    split at h
    · cases hr : parseRepeatUntil parseRow .rbrace rest with
      | error e => simp [hr, bind, Except.bind] at h
      | ok q =>
        simp only [hr, bind, Except.bind] at h
        have ⟨hrows, hvq⟩ := parseRepeatUntil_valid hrow (validToks_tail (validToks_tail hv)) hr
        cases hq : q.2 with
        | nil => simp [hq] at h
        | cons u ru =>
          simp only [hq] at h
          cases u with
          | rbrace =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hrows, validToks_tail (hq ▸ hvq)⟩
          | _ => cases h
    · cases h; exact ⟨fun _ hx => (by cases hx), hv⟩
  · cases h; exact ⟨fun _ hx => (by cases hx), hv⟩

theorem parseModule_emitCanonical (m : CanonicalHOModule) (hwf : WellFormedCanonical m = true) :
    parseModule (emitCanonical m) = .ok (m, []) := by
  rcases m with ⟨moduleName, theoryName, types, terms, relations, judgments, inferences, equations, rewrites⟩
  simp only [WellFormedCanonical, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, htypes⟩, hterms⟩, hrels⟩, hjudgs⟩, hinfs⟩, heqs⟩, hrws⟩ := hwf
  let footer : List Tok := [.rbrace, .ident "theory", .ident theoryName, .lparen, .rparen, .rbrace]
  let b7 := emitBlock "Rewrites" emitRewriteRule rewrites ++ footer
  let b6 := emitBlock "Equations" emitEquation equations ++ b7
  let b5 := emitBlock "Inferences" emitCanonicalInference inferences ++ b6
  let b4 := emitBlock "Judgments" emitJudgmentDecl judgments ++ b5
  let b3 := emitBlock "Relations" emitLogicRelationDecl relations ++ b4
  let b2 := emitBlock "Terms" emitGrammarRule terms ++ b3
  let b1 := emitBlock "Types" emitTypeDecl types ++ b2
  have hfoot : ∀ t, footer.head? = some t → t ∈ [Tok.rbrace] := by
    intro t ht; simp [footer] at ht; subst ht; simp
  have hb7m : ∀ t, b7.head? = some t → t ∈ [Tok.ident "Rewrites", .rbrace] :=
    emitBlock_head_mem "Rewrites" _ _ _ _ (by simp) (fun t ht => by
      have := hfoot t ht; simp at this; simp [this])
  have hb6m : ∀ t, b6.head? = some t → t ∈ [Tok.ident "Equations", .ident "Rewrites", .rbrace] :=
    emitBlock_head_mem "Equations" _ _ _ _ (by simp) (fun t ht => by
      have := hb7m t ht; simp at this ⊢; tauto)
  have hb5m : ∀ t, b5.head? = some t →
      t ∈ [Tok.ident "Inferences", .ident "Equations", .ident "Rewrites", .rbrace] :=
    emitBlock_head_mem "Inferences" _ _ _ _ (by simp) (fun t ht => by
      have := hb6m t ht; simp at this ⊢; tauto)
  have hb4m : ∀ t, b4.head? = some t →
      t ∈ [Tok.ident "Judgments", .ident "Inferences", .ident "Equations", .ident "Rewrites", .rbrace] :=
    emitBlock_head_mem "Judgments" _ _ _ _ (by simp) (fun t ht => by
      have := hb5m t ht; simp at this ⊢; tauto)
  have hb3m : ∀ t, b3.head? = some t →
      t ∈ [Tok.ident "Relations", .ident "Judgments", .ident "Inferences", .ident "Equations",
           .ident "Rewrites", .rbrace] :=
    emitBlock_head_mem "Relations" _ _ _ _ (by simp) (fun t ht => by
      have := hb4m t ht; simp at this ⊢; tauto)
  have hb2m : ∀ t, b2.head? = some t →
      t ∈ [Tok.ident "Terms", .ident "Relations", .ident "Judgments", .ident "Inferences",
           .ident "Equations", .ident "Rewrites", .rbrace] :=
    emitBlock_head_mem "Terms" _ _ _ _ (by simp) (fun t ht => by
      have := hb3m t ht; simp at this ⊢; tauto)
  have hp1 : parseOptionalBlock "Types" parseTypeDecl b1 = .ok (types, b2) :=
    parseOptionalBlock_emitBlock "Types" parseTypeDecl emitTypeDecl types b2
      (fun heq => by have := hb2m _ heq; simp at this)
      (fun d _ => by rcases d with ⟨nm, car⟩; cases car <;> exact ⟨.ident nm, _, rfl, fun h => by cases h⟩)
      (fun d _ rem => parseTypeDecl_emitTypeDecl d rem)
  have hp2 : parseOptionalBlock "Terms" parseGrammarRule b2 = .ok (terms, b3) :=
    parseOptionalBlock_emitBlock "Terms" parseGrammarRule emitGrammarRule terms b3
      (fun heq => by have := hb3m _ heq; simp at this)
      (fun r _ => ⟨.str r.label, _, rfl, fun h => by cases h⟩)
      (fun r hr rem => parseGrammarRule_emitGrammarRule r rem (hterms r hr))
  have hp3 : parseOptionalBlock "Relations" parseLogicRelationDecl b3 = .ok (relations, b4) :=
    parseOptionalBlock_emitBlock "Relations" parseLogicRelationDecl emitLogicRelationDecl relations b4
      (fun heq => by have := hb4m _ heq; simp at this)
      (fun d _ => ⟨.str d.name, _, rfl, fun h => by cases h⟩)
      (fun d _ rem => parseLogicRelationDecl_emitLogicRelationDecl d rem)
  have hp4 : parseOptionalBlock "Judgments" parseJudgmentDecl b4 = .ok (judgments, b5) :=
    parseOptionalBlock_emitBlock "Judgments" parseJudgmentDecl emitJudgmentDecl judgments b5
      (fun heq => by have := hb5m _ heq; simp at this)
      (fun d _ => by rcases d with ⟨nm, ins, outs, obs⟩; cases obs <;> cases outs <;> exact ⟨.ident nm, _, rfl, fun h => by cases h⟩)
      (fun d _ rem => parseJudgmentDecl_emitJudgmentDecl d rem)
  have hp5 : parseOptionalBlock "Inferences" parseCanonicalInference b5 = .ok (inferences, b6) :=
    parseOptionalBlock_emitBlock "Inferences" parseCanonicalInference emitCanonicalInference inferences b6
      (fun heq => by have := hb6m _ heq; simp at this)
      (fun i _ => ⟨.str i.name, _, rfl, fun h => by cases h⟩)
      (fun i hi rem => parseCanonicalInference_emit i rem (hinfs i hi))
  have hp6 : parseOptionalBlock "Equations" parseEquation b6 = .ok (equations, b7) :=
    parseOptionalBlock_emitBlock "Equations" parseEquation emitEquation equations b7
      (fun heq => by have := hb7m _ heq; simp at this)
      (fun e _ => ⟨.str e.name, _, rfl, fun h => by cases h⟩)
      (fun e he rem => parseEquation_emitEquation e rem (heqs e he))
  have hp7 : parseOptionalBlock "Rewrites" parseRewriteRule b7 = .ok (rewrites, footer) :=
    parseOptionalBlock_emitBlock "Rewrites" parseRewriteRule emitRewriteRule rewrites footer
      (fun heq => by have := hfoot _ heq; simp at this)
      (fun r _ => ⟨.str r.name, _, rfl, fun h => by cases h⟩)
      (fun r hr rem => parseRewriteRule_emitRewriteRule r rem (hrws r hr))
  have hcanon : emitCanonical (CanonicalHOModule.mk moduleName theoryName types terms relations
      judgments inferences equations rewrites) =
      .ident "Module" :: .ident moduleName :: .lbrace ::
      .ident "Theory" :: .ident theoryName :: .lparen :: .rparen :: .lbrace :: b1 := by
    simp only [emitCanonical, b1, b2, b3, b4, b5, b6, b7, footer,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hcanon]
  simp only [parseModule, hp1, hp2, hp3, hp4, hp5, hp6, hp7, footer,
    beq_self_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]

theorem parseModule_valid {ts rem : List Tok} {m : CanonicalHOModule}
    (hv : ValidToks ts) (h : parseModule ts = .ok (m, rem)) :
    WellFormedCanonical m = true ∧ ValidToks rem := by
  unfold parseModule at h
  split at h
  · rename_i moduleName theoryName rest
    have hmod : isCanonIdent moduleName = true := validToks_head (validToks_tail hv)
    have hthy : isCanonIdent theoryName = true :=
      validToks_head (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv))))
    have hv0 : ValidToks rest :=
      validToks_tail (validToks_tail (validToks_tail (validToks_tail
        (validToks_tail (validToks_tail (validToks_tail (validToks_tail hv)))))))
    cases h1 : parseOptionalBlock "Types" parseTypeDecl rest with
    | error e => simp [h1, bind, Except.bind] at h
    | ok q1 =>
      simp only [h1, bind, Except.bind] at h
      have ⟨hw1, hv1⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseTypeDecl_valid hv' hr) hv0 h1
      cases h2 : parseOptionalBlock "Terms" parseGrammarRule q1.2 with
      | error e => simp [h2] at h
      | ok q2 =>
        simp only [h2] at h
        have ⟨hw2, hv2⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseGrammarRule_valid hv' hr) hv1 h2
        cases h3 : parseOptionalBlock "Relations" parseLogicRelationDecl q2.2 with
        | error e => simp [h3] at h
        | ok q3 =>
          simp only [h3] at h
          have ⟨hw3, hv3⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseLogicRelationDecl_valid hv' hr) hv2 h3
          cases h4 : parseOptionalBlock "Judgments" parseJudgmentDecl q3.2 with
          | error e => simp [h4] at h
          | ok q4 =>
            simp only [h4] at h
            have ⟨hw4, hv4⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseJudgmentDecl_valid hv' hr) hv3 h4
            cases h5 : parseOptionalBlock "Inferences" parseCanonicalInference q4.2 with
            | error e => simp [h5] at h
            | ok q5 =>
              simp only [h5] at h
              have ⟨hw5, hv5⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseCanonicalInference_valid hv' hr) hv4 h5
              cases h6 : parseOptionalBlock "Equations" parseEquation q5.2 with
              | error e => simp [h6] at h
              | ok q6 =>
                simp only [h6] at h
                have ⟨hw6, hv6⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseEquation_valid hv' hr) hv5 h6
                cases h7 : parseOptionalBlock "Rewrites" parseRewriteRule q6.2 with
                | error e => simp [h7] at h
                | ok q7 =>
                  simp only [h7] at h
                  have ⟨hw7, hv7⟩ := parseOptionalBlock_valid (fun _ _ _ hv' hr => parseRewriteRule_valid hv' hr) hv6 h7
                  split at h
                  · rename_i entryName rem' hq7
                    split at h
                    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      refine ⟨?_, validToks_tail (validToks_tail (validToks_tail
                        (validToks_tail (validToks_tail (validToks_tail (hq7 ▸ hv7))))))⟩
                      simp only [WellFormedCanonical, Bool.and_eq_true, List.all_eq_true]
                      exact ⟨⟨⟨⟨⟨⟨⟨⟨hmod, hthy⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩
                    · cases h
                  · cases h
  · cases h

/-- **Main Pillar 1 Theorem (Exact Universal Round-Trip):**
For every well-formed resolved higher-order canonical module `m`, printing `m` and parsing the
resulting string recovers `m` identically, preserving every higher-order binder, binder display
name, continuation application, explicit substitution, collection, and rule metadata. -/
theorem parseCanonical_printCanonical (m : CanonicalHOModule)
    (hwf : WellFormedCanonical m = true) :
    parseCanonical (printCanonical m) = .ok m := by
  unfold parseCanonical printCanonical
  rw [lex_renderTokens (emitCanonical m) (emitCanonical_valid hwf)]
  simp only [bind, Except.bind, parseModule_emitCanonical m hwf, List.isEmpty_nil, ↓reduceIte,
    pure, Except.pure]

/-- Any module accepted by `parseCanonical` satisfies `WellFormedCanonical`. -/
theorem parseCanonical_wf {s : String} {m : CanonicalHOModule}
    (h : parseCanonical s = .ok m) :
    WellFormedCanonical m = true := by
  unfold parseCanonical at h
  cases hl : lex s with
  | error e => simp [hl, bind, Except.bind] at h
  | ok ts =>
    simp only [hl, bind, Except.bind] at h
    have hv : ValidToks ts := lex_valid hl
    cases hm : parseModule ts with
    | error e => simp [hm] at h
    | ok q =>
      simp only [hm] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact (parseModule_valid hv hm).1
      · cases h

/-- **Exact Canonical Idempotence:**
Re-printing any parsed canonical module parses back to the identical AST and re-prints to the
identical canonical string. -/
theorem printCanonical_parseCanonical_roundtrip {s : String} {m : CanonicalHOModule}
    (h : parseCanonical s = .ok m) :
    parseCanonical (printCanonical m) = .ok m ∧
    (∀ m', parseCanonical (printCanonical m) = .ok m' → printCanonical m' = printCanonical m) := by
  have hrt := parseCanonical_printCanonical m (parseCanonical_wf h)
  refine ⟨hrt, fun m' hm' => ?_⟩
  rw [hrt] at hm'
  cases hm'
  rfl

/-- `printCanonical` is injective on all well-formed canonical higher-order modules. -/
theorem printCanonical_injective {m₁ m₂ : CanonicalHOModule}
    (h1 : WellFormedCanonical m₁ = true) (h2 : WellFormedCanonical m₂ = true)
    (heq : printCanonical m₁ = printCanonical m₂) :
    m₁ = m₂ := by
  have hrt1 := parseCanonical_printCanonical m₁ h1
  have hrt2 := parseCanonical_printCanonical m₂ h2
  rw [heq, hrt2] at hrt1
  cases hrt1
  rfl

/-! ## Section 7: Stratified `not p(x)` Premise Semantics & Finite-Ground Complement Equivalence -/

/-! ### 7A. Closed-Signature Ground Terms & Acyclic Finite-Ground Carriers -/

/-- Extract base parameter sorts of a first-order algebraic constructor rule. Any rule with a
higher-order abstraction, arrow, multi-binder, or collection parameter returns `none`, ensuring
that `FiniteGroundSort` never erroneously claims a higher-order sort has a finite algebraic
ground carrier. -/
def simpleBaseParamSorts? : List TermParam → Option (List String)
  | [] => some []
  | .simple _ (.base s) :: ps => (simpleBaseParamSorts? ps).map (s :: ·)
  | _ :: _ => none

mutual
  /-- Closed-signature ground terms generated by a finite list of grammar rules `G`. -/
  inductive GroundTerm (G : List GrammarRule) : String → Pattern → Prop where
    | ctor {r : GrammarRule} {argSorts : List String} {args : List Pattern}
        (hmem : r ∈ G)
        (hparams : simpleBaseParamSorts? r.params = some argSorts)
        (hargs : GroundTerms G argSorts args) :
        GroundTerm G r.category (.apply r.label args)

  inductive GroundTerms (G : List GrammarRule) : List String → List Pattern → Prop where
    | nil : GroundTerms G [] []
    | cons {s : String} {ss : List String} {t : Pattern} {ts : List Pattern}
        (ht : GroundTerm G s t) (hts : GroundTerms G ss ts) :
        GroundTerms G (s :: ss) (t :: ts)
end

/-- All grammar rules in `G` producing sort `S`. -/
def rulesForSort (G : List GrammarRule) (S : String) : List GrammarRule :=
  G.filter fun r => r.category == S

/-- Acyclic rank-`k` finite-ground sort check: sort `S` has finite ground rank `≤ k` iff `k ≥ 1`
and every constructor in `G` producing `S` is first-order algebraic with all argument sorts having
strictly smaller rank `≤ k - 1`. -/
def isFiniteGroundSortAt (G : List GrammarRule) : Nat → String → Bool
  | 0, _ => false
  | k + 1, S =>
      (rulesForSort G S).all fun r =>
        match simpleBaseParamSorts? r.params with
        | none => false
        | some argSorts => argSorts.all (isFiniteGroundSortAt G k)

/-- A sort `S` in closed signature `G` has a finite ground carrier when it satisfies the acyclic
finite-ground criterion at some rank `k`. -/
def FiniteGroundSort (G : List GrammarRule) (S : String) : Prop :=
  ∃ k, isFiniteGroundSortAt G k S = true

theorem isFiniteGroundSortAt_mono {G : List GrammarRule} {k₁ k₂ : Nat} {S : String}
    (hle : k₁ ≤ k₂) (h : isFiniteGroundSortAt G k₁ S = true) :
    isFiniteGroundSortAt G k₂ S = true := by
  induction k₁ generalizing k₂ S with
  | zero => cases h
  | succ j ih =>
    cases k₂ with
    | zero => omega
    | succ m =>
      simp only [isFiniteGroundSortAt, List.all_eq_true] at h ⊢
      intro r hr
      have hrule := h r hr
      cases hps : simpleBaseParamSorts? r.params with
      | none => rw [hps] at hrule; cases hrule
      | some argSorts =>
        rw [hps] at hrule
        simp only [List.all_eq_true] at hrule ⊢
        intro s hs
        exact ih (by omega) (hrule s hs)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
    have hih := nodup_length_le_of_subset as (ys.erase a) hnd.2 hsub'
    have hlen : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 1 ≤ ys.length := by
      cases ys with
      | nil => cases ha
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

private theorem exists_min_rank (G : List GrammarRule) (S : String) {m : Nat}
    (hm : isFiniteGroundSortAt G m S = true) :
    ∃ r, r ≤ m ∧ isFiniteGroundSortAt G r S = true ∧
      ∀ j < r, isFiniteGroundSortAt G j S = false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ j < m, isFiniteGroundSortAt G j S = true
    · rcases h with ⟨j, hlt, hj⟩
      obtain ⟨r, hrle, hrt, hmin⟩ := ih j hlt hj
      exact ⟨r, by omega, hrt, hmin⟩
    · refine ⟨m, Nat.le_refl _, hm, fun j hlt => ?_⟩
      cases hval : isFiniteGroundSortAt G j S with
      | false => rfl
      | true => exact False.elim (h ⟨j, hlt, hval⟩)

private theorem exists_false_of_all_false {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = false → ∃ x ∈ xs, p x = false
  | [], h => by cases h
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    rcases h with hx | hxs
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨y, hy, hp⟩ := exists_false_of_all_false hxs
      exact ⟨y, by simp [hy], hp⟩

private theorem finiteGroundSort_chain (G : List GrammarRule) :
    ∀ (k : Nat) (S : String) (r : Nat),
      isFiniteGroundSortAt G r S = true →
      (∀ j < r, isFiniteGroundSortAt G j S = false) →
      k < r →
      ∃ (chain : List String),
        chain.length = k ∧
        chain.Nodup ∧
        (∀ x ∈ chain, x ∈ G.map (·.category)) ∧
        (∀ x ∈ chain, isFiniteGroundSortAt G r x = true) := by
  intro k
  induction k with
  | zero =>
    intro S r _ _ _
    exact ⟨[], rfl, List.nodup_nil, fun _ hx => (by cases hx), fun _ hx => (by cases hx)⟩
  | succ k' ih =>
    intro S r hr hmin hlt
    cases r with
    | zero => omega
    | succ r' =>
      have hkFalse : isFiniteGroundSortAt G (k' + 1) S = false := hmin (k' + 1) hlt
      obtain ⟨rule, hruleMem, hruleFalse⟩ := exists_false_of_all_false hkFalse
      have hruleFilt := List.mem_filter.mp hruleMem
      have hcatEq : rule.category = S := beq_iff_eq.mp hruleFilt.2
      have hSinG : S ∈ G.map (·.category) := List.mem_map.mpr ⟨rule, hruleFilt.1, hcatEq⟩
      have hruleTrue := (List.all_eq_true.mp hr) rule hruleMem
      cases hps : simpleBaseParamSorts? rule.params with
      | none => rw [hps] at hruleTrue; cases hruleTrue
      | some argSorts =>
        rw [hps] at hruleTrue hruleFalse
        simp only [List.all_eq_true] at hruleTrue
        obtain ⟨S', hS'mem, hS'kFalse⟩ := exists_false_of_all_false hruleFalse
        have hS'r'True : isFiniteGroundSortAt G r' S' = true := hruleTrue S' hS'mem
        obtain ⟨r₂, hr₂le, hr₂True, hr₂Min⟩ := exists_min_rank G S' hS'r'True
        have hklt₂ : k' < r₂ := by
          by_cases hle : r₂ ≤ k'
          · have := isFiniteGroundSortAt_mono hle hr₂True
            rw [hS'kFalse] at this; cases this
          · omega
        obtain ⟨chain', hlen', hnd', hsub', hr₂All⟩ := ih S' r₂ hr₂True hr₂Min hklt₂
        have hSnotMem : S ∉ chain' := by
          intro hmem
          have hSr₂ := hr₂All S hmem
          have hSr₂False := hmin r₂ (by omega)
          rw [hSr₂] at hSr₂False; cases hSr₂False
        refine ⟨S :: chain', by simp [hlen'], List.nodup_cons.mpr ⟨hSnotMem, hnd'⟩, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact hSinG
          · exact hsub' x hxm
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact hr
          · exact isFiniteGroundSortAt_mono (by omega) (hr₂All x hxm)

/-- Exact rank stabilization: a sort satisfies `FiniteGroundSort G S` iff the decidable rank check
succeeds at rank `G.length + 1`. -/
theorem finiteGroundSort_stabilizes {G : List GrammarRule} {S : String} :
    FiniteGroundSort G S ↔ isFiniteGroundSortAt G (G.length + 1) S = true := by
  constructor
  · intro ⟨m, hm⟩
    obtain ⟨r, _, hrTrue, hrMin⟩ := exists_min_rank G S hm
    by_cases hle : r ≤ G.length + 1
    · exact isFiniteGroundSortAt_mono hle hrTrue
    · obtain ⟨chain, hlen, hnd, hsub, _⟩ := finiteGroundSort_chain G (G.length + 1) S r hrTrue hrMin (by omega)
      have hbound := nodup_length_le_of_subset chain (G.map (·.category)) hnd hsub
      simp only [List.length_map] at hbound
      omega
  · intro h
    exact ⟨G.length + 1, h⟩

/-- Finite Cartesian product of lists. -/
def cartesianProduct {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (cartesianProduct xss).map (x :: ·)

/-- Compute all ground terms of sort `S` of constructor height `≤ k`. -/
def groundCarrierAt (G : List GrammarRule) : Nat → String → List Pattern
  | 0, _ => []
  | k + 1, S =>
      (rulesForSort G S).flatMap fun r =>
        match simpleBaseParamSorts? r.params with
        | none => []
        | some argSorts =>
            (cartesianProduct (argSorts.map (groundCarrierAt G k))).map (.apply r.label)

/-- Compute the complete closed ground carrier of sort `S` in signature `G`. -/
def groundCarrier (G : List GrammarRule) (S : String) : List Pattern :=
  groundCarrierAt G (G.length + 1) S

private theorem mem_cartesianProduct_groundTerms (G : List GrammarRule) (k : Nat)
    (hsound : ∀ s t, t ∈ groundCarrierAt G k s → GroundTerm G s t) :
    ∀ (sorts : List String) (args : List Pattern),
      args ∈ cartesianProduct (sorts.map (groundCarrierAt G k)) →
      GroundTerms G sorts args
  | [], args, hmem => by
    simp only [List.map_nil, cartesianProduct, List.mem_singleton] at hmem
    subst hmem; exact .nil
  | s :: ss, args, hmem => by
    simp only [List.map_cons, cartesianProduct, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨x, hx, xs, hxs, rfl⟩
    exact .cons (hsound s x hx) (mem_cartesianProduct_groundTerms G k hsound ss xs hxs)

private theorem groundTerms_mem_cartesianProduct (G : List GrammarRule) (k : Nat)
    (hcomp : ∀ s t, isFiniteGroundSortAt G k s = true → GroundTerm G s t → t ∈ groundCarrierAt G k s) :
    ∀ {sorts : List String} {args : List Pattern},
      GroundTerms G sorts args →
      (∀ s ∈ sorts, isFiniteGroundSortAt G k s = true) →
      args ∈ cartesianProduct (sorts.map (groundCarrierAt G k))
  | [], [], .nil, _ => by simp [cartesianProduct]
  | s :: ss, t :: ts, .cons ht hts, hall => by
    simp only [List.map_cons, cartesianProduct, List.mem_flatMap, List.mem_map]
    refine ⟨t, hcomp s t (hall s (by simp)) ht, ts,
      groundTerms_mem_cartesianProduct G k hcomp hts (fun x hx => hall x (by simp [hx])), rfl⟩

/-- Every term enumerated by `groundCarrierAt` is a genuine closed `GroundTerm`. -/
theorem mem_groundCarrierAt_sound {G : List GrammarRule} :
    ∀ (k : Nat) (S : String) (t : Pattern),
      t ∈ groundCarrierAt G k S → GroundTerm G S t
  | 0, _, _, h => by cases h
  | k + 1, S, t, h => by
    simp only [groundCarrierAt, List.mem_flatMap] at h
    rcases h with ⟨r, hrMem, htMem⟩
    have hrFilt := List.mem_filter.mp hrMem
    have hcat : r.category = S := beq_iff_eq.mp hrFilt.2
    cases hps : simpleBaseParamSorts? r.params with
    | none => rw [hps] at htMem; cases htMem
    | some argSorts =>
      rw [hps] at htMem
      simp only [List.mem_map] at htMem
      rcases htMem with ⟨args, hargsMem, rfl⟩
      rw [← hcat]
      exact .ctor hrFilt.1 hps
        (mem_cartesianProduct_groundTerms G k (mem_groundCarrierAt_sound k) argSorts args hargsMem)

mutual
  private theorem groundTerm_mem_groundCarrierAt {G : List GrammarRule} {S : String} {t : Pattern}
      (ht : GroundTerm G S t) :
      ∀ k, isFiniteGroundSortAt G k S = true → t ∈ groundCarrierAt G k S := by
    cases ht with
    | @ctor r argSorts args hmem hparams hargs =>
      intro k hk
      cases k with
      | zero => cases hk
      | succ k' =>
        have hrFilt : r ∈ rulesForSort G r.category :=
          List.mem_filter.mpr ⟨hmem, beq_self_eq_true _⟩
        have hrule := (List.all_eq_true.mp hk) r hrFilt
        rw [hparams] at hrule
        simp only [List.all_eq_true] at hrule
        simp only [groundCarrierAt, List.mem_flatMap]
        refine ⟨r, hrFilt, ?_⟩
        rw [hparams]
        simp only [List.mem_map]
        exact ⟨args, groundTerms_mem_groundCarrierAt hargs k' hrule, rfl⟩

  private theorem groundTerms_mem_groundCarrierAt {G : List GrammarRule} {sorts : List String}
      {args : List Pattern} (hts : GroundTerms G sorts args) :
      ∀ k, (∀ s ∈ sorts, isFiniteGroundSortAt G k s = true) →
        args ∈ cartesianProduct (sorts.map (groundCarrierAt G k)) := by
    cases hts with
    | nil =>
      intro k _; simp [cartesianProduct]
    | cons ht hts' =>
      intro k hall
      simp only [List.map_cons, cartesianProduct, List.mem_flatMap, List.mem_map]
      exact ⟨_, groundTerm_mem_groundCarrierAt ht k (hall _ (by simp)), _,
        groundTerms_mem_groundCarrierAt hts' k (fun x hx => hall x (by simp [hx])), rfl⟩
end

/-- **Exact Closed Finite-Ground Carrier Characterization:**
Whenever sort `S` satisfies `FiniteGroundSort G S`, `groundCarrier G S` enumerates the exact set
of closed ground terms of sort `S`. -/
theorem mem_groundCarrier_iff {G : List GrammarRule} {S : String}
    (hfin : FiniteGroundSort G S) (t : Pattern) :
    t ∈ groundCarrier G S ↔ GroundTerm G S t := by
  constructor
  · exact mem_groundCarrierAt_sound (G.length + 1) S t
  · intro ht
    exact groundTerm_mem_groundCarrierAt ht (G.length + 1)
      (finiteGroundSort_stabilizes.mp hfin)

/-- True iff sort `S` is declared in `types` and every declaration of `S` has algebraic `.ast`
carrier (rejecting undeclared sorts and builtin/token carriers such as `String`, `Int`, `Bool`,
`label`, `raw`, `proofTok`, `path`). -/
def isAstDeclaredSort (types : List TypeDecl) (S : String) : Bool :=
  types.any (fun d => d.name == S) &&
  types.all (fun d => d.name != S || d.carrier == .ast)

/-- Module-aware rank-`k` finite-ground sort check: sort `S` has finite ground rank `≤ k` in
resolved module `m` iff `k ≥ 1`, `S` is declared in `m.types` with `.ast` carrier, and every
constructor producing `S` in `m.terms` is first-order algebraic with all argument sorts
satisfying the same `.ast`-guarded criterion at rank `k - 1` (ensuring every sort reachable from
`S` through constructor parameters has `.ast` carrier and no cycles). -/
def isFiniteGroundSortInModuleAt (m : CanonicalHOModule) : Nat → String → Bool
  | 0, _ => false
  | k + 1, S =>
      isAstDeclaredSort m.types S &&
      (rulesForSort m.terms S).all fun r =>
        match simpleBaseParamSorts? r.params with
        | none => false
        | some argSorts => argSorts.all (isFiniteGroundSortInModuleAt m k)

/-- Computable module-level finite-ground sort checker evaluated at stabilized rank
`m.terms.length + 1`. -/
def isFiniteGroundSortInModule (m : CanonicalHOModule) (S : String) : Bool :=
  isFiniteGroundSortInModuleAt m (m.terms.length + 1) S

/-- Module-aware finite-ground sort predicate: `S` and every sort reachable from `S` through
constructor parameters in `m.terms` is declared in `m.types` with `.ast` carrier, and `S` is
acyclic first-order finite-ground in `m.terms`. -/
def FiniteGroundSortInModule (m : CanonicalHOModule) (S : String) : Prop :=
  ∃ k, isFiniteGroundSortInModuleAt m k S = true

theorem isFiniteGroundSortInModuleAt_mono {m : CanonicalHOModule} {k₁ k₂ : Nat} {S : String}
    (hle : k₁ ≤ k₂) (h : isFiniteGroundSortInModuleAt m k₁ S = true) :
    isFiniteGroundSortInModuleAt m k₂ S = true := by
  induction k₁ generalizing k₂ S with
  | zero => cases h
  | succ j ih =>
    cases k₂ with
    | zero => omega
    | succ k' =>
      simp only [isFiniteGroundSortInModuleAt, Bool.and_eq_true, List.all_eq_true] at h ⊢
      refine ⟨h.1, fun r hr => ?_⟩
      have hrule := h.2 r hr
      cases hps : simpleBaseParamSorts? r.params with
      | none => rw [hps] at hrule; cases hrule
      | some argSorts =>
        rw [hps] at hrule
        simp only [List.all_eq_true] at hrule ⊢
        intro s hs
        exact ih (by omega) (hrule s hs)

theorem isFiniteGroundSortInModuleAt_implies_ast {m : CanonicalHOModule} {k : Nat} {S : String}
    (h : isFiniteGroundSortInModuleAt m k S = true) :
    isAstDeclaredSort m.types S = true := by
  cases k with
  | zero => cases h
  | succ j =>
    simp only [isFiniteGroundSortInModuleAt, Bool.and_eq_true] at h
    exact h.1

theorem isFiniteGroundSortInModuleAt_implies_at {m : CanonicalHOModule} :
    ∀ {k : Nat} {S : String},
      isFiniteGroundSortInModuleAt m k S = true →
      isFiniteGroundSortAt m.terms k S = true
  | 0, _, h => by cases h
  | k + 1, S, h => by
    simp only [isFiniteGroundSortInModuleAt, Bool.and_eq_true, List.all_eq_true] at h
    simp only [isFiniteGroundSortAt, List.all_eq_true]
    intro r hr
    have hrule := h.2 r hr
    cases hps : simpleBaseParamSorts? r.params with
    | none => rw [hps] at hrule; cases hrule
    | some argSorts =>
      rw [hps] at hrule
      simp only [List.all_eq_true] at hrule ⊢
      intro s hs
      exact isFiniteGroundSortInModuleAt_implies_at (hrule s hs)

/-- Every module-guarded finite-ground sort is a signature-level `FiniteGroundSort`. -/
theorem finiteGroundSortInModule_implies_finiteGroundSort {m : CanonicalHOModule} {S : String}
    (h : FiniteGroundSortInModule m S) :
    FiniteGroundSort m.terms S :=
  let ⟨k, hk⟩ := h
  ⟨k, isFiniteGroundSortInModuleAt_implies_at hk⟩

/-- Every module-guarded finite-ground sort must be declared in `m.types` with `.ast` carrier. -/
theorem finiteGroundSortInModule_implies_ast {m : CanonicalHOModule} {S : String}
    (h : FiniteGroundSortInModule m S) :
    isAstDeclaredSort m.types S = true :=
  let ⟨_, hk⟩ := h
  isFiniteGroundSortInModuleAt_implies_ast hk

private theorem exists_min_rank_inModule (m : CanonicalHOModule) (S : String) {bound : Nat}
    (hb : isFiniteGroundSortInModuleAt m bound S = true) :
    ∃ r, r ≤ bound ∧ isFiniteGroundSortInModuleAt m r S = true ∧
      ∀ j < r, isFiniteGroundSortInModuleAt m j S = false := by
  induction bound using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j < n, isFiniteGroundSortInModuleAt m j S = true
    · rcases h with ⟨j, hlt, hj⟩
      obtain ⟨r, hrle, hrt, hmin⟩ := ih j hlt hj
      exact ⟨r, by omega, hrt, hmin⟩
    · refine ⟨n, Nat.le_refl _, hb, fun j hlt => ?_⟩
      cases hval : isFiniteGroundSortInModuleAt m j S with
      | false => rfl
      | true => exact False.elim (h ⟨j, hlt, hval⟩)

private theorem finiteGroundSortInModule_chain (m : CanonicalHOModule) :
    ∀ (k : Nat) (S : String) (r : Nat),
      isFiniteGroundSortInModuleAt m r S = true →
      (∀ j < r, isFiniteGroundSortInModuleAt m j S = false) →
      k < r →
      ∃ (chain : List String),
        chain.length = k ∧
        chain.Nodup ∧
        (∀ x ∈ chain, x ∈ m.terms.map (·.category)) ∧
        (∀ x ∈ chain, isFiniteGroundSortInModuleAt m r x = true) := by
  intro k
  induction k with
  | zero =>
    intro S r _ _ _
    exact ⟨[], rfl, List.nodup_nil, fun _ hx => (by cases hx), fun _ hx => (by cases hx)⟩
  | succ k' ih =>
    intro S r hr hmin hlt
    cases r with
    | zero => omega
    | succ r' =>
      have hast : isAstDeclaredSort m.types S = true := isFiniteGroundSortInModuleAt_implies_ast hr
      have hkFalse : isFiniteGroundSortInModuleAt m (k' + 1) S = false := hmin (k' + 1) hlt
      simp only [isFiniteGroundSortInModuleAt, hast, Bool.true_and] at hkFalse
      obtain ⟨rule, hruleMem, hruleFalse⟩ := exists_false_of_all_false hkFalse
      have hruleFilt := List.mem_filter.mp hruleMem
      have hcatEq : rule.category = S := beq_iff_eq.mp hruleFilt.2
      have hSinG : S ∈ m.terms.map (·.category) := List.mem_map.mpr ⟨rule, hruleFilt.1, hcatEq⟩
      have hrRules := (Bool.and_eq_true _ _).mp hr
      have hruleTrue := (List.all_eq_true.mp hrRules.2) rule hruleMem
      cases hps : simpleBaseParamSorts? rule.params with
      | none => rw [hps] at hruleTrue; cases hruleTrue
      | some argSorts =>
        rw [hps] at hruleTrue hruleFalse
        simp only [List.all_eq_true] at hruleTrue
        obtain ⟨S', hS'mem, hS'kFalse⟩ := exists_false_of_all_false hruleFalse
        have hS'r'True : isFiniteGroundSortInModuleAt m r' S' = true := hruleTrue S' hS'mem
        obtain ⟨r₂, hr₂le, hr₂True, hr₂Min⟩ := exists_min_rank_inModule m S' hS'r'True
        have hklt₂ : k' < r₂ := by
          by_cases hle : r₂ ≤ k'
          · have := isFiniteGroundSortInModuleAt_mono hle hr₂True
            rw [hS'kFalse] at this; cases this
          · omega
        obtain ⟨chain', hlen', hnd', hsub', hr₂All⟩ := ih S' r₂ hr₂True hr₂Min hklt₂
        have hSnotMem : S ∉ chain' := by
          intro hmem
          have hSr₂ := hr₂All S hmem
          have hSr₂False := hmin r₂ (by omega)
          rw [hSr₂] at hSr₂False; cases hSr₂False
        refine ⟨S :: chain', by simp [hlen'], List.nodup_cons.mpr ⟨hSnotMem, hnd'⟩, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact hSinG
          · exact hsub' x hxm
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact hr
          · exact isFiniteGroundSortInModuleAt_mono (by omega) (hr₂All x hxm)

/-- Exact rank stabilization for module-aware finite-ground sorts: `FiniteGroundSortInModule m S`
is equivalent to the computable checker `isFiniteGroundSortInModule m S = true`. -/
theorem finiteGroundSortInModule_stabilizes {m : CanonicalHOModule} {S : String} :
    FiniteGroundSortInModule m S ↔ isFiniteGroundSortInModule m S = true := by
  constructor
  · intro ⟨b, hb⟩
    obtain ⟨r, _, hrTrue, hrMin⟩ := exists_min_rank_inModule m S hb
    by_cases hle : r ≤ m.terms.length + 1
    · exact isFiniteGroundSortInModuleAt_mono hle hrTrue
    · obtain ⟨chain, hlen, hnd, hsub, _⟩ :=
        finiteGroundSortInModule_chain m (m.terms.length + 1) S r hrTrue hrMin (by omega)
      have hbound := nodup_length_le_of_subset chain (m.terms.map (·.category)) hnd hsub
      simp only [List.length_map] at hbound
      omega
  · intro h
    exact ⟨m.terms.length + 1, h⟩

/-- Lifted closed finite-ground carrier characterization for module-guarded sorts. -/
theorem mem_groundCarrier_iff_inModule {m : CanonicalHOModule} {S : String}
    (hfin : FiniteGroundSortInModule m S) (t : Pattern) :
    t ∈ groundCarrier m.terms S ↔ GroundTerm m.terms S t :=
  mem_groundCarrier_iff (finiteGroundSortInModule_implies_finiteGroundSort hfin) t

/-! ### 7B. Stratified Positive/Negative Horn Semantics & Exact Complement Equivalence -/

/-- A ground literal in a stratified Horn program: positive query or sort-typed negative query. -/
inductive StratLiteral where
  | pos (rel : String) (args : List Pattern)
  | neg (rel : String) (sort : String) (arg : Pattern)
  deriving DecidableEq, Repr

/-- One ground rule in a stratified Horn program. -/
structure StratRule where
  headRel : String
  headArgs : List Pattern
  body : List StratLiteral
  deriving DecidableEq, Repr

/-- Stratification condition: every positive premise stays at or below the head stratum, while every
negative premise `not q(x)` lies in a strictly lower stratum than the head relation. -/
def ValidStratification (prog : List StratRule) (rank : String → Nat) : Prop :=
  ∀ r ∈ prog, ∀ lit ∈ r.body,
    match lit with
    | .pos q _ => rank q ≤ rank r.headRel
    | .neg q _ _ => rank q < rank r.headRel

/-- Least-fixed-point derivation at stratum `k`, given fixed interpretation `lower` for all strictly
lower strata `< k`. -/
inductive StratumDerives (G : List GrammarRule) (prog : List StratRule) (rank : String → Nat)
    (k : Nat) (lower : String → List Pattern → Prop) : String → List Pattern → Prop where
  | rule {r : StratRule}
      (hmem : r ∈ prog)
      (hrank : rank r.headRel = k)
      (hposLow : ∀ q args, .pos q args ∈ r.body → rank q < k → lower q args)
      (hposEq : ∀ q args, .pos q args ∈ r.body → ¬ rank q < k →
        StratumDerives G prog rank k lower q args)
      (hneg : ∀ q S arg, .neg q S arg ∈ r.body → GroundTerm G S arg ∧ ¬ lower q [arg]) :
      StratumDerives G prog rank k lower r.headRel r.headArgs

/-- Canonical stratified model up to stratum `k`. -/
def StratifiedAt (G : List GrammarRule) (prog : List StratRule) (rank : String → Nat) :
    Nat → String → List Pattern → Prop
  | 0, rel, args => StratumDerives G prog rank 0 (fun _ _ => False) rel args
  | k + 1, rel, args =>
      if rank rel ≤ k then StratifiedAt G prog rank k rel args
      else StratumDerives G prog rank (k + 1) (StratifiedAt G prog rank k) rel args

/-- Stratified derivability of `rel(args)` in a stratified program `prog` over closed signature `G`. -/
def StratifiedDerives (G : List GrammarRule) (prog : List StratRule) (rank : String → Nat)
    (rel : String) (args : List Pattern) : Prop :=
  StratifiedAt G prog rank (rank rel) rel args

/-- One negation-free positive Horn rule (as consumed directly by positive OSLF inference). -/
structure PosRule where
  headRel : String
  headArgs : List Pattern
  body : List (String × List Pattern)
  deriving DecidableEq, Repr

/-- Purely positive Horn derivability (zero negation). -/
inductive PositiveDerives (prog : List PosRule) : String → List Pattern → Prop where
  | rule {r : PosRule}
      (hmem : r ∈ prog)
      (hbody : ∀ p ∈ r.body, PositiveDerives prog p.1 p.2) :
      PositiveDerives prog r.headRel r.headArgs

theorem PositiveDerives.inv {prog : List PosRule} {rel : String} {args : List Pattern}
    (h : PositiveDerives prog rel args) :
    ∃ r ∈ prog, r.headRel = rel ∧ r.headArgs = args ∧
      ∀ p ∈ r.body, PositiveDerives prog p.1 p.2 := by
  cases h with
  | @rule r hmem hbody => exact ⟨r, hmem, rfl, rfl, hbody⟩

/-- Computable finite-ground complement list for a decidable predicate `decP` on closed sort `S`. -/
def complementTerms (G : List GrammarRule) (S : String) (decP : Pattern → Bool) : List Pattern :=
  (groundCarrier G S).filter fun t => !decP t

/-- Computable positive fact rules enumerating the finite-ground complement `notRel(t)` for every
`t ∈ groundCarrier G S` with `decP t = false`. -/
def complementFacts (G : List GrammarRule) (S : String) (notRel : String)
    (decP : Pattern → Bool) : List PosRule :=
  (complementTerms G S decP).map fun t => { headRel := notRel, headArgs := [t], body := [] }

/-- **Main Pillar 2 Theorem (Exact Finite-Ground Complement Equivalence):**
For any closed canonical signature `G`, finite-ground sort `S`, and predicate `P` decided on
`GroundTerm G S` by `decP`, membership in `complementTerms G S decP` is both sound and complete
for `¬ P t`. -/
theorem finite_ground_not_iff_complement
    {G : List GrammarRule} {S : String}
    (hfin : FiniteGroundSort G S)
    {P : Pattern → Prop} {decP : Pattern → Bool}
    (hdec : ∀ t, GroundTerm G S t → (decP t = true ↔ P t))
    (t : Pattern) (ht : GroundTerm G S t) :
    t ∈ complementTerms G S decP ↔ ¬ P t := by
  simp only [complementTerms, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro ⟨_, hfalse⟩ hP
    have htrue := (hdec t ht).mpr hP
    rw [hfalse] at htrue; cases htrue
  · intro hnotP
    refine ⟨(mem_groundCarrier_iff hfin t).mpr ht, ?_⟩
    cases hval : decP t with
    | false => rfl
    | true => exact False.elim (hnotP ((hdec t ht).mp hval))

/-- Positive Horn derivability from `complementFacts` holds iff `t` is a closed ground term of `S`
falsifying `P` — requiring zero negation in OSLF. -/
theorem positiveDerives_complementFacts_iff
    {G : List GrammarRule} {S notRel : String}
    (hfin : FiniteGroundSort G S)
    {P : Pattern → Prop} {decP : Pattern → Bool}
    (hdec : ∀ t, GroundTerm G S t → (decP t = true ↔ P t))
    (t : Pattern) :
    PositiveDerives (complementFacts G S notRel decP) notRel [t] ↔
      (GroundTerm G S t ∧ ¬ P t) := by
  constructor
  · intro h
    obtain ⟨r, hmem, _, hargs, _⟩ := PositiveDerives.inv h
    simp only [complementFacts, List.mem_map] at hmem
    rcases hmem with ⟨u, huMem, rfl⟩
    have huEq : u = t := (List.cons.inj hargs).1
    subst huEq
    have hground : GroundTerm G S u :=
      (mem_groundCarrier_iff hfin u).mp (List.mem_filter.mp huMem).1
    exact ⟨hground, (finite_ground_not_iff_complement hfin hdec u hground).mp huMem⟩
  · intro ⟨ht, hnotP⟩
    have hmem : t ∈ complementTerms G S decP :=
      (finite_ground_not_iff_complement hfin hdec t ht).mpr hnotP
    exact .rule (List.mem_map.mpr ⟨t, hmem, rfl⟩) (fun _ hp => by cases hp)

/-- Lower a stratified rule to a purely positive Horn rule by replacing every negative query
`not q(x)` with a positive query `notRelName q (x)`. -/
def expandStratRule (notRelName : String → String) (r : StratRule) : PosRule where
  headRel := r.headRel
  headArgs := r.headArgs
  body := r.body.map fun
    | .pos q args => (q, args)
    | .neg q _ arg => (notRelName q, [arg])

/-- **End-to-End Stratified Negation Elimination Theorem (Two-Stratum Unary Ground Scope):**
Given a closed signature `G`, a finite-ground sort `S`, a rank-0 positive ground Horn program
`baseProg`, and a rank-1 ground Horn program `topProg` whose negative premises query a unary
lower-stratum predicate `not targetRel(x)` over sort `S` (decided on `GroundTerm G S` by `decP`),
expanding `not targetRel(x)` into positive facts `complementFacts G S notRel decP` yields a purely
positive Horn program `expandedProg` whose derivations coincide identically with
`StratifiedDerives` on every relation `rel` of rank `≤ 1` (`rel ≠ notRel`). -/
theorem stratified_neg_elim_iff_positive
    {G : List GrammarRule} {S targetRel notRel : String}
    (hfin : FiniteGroundSort G S)
    (baseProg topProg : List StratRule)
    (rank : String → Nat)
    (hbaseRank : ∀ r ∈ baseProg, rank r.headRel = 0)
    (hbasePos : ∀ r ∈ baseProg, ∀ lit ∈ r.body, ∃ q args, lit = .pos q args ∧ rank q = 0)
    (htopRank : ∀ r ∈ topProg, rank r.headRel = 1)
    (htopBody : ∀ r ∈ topProg, ∀ lit ∈ r.body,
      (∃ q args, lit = .pos q args ∧ rank q ≤ 1) ∨
      (∃ arg, lit = .neg targetRel S arg))
    (hfresh : ∀ r ∈ baseProg ++ topProg,
      r.headRel ≠ notRel ∧ ∀ lit ∈ r.body, ∀ q args, lit = .pos q args → q ≠ notRel)
    (decP : Pattern → Bool)
    (hdec : ∀ t, GroundTerm G S t →
      (decP t = true ↔ StratifiedAt G (baseProg ++ topProg) rank 0 targetRel [t])) :
    let fullProg := baseProg ++ topProg
    let expandedProg :=
      baseProg.map (expandStratRule (fun _ => notRel)) ++
      complementFacts G S notRel decP ++
      topProg.map (expandStratRule (fun _ => notRel))
    ∀ rel args, rank rel ≤ 1 → rel ≠ notRel →
      (StratifiedDerives G fullProg rank rel args ↔ PositiveDerives expandedProg rel args) := by
  intro fullProg expandedProg
  have hrank0_fwd : ∀ rel args,
      StratumDerives G fullProg rank 0 (fun _ _ => False) rel args →
      PositiveDerives expandedProg rel args := by
    intro rel args h
    induction h with
    | @rule r hmem hrank _ _ _ ih =>
      have hrBase : r ∈ baseProg := by
        rcases List.mem_append.mp hmem with hb | ht
        · exact hb
        · have := htopRank r ht; omega
      have hrExp : expandStratRule (fun _ => notRel) r ∈ expandedProg :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hrBase, rfl⟩))
      apply PositiveDerives.rule hrExp
      intro p hp
      simp only [expandStratRule, List.mem_map] at hp
      rcases hp with ⟨lit, hlit, rfl⟩
      obtain ⟨q, qargs, rfl, _⟩ := hbasePos r hrBase lit hlit
      exact ih q qargs hlit (Nat.not_lt_zero _)
  have hrank0_bwd : ∀ rel args,
      PositiveDerives expandedProg rel args →
      rank rel = 0 → rel ≠ notRel →
      StratumDerives G fullProg rank 0 (fun _ _ => False) rel args := by
    intro rel args h
    induction h with
    | @rule pr hmem hbody ih =>
      intro hr0 hne
      simp only [expandedProg, List.mem_append, List.mem_map] at hmem
      rcases hmem with (⟨r, hrBase, rfl⟩ | hcomp) | ⟨r, hrTop, rfl⟩
      · apply StratumDerives.rule (List.mem_append_left _ hrBase) (hbaseRank r hrBase)
        · intro q qargs _ hlt; omega
        · intro q qargs hlit _
          obtain ⟨q', _, heq, hq0⟩ := hbasePos r hrBase (.pos q qargs) hlit
          cases heq
          have hqne : q ≠ notRel :=
            (hfresh r (List.mem_append_left _ hrBase)).2 (.pos q qargs) hlit q qargs rfl
          exact ih (q, qargs)
            (by simp only [expandStratRule, List.mem_map]; exact ⟨.pos q qargs, hlit, rfl⟩) hq0 hqne
        · intro q S' arg hlit
          obtain ⟨_, _, heq, _⟩ := hbasePos r hrBase (.neg q S' arg) hlit
          cases heq
      · simp only [complementFacts, List.mem_map] at hcomp
        rcases hcomp with ⟨_, _, rfl⟩
        exact False.elim (hne rfl)
      · have := htopRank r hrTop; simp only [expandStratRule] at hr0; omega
  have hnotRel_iff : ∀ t,
      PositiveDerives expandedProg notRel [t] ↔
        (GroundTerm G S t ∧ ¬ StratifiedAt G fullProg rank 0 targetRel [t]) := by
    intro t
    constructor
    · intro h
      obtain ⟨pr, hmem, hhd, hargs, _⟩ := PositiveDerives.inv h
      simp only [expandedProg, List.mem_append, List.mem_map] at hmem
      rcases hmem with (⟨r, hrBase, rfl⟩ | hcomp) | ⟨r, hrTop, rfl⟩
      · exact False.elim ((hfresh r (List.mem_append_left _ hrBase)).1 hhd)
      · simp only [complementFacts, List.mem_map] at hcomp
        rcases hcomp with ⟨u, huMem, rfl⟩
        have huEq : u = t := (List.cons.inj hargs).1
        subst huEq
        have hground : GroundTerm G S u :=
          (mem_groundCarrier_iff hfin u).mp (List.mem_filter.mp huMem).1
        exact ⟨hground, (finite_ground_not_iff_complement hfin hdec u hground).mp huMem⟩
      · exact False.elim ((hfresh r (List.mem_append_right _ hrTop)).1 hhd)
    · intro h
      have hcf := (positiveDerives_complementFacts_iff (notRel := notRel) hfin hdec t).mpr h
      obtain ⟨pr, hmem, hhd, hargs, _⟩ := PositiveDerives.inv hcf
      simp only [complementFacts, List.mem_map] at hmem
      rcases hmem with ⟨u, huMem, rfl⟩
      have huEq : u = t := (List.cons.inj hargs).1
      subst huEq
      exact .rule
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, huMem, rfl⟩)))
        (fun _ hp => by cases hp)
  have hrank1_fwd : ∀ rel args,
      StratumDerives G fullProg rank 1 (StratifiedAt G fullProg rank 0) rel args →
      PositiveDerives expandedProg rel args := by
    intro rel args h
    induction h with
    | @rule r hmem hrank hposLow _ hneg ih =>
      have hrTop : r ∈ topProg := by
        rcases List.mem_append.mp hmem with hb | ht
        · have := hbaseRank r hb; omega
        · exact ht
      have hrExp : expandStratRule (fun _ => notRel) r ∈ expandedProg :=
        List.mem_append_right _ (List.mem_map.mpr ⟨r, hrTop, rfl⟩)
      apply PositiveDerives.rule hrExp
      intro p hp
      simp only [expandStratRule, List.mem_map] at hp
      rcases hp with ⟨lit, hlit, rfl⟩
      rcases htopBody r hrTop lit hlit with ⟨q, qargs, rfl, _⟩ | ⟨arg, rfl⟩
      · by_cases hlt : rank q < 1
        · exact hrank0_fwd q qargs (hposLow q qargs hlit hlt)
        · exact ih q qargs hlit hlt
      · exact (hnotRel_iff arg).mpr (hneg targetRel S arg hlit)
  have hrank1_bwd : ∀ rel args,
      PositiveDerives expandedProg rel args →
      rank rel = 1 → rel ≠ notRel →
      StratumDerives G fullProg rank 1 (StratifiedAt G fullProg rank 0) rel args := by
    intro rel args h
    induction h with
    | @rule pr hmem hbody ih =>
      intro hr1 hne
      simp only [expandedProg, List.mem_append, List.mem_map] at hmem
      rcases hmem with (⟨r, hrBase, rfl⟩ | hcomp) | ⟨r, hrTop, rfl⟩
      · have := hbaseRank r hrBase; simp only [expandStratRule] at hr1; omega
      · simp only [complementFacts, List.mem_map] at hcomp
        rcases hcomp with ⟨_, _, rfl⟩
        exact False.elim (hne rfl)
      · apply StratumDerives.rule (List.mem_append_right _ hrTop) (htopRank r hrTop)
        · intro q qargs hlit hlt
          have hqne : q ≠ notRel :=
            (hfresh r (List.mem_append_right _ hrTop)).2 (.pos q qargs) hlit q qargs rfl
          have hmemB : (q, qargs) ∈ (expandStratRule (fun _ => notRel) r).body := by
            simp only [expandStratRule, List.mem_map]; exact ⟨.pos q qargs, hlit, rfl⟩
          exact hrank0_bwd q qargs (hbody (q, qargs) hmemB) (by omega) hqne
        · intro q qargs hlit hnlt
          rcases htopBody r hrTop (.pos q qargs) hlit with ⟨_, _, heq, hqle⟩ | ⟨_, heq⟩
          · cases heq
            have hqne : q ≠ notRel :=
              (hfresh r (List.mem_append_right _ hrTop)).2 (.pos q qargs) hlit q qargs rfl
            have hmemB : (q, qargs) ∈ (expandStratRule (fun _ => notRel) r).body := by
              simp only [expandStratRule, List.mem_map]; exact ⟨.pos q qargs, hlit, rfl⟩
            exact ih (q, qargs) hmemB (by dsimp only; omega) hqne
          · cases heq
        · intro q S' arg hlit
          rcases htopBody r hrTop (.neg q S' arg) hlit with ⟨_, _, heq, _⟩ | ⟨_, heq⟩
          · cases heq
          · cases heq
            have hmemB : (notRel, [arg]) ∈ (expandStratRule (fun _ => notRel) r).body := by
              simp only [expandStratRule, List.mem_map]; exact ⟨.neg targetRel S arg, hlit, rfl⟩
            exact (hnotRel_iff arg).mp (hbody (notRel, [arg]) hmemB)
  intro rel args hle hne
  by_cases h0 : rank rel = 0
  · simp only [StratifiedDerives, h0, StratifiedAt]
    exact ⟨hrank0_fwd rel args, fun hp => hrank0_bwd rel args hp h0 hne⟩
  · have h1 : rank rel = 1 := by omega
    simp only [StratifiedDerives, h1, StratifiedAt]
    exact ⟨hrank1_fwd rel args, fun hp => hrank1_bwd rel args hp h1 hne⟩

/-- Module-guarded lift of `finite_ground_not_iff_complement`: requires `S` (and all reachable
constructor parameter sorts) to be declared `.ast` in `m.types`, ruling out infinite builtin
carriers such as `String` or `Int`. -/
theorem finite_ground_not_iff_complement_inModule
    {m : CanonicalHOModule} {S : String}
    (hfin : FiniteGroundSortInModule m S)
    {P : Pattern → Prop} {decP : Pattern → Bool}
    (hdec : ∀ t, GroundTerm m.terms S t → (decP t = true ↔ P t))
    (t : Pattern) (ht : GroundTerm m.terms S t) :
    t ∈ complementTerms m.terms S decP ↔ ¬ P t :=
  finite_ground_not_iff_complement (finiteGroundSortInModule_implies_finiteGroundSort hfin) hdec t ht

/-- Module-guarded lift of `stratified_neg_elim_iff_positive`. -/
theorem stratified_neg_elim_iff_positive_inModule
    {m : CanonicalHOModule} {S targetRel notRel : String}
    (hfin : FiniteGroundSortInModule m S)
    (baseProg topProg : List StratRule)
    (rank : String → Nat)
    (hbaseRank : ∀ r ∈ baseProg, rank r.headRel = 0)
    (hbasePos : ∀ r ∈ baseProg, ∀ lit ∈ r.body, ∃ q args, lit = .pos q args ∧ rank q = 0)
    (htopRank : ∀ r ∈ topProg, rank r.headRel = 1)
    (htopBody : ∀ r ∈ topProg, ∀ lit ∈ r.body,
      (∃ q args, lit = .pos q args ∧ rank q ≤ 1) ∨
      (∃ arg, lit = .neg targetRel S arg))
    (hfresh : ∀ r ∈ baseProg ++ topProg,
      r.headRel ≠ notRel ∧ ∀ lit ∈ r.body, ∀ q args, lit = .pos q args → q ≠ notRel)
    (decP : Pattern → Bool)
    (hdec : ∀ t, GroundTerm m.terms S t →
      (decP t = true ↔ StratifiedAt m.terms (baseProg ++ topProg) rank 0 targetRel [t])) :
    let fullProg := baseProg ++ topProg
    let expandedProg :=
      baseProg.map (expandStratRule (fun _ => notRel)) ++
      complementFacts m.terms S notRel decP ++
      topProg.map (expandStratRule (fun _ => notRel))
    ∀ rel args, rank rel ≤ 1 → rel ≠ notRel →
      (StratifiedDerives m.terms fullProg rank rel args ↔ PositiveDerives expandedProg rel args) :=
  stratified_neg_elim_iff_positive (finiteGroundSortInModule_implies_finiteGroundSort hfin)
    baseProg topProg rank hbaseRank hbasePos htopRank htopBody hfresh decP hdec

/-! ### 7C. Three Separating Obstructions (Infinite Ground Carrier, Open Theory Extension, Unstratified Cycle) -/

def natZeroRule : GrammarRule :=
  { label := "Zero", category := "Nat", params := [], syntaxPattern := [.terminal "0"] }

def natSuccRule : GrammarRule :=
  { label := "Succ", category := "Nat", params := [.simple "n" (.base "Nat")],
    syntaxPattern := [.terminal "S", .nonTerminal "n"] }

/-- Canonical `Nat` signature with ONLY TWO constructors (`Zero : Nat`, `Succ : Nat → Nat`). -/
def natSig : List GrammarRule := [natZeroRule, natSuccRule]

/-- Construct the `n`-th closed ground `Nat` pattern. -/
def natTerm : Nat → Pattern
  | 0 => .apply "Zero" []
  | n + 1 => .apply "Succ" [natTerm n]

/-- Structural depth of a `Pattern`. -/
def patDepth : Pattern → Nat
  | .apply _ args => patDepthList args + 1
  | .lambda _ b => patDepth b + 1
  | .multiLambda _ _ b => patDepth b + 1
  | .subst b r => max (patDepth b) (patDepth r) + 1
  | .collection _ es _ => patDepthList es + 1
  | _ => 1
where
  patDepthList : List Pattern → Nat
    | [] => 0
    | p :: ps => max (patDepth p) (patDepthList ps)

theorem natTerm_ground (n : Nat) : GroundTerm natSig "Nat" (natTerm n) := by
  induction n with
  | zero =>
    exact .ctor (r := natZeroRule) (by simp [natSig]) rfl .nil
  | succ k ih =>
    exact .ctor (r := natSuccRule) (by simp [natSig]) rfl (.cons ih .nil)

theorem patDepth_natTerm (n : Nat) : patDepth (natTerm n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natTerm, patDepth, patDepth.patDepthList, ih]

private theorem maxListDepth_ge (ps : List Pattern) :
    ∀ p ∈ ps, patDepth p ≤ ps.foldl (fun acc q => max acc (patDepth q)) 0 := by
  have hgen : ∀ (acc : Nat) (xs : List Pattern),
      acc ≤ xs.foldl (fun a q => max a (patDepth q)) acc ∧
      ∀ p ∈ xs, patDepth p ≤ xs.foldl (fun a q => max a (patDepth q)) acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => exact ⟨Nat.le_refl _, fun _ hx => (by cases hx)⟩
    | cons x rest ih =>
      obtain ⟨h1, h2⟩ := ih (max acc (patDepth x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun p hp => ?_⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 p hm
  exact (hgen 0 ps).2

/-- **Obstruction 1 (Finitely Many Constructors Do Not Imply a Finite Ground Carrier):**
`Nat` has only 2 constructors, yet admits infinitely many distinct closed `GroundTerm`s (no finite
list contains them all) and fails `FiniteGroundSort`. -/
theorem nat_finitely_many_ctors_infinite_ground :
    natSig.length = 2 ∧
    (∀ L : List Pattern, ∃ t, GroundTerm natSig "Nat" t ∧ t ∉ L) ∧
    ¬ FiniteGroundSort natSig "Nat" := by
  refine ⟨rfl, ?_, ?_⟩
  · intro L
    let m := L.foldl (fun acc q => max acc (patDepth q)) 0
    refine ⟨natTerm m, natTerm_ground m, fun hmem => ?_⟩
    have hle := maxListDepth_ge L (natTerm m) hmem
    rw [patDepth_natTerm] at hle
    omega
  · intro ⟨k, hk⟩
    have hfalse : ∀ n, isFiniteGroundSortAt natSig n "Nat" = false := by
      intro n
      induction n with
      | zero => rfl
      | succ j ih =>
        change (true && ((isFiniteGroundSortAt natSig j "Nat" && true) && true)) = false
        simp [ih]
    rw [hfalse k] at hk; cases hk

/-- Closed three-constructor `Signal` signature (`User`, `Notice`, `Quiet`). -/
def signalSigClosed : List GrammarRule :=
  [ { label := "User", category := "Signal", params := [], syntaxPattern := [.terminal "User"] }
  , { label := "Notice", category := "Signal", params := [], syntaxPattern := [.terminal "Notice"] }
  , { label := "Quiet", category := "Signal", params := [], syntaxPattern := [.terminal "Quiet"] } ]

def timeoutRule : GrammarRule :=
  { label := "Timeout", category := "Signal", params := [], syntaxPattern := [.terminal "Timeout"] }

/-- Extended four-constructor `Signal` signature adding `Timeout : Signal` in a later theory join. -/
def signalSigExtended : List GrammarRule := signalSigClosed ++ [timeoutRule]

def isUserDec (t : Pattern) : Bool := t == .apply "User" []

/-- **Obstruction 2 (Open Theory Extension Breaks Premature Complement Expansion):**
Expanding `not isUser(s)` to `[Notice, Quiet]` before theory joins close `Signal` becomes unsound
once a later theory adds `Timeout : Signal`: `¬ isUser(Timeout)` holds on the extended closed sort,
yet `Timeout` is missing from the premature complement `[Notice, Quiet]`. -/
theorem open_theory_extension_breaks_complement :
    let premature := complementTerms signalSigClosed "Signal" isUserDec
    let timeout := Pattern.apply "Timeout" []
    premature = [.apply "Notice" [], .apply "Quiet" []] ∧
    GroundTerm signalSigExtended "Signal" timeout ∧
    isUserDec timeout = false ∧
    timeout ∉ premature ∧
    timeout ∈ complementTerms signalSigExtended "Signal" isUserDec := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · exact .ctor (r := timeoutRule) (by simp [signalSigExtended, signalSigClosed]) rfl .nil
  · intro hmem
    have hpre : complementTerms signalSigClosed "Signal" isUserDec =
        [.apply "Notice" [], .apply "Quiet" []] := rfl
    rw [hpre] at hmem
    simp at hmem
  · have hext : complementTerms signalSigExtended "Signal" isUserDec =
        [.apply "Notice" [], .apply "Quiet" [], .apply "Timeout" []] := rfl
    rw [hext]; simp

/-- Unstratified self-negating rule `p(a) :- not p(a)`. -/
def selfNegProg (a : Pattern) : List StratRule :=
  [{ headRel := "p", headArgs := [a], body := [.neg "p" "A" a] }]

/-- **Obstruction 3 (Unstratified Cyclic Negation Admits Neither Stratification Nor Model):**
`p(a) :- not p(a)` admits no valid stratification rank and no consistent two-valued model. -/
theorem unstratified_not_no_consistent_model (a : Pattern) :
    (¬ ∃ rank : String → Nat, ValidStratification (selfNegProg a) rank) ∧
    (¬ ∃ M : Pattern → Prop, M a ↔ ¬ M a) := by
  constructor
  · intro ⟨rank, hstrat⟩
    have hlt := hstrat { headRel := "p", headArgs := [a], body := [.neg "p" "A" a] }
      (by simp [selfNegProg]) (.neg "p" "A" a) (by simp)
    exact Nat.lt_irrefl _ hlt
  · intro ⟨M, hiff⟩
    have hnot : ¬ M a := fun hM => hiff.mp hM hM
    exact hnot (hiff.mpr hnot)

/-! ## Section 8: Authentic Higher-Order `Iter.Loop` Control + Positive & Negative Controls -/

/-! ### 8A. Positive Control 1: Authentic Resolved Higher-Order `Iter.Loop` -/

def nullaryRule (label category : String) : GrammarRule :=
  { label, category, params := [], syntaxPattern := [.terminal label] }

/-- Authentic resolved single-theory canonical higher-order `Iter.Loop` module (expanding the
module-algebra joins `Pacing ⊆ TurnDecisions ⊆ Loop` into 11 types, 57 terms, 1 judgment,
2 inferences, and all 29 rewrites while keeping higher-order constructors `Ask` / `Execute`,
binder display names, continuation applications `?k[x]` / `?k[n,x]`, judgments, inferences,
and rewrites 100% native higher-order). -/
def iterLoopCanonical : CanonicalHOModule where
  moduleName := "Iter"
  theoryName := "Loop"
  types :=
    [ { name := "Bit" }, { name := "Speed" }, { name := "Instruction" }
    , { name := "Signal" }, { name := "Phase" }, { name := "Direction" }
    , { name := "Clock" }, { name := "Call" }, { name := "Answer" }
    , { name := "Route" }, { name := "ResponseKind" } ]
  terms :=
    [ -- Pacing
      nullaryRule "On" "Bit"
    , nullaryRule "Off" "Bit"
    , nullaryRule "Fast" "Speed"
    , nullaryRule "Rest" "Speed"
    , { label := "Finish", category := "Instruction",
        params := [.simple "nop" (.base "Bit"), .simple "full" (.base "Bit")],
        syntaxPattern := [.terminal "finish", .nonTerminal "nop", .nonTerminal "full"] }
    , { label := "Boundary", category := "Instruction",
        params := [.simple "pace" (.base "Speed"), .simple "fresh" (.base "Bit"), .simple "reset" (.base "Bit")],
        syntaxPattern := [.terminal "boundary", .nonTerminal "pace", .nonTerminal "fresh", .nonTerminal "reset"] }
      -- TurnDecisions
    , nullaryRule "User" "Signal"
    , nullaryRule "Notice" "Signal"
    , nullaryRule "Quiet" "Signal"
    , nullaryRule "Focus" "Phase"
    , nullaryRule "Auto" "Phase"
    , nullaryRule "Direct" "Direction"
    , nullaryRule "Select" "Direction"
    , nullaryRule "Continue" "Direction"
    , nullaryRule "Explore" "Direction"
    , nullaryRule "Reset" "Clock"
    , nullaryRule "Advance" "Clock"
    , nullaryRule "Calls" "Call"
    , nullaryRule "Empty" "Call"
    , nullaryRule "Length" "Call"
    , nullaryRule "Failed" "Call"
    , nullaryRule "Dispatch" "Answer"
    , nullaryRule "Retry" "Answer"
    , nullaryRule "Shorter" "Answer"
    , nullaryRule "Recover" "Answer"
    , { label := "Poll", category := "Instruction",
        params := [.simple "sig" (.base "Signal"), .simple "fresh" (.base "Bit"), .simple "phase" (.base "Phase")],
        syntaxPattern := [.terminal "poll", .nonTerminal "sig", .nonTerminal "fresh", .nonTerminal "phase"] }
    , { label := "Prepare", category := "Instruction",
        params := [.simple "dir" (.base "Direction"), .simple "phase" (.base "Phase"), .simple "clock" (.base "Clock")],
        syntaxPattern := [.terminal "prepare", .nonTerminal "dir", .nonTerminal "phase", .nonTerminal "clock"] }
    , { label := "Fold", category := "Instruction",
        params := [.simple "valid" (.base "Bit")],
        syntaxPattern := [.terminal "fold", .nonTerminal "valid"] }
    , nullaryRule "Keep" "Instruction"
    , nullaryRule "Install" "Instruction"
    , { label := "Response", category := "Instruction",
        params := [.simple "call" (.base "Call")],
        syntaxPattern := [.terminal "response", .nonTerminal "call"] }
    , { label := "Handle", category := "Instruction",
        params := [.simple "ans" (.base "Answer")],
        syntaxPattern := [.terminal "handle", .nonTerminal "ans"] }
      -- Loop (including native higher-order `Ask` and `Execute`!)
    , nullaryRule "StartCycle" "Instruction"
    , nullaryRule "ReadInput" "Instruction"
    , nullaryRule "Request" "Instruction"
    , nullaryRule "FailureStep" "Instruction"
    , { label := "Clean", category := "Instruction",
        params := [.simple "body" (.base "Instruction")],
        syntaxPattern := [.terminal "clean", .nonTerminal "body"] }
    , { label := "Delay", category := "Instruction",
        params := [.simple "body" (.base "Instruction")],
        syntaxPattern := [.terminal "delay", .nonTerminal "body"] }
    , { label := "StartTurn", category := "Instruction",
        params := [.simple "sig" (.base "Signal"), .simple "fresh" (.base "Bit"), .simple "phase" (.base "Phase")],
        syntaxPattern := [.terminal "turn", .nonTerminal "sig", .nonTerminal "fresh", .nonTerminal "phase"] }
    , { label := "Prompt", category := "Instruction",
        params := [.simple "dir" (.base "Direction"), .simple "phase" (.base "Phase"),
                   .simple "clock" (.base "Clock"), .simple "body" (.base "Instruction")],
        syntaxPattern := [.terminal "prompt", .nonTerminal "dir", .nonTerminal "phase",
                          .nonTerminal "clock", .nonTerminal "body"] }
    , { label := "Ask", category := "Instruction",
        params := [.abstractionNamed (some "r") "k" (.arrow (.base "Call") (.base "Instruction"))],
        syntaxPattern := [.terminal "ask", .nonTerminal "k"] }
    , { label := "Received", category := "Instruction",
        params := [.simple "body" (.base "Instruction"), .simple "call" (.base "Call")],
        syntaxPattern := [.terminal "received", .nonTerminal "body", .nonTerminal "call"] }
    , { label := "Follow", category := "Instruction",
        params := [.simple "ans" (.base "Answer")],
        syntaxPattern := [.terminal "follow", .nonTerminal "ans"] }
    , { label := "AskAgain", category := "Instruction",
        params := [.simple "ans" (.base "Answer"), .simple "body" (.base "Instruction")],
        syntaxPattern := [.terminal "ask-again", .nonTerminal "ans", .nonTerminal "body"] }
    , { label := "Execute", category := "Instruction",
        params := [.multiAbstractionNamed ["nop", "full"] "k"
                    (.arrow (.base "Bit") (.arrow (.base "Bit") (.base "Instruction")))],
        syntaxPattern := [.terminal "execute", .nonTerminal "k"] }
    , { label := "AfterTools", category := "Instruction",
        params := [.simple "body" (.base "Instruction"), .simple "nop" (.base "Bit"), .simple "full" (.base "Bit")],
        syntaxPattern := [.terminal "after-tools", .nonTerminal "body", .nonTerminal "nop", .nonTerminal "full"] }
    , nullaryRule "Last" "Route"
    , nullaryRule "Spare" "Route"
    , nullaryRule "AnsweredRequest" "ResponseKind"
    , nullaryRule "Declined" "ResponseKind"
    , nullaryRule "Unavailable" "ResponseKind"
    , { label := "Receive", category := "Instruction",
        params := [.simple "path" (.base "Route"), .simple "kind" (.base "ResponseKind")],
        syntaxPattern := [.terminal "receive", .nonTerminal "path", .nonTerminal "kind"] }
    , { label := "Backup", category := "Instruction",
        params := [.simple "path" (.base "Route")],
        syntaxPattern := [.terminal "backup", .nonTerminal "path"] }
    , nullaryRule "Deliver" "Instruction"
    , nullaryRule "Raise" "Instruction"
    , { label := "Tally", category := "Instruction",
        params := [.simple "prior" (.base "Bit"), .simple "nop" (.base "Bit")],
        syntaxPattern := [.terminal "tally", .nonTerminal "prior", .nonTerminal "nop"] }
    , { label := "Burst", category := "Instruction",
        params := [.simple "fresh" (.base "Bit")],
        syntaxPattern := [.terminal "burst", .nonTerminal "fresh"] } ]
  judgments :=
    [ { name := "noTask", inputs := [.base "Signal"], outputs := [], observation := .ordinary } ]
  inferences :=
    [ { name := "Woken", context := [], premises := [],
        conclusion := { head := "noTask", args := [.apply "Notice" []] } }
    , { name := "Idle", context := [], premises := [],
        conclusion := { head := "noTask", args := [.apply "Quiet" []] } } ]
  rewrites :=
    [ -- Pacing
      { name := "Nop", typeContext := [("full", .base "Bit")], premises := [],
        left := .apply "Finish" [.apply "On" [], .fvar "full"],
        right := .apply "Boundary" [.apply "Rest" [], .apply "On" [], .apply "On" []] }
    , { name := "Limit", typeContext := [], premises := [],
        left := .apply "Finish" [.apply "Off" [], .apply "On" []],
        right := .apply "Boundary" [.apply "Rest" [], .apply "Off" [], .apply "On" []] }
    , { name := "More", typeContext := [], premises := [],
        left := .apply "Finish" [.apply "Off" [], .apply "Off" []],
        right := .apply "Boundary" [.apply "Fast" [], .apply "Off" [], .apply "Off" []] }
      -- TurnDecisions
    , { name := "Human", typeContext := [("n", .base "Bit"), ("p", .base "Phase")], premises := [],
        left := .apply "Poll" [.apply "User" [], .fvar "n", .fvar "p"],
        right := .apply "Prepare" [.apply "Direct" [], .apply "Focus" [], .apply "Reset" []] }
    , { name := "SelectFallback", typeContext := [("s", .base "Signal"), ("p", .base "Phase")],
        premises := [.relationQuery "noTask" [.fvar "s"]],
        left := .apply "Poll" [.fvar "s", .apply "On" [], .fvar "p"],
        right := .apply "Prepare" [.apply "Select" [], .apply "Auto" [], .apply "Advance" []] }
    , { name := "StayFocused", typeContext := [("s", .base "Signal")],
        premises := [.relationQuery "noTask" [.fvar "s"]],
        left := .apply "Poll" [.fvar "s", .apply "Off" [], .apply "Focus" []],
        right := .apply "Prepare" [.apply "Continue" [], .apply "Focus" [], .apply "Advance" []] }
    , { name := "Free", typeContext := [("s", .base "Signal")],
        premises := [.relationQuery "noTask" [.fvar "s"]],
        left := .apply "Poll" [.fvar "s", .apply "Off" [], .apply "Auto" []],
        right := .apply "Prepare" [.apply "Explore" [], .apply "Auto" [], .apply "Advance" []] }
    , { name := "Changed", typeContext := [], premises := [],
        left := .apply "Fold" [.apply "On" []], right := .apply "Install" [] }
    , { name := "Unchanged", typeContext := [], premises := [],
        left := .apply "Fold" [.apply "Off" []], right := .apply "Keep" [] }
    , { name := "GotCalls", typeContext := [], premises := [],
        left := .apply "Response" [.apply "Calls" []], right := .apply "Handle" [.apply "Dispatch" []] }
    , { name := "NoCalls", typeContext := [], premises := [],
        left := .apply "Response" [.apply "Empty" []], right := .apply "Handle" [.apply "Retry" []] }
    , { name := "Exhausted", typeContext := [], premises := [],
        left := .apply "Response" [.apply "Length" []], right := .apply "Handle" [.apply "Shorter" []] }
    , { name := "Failure", typeContext := [], premises := [],
        left := .apply "Response" [.apply "Failed" []], right := .apply "Handle" [.apply "Recover" []] }
      -- Loop (including native higher-order `AskModel`, `Answered`, `RunCalls`, `EndTurn`)
    , { name := "Begin", typeContext := [], premises := [],
        left := .apply "StartCycle" [],
        right := .apply "Clean" [.apply "Delay" [.apply "ReadInput" []]] }
    , { name := "BeginTurn",
        typeContext := [("s", .base "Signal"), ("b", .base "Bit"), ("p", .base "Phase"),
                        ("d", .base "Direction"), ("phase", .base "Phase"),
                        ("clock", .base "Clock"), ("ask", .base "Instruction")],
        premises :=
          [ .congruence (.apply "Poll" [.fvar "s", .fvar "b", .fvar "p"])
                        (.apply "Prepare" [.fvar "d", .fvar "phase", .fvar "clock"])
          , .congruence (.apply "Request" []) (.fvar "ask") ],
        left := .apply "StartTurn" [.fvar "s", .fvar "b", .fvar "p"],
        right := .apply "Prompt" [.fvar "d", .fvar "phase", .fvar "clock", .fvar "ask"] }
    , { name := "AskModel", typeContext := [], premises := [],
        left := .apply "Request" [],
        right := .apply "Ask" [.lambda (some "r") (.apply "Response" [.bvar 0])] }
    , { name := "Answered",
        typeContext := [("k", .arrow (.base "Call") (.base "Instruction")),
                        ("next", .base "Instruction"), ("r", .base "Call"), ("a", .base "Answer")],
        premises :=
          [ .congruence (.apply Pattern.evalHead [.fvar "k", .fvar "r"]) (.apply "Handle" [.fvar "a"])
          , .congruence (.apply "Follow" [.fvar "a"]) (.fvar "next") ],
        left := .apply "Received"
          [.apply "Ask" [.lambda (some "x") (.apply Pattern.evalHead [.fvar "k", .bvar 0])], .fvar "r"],
        right := .fvar "next" }
    , { name := "RunCalls", typeContext := [], premises := [],
        left := .apply "Follow" [.apply "Dispatch" []],
        right := .apply "Execute"
          [.lambda (some "n") (.lambda (some "f") (.apply "Finish" [.bvar 1, .bvar 0]))] }
    , { name := "EndTurn",
        typeContext := [("k", .arrow (.base "Bit") (.arrow (.base "Bit") (.base "Instruction"))),
                        ("next", .base "Instruction"), ("b", .base "Bit"), ("f", .base "Bit")],
        premises :=
          [ .congruence (.apply Pattern.evalHead [.fvar "k", .fvar "b", .fvar "f"]) (.fvar "next") ],
        left := .apply "AfterTools"
          [.apply "Execute"
            [.lambda (some "n") (.lambda (some "x")
              (.apply Pattern.evalHead [.fvar "k", .bvar 1, .bvar 0]))],
           .fvar "b", .fvar "f"],
        right := .fvar "next" }
    , { name := "Interrupted", typeContext := [], premises := [],
        left := .apply "Follow" [.apply "Recover" []], right := .apply "FailureStep" [] }
    , { name := "Explain", typeContext := [("k", .base "Instruction")],
        premises := [.congruence (.apply "Request" []) (.fvar "k")],
        left := .apply "Follow" [.apply "Retry" []],
        right := .apply "AskAgain" [.apply "Retry" [], .fvar "k"] }
    , { name := "Condense", typeContext := [("k", .base "Instruction")],
        premises := [.congruence (.apply "Request" []) (.fvar "k")],
        left := .apply "Follow" [.apply "Shorter" []],
        right := .apply "AskAgain" [.apply "Shorter" [], .fvar "k"] }
    , { name := "Answer", typeContext := [("path", .base "Route")], premises := [],
        left := .apply "Receive" [.fvar "path", .apply "AnsweredRequest" []],
        right := .apply "Deliver" [] }
    , { name := "TryAnother", typeContext := [], premises := [],
        left := .apply "Receive" [.apply "Spare" [], .apply "Declined" []],
        right := .apply "Backup" [.apply "Last" []] }
    , { name := "Down", typeContext := [], premises := [],
        left := .apply "Receive" [.apply "Spare" [], .apply "Unavailable" []],
        right := .apply "Backup" [.apply "Last" []] }
    , { name := "FinalReply", typeContext := [], premises := [],
        left := .apply "Receive" [.apply "Last" [], .apply "Declined" []],
        right := .apply "Deliver" [] }
    , { name := "FinalError", typeContext := [], premises := [],
        left := .apply "Receive" [.apply "Last" [], .apply "Unavailable" []],
        right := .apply "Raise" [] }
    , { name := "Declared", typeContext := [("p", .base "Bit")], premises := [],
        left := .apply "Tally" [.fvar "p", .apply "On" []],
        right := .apply "Burst" [.apply "On" []] }
    , { name := "OtherCall", typeContext := [("p", .base "Bit")], premises := [],
        left := .apply "Tally" [.fvar "p", .apply "Off" []],
        right := .apply "Burst" [.fvar "p"] } ]

theorem iterLoopCanonical_wf : WellFormedCanonical iterLoopCanonical = true := by
  decide

/-- **Positive Control 1 (`Iter.Loop` Exact Round-Trip):**
Printing the authentic resolved higher-order `Iter.Loop` module and parsing it back recovers the
exact AST identically, preserving every higher-order binder, binder display name, `?k[args]`
continuation application, and rewrite rule. -/
theorem iterLoop_canonical_roundtrip :
    parseCanonical (printCanonical iterLoopCanonical) = .ok iterLoopCanonical :=
  parseCanonical_printCanonical iterLoopCanonical iterLoopCanonical_wf

/-- Explicit preservation check: the parsed `Iter.Loop` retains native higher-order `Ask`,
`Execute`, `AskModel`, `Answered` (`^x.?k[x]`), and `EndTurn` (`^n.^x.?k[n,x]`). -/
theorem iterLoop_preserves_HO_binders :
    ∃ m, parseCanonical (printCanonical iterLoopCanonical) = .ok m ∧
      (∃ r ∈ m.terms, r.label = "Ask" ∧
        r.params = [.abstractionNamed (some "r") "k" (.arrow (.base "Call") (.base "Instruction"))]) ∧
      (∃ r ∈ m.terms, r.label = "Execute" ∧
        r.params = [.multiAbstractionNamed ["nop", "full"] "k"
          (.arrow (.base "Bit") (.arrow (.base "Bit") (.base "Instruction")))]) ∧
      (∃ rw ∈ m.rewrites, rw.name = "Answered" ∧
        rw.left = .apply "Received"
          [.apply "Ask" [.lambda (some "x") (.apply Pattern.evalHead [.fvar "k", .bvar 0])], .fvar "r"]) ∧
      (∃ rw ∈ m.rewrites, rw.name = "EndTurn" ∧
        rw.left = .apply "AfterTools"
          [.apply "Execute"
            [.lambda (some "n") (.lambda (some "x")
              (.apply Pattern.evalHead [.fvar "k", .bvar 1, .bvar 0]))],
           .fvar "b", .fvar "f"]) := by
  refine ⟨iterLoopCanonical, iterLoop_canonical_roundtrip, ?_, ?_, ?_, ?_⟩
  · exact ⟨{ label := "Ask", category := "Instruction",
             params := [.abstractionNamed (some "r") "k" (.arrow (.base "Call") (.base "Instruction"))],
             syntaxPattern := [.terminal "ask", .nonTerminal "k"] },
           by simp [iterLoopCanonical], rfl, rfl⟩
  · exact ⟨{ label := "Execute", category := "Instruction",
             params := [.multiAbstractionNamed ["nop", "full"] "k"
               (.arrow (.base "Bit") (.arrow (.base "Bit") (.base "Instruction")))],
             syntaxPattern := [.terminal "execute", .nonTerminal "k"] },
           by simp [iterLoopCanonical], rfl, rfl⟩
  · exact ⟨{ name := "Answered",
             typeContext := [("k", .arrow (.base "Call") (.base "Instruction")),
                             ("next", .base "Instruction"), ("r", .base "Call"), ("a", .base "Answer")],
             premises :=
               [ .congruence (.apply Pattern.evalHead [.fvar "k", .fvar "r"]) (.apply "Handle" [.fvar "a"])
               , .congruence (.apply "Follow" [.fvar "a"]) (.fvar "next") ],
             left := .apply "Received"
               [.apply "Ask" [.lambda (some "x") (.apply Pattern.evalHead [.fvar "k", .bvar 0])], .fvar "r"],
             right := .fvar "next" },
           by decide, rfl, rfl⟩
  · exact ⟨{ name := "EndTurn",
             typeContext := [("k", .arrow (.base "Bit") (.arrow (.base "Bit") (.base "Instruction"))),
                             ("next", .base "Instruction"), ("b", .base "Bit"), ("f", .base "Bit")],
             premises :=
               [ .congruence (.apply Pattern.evalHead [.fvar "k", .fvar "b", .fvar "f"]) (.fvar "next") ],
             left := .apply "AfterTools"
               [.apply "Execute"
                 [.lambda (some "n") (.lambda (some "x")
                   (.apply Pattern.evalHead [.fvar "k", .bvar 1, .bvar 0]))],
                .fvar "b", .fvar "f"],
             right := .fvar "next" },
           by decide, rfl, rfl⟩

/-! ### 8B. Positive Control 2: `Iter.Loop`'s `Signal` Complement Matches `noTask` Set-for-Set -/

/-- **Positive Control 2 (`Signal` Complement = `noTask`):**
On `iterLoopCanonical`'s closed `Signal` sort, `FiniteGroundSort` holds, `groundCarrier` enumerates
`[User, Notice, Quiet]`, and the generated positive complement of `isUser` equals `[Notice, Quiet]`
— matching `Iter.module`'s hand-written `Woken : noTask(Notice)` and `Idle : noTask(Quiet)`
set-for-set. Meanwhile, higher-order/recursive `Instruction` honestly fails `FiniteGroundSort`. -/
theorem signal_complement_matches_noTask :
    FiniteGroundSort iterLoopCanonical.terms "Signal" ∧
    groundCarrier iterLoopCanonical.terms "Signal" =
      [.apply "User" [], .apply "Notice" [], .apply "Quiet" []] ∧
    complementTerms iterLoopCanonical.terms "Signal" isUserDec =
      [.apply "Notice" [], .apply "Quiet" []] ∧
    (∀ t, GroundTerm iterLoopCanonical.terms "Signal" t →
      (t ∈ complementTerms iterLoopCanonical.terms "Signal" isUserDec ↔
        (t = .apply "Notice" [] ∨ t = .apply "Quiet" []))) ∧
    ¬ FiniteGroundSort iterLoopCanonical.terms "Instruction" := by
  have hfinSig : FiniteGroundSort iterLoopCanonical.terms "Signal" :=
    ⟨1, by decide⟩
  have hcar : groundCarrier iterLoopCanonical.terms "Signal" =
      [.apply "User" [], .apply "Notice" [], .apply "Quiet" []] := by
    decide
  have hcomp : complementTerms iterLoopCanonical.terms "Signal" isUserDec =
      [.apply "Notice" [], .apply "Quiet" []] := by
    decide
  refine ⟨hfinSig, hcar, hcomp, ?_, ?_⟩
  · intro t _
    rw [hcomp]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  · intro ⟨k, hk⟩
    cases k with
    | zero => cases hk
    | succ j =>
      have hask :
          { label := "Ask", category := "Instruction",
            params := [.abstractionNamed (some "r") "k" (.arrow (.base "Call") (.base "Instruction"))],
            syntaxPattern := [.terminal "ask", .nonTerminal "k"] } ∈
          rulesForSort iterLoopCanonical.terms "Instruction" := by
        simp [rulesForSort, iterLoopCanonical]
      have hbad := (List.all_eq_true.mp hk) _ hask
      simp [simpleBaseParamSorts?] at hbad

/-- Module-guarded positive control: `Signal` in `iterLoopCanonical` is declared `.ast` and
satisfies `FiniteGroundSortInModule` (and `isFiniteGroundSortInModule = true`). -/
theorem iterLoop_signal_finiteGroundInModule :
    FiniteGroundSortInModule iterLoopCanonical "Signal" :=
  ⟨1, by decide⟩

/-! ### 8C. Positive Control 3: Nested Multi-Binders, Substitutions, Special Strings, Collections & All 4 Observations -/

/-- Rich canonical module exercising every higher-order AST feature simultaneously:
all 8 `TypeCarrier`s, arrow/multiBinder/collection `TypeExpr`s, named/anonymous/shadowed/multi-binders,
explicit substitution `[arg/#0]body`, `(subst body, arg)`, `?k[args]`, `$eval(...)`, special-char
quoted constructor labels, `HashBag`/`HashSet`/`Vec` collections with rests, all 5 `SyntaxPatternOp`s,
eval policies/collection algebras, all 4 `Judgments.Observation` polarities (`ordinary`, `step` `~>`,
`path` `~>*`, `equation` `==`), all `Premise` variants + `negQuery`, and full `RuleBindingSpec`. -/
def richHOModule : CanonicalHOModule where
  moduleName := "RichHO"
  theoryName := "Core"
  types :=
    [ { name := "Expr", carrier := .ast }
    , { name := "Name", carrier := .builtinString }
    , { name := "Num", carrier := .builtinInt }
    , { name := "Flag", carrier := .builtinBool }
    , { name := "Lbl", carrier := .tokenLabel }
    , { name := "Raw", carrier := .tokenRaw }
    , { name := "Pf", carrier := .tokenProof }
    , { name := "Pth", carrier := .tokenPath } ]
  terms :=
    [ { label := "Lam\"quote\n\\x\x01", category := "Expr",
        params :=
          [ .simple "x" (.collection .vec (.base "Expr"))
          , .abstractionNamed none "b" (.arrow (.base "Expr") (.base "Expr"))
          , .abstractionNamed (some "y") "c" (.arrow (.multiBinder (.base "Expr")) (.collection .hashBag (.base "Expr")))
          , .multiAbstractionNamed ["u", "v"] "m" (.arrow (.arrow (.base "Expr") (.base "Expr")) (.collection .hashSet (.base "Expr"))) ],
        syntaxPattern :=
          [ .terminal "lam", .nonTerminal "x", .separator ",", .delimiter "(" ")"
          , .op (.var "b")
          , .op (.sep "xs" "," none)
          , .op (.sep "ys" ";" (some (.zip "u" "v")))
          , .op (.map (.var "c") ["p", "q"] [.terminal "=>", .nonTerminal "p"])
          , .op (.opt [.terminal "opt", .nonTerminal "m"]) ],
        evalPolicy? := some .fold,
        algebra? := some { flatten := true, unit := some "Zero" },
        collectionRepresentation := .wrapped } ]
  relations :=
    [ { name := "rel \"edge\"", argTypes := [.base "Expr", .arrow (.base "Expr") (.base "Expr")] } ]
  judgments :=
    [ { name := "typed", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .ordinary }
    , { name := "oneStep", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .step }
    , { name := "reaches", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .path }
    , { name := "equiv", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .equation } ]
  inferences :=
    [ { name := "NegCheck", context := [("e", .base "Expr")],
        premises :=
          [ .negQuery "isBad" [.fvar "e"]
          , .base (.freshness { varName := "x", term := .fvar "e" })
          , .base (.scopedStep { binders := [.base "Expr"], resultType := .base "Expr",
                                 source := .bvar 0, target := .fvar "e" })
          , .base (.forAll "xs" "el" (.relationQuery "ok" [.fvar "el"])) ],
        conclusion := { head := "reaches", args := [.fvar "e", .fvar "e"] } } ]
  equations :=
    [ { name := "ShadowAndSubst",
        typeContext := [("k", .arrow (.base "Expr") (.base "Expr")), ("a", .base "Expr")],
        premises := [.relationQuery "ok" [.fvar "a"]],
        left := .multiLambda 2 ["x", "y"]
          (.subst
            (.lambda (some "x") (.lambda (some "x")
              (.collection .hashBag [.bvar 0, .bvar 1, .bvar 2, .bvar 3] (some "bagRest"))))
            (.apply Pattern.evalHead [.lambda none (.bvar 0), .fvar "a"])),
        right := .collection .vec
          [ .multiLambda 0 [] (.fvar "a")
          , .multiLambda 2 [] (.bvar 1)
          , .collection .hashSet [.apply Pattern.evalHead [.fvar "k", .fvar "a"],
                                  .apply Pattern.evalHead [.apply "K" [], .fvar "a", .fvar "a"]] (some "setRest") ]
          (some "vecRest"),
        bindings := some
          { dependencies := [("k", [.base "Expr"])]
            occurrences :=
              [ { name := "k", site := .right, path := [2, 0], arguments := [.fvar "a"] }
              , { name := "a", site := .premise 0 0 0, path := [], arguments := [] } ] } } ]
  rewrites :=
    [ { name := "BetaHO",
        typeContext := [("f", .arrow (.base "Expr") (.base "Expr")), ("v", .base "Expr")],
        premises := [.congruence (.apply Pattern.evalHead [.fvar "f", .fvar "v"]) (.fvar "v")],
        left := .apply "App" [.lambda (some "z") (.apply Pattern.evalHead [.fvar "f", .bvar 0]), .fvar "v"],
        right := .subst (.apply Pattern.evalHead [.fvar "f", .bvar 0]) (.fvar "v"),
        bindings := some
          { dependencies := [("f", [.base "Expr"])]
            occurrences := [{ name := "f", site := .left, path := [0, 0], arguments := [.bvar 0] }] } } ]

theorem richHOModule_wf : WellFormedCanonical richHOModule = true := by
  decide

/-- **Positive Control 3 (Rich Nested HO, Collections, Escapes & All 4 Observation Polarities):**
Every feature — including multi-binders, shadowed binders, explicit substitution, `?k[args]`,
`(subst body, arg)`, `$eval(...)`, all three collection kinds with rests, escaped special
characters, and the distinct observation polarities `->`, `~>`, `~>*`, `==` — round-trips
identically through `printCanonical` and `parseCanonical`. -/
theorem nested_binder_and_collection_roundtrip :
    parseCanonical (printCanonical richHOModule) = .ok richHOModule ∧
    (∃ j1 ∈ richHOModule.judgments, j1.observation = .step) ∧
    (∃ j2 ∈ richHOModule.judgments, j2.observation = .path) ∧
    (∃ j3 ∈ richHOModule.judgments, j3.observation = .equation) ∧
    Tok.dollarEval ∈ emitCanonical richHOModule := by
  refine ⟨parseCanonical_printCanonical richHOModule richHOModule_wf, ?_, ?_, ?_, ?_⟩
  · exact ⟨{ name := "oneStep", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .step },
           by decide, rfl⟩
  · exact ⟨{ name := "reaches", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .path },
           by decide, rfl⟩
  · exact ⟨{ name := "equiv", inputs := [.base "Expr"], outputs := [.base "Expr"], observation := .equation },
           by decide, rfl⟩
  · simp [emitCanonical, emitBlock, emitEquation, emitPattern_collection, emitPattern_apply,
      joinCommaToks, emitCommaSep, richHOModule]

/-- Compact higher-order module exercising canonical idempotence via `parseCanonical_printCanonical`
and `printCanonical_parseCanonical_roundtrip`. -/
def miniHOModule : CanonicalHOModule where
  moduleName := "Mini"
  theoryName := "HO"
  types := [{ name := "T" }]
  terms :=
    [ { label := "Lam", category := "T",
        params := [.abstractionNamed (some "x") "k" (.arrow (.base "T") (.base "T"))],
        syntaxPattern := [.terminal "lam", .nonTerminal "k"] } ]
  judgments :=
    [ { name := "step", inputs := [.base "T"], outputs := [.base "T"], observation := .step }
    , { name := "path", inputs := [.base "T"], outputs := [.base "T"], observation := .path }
    , { name := "eqv", inputs := [.base "T"], outputs := [.base "T"], observation := .equation } ]
  rewrites :=
    [ { name := "R", typeContext := [("k", .arrow (.base "T") (.base "T"))], premises := [],
        left := .apply "Lam" [.lambda (some "x") (.apply Pattern.evalHead [.fvar "k", .bvar 0])],
        right := .subst (.bvar 0) (.fvar "k") } ]

/-- Concrete canonical HO `.module` text for `miniHOModule`, exercising native HO abstraction
(`^x.k:[T -> T]`), `^x.?k[x]`, explicit substitution `[ ? "k" /#0 ] #0`, and the three-way
computational observation distinction `~>`, `~>*`, and `==`. -/
def miniHOText : String := printCanonical miniHOModule

/-- Exact round-trip and canonical idempotence on `miniHOModule`, preserving native HO binders
and all three computational observation polarities (`~>`, `~>*`, `==`). -/
theorem miniHO_canonical_roundtrip :
    parseCanonical miniHOText = .ok miniHOModule ∧
    (∀ m', parseCanonical (printCanonical miniHOModule) = .ok m' →
      printCanonical m' = printCanonical miniHOModule) :=
  printCanonical_parseCanonical_roundtrip
    (parseCanonical_printCanonical miniHOModule (by decide))

/-! ### 8D. Negative Controls: Malformed Canonical Inputs & Concrete Semantic Obstructions -/

private theorem parseSyntaxItemsFuel_step_str (f : Nat) (stop : Tok) (s : String) (rest : List Tok)
    (hne : Tok.str s ≠ stop) :
    parseSyntaxItemsFuel (f + 2) stop (.str s :: rest) =
      (do let (is, rem) ← parseSyntaxItemsFuel (f + 1) stop rest; pure (.terminal s :: is, rem)) := by
  conv_lhs => unfold parseSyntaxItemsFuel
  simp [beq_false_of_ne hne, parseSyntaxItemFuel, bind, Except.bind]

private theorem parseSyntaxItemsFuel_step_ident (f : Nat) (stop : Tok) (nm : String) (t : Tok)
    (rest : List Tok) (hne : Tok.ident nm ≠ stop) (hlp : t ≠ .lparen) :
    parseSyntaxItemsFuel (f + 2) stop (.ident nm :: t :: rest) =
      (do let (is, rem) ← parseSyntaxItemsFuel (f + 1) stop (t :: rest)
          pure (.nonTerminal nm :: is, rem)) := by
  conv_lhs => unfold parseSyntaxItemsFuel
  have hitem : parseSyntaxItemFuel (f + 1) (.ident nm :: t :: rest) = .ok (.nonTerminal nm, t :: rest) := by
    cases t <;> first | exact False.elim (hlp rfl) | rfl
  simp [beq_false_of_ne hne, hitem, bind, Except.bind]

private theorem parseSyntaxItemsFuel_err_semi (f : Nat) (rest : List Tok) :
    parseSyntaxItemsFuel (f + 3) .colon (.semi :: rest) = .error "expected syntax pattern operator" := by
  conv_lhs => unfold parseSyntaxItemsFuel
  simp [parseSyntaxItemFuel, parseSyntaxOpFuel, bind, Except.bind]

/-- **Negative Control 1 (Malformed Canonical Inputs Rejected):**
Truncated modules, unclosed string literals, invalid missing-colon term declarations, and
mismatched entry theory names are all deterministically rejected (`.error _`) by `parseCanonical`. -/
theorem malformed_canonical_text_rejected :
    (∃ e, parseCanonical "Module Bad { Theory T() { Types { A;" = .error e) ∧
    (∃ e, parseCanonical "Module Bad { Theory T() { Terms { \"unclosed" = .error e) ∧
    (∃ e, parseCanonical "Module Bad { Theory T() { Terms { \"C\" . |- \"c\" A; } } theory T() }" = .error e) ∧
    (∃ e, parseCanonical "Module Bad { Theory A() { } theory B() }" = .error e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Truncated module text (missing closing braces & footer)
    refine ⟨"unexpected end of tokens before closing delimiter", ?_⟩
    have hlex : lex "Module Bad { Theory T() { Types { A;" =
        .ok [.ident "Module", .ident "Bad", .lbrace, .ident "Theory", .ident "T", .lparen, .rparen,
             .lbrace, .ident "Types", .lbrace, .ident "A", .semi] := rfl
    simp only [parseCanonical, hlex, bind, Except.bind]
    rfl
  · -- 2. Unclosed string literal rejected by lexer
    refine ⟨"unterminated string literal", ?_⟩
    have hlex : lex "Module Bad { Theory T() { Terms { \"unclosed" =
        .error "unterminated string literal" := rfl
    simp only [parseCanonical, hlex, bind, Except.bind]
  · -- 3. Invalid missing-colon term syntax rejected by grammar rule parser
    refine ⟨"expected syntax pattern operator", ?_⟩
    have hlex : lex "Module Bad { Theory T() { Terms { \"C\" . |- \"c\" A; } } theory T() }" =
        .ok [.ident "Module", .ident "Bad", .lbrace, .ident "Theory", .ident "T", .lparen, .rparen,
             .lbrace, .ident "Terms", .lbrace, .str "C", .dot, .turnstile, .str "c", .ident "A",
             .semi, .rbrace, .rbrace, .ident "theory", .ident "T", .lparen, .rparen, .rbrace] := rfl
    have hsyn : parseSyntaxItemsTop .colon
        [.str "c", .ident "A", .semi, .rbrace, .rbrace, .ident "theory", .ident "T", .lparen, .rparen, .rbrace] =
        .error "expected syntax pattern operator" := by
      unfold parseSyntaxItemsTop
      change parseSyntaxItemsFuel (19 + 2) .colon _ = _
      rw [parseSyntaxItemsFuel_step_str 19 .colon "c" _ (by intro h; cases h)]
      rw [parseSyntaxItemsFuel_step_ident 18 .colon "A" .semi _ (by intro h; cases h) (by intro h; cases h)]
      rw [parseSyntaxItemsFuel_err_semi 16 _]
      rfl
    have hgr : parseGrammarRule
        [.str "C", .dot, .turnstile, .str "c", .ident "A", .semi, .rbrace, .rbrace,
         .ident "theory", .ident "T", .lparen, .rparen, .rbrace] =
        .error "expected syntax pattern operator" := by
      simp only [parseGrammarRule, parseCommaSep, beq_self_eq_true, ↓reduceIte, bind, Except.bind, hsyn]
    have hblock : parseOptionalBlock "Terms" parseGrammarRule
        [.ident "Terms", .lbrace, .str "C", .dot, .turnstile, .str "c", .ident "A", .semi,
         .rbrace, .rbrace, .ident "theory", .ident "T", .lparen, .rparen, .rbrace] =
        .error "expected syntax pattern operator" := by
      simp only [parseOptionalBlock, beq_self_eq_true, ↓reduceIte, parseRepeatUntil,
        parseRepeatUntilGo, bind, Except.bind, hgr]
      rfl
    have htypes : parseOptionalBlock "Types" parseTypeDecl
        [.ident "Terms", .lbrace, .str "C", .dot, .turnstile, .str "c", .ident "A", .semi,
         .rbrace, .rbrace, .ident "theory", .ident "T", .lparen, .rparen, .rbrace] =
        .ok ([], [.ident "Terms", .lbrace, .str "C", .dot, .turnstile, .str "c", .ident "A", .semi,
         .rbrace, .rbrace, .ident "theory", .ident "T", .lparen, .rparen, .rbrace]) := rfl
    simp only [parseCanonical, hlex, bind, Except.bind, parseModule, htypes, hblock]
  · -- 4. Mismatched entry theory name rejected by module footer check
    refine ⟨"entry theory 'B' does not match declared theory 'A'", ?_⟩
    have hlex : lex "Module Bad { Theory A() { } theory B() }" =
        .ok [.ident "Module", .ident "Bad", .lbrace, .ident "Theory", .ident "A", .lparen, .rparen,
             .lbrace, .rbrace, .ident "theory", .ident "B", .lparen, .rparen, .rbrace] := rfl
    simp only [parseCanonical, hlex, bind, Except.bind]
    rfl

/-- **Negative Control 2A (Concrete Infinite-Ground Obstruction on `Nat`):** -/
theorem nat_not_finite_ground :
    ¬ FiniteGroundSort natSig "Nat" ∧
    ∃ t, GroundTerm natSig "Nat" t ∧ t ∉ [natTerm 0, natTerm 1, natTerm 2] :=
  ⟨nat_finitely_many_ctors_infinite_ground.2.2,
   nat_finitely_many_ctors_infinite_ground.2.1 [natTerm 0, natTerm 1, natTerm 2]⟩

/-- **Negative Control 2B (Concrete Open-Theory Extension Counterexample on `Signal`):** -/
theorem open_extension_counterexample :
    let premature := complementTerms signalSigClosed "Signal" isUserDec
    let timeout := Pattern.apply "Timeout" []
    GroundTerm signalSigExtended "Signal" timeout ∧
    isUserDec timeout = false ∧
    timeout ∉ premature ∧
    timeout ∈ complementTerms signalSigExtended "Signal" isUserDec :=
  let h := open_theory_extension_breaks_complement
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Negative Control 2C (Concrete Unstratified Cycle Rejection on `p(a) :- not p(a)`):** -/
theorem unstratified_cycle_rejected :
    (¬ ∃ rank : String → Nat, ValidStratification (selfNegProg (.apply "a" [])) rank) ∧
    (¬ ∃ M : Pattern → Prop, M (.apply "a" []) ↔ ¬ M (.apply "a" [])) :=
  unstratified_not_no_consistent_model (.apply "a" [])

/-- **Negative Control 2D (Builtin Infinite Carrier Guard):**
Even though `Name = String` in `richHOModule` has zero grammar rules in `richHOModule.terms`,
`FiniteGroundSortInModule` rejects it because `Name` carries `.builtinString` rather than `.ast`. -/
theorem richHOModule_builtin_string_not_finiteGroundInModule :
    ¬ FiniteGroundSortInModule richHOModule "Name" := by
  intro h
  have hast := finiteGroundSortInModule_implies_ast h
  exact absurd hast (by decide)

end Mettapedia.GSLT.LanguageDef.ModuleSource.CanonicalHOPrint
