module

meta import MeTTailCore.Tools.ReprMatchers
public import Mettapedia.GSLT.LanguageDef.NativeOpsSyntax
public import Mettapedia.GSLT.LanguageDef.NativeOpsQuotedString

/-!
# Lexing the emitted native C fragment

Tokens retain character lists, avoiding opaque UTF-8 reconstruction during
artifact checking. The fragment includes decimal and hexadecimal number tokens, identifiers,
punctuation, quoted strings with generated C escapes, and C comments.
Unsupported characters and unfinished strings or comments are refused. This is the
required generated fragment, rather than the whole C preprocessing language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.NativeOps.NativeC

inductive Token where
  | identifier (characters : List Char)
  | number (characters : List Char)
  | quoted (characters : List Char)
  | punctuation (characters : List Char)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.GSLT.LanguageDef.NativeOps.NativeC.Token

inductive LexFault where
  | character | escape | unfinishedQuoted | unfinishedComment
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.GSLT.LanguageDef.NativeOps.NativeC.LexFault

inductive LexMode where
  | idle | identifier | number | quoted | quotedEscape | slash | lineComment | blockComment | commentStar
  | quotedOctal (value remaining : Nat)
  | pair (first : Char)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.GSLT.LanguageDef.NativeOps.NativeC.LexMode

structure LexState where
  mode : LexMode := .idle
  currentRev : List Char := []
  tokensRev : List Token := []
  fault : Option LexFault := none
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.GSLT.LanguageDef.NativeOps.NativeC.LexState

def initial : LexState := {}

def letter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The lexical prefix fixes radix without changing the retained spelling.
The numeric reader separately requires at least one valid digit. -/
def hexadecimalPrefix (reversed : List Char) : Bool :=
  match reversed.reverse with
  | '0' :: 'x' :: _ | '0' :: 'X' :: _ => true
  | _ => false

def octalDigit (c : Char) : Bool := '0' ≤ c && c ≤ '7'

def whitespace (c : Char) : Bool := [' ', '\t', '\n', '\r', '\x0b', '\x0c'].contains c

def punctuation (c : Char) : Bool :=
  ['(', ')', '{', '}', '[', ']', '.', ',', ';', ':', '?', '#', '~'].contains c

def pairedFirst (c : Char) : Bool := ['-', '+', '=', '!', '<', '>', '&', '|', '*', '%', '^'].contains c

def pairAllowed (first second : Char) : Bool :=
  ((first == '-' && second == '>') ||
    (first == '+' && second == '+') ||
    (first == '-' && second == '-') ||
    (first == '<' && second == '<') ||
    (first == '>' && second == '>') ||
    (first == '&' && second == '&') ||
    (first == '|' && second == '|') ||
    (['-', '+', '=', '!', '<', '>', '&', '|', '*', '%', '^'].contains first && second == '='))

def emit (state : LexState) (token : Token) : LexState :=
  { state with mode := .idle, currentRev := [], tokensRev := token :: state.tokensRev }

def idle (state : LexState) (c : Char) : LexState :=
  if whitespace c then state
  else if letter c then { state with mode := .identifier, currentRev := [c] }
  else if digit c then { state with mode := .number, currentRev := [c] }
  else if c == '"' then { state with mode := .quoted, currentRev := [] }
  else if c == '/' then { state with mode := .slash }
  else if pairedFirst c then { state with mode := .pair c }
  else if punctuation c then emit state (.punctuation [c])
  else { state with fault := some .character }

def step (state : LexState) (c : Char) : LexState :=
  if state.fault.isSome then state
  else match state.mode with
    | .idle => idle state c
    | .identifier =>
        if letter c || digit c then { state with currentRev := c :: state.currentRev }
        else idle (emit state (.identifier state.currentRev.reverse)) c
    | .number =>
        if state.currentRev.head? == some 'u' || state.currentRev.head? == some 'U' then
          if letter c || digit c then { state with fault := some .character }
          else idle (emit state (.number state.currentRev.reverse)) c
        else if state.currentRev == ['0'] && (c == 'x' || c == 'X') then
          { state with currentRev := c :: state.currentRev }
        else if digit c || (hexadecimalPrefix state.currentRev &&
            (Mettapedia.GSLT.LanguageDef.NativeOpsQuotedString.hexDigit c).isSome) then
          { state with currentRev := c :: state.currentRev }
        else if c == 'u' || c == 'U' then { state with currentRev := c :: state.currentRev }
        else if letter c then { state with fault := some .character }
        else idle (emit state (.number state.currentRev.reverse)) c
    | .quoted =>
        if c == '"' then emit state (.quoted state.currentRev.reverse)
        else if c == '\\' then { state with mode := .quotedEscape }
        else if c < ' ' then { state with fault := some .character }
        else { state with currentRev := c :: state.currentRev }
    | .quotedEscape =>
        if c == '"' || c == '\\' then { state with mode := .quoted, currentRev := c :: state.currentRev }
        else if octalDigit c then { state with mode := .quotedOctal (c.toNat - '0'.toNat) 2 }
        else { state with fault := some .escape }
    | .quotedOctal value remaining =>
        if octalDigit c then
          let next := value * 8 + (c.toNat - '0'.toNat)
          if remaining = 1 then
            if 0 < next ∧ next < 128 then
              { state with mode := .quoted, currentRev := Char.ofNat next :: state.currentRev }
            else { state with fault := some .escape }
          else { state with mode := .quotedOctal next (remaining - 1) }
        else { state with fault := some .escape }
    | .slash =>
        if c == '/' then { state with mode := .lineComment }
        else if c == '*' then { state with mode := .blockComment }
        else idle (emit state (.punctuation ['/'])) c
    | .lineComment => if c == '\n' then { state with mode := .idle } else state
    | .blockComment => if c == '*' then { state with mode := .commentStar } else state
    | .commentStar =>
        if c == '/' then { state with mode := .idle }
        else if c == '*' then state
        else { state with mode := .blockComment }
    | .pair first =>
        if pairAllowed first c then emit state (.punctuation [first, c])
        else idle (emit state (.punctuation [first])) c

def finish (state : LexState) : Except LexFault (List Token) :=
  match state.fault with
  | some fault => .error fault
  | none => match state.mode with
    | .idle | .lineComment => .ok state.tokensRev.reverse
    | .identifier => .ok ((.identifier state.currentRev.reverse) :: state.tokensRev).reverse
    | .number => .ok ((.number state.currentRev.reverse) :: state.tokensRev).reverse
    | .pair first => .ok ((.punctuation [first]) :: state.tokensRev).reverse
    | .slash => .ok ((.punctuation ['/']) :: state.tokensRev).reverse
    | .quoted | .quotedEscape | .quotedOctal .. => .error .unfinishedQuoted
    | .blockComment | .commentStar => .error .unfinishedComment

def lex (characters : List Char) : Except LexFault (List Token) :=
  finish (characters.foldl step initial)

theorem unsigned_suffix_retained : lex "0u;0U".toList = .ok
    [.number ['0', 'u'], .punctuation [';'], .number ['0', 'U']] := (rfl)

theorem mixed_unsigned_suffix_refused : lex "0u1".toList = .error .character := (rfl)

theorem scan_append (state : LexState) (first second : List Char) :
    (first ++ second).foldl step state = second.foldl step (first.foldl step state) :=
  List.foldl_append

/-- Completed tokens do not affect the scanning of later characters. -/
def withEarlierTokens (state : LexState) (earlier : List Token) : LexState :=
  { state with tokensRev := state.tokensRev ++ earlier }

theorem with_earlier_mode (state : LexState) (earlier : List Token) :
    (withEarlierTokens state earlier).mode = state.mode := rfl

theorem with_earlier_current (state : LexState) (earlier : List Token) :
    (withEarlierTokens state earlier).currentRev = state.currentRev := rfl

theorem with_earlier_fault (state : LexState) (earlier : List Token) :
    (withEarlierTokens state earlier).fault = state.fault := rfl

theorem emit_with_earlier_tokens (state : LexState) (earlier : List Token) (token : Token) :
    emit (withEarlierTokens state earlier) token =
      withEarlierTokens (emit state token) earlier := by
  cases state
  rfl

theorem idle_with_earlier_tokens (state : LexState) (earlier : List Token) (c : Char) :
    idle (withEarlierTokens state earlier) c = withEarlierTokens (idle state c) earlier := by
  unfold idle
  split_ifs <;> rfl

theorem step_with_earlier_tokens (state : LexState) (earlier : List Token) (c : Char) :
    step (withEarlierTokens state earlier) c = withEarlierTokens (step state c) earlier := by
  cases state with
  | mk mode current tokens fault =>
    cases fault with
    | some fault => rfl
    | none =>
      cases mode <;> simp only [step, with_earlier_mode, with_earlier_current,
        with_earlier_fault, Option.isSome_none, Bool.false_eq_true, ite_false,
        emit_with_earlier_tokens, idle_with_earlier_tokens]
      all_goals split_ifs <;> rfl

theorem scan_with_earlier_tokens (state : LexState) (earlier : List Token)
    (characters : List Char) :
    characters.foldl step (withEarlierTokens state earlier) =
      withEarlierTokens (characters.foldl step state) earlier := by
  induction characters generalizing state with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.foldl_cons, step_with_earlier_tokens, ih]

/-- A segment ending between tokens can be composed without rechecking the
already completed prefix. This does not split a pending token or comment. -/
def completed (tokens : List Token) : LexState :=
  { tokensRev := tokens.reverse }

theorem completed_segments (first second : List Char) (firstTokens secondTokens : List Token)
    (firstScan : first.foldl step initial = completed firstTokens)
    (secondScan : second.foldl step initial = completed secondTokens) :
    (first ++ second).foldl step initial = completed (firstTokens ++ secondTokens) := by
  rw [scan_append, firstScan]
  change second.foldl step (withEarlierTokens initial firstTokens.reverse) = _
  rw [scan_with_earlier_tokens, secondScan]
  simp [withEarlierTokens, completed, List.reverse_append]

/-- Finite source pieces compose only when each ends between tokens. Each
piece retains its independently supplied token list and scanner certificate. -/
theorem completed_pieces (pieces : List (List Char × List Token))
    (scanned : List.Forall (fun piece =>
      piece.1.foldl step initial = completed piece.2) pieces) :
    (pieces.flatMap Prod.fst).foldl step initial =
      completed (pieces.flatMap Prod.snd) := by
  induction pieces with
  | nil => rfl
  | cons piece rest ih =>
    have parts := (List.forall_cons _ piece rest).mp scanned
    exact completed_segments piece.1 (rest.flatMap Prod.fst)
      piece.2 (rest.flatMap Prod.snd) parts.1 (ih parts.2)

theorem lex_of_completed (characters : List Char) (tokens : List Token)
    (scanned : characters.foldl step initial = completed tokens) :
    lex characters = .ok tokens := by
  unfold lex
  rw [scanned]
  simp [finish, completed]

theorem failed_step (state : LexState) (fault : LexFault)
    (failed : state.fault = some fault) (c : Char) : step state c = state := by
  simp [step, failed]

theorem failed_scan (state : LexState) (fault : LexFault)
    (failed : state.fault = some fault) (characters : List Char) :
    characters.foldl step state = state := by
  induction characters with
  | nil => rfl
  | cons c rest ih => simpa only [List.foldl_cons, failed_step state fault failed c] using ih

theorem segment_composition (state next final : LexState) (piece rest : List Char)
    (transition : piece.foldl step state = next)
    (tail : rest.foldl step next = final) :
    (piece ++ rest).foldl step state = final := by
  rw [scan_append, transition, tail]

theorem emitted_arrow_guard_tokens : lex "x->y>=UINT64_C(64)".toList = .ok
    [.identifier ['x'], .punctuation ['-', '>'], .identifier ['y'], .punctuation ['>', '='],
      .identifier "UINT64_C".toList, .punctuation ['('], .number ['6', '4'],
      .punctuation [')']] := (rfl)

theorem comments_separate_identifiers : lex "x/* kept apart */y// tail".toList =
    .ok [.identifier ['x'], .identifier ['y']] := (rfl)

theorem quoted_include_path : lex "#include \"native_ops.h\"".toList = .ok
    [.punctuation ['#'], .identifier "include".toList, .quoted "native_ops.h".toList] :=
  (rfl)

theorem unfinished_comment_refused : lex "x/*".toList = .error .unfinishedComment :=
  (rfl)

theorem unfinished_quote_refused : lex "\"path".toList = .error .unfinishedQuoted :=
  (rfl)

theorem unsupported_escape_refused : lex "\"a\\b\"".toList = .error .escape :=
  (rfl)

theorem generated_string_escapes_decode : lex ['"','\\','"','\\','\\','\\','0','1','2','"'] =
    .ok [.quoted ['"','\\','\n']] := rfl

theorem unfinished_octal_escape_refused : lex ['"','\\','0','1'] = .error .unfinishedQuoted := rfl

theorem nul_octal_escape_refused : lex ['"','\\','0','0','0','"'] = .error .escape := rfl

theorem hexadecimal_number_retained : lex "0x10".toList = .ok [.number "0x10".toList] :=
  (rfl)

theorem hexadecimal_unsigned_spelling_retained : lex "0XAfU;".toList =
    .ok [.number "0XAfU".toList, .punctuation [';']] := (rfl)

theorem invalid_hexadecimal_digit_refused : lex "0x1g".toList = .error .character :=
  (rfl)

theorem hexadecimal_suffix_is_terminal : lex "0x1u2".toList = .error .character :=
  (rfl)

end Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
