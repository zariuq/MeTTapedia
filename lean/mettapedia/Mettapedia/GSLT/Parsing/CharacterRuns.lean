module

public import Mettapedia.GSLT.Parsing.CharacterClass
public import Mettapedia.GSLT.Parsing.ParserPackInputOccurrence
public import Mettapedia.GSLT.Parsing.PrattTransition

/-!
# Character runs, restart positions and consuming failures

The source consumes the maximal initial list satisfying a predicate.
The scanner advances its byte pointer one scalar at a time. The
composed result includes the next unread input and the byte position,
even when a continuation reports an error.

A character-level recovery handler can be used after token parsing
fails. If that handler itself fails we retain the original failure.
Otherwise the original diagnostic is saved at the restart position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.CharacterClass

open ParserPackInputOccurrence

structure Point where
  bytes : Nat
  rest : List Char
  deriving DecidableEq, Repr

/-- Only the table and the next scalar are inspected at each step. -/
def scan (t : Table Char) (base : Nat) : List Char → Point
  | [] => ⟨base, []⟩
  | c :: more =>
    if t.test c then scan t (base + c.utf8Size) more else ⟨base, c :: more⟩

noncomputable def span (p : Predicate Char) (base : Nat) (input : List Char) : Point :=
  let test := fun c => p.eval c
  ⟨base + (input.takeWhile test).utf8Encode.size, input.dropWhile test⟩

private theorem byte_step (c : Char) (cs : List Char) :
    (c :: cs).utf8Encode.size = c.utf8Size + cs.utf8Encode.size := by
  rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
    List.size_toByteArray, String.length_utf8EncodeChar]

theorem scan_correct (p : Predicate Char) (base : Nat) (input : List Char) :
    scan p.compile base input = span p base input := by
  induction input generalizing base with
  | nil => simp [scan, span]
  | cons c cs ih =>
    rw [scan, Predicate.correct]
    cases hit : p.eval c <;>
      simp [hit, ih, span, byte_step, Nat.add_assoc]

/-- The arithmetic cursor is precisely an entry of the input's
position table, even when a scalar occupies several bytes. -/
theorem scan_offset (p : Predicate Char) (base : Nat) (input : List Char) :
    let n := (input.takeWhile fun c => p.eval c).length
    (byteOffsetsFrom base input)[n]? = some (scan p.compile base input).bytes := by
  let test := fun c => p.eval c
  have split : input.takeWhile test ++ input.dropWhile test = input :=
    List.takeWhile_append_dropWhile
  have shorter : (input.takeWhile test).length ≤ input.length := by
    conv => rhs; rw [← split, List.length_append]
    omega
  have taken : input.take (input.takeWhile test).length = input.takeWhile test := by
    conv => lhs; arg 2; rw [← split]
    rw [List.take_left]
  rw [scan_correct]
  exact (byteOffsetsFrom_lookup base input _ shorter).trans (by rw [taken]; rfl)

/-- The first character is compulsory. The two other components
can include the grammar's own handling of comments or whitespace. -/
def handler (first more : Predicate Char) (after : Point → Option Point) (atError : Point) :
    Option Point :=
  match atError.rest with
  | [] => none
  | c :: cs =>
    if first.compile.test c then after (scan more.compile (atError.bytes + c.utf8Size) cs)
    else none

inductive Recovery (D : Type) where
  | failed (position : Point) (error : D)
  | resumed (position : Point) (saved : D)
  deriving DecidableEq, Repr

def recover {D : Type} (first more : Predicate Char) (after : Point → Option Point)
    (position : Point) (reason : D) : Recovery D :=
  match handler first more after position with
  | none => .failed position reason
  | some stop => .resumed stop reason

variable {D : Type} (first more : Predicate Char) (after : Point → Option Point)
  (atError : Point) (reason : D)

theorem resumes_iff (stop : Point) (msg : D) :
    recover first more after atError reason = .resumed stop msg ↔
      reason = msg ∧ ∃ c cs, atError.rest = c :: cs ∧ first.eval c = true ∧
        after (span more (atError.bytes + c.utf8Size) cs) = some stop := by
  unfold recover handler
  cases atError.rest with
  | nil => simp
  | cons c cs =>
    simp only [Predicate.correct, scan_correct]
    cases step : first.eval c <;> simp [step]
    cases after (span more (atError.bytes + c.utf8Size) cs) <;> simp [and_comm]

theorem retains_error :
    recover first more after atError reason = .failed atError reason ↔
      ¬ ∃ c cs stop, atError.rest = c :: cs ∧ first.eval c = true ∧
        after (span more (atError.bytes + c.utf8Size) cs) = some stop := by
  unfold recover handler
  cases atError.rest with
  | nil => simp
  | cons c cs =>
    simp only [Predicate.correct, scan_correct]
    cases step : first.eval c <;> simp [step]
    cases after (span more (atError.bytes + c.utf8Size) cs) <;> simp

/-- Once an opener has been consumed, resetting the byte position
would turn a visible failure into the end of a repetition. -/
theorem rollback_changes_answer {N E : Type} {limit : Nat} {left next : Pratt.Cursor N}
    (issue : D) (consumed : left.pos < next.pos) (inside : next.pos ≤ limit) :
    let result := @Pratt.trailing N D E limit left
    result (.tried ⟨next, some issue⟩) = .done (.refused next issue) ∧
    result (.tried ⟨{ next with pos := left.pos }, some issue⟩) =
      .done (.parsed {left with prec := next.prec}) := by
  have valid : left.pos ≤ limit := by omega
  simp [Pratt.trailing, Nat.not_lt_of_ge inside, Nat.not_lt_of_ge valid,
        Nat.not_lt_of_ge (Nat.le_of_lt consumed), Nat.ne_of_gt consumed]

/-- A non-ASCII delimiter following a multibyte run is left for its
owner. A recovery that starts on the delimiter makes no progress. -/
theorem delimiter_cases :
    let first := (Predicate.one '終').neg
    let more := (Predicate.among ['終', ' ']).neg
    recover first more some ⟨8, ['λ', '猫', '終']⟩ 7 = .resumed ⟨13, ['終']⟩ 7 ∧
    recover first more some ⟨8, ['終', '猫']⟩ 7 = .failed ⟨8, ['終', '猫']⟩ 7 := by
  decide

end Mettapedia.GSLT.Parsing.CharacterClass
