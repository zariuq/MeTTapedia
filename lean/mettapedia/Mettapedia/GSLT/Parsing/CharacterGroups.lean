module

public import Mettapedia.GSLT.Parsing.CharacterRuns

/-!
# Scanning to a group of characters with consuming restart

A source rule reads a character for each predicate. Failure of a
predicate consumes that character and returns to the start of the
rule. A partial match is never backed up. The machine retains just
an index into the compiled table, its byte position, and the input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.CharacterClass.Group

abbrev Pattern := List (Predicate Char)

/-- A successful group leaves the following characters alone. The
middle list of the conclusion records precisely the consumed text. -/
inductive Reads (all : Pattern) : Pattern → List Char → List Char → List Char → Bool → Prop
  | done {cs} : Reads all [] cs [] cs true
  | eof {p ps} : Reads all (p :: ps) [] [] [] false
  | next {c cs p ps taken rest hit} :
      Predicate.eval c p = true → Reads all ps cs taken rest hit →
      Reads all (p :: ps) (c :: cs) (c :: taken) rest hit
  | again {c cs p ps taken rest hit} :
      Predicate.eval c p = false → Reads all all cs taken rest hit →
      Reads all (p :: ps) (c :: cs) (c :: taken) rest hit

structure Result where
  found : Bool
  position : Point
  tests : Nat
  deriving DecidableEq, Repr

def emit (group : Pattern) := group.map Predicate.compile

/-- An empty tail of tests succeeds even on the last byte.
Only a non-final state tests a character. -/
def execute (code : List (Table Char)) (i base : Nat) : List Char → Result
  | [] => ⟨decide (code.length ≤ i), ⟨base, []⟩, 0⟩
  | c :: cs =>
    match code[i]? with
    | none => ⟨true, ⟨base, c :: cs⟩, 0⟩
    | some t =>
      let r := execute code (if t.test c then i + 1 else 0) (base + c.utf8Size) cs
      { r with tests := r.tests + 1 }

variable {all pending : Pattern} {input taken rest : List Char} {hit : Bool}

theorem Reads.partition (h : Reads all pending input taken rest hit) :
    input = taken ++ rest ∧ (hit = false → rest = []) := by
  induction h with
  | done | eof => simp
  | next _ _ ih | again _ _ ih => exact ⟨by simp [ih.1], ih.2⟩

private theorem at_test {i : Nat} {p : Predicate Char} {ps : Pattern}
    (atIndex : all.drop i = p :: ps) :
    (emit all)[i]? = some p.compile ∧ all.drop (i + 1) = ps := by
  have start := congrArg List.head? atIndex
  have tail := congrArg List.tail atIndex
  simp only [List.head?_drop, List.head?_cons] at start
  exact ⟨by simp [emit, start], by simpa [List.tail_drop] using tail⟩

private theorem next_byte (c : Char) (cs : List Char) :
    (c :: cs).utf8Encode.size = c.utf8Size + cs.utf8Encode.size := by
  rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
    List.size_toByteArray, String.length_utf8EncodeChar]

theorem Reads.machine (h : Reads all pending input taken rest hit)
    (base i : Nat) (atIndex : all.drop i = pending) :
    execute (emit all) i base input =
      ⟨hit, ⟨base + taken.utf8Encode.size, rest⟩, taken.length⟩ := by
  induction h generalizing base i with
  | @done cs =>
    have endPos : all.length ≤ i := by
      have count := congrArg List.length atIndex
      rw [List.length_drop, List.length_nil] at count
      omega
    cases cs <;> simp [execute, emit, endPos]
  | eof =>
    have short : ¬ all.length ≤ i := fun le => by
      rw [List.drop_eq_nil_of_le le] at atIndex
      contradiction
    simp [execute, emit, short]
  | @next c cs p ps _ _ _ accepts _ ih =>
    obtain ⟨test, tail⟩ := at_test atIndex
    simp [execute, test, Predicate.correct, accepts, ih _ _ tail, next_byte, Nat.add_assoc]
  | @again c cs p ps _ _ _ misses _ ih =>
    have test := (at_test atIndex).1
    simp [execute, test, Predicate.correct, misses, ih _ 0 rfl, next_byte, Nat.add_assoc]

/-- At every position the source rule has an outcome. No fuel for
backtracking or searching for a delimiter is needed. -/
theorem total (all pending : Pattern) (input : List Char) :
    ∃ taken rest hit, Reads all pending input taken rest hit := by
  induction input generalizing pending with
  | nil =>
    cases pending with
    | nil => exact ⟨_, _, _, .done⟩
    | cons => exact ⟨_, _, _, .eof⟩
  | cons c cs ih =>
    cases pending with
    | nil => exact ⟨_, _, _, .done⟩
    | cons p ps =>
      cases test : p.eval c with
      | true =>
        obtain ⟨_, _, _, next⟩ := ih ps
        exact ⟨_, _, _, .next test next⟩
      | false =>
        obtain ⟨_, _, _, again⟩ := ih all
        exact ⟨_, _, _, .again test again⟩

theorem correct (group : Pattern) (input : List Char) (base : Nat) :
    ∃ taken rest hit, Reads group group input taken rest hit ∧
      input = taken ++ rest ∧
      execute (emit group) 0 base input =
        ⟨hit, ⟨base + taken.utf8Encode.size, rest⟩, taken.length⟩ := by
  obtain ⟨taken, rest, hit, h⟩ := total group group input
  exact ⟨taken, rest, hit, h, h.partition.1, h.machine base 0 rfl⟩

theorem linear (group : Pattern) (input : List Char) (base : Nat) :
    let r := execute (emit group) 0 base input
    r.tests + r.position.rest.length = input.length ∧
    (r.found = false → r.tests = input.length) := by
  obtain ⟨taken, rest, hit, h, split, result⟩ := correct group input base
  rw [result]
  have size := congrArg List.length split
  simp only [List.length_append] at size
  exact ⟨size.symm, fun failed => by rw [h.partition.2 failed] at size; simpa using size.symm⟩

def delimiter : Pattern := [.among ['λ', 'Ω'], .one '!']

theorem after_mismatch :
    execute (emit delimiter) 0 7 ['λ','λ','!','z','Ω','!','x'] =
      ⟨true, ⟨16, ['x']⟩, 6⟩ ∧
    execute (emit delimiter) 0 7 ['λ','λ','!'] =
      ⟨false, ⟨12, []⟩, 3⟩ ∧
    execute (emit delimiter) 0 7 ['λ','!'] =
      ⟨true, ⟨10, []⟩, 2⟩ := by decide +kernel

end Mettapedia.GSLT.Parsing.CharacterClass.Group
