module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterCode
public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame

/-!
# Local operands and dispatch for a register instruction

Preparation uses the original test or condition service, before publishing
any store change. The register instruction chooses an exit by the actual
candidate count. A many-answer condition leaves the original bindings
and the entire candidate list at its choice exit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterInstruction

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open Derivation (Matcher Store)
open Derivation.Conditions
open PackedOccurrences (Codes)

variable {F T V B : Type}

inductive Tag where
  | failed | returned | choice | advance | wrongMatch
  deriving DecidableEq, Repr

def Tag.word : Tag → BitVec 32
  | .failed => 0 | .returned => 1 | .choice => 2 | .advance => 3 | .wrongMatch => 4

structure Operands (F T V B : Type) where
  terminal : Bool
  count : Nat
  update : Option (PointedMatch V B)
  choice : Option (Condition F T × List V)

/-- For a many-answer ask, do not trial even its first point. The frame
holds the untried list and the match at which the ask was entered. -/
def prepare [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B) (s : Store V)
    (code : RegisterCode F T) (m : PointedMatch V B) : Operands F T V B :=
  match code with
  | [] => ⟨true, 0, none, none⟩
  | .test test :: _ => ⟨false, 1, (test.apply M s m.base).map (fun base => ⟨base, m.points⟩), none⟩
  | .ask c :: _ =>
    let candidates := A.list c m.base.bindings
    ⟨false, candidates.length,
      (match candidates with | [point] => answer M A c m point | _ => none),
      some (c, candidates)⟩

def classify (op : Operands F T V B) : Tag :=
  if op.terminal then .returned
  else if op.count = 0 then .failed
  else if 1 < op.count then .choice
  else if op.update.isSome then .advance
  else .failed

inductive Transfer (F T V B : Type) where
  | continue (code : RegisterCode F T) (m : PointedMatch V B)
  | leave (exit : RegisterCode.Exit F T V B)

def transfer (op : Operands F T V B) (code : RegisterCode F T) (m : PointedMatch V B) :
    Tag → Option (Transfer F T V B)
  | .wrongMatch => none
  | .failed => some (.leave .none)
  | .returned => some (.leave (.one m))
  | .advance => op.update.map (.continue code.tail)
  | .choice => op.choice.map fun (c, values) => .leave (.choice c code.tail values m)

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B) (s : Store V)

def complete (transfer : Transfer F T V B) : RegisterCode.Exit F T V B :=
  match transfer with
  | .continue rest next => RegisterCode.execute M A s rest next
  | .leave result => result

theorem local_exact (code : RegisterCode F T) (m : PointedMatch V B) :
    (transfer (prepare M A s code m) code m (classify (prepare M A s code m))).map (complete M A s) =
      some (RegisterCode.execute M A s code m) := by
  cases code with
  | nil => rfl
  | cons op rest =>
    cases op with
    | test test =>
      cases result : test.apply M s m.base <;> simp [prepare, classify, transfer, complete, RegisterCode.execute, result]
    | ask c =>
      cases result : A.list c m.base.bindings with
      | nil => simp [prepare, classify, transfer, complete, RegisterCode.execute, result]
      | cons point tail =>
        cases tail with
        | nil =>
          cases found : answer M A c m point <;>
            simp [prepare, classify, transfer, complete, RegisterCode.execute, result, found]
        | cons second others => simp [prepare, classify, transfer, complete, RegisterCode.execute, result]

theorem many_preserves_choice (c : Condition F T) (rest : RegisterCode F T) (m : PointedMatch V B)
    (point second : V) (tail : List V) (offered : A.list c m.base.bindings = point :: second :: tail) :
    let op := prepare M A s (.ask c :: rest) m
    classify op = .choice ∧
      transfer op (.ask c :: rest) m .choice = some (.leave (.choice c rest (point :: second :: tail) m)) := by
  simp [prepare, classify, transfer, offered]

/-! ## A checked word encoding -/

def wordUpdate (codec : Codes (PointedMatch V B)) : Option (PointedMatch V B) → Option Word
  | none => some 0
  | some result => (codec.encode result).filter (fun word => decide (word ≠ 0))

def decodeUpdate (codec : Codes (PointedMatch V B)) (word : Word) : Option (Option (PointedMatch V B)) :=
  if word = 0 then some none else (codec.decode word).map some

omit [DecidableEq V] in
theorem update_roundtrip (codec : Codes (PointedMatch V B)) {next : Option (PointedMatch V B)} {word : Word}
    (encoded : wordUpdate codec next = some word) : decodeUpdate codec word = some next := by
  cases next with
  | none =>
    have zero : (0 : Word) = word := Option.some.inj encoded
    subst word
    rfl
  | some next =>
    have seen : codec.encode next = some word ∧ word ≠ 0 := by
      simpa [wordUpdate, Option.filter_eq_some_iff] using encoded
    rw [decodeUpdate, if_neg seen.2, codec.reads seen.1]
    rfl

structure Fields where
  terminal : Word
  count : Word
  update : Word
  expected : Word
  deriving DecidableEq, Repr

/-- No store-closing service or outcome is supplied by this encoding.
It packs the operands that the comparisons will read. -/
def pack (codec : Codes (PointedMatch V B)) (op : Operands F T V B) (seed : PointedMatch V B) :
    Option Fields := do
  if op.count < 2^64 then
    let update ← wordUpdate codec op.update
    let expected ← codec.encode seed
    some ⟨booleanWord op.terminal, BitVec.ofNat 64 op.count, update, expected⟩
  else none

def Fields.route (fields : Fields) (current : Word) : Tag :=
  if current ≠ fields.expected then .wrongMatch
  else if fields.terminal = 1 then .returned
  else if fields.count = 0 then .failed
  else if (1 : Word) < fields.count then .choice
  else if fields.update = 0 then .failed else .advance

omit [DecidableEq V] in
theorem packed_operands (codec : Codes (PointedMatch V B)) (op : Operands F T V B) (seed : PointedMatch V B)
    {fields : Fields} (packed : pack codec op seed = some fields) :
    codec.encode seed = some fields.expected ∧ wordUpdate codec op.update = some fields.update := by
  unfold pack at packed
  by_cases fits : op.count < 2^64
  · simp only [if_pos fits] at packed
    change (wordUpdate codec op.update).bind (fun update =>
      (codec.encode seed).bind (fun expected => some ⟨booleanWord op.terminal,
        BitVec.ofNat 64 op.count, update, expected⟩)) = some fields at packed
    obtain ⟨update, made, rest⟩ := Option.bind_eq_some_iff.mp packed
    obtain ⟨expected, seedFound, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact ⟨seedFound, made⟩
  · rw [if_neg fits] at packed
    cases packed

omit [DecidableEq V] in
theorem route_exact (codec : Codes (PointedMatch V B)) (op : Operands F T V B) (seed : PointedMatch V B)
    {fields : Fields} (packed : pack codec op seed = some fields) :
    codec.decode fields.expected = some seed ∧ decodeUpdate codec fields.update = some op.update ∧
      fields.route fields.expected = classify op := by
  unfold pack at packed
  by_cases fits : op.count < 2^64
  · simp only [if_pos fits] at packed
    change (wordUpdate codec op.update).bind (fun update =>
      (codec.encode seed).bind (fun expected => some ⟨booleanWord op.terminal,
        BitVec.ofNat 64 op.count, update, expected⟩)) = some fields at packed
    obtain ⟨update, made, rest⟩ := Option.bind_eq_some_iff.mp packed
    obtain ⟨expected, seedFound, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    refine ⟨codec.reads seedFound, update_roundtrip codec made, ?_⟩
    have couldRead := update_roundtrip codec made
    have zero : update = 0 ↔ op.update = none := by
      constructor
      · intro eq
        rw [eq] at couldRead
        exact (Option.some.inj couldRead).symm
      · intro absent
        rw [absent] at made
        exact (Option.some.inj made).symm
    have count : (BitVec.ofNat 64 op.count).toNat = op.count := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    have empty : BitVec.ofNat 64 op.count = 0 ↔ op.count = 0 := by
      constructor
      · intro zeroCount
        have equal := congrArg BitVec.toNat zeroCount
        rw [count] at equal
        exact equal
      · intro equal
        rw [equal]
        rfl
    have many : (1 : Word) < BitVec.ofNat 64 op.count ↔ 1 < op.count := by
      change 1 < (BitVec.ofNat 64 op.count).toNat ↔ 1 < op.count
      rw [count]
    have updatePresent : op.update.isSome = true ↔ update ≠ 0 := by
      rw [ne_eq, zero]
      cases op.update <;> simp
    have terminal : booleanWord op.terminal = 1 ↔ op.terminal = true := by
      cases op.terminal <;> decide
    simp only [Fields.route, ne_self_iff_false, if_false, terminal, empty, many, classify, updatePresent]
    by_cases missing : update = 0 <;> simp [missing]
  · rw [if_neg fits] at packed
    cases packed

theorem wrong_match_is_refused (fields : Fields) (current : Word) (diff : current ≠ fields.expected) :
    fields.route current = .wrongMatch := by simp [Fields.route, diff]

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterInstruction
