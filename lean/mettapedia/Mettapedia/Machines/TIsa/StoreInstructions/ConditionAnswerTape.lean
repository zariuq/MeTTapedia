module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Instructions
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingWindow
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedOccurrences

/-!
# A lowered answer tape for one entered condition

The tape is compiled at an entered request, under its bindings and ordered
answer list. It has one word per candidate, including rejected candidates
and repeated equal answers. A nonzero word names the extended bindings
and the chosen point. Zero says the candidate did not match; it is not
the end of the tape.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionAnswerTape

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition callRow)
open Derivation (Matcher Store Instruction)
open Derivation.Conditions
open PackedOccurrences (Codes)

variable {F T V B : Type}

/-- Precompute the binding extension, retaining the candidate itself. -/
def trial (M : Matcher T V B) (A : Answers F T V B)
    (c : Condition F T) (m : PointedMatch V B) (point : V) : Option (B × V) :=
  (M.extend m.base.bindings (callRow A.table c) point).map (fun b => (b, point))

def packReply (codes : Codes (B × V)) : Option (B × V) → Option Word
  | none => some 0
  | some value => (codes.encode value).filter (fun w => decide (w ≠ 0))

def readReply (codes : Codes (B × V)) (word : Word) : Option (Option (B × V)) :=
  if word = 0 then some none else (codes.decode word).map some

theorem reply_roundtrip (codes : Codes (B × V)) {result : Option (B × V)} {word : Word}
    (packed : packReply codes result = some word) : readReply codes word = some result := by
  cases result with
  | none =>
    obtain rfl : (0 : Word) = word := Option.some.inj packed
    rfl
  | some value =>
    have found : codes.encode value = some word ∧ word ≠ 0 := by
      simpa [packReply, Option.filter_eq_some_iff] using packed
    rw [readReply, if_neg found.2, codes.reads found.1]
    rfl

structure Tape (codes : Codes (B × V)) (M : Matcher T V B) (A : Answers F T V B)
    (c : Condition F T) (m : PointedMatch V B) (points : List V) where
  words : List Word
  encoded : List.Forall₂ (fun point word => packReply codes (trial M A c m point) = some word) points words

variable {codes : Codes (B × V)} {M : Matcher T V B} {A : Answers F T V B}
variable {c : Condition F T} {m : PointedMatch V B} {points : List V}

def compile (codes : Codes (B × V)) (M : Matcher T V B) (A : Answers F T V B)
    (c : Condition F T) (m : PointedMatch V B) : (points : List V) → Option (Tape codes M A c m points)
  | [] => some ⟨[], .nil⟩
  | point :: rest =>
    match here : packReply codes (trial M A c m point) with
    | none => none
    | some word => (compile codes M A c m rest).map fun tail => ⟨word :: tail.words, .cons here tail.encoded⟩

def enter (codes : Codes (B × V)) (M : Matcher T V B) (A : Answers F T V B)
    (c : Condition F T) (m : PointedMatch V B) : Option (Tape codes M A c m (A.list c m.base.bindings)) :=
  compile codes M A c m (A.list c m.base.bindings)

theorem Tape.length (tape : Tape codes M A c m points) : tape.words.length = points.length :=
  tape.encoded.length_eq.symm

theorem Tape.read_at (tape : Tape codes M A c m points) (pos : Nat) (inside : pos < points.length) :
    readReply codes (tape.words[pos]'(tape.length.symm ▸ inside)) =
      some (trial M A c m points[pos]) := by
  apply reply_roundtrip
  exact tape.encoded.get inside (tape.length.symm ▸ inside)

def index (tape : Tape codes M A c m points) : PackedIndex.Layout :=
  ⟨#[(0, BitVec.ofNat 64 tape.words.length)], tape.words.toArray⟩

def window (tape : Tape codes M A c m points) (fits : tape.words.length < 2 ^ 64) :
    NativePostingWindow.Window (index tape) 0 :=
  ⟨0, BitVec.ofNat 64 tape.words.length, rfl, by
    change 0 + (BitVec.ofNat 64 tape.words.length).toNat ≤ tape.words.toArray.size
    rw [Nat.zero_add, List.size_toArray, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]⟩

@[simp] theorem window_count (tape : Tape codes M A c m points) (fits : tape.words.length < 2 ^ 64) :
    (window tape fits).count = points.length := by
  change (BitVec.ofNat 64 tape.words.length).toNat = points.length
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, tape.length]

theorem window_entries (tape : Tape codes M A c m points) (fits : tape.words.length < 2 ^ 64) :
    (window tape fits).entries = tape.words.toArray := by
  unfold NativePostingWindow.Window.entries
  rw [show (window tape fits).offset = 0 from rfl, Nat.zero_add]
  change tape.words.toArray.extract 0 (window tape fits).count = tape.words.toArray
  rw [window_count, ← tape.length]
  exact Array.extract_eq_self_of_le (by simp)

/-- Rejected candidates advance the same ask. A successful extension keeps
the old match and the untried suffix in the retry continuation. -/
def advance (a : Nat) (s : Store V) (c : Condition F T) (sk : Success F T)
    (m : PointedMatch V B) (fk : Failure F T V B) (tail : List V) :
    Option (B × V) → Config F T V B
  | none => .ask a s c sk tail m fk
  | some (bindings, point) =>
    .succeed a s sk ⟨{ m.base with bindings }, m.points ++ [point]⟩ (.ask c sk tail m fk)

def readStep (codes : Codes (B × V)) (a : Nat) (s : Store V) (c : Condition F T) (sk : Success F T)
    (m : PointedMatch V B) (fk : Failure F T V B) (points : List V) (pos : Nat) :
    Option Word → Option (Config F T V B)
  | none => some (.fail a s fk)
  | some word => (readReply codes word).map (advance a s c sk m fk (points.drop (pos + 1)))

variable [DecidableEq V] (P : List (RuleWithCondition F T))

theorem candidate_exact (tape : Tape codes M A c m points) (fits : tape.words.length < 2 ^ 64)
    (a : Nat) (s : Store V) (sk : Success F T) (fk : Failure F T V B) (pos : Nat)
    (inside : pos < (window tape fits).count) :
    readStep codes a s c sk m fk points pos
      (some ((window tape fits).entries[pos]'((window tape fits).length.symm ▸ inside))) =
      Derivation.Conditions.execute M A P .answerCandidate (.ask a s c sk (points.drop pos) m fk) := by
  have bound : pos < points.length := by simpa using inside
  have scanned : (window tape fits).entries[pos]'((window tape fits).length.symm ▸ inside) =
      tape.words[pos]'(tape.length.symm ▸ bound) := by simp [window_entries]
  rw [List.drop_eq_getElem_cons bound, readStep, scanned, tape.read_at pos bound, Option.map_some]
  simp only [advance, trial, Derivation.Conditions.execute, Derivation.Conditions.answer]
  cases M.extend m.base.bindings (callRow A.table c) points[pos] <;> rfl

theorem exhausted_exact (tape : Tape codes M A c m points) (fits : tape.words.length < 2 ^ 64)
    (a : Nat) (s : Store V) (sk : Success F T) (fk : Failure F T V B) (pos : Nat)
    (finished : pos = (window tape fits).count) :
    readStep codes a s c sk m fk points pos none =
      Derivation.Conditions.execute M A P .fail (.ask a s c sk (points.drop pos) m fk) := by
  have length : pos = points.length := by simpa using finished
  rw [length, List.drop_length]
  rfl

theorem open_exact (a : Nat) (s : Store V) (gs : List (Goal F T)) (sk : Success F T) (fk : Failure F T V B) :
    Derivation.Conditions.execute M A P .askCondition (.solve a s (.condition c :: gs) m sk fk) =
      some (.ask a s c (.goals gs sk) ((A.list c m.base.bindings).drop 0) m fk) := rfl

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionAnswerTape
