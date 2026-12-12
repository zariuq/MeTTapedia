module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionReplayTable
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Lemmas

/-!
# Retiring conversion results after their last read

A replay schedule can forget endpoints whose remaining uses are exhausted.
Requested rows retain their order and repetitions. A missing row and a row
with a failed conversion remain distinct results.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace StructuralConversionCode.ConversionRow

variable {Head : Type} {RootCode : Nat → Type} {n : Nat}

def references : ConversionRow Head RootCode n → List Nat
  | .single _ | .refl _ => []
  | .symm row => [row]
  | .trans first second => [first, second]

structure ScheduledRow (Head : Type) (RootCode : Nat → Type) (n : Nat) where
  row : ConversionRow Head RootCode n
  retire : List Nat

def required (roots : List Nat) (rows : List (ScheduledRow Head RootCode n)) : List Nat :=
  rows.flatMap (fun entry => entry.row.references) ++ roots

/-- Every retired index is absent from subsequent row reads and requested outputs. -/
def Safe (roots : List Nat) : List (ScheduledRow Head RootCode n) → Prop
  | [] => True
  | entry :: rest =>
      (∀ key ∈ entry.retire, key ∉ required roots rest) ∧ Safe roots rest

/-- A backwards pass uses only row addresses. Endpoints are decoded later. -/
def checkSuffix (roots : List Nat) :
    List (ScheduledRow Head RootCode n) → Bool × Std.HashSet Nat
  | [] => (true, (∅ : Std.HashSet Nat).insertMany roots)
  | entry :: rest =>
      let suffix := checkSuffix roots rest
      (suffix.1 && entry.retire.all (fun key => !suffix.2.contains key),
        suffix.2.insertMany entry.row.references)

private theorem checkSuffix_spec (roots : List Nat) (rows : List (ScheduledRow Head RootCode n)) :
    ((checkSuffix roots rows).1 = true ↔ Safe roots rows) ∧
      ∀ key, key ∈ (checkSuffix roots rows).2 ↔ key ∈ required roots rows := by
  induction rows with
  | nil =>
    simp [checkSuffix, Safe, required]
  | cons entry rest ih =>
    obtain ⟨valid, reads⟩ := ih
    constructor
    · simp [checkSuffix, Safe, valid, reads, and_comm]
    · intro key
      simp [checkSuffix, required, reads, or_comm]

def validSchedule (roots : List Nat) (rows : List (ScheduledRow Head RootCode n)) : Bool :=
  (checkSuffix roots rows).1

theorem validSchedule_iff (roots : List Nat) (rows : List (ScheduledRow Head RootCode n)) :
    validSchedule roots rows = true ↔ Safe roots rows :=
  (checkSuffix_spec roots rows).1

/-- Once a row has run, the current result and its inputs can be retired
whenever the suffix and the requested outputs have no further use for them. -/
def scheduleFrom (roots : List Nat) :
    Nat → List (ConversionRow Head RootCode n) → List (ScheduledRow Head RootCode n) × Std.HashSet Nat
  | _, [] => ([], (∅ : Std.HashSet Nat).insertMany roots)
  | next, row :: rest =>
      let suffix := scheduleFrom roots (next + 1) rest
      let drop := (next :: row.references).filter (fun key => !suffix.2.contains key)
      (⟨row, drop.eraseDups⟩ :: suffix.1, suffix.2.insertMany row.references)

theorem scheduleFrom_spec (roots : List Nat) (next : Nat)
    (rows : List (ConversionRow Head RootCode n)) :
    let result := scheduleFrom roots next rows
    result.1.map ScheduledRow.row = rows ∧ Safe roots result.1 ∧
      ∀ key, key ∈ result.2 ↔ key ∈ required roots result.1 := by
  induction rows generalizing next with
  | nil => simp [scheduleFrom, Safe, required]
  | cons row rest ih =>
    obtain ⟨original, safe, reads⟩ := ih (next + 1)
    refine ⟨?_, ?_, ?_⟩
    · simp [scheduleFrom, original]
    · simp only [scheduleFrom, Safe, List.mem_eraseDups, List.mem_filter]
      refine ⟨fun key member future => ?_, safe⟩
      have present := Std.HashSet.contains_iff_mem.mpr ((reads key).mpr future)
      simp [present] at member
    · intro key
      simp [scheduleFrom, required, reads, or_comm]

abbrev Verdict (Head : Type) (n : Nat) := Option (Tm Head n × Tm Head n)

variable [DecidableEq Head] (headEq : Head → Head → Prop) [DecidableRel headEq]
  (decodeRoot : {scope : Nat} → RootCode scope → Option (Tm Head scope × Tm Head scope))

def evaluateReading (read : Nat → Option (Verdict Head n)) :
    ConversionRow Head RootCode n → Option (Verdict Head n)
  | .single step => some (step.decode headEq decodeRoot)
  | .refl term => some (some (term, term))
  | .symm row => (read row).map reverseEndpoints
  | .trans first second => do
      let left ← read first
      let right ← read second
      return joinEndpoints left right

theorem evaluateReading_agrees (row : ConversionRow Head RootCode n)
    {read : Nat → Option (Verdict Head n)} {dense : Array (Verdict Head n)}
    (same : ∀ key ∈ row.references, read key = dense[key]?) :
    evaluateReading headEq decodeRoot read row = evaluate headEq decodeRoot dense row := by
  cases row with
  | single _ | refl _ => rfl
  | symm index =>
    simp only [evaluateReading, evaluate, same index (by simp [references])]
  | trans first second =>
    simp only [evaluateReading, evaluate, same first (by simp [references]),
      same second (by simp [references])]

private theorem read_after_retiring {α : Type} (retired : List Nat) (cache : Std.HashMap Nat α)
    (key : Nat) (needed : key ∉ retired) :
    (retired.foldl (fun map index => map.erase index) cache)[key]? = cache[key]? := by
  induction retired generalizing cache with
  | nil => rfl
  | cons index rest ih =>
    rw [List.foldl_cons, ih _ (fun member => needed (List.mem_cons_of_mem _ member)),
      Std.HashMap.getElem?_erase]
    have different : index ≠ key :=
      fun equal => needed (List.mem_cons.mpr (.inl equal.symm))
    simp [different]

/-- The returned count is the peak number of retained verdicts, including the
new value just before its row's retirements. -/
def evaluateScheduled (roots : List Nat) :
    List (ScheduledRow Head RootCode n) → Nat → Std.HashMap Nat (Verdict Head n) →
      Option (List (Option (Verdict Head n)) × Nat)
  | [], _, cache => some (roots.map (fun key => cache[key]?), cache.size)
  | entry :: rest, next, cache => do
      let value ← evaluateReading headEq decodeRoot (fun key => cache[key]?) entry.row
      let appended := cache.insert next value
      let kept := entry.retire.foldl (fun map key => map.erase key) appended
      let outcome ← evaluateScheduled roots rest (next + 1) kept
      return (outcome.1, max appended.size outcome.2)

/-- The schedule changes only which endpoints stay resident between reads.
Every requested result agrees with the full table, even when replay rejects. -/
theorem evaluateScheduled_agrees (roots : List Nat) (rows : List (ScheduledRow Head RootCode n))
    (safe : Safe roots rows) (dense : Array (Verdict Head n))
    (cache : Std.HashMap Nat (Verdict Head n))
    (same : ∀ key ∈ required roots rows, cache[key]? = dense[key]?) :
    (evaluateScheduled headEq decodeRoot roots rows dense.size cache).map Prod.fst =
      (evaluateTable headEq decodeRoot (rows.map ScheduledRow.row) dense).map
        (fun table => roots.map (fun key => table[key]?)) := by
  induction rows generalizing dense cache with
  | nil =>
    simp only [evaluateScheduled, List.map_nil, evaluateTable, List.foldlM_nil,
      pure, Option.map_some]
    congr 1
    exact List.map_congr_left fun key member => same key (by simpa [required] using member)
  | cons entry rest ih =>
    have needed : required roots (entry :: rest) = entry.row.references ++ required roots rest := by
      simp [required, List.append_assoc]
    have step := evaluateReading_agrees headEq decodeRoot entry.row
      (read := fun key => cache[key]?) (dense := dense) fun key member =>
        same key (by rw [needed]; exact List.mem_append_left _ member)
    simp only [evaluateScheduled, List.map_cons, evaluateTable, List.foldlM_cons, step]
    cases evaluated : evaluate headEq decodeRoot dense entry.row with
    | none => rfl
    | some value =>
      let kept := entry.retire.foldl (fun map key => map.erase key) (cache.insert dense.size value)
      have retained (key : Nat) (member : key ∈ required roots rest) :
          kept[key]? = (dense.push value)[key]? := by
        unfold kept
        rw [read_after_retiring _ _ _ (fun dropped => safe.1 key dropped member),
          Std.HashMap.getElem?_insert, Array.getElem?_push]
        by_cases index : key = dense.size
        · simp [index]
        · have distinct : dense.size ≠ key := Ne.symm index
          simp [distinct, index, same key (by rw [needed]; exact List.mem_append_right _ member)]
      have tail := ih safe.2 (dense.push value) kept retained
      rw [Array.size_push] at tail
      change (do
        let out ← evaluateScheduled headEq decodeRoot roots rest (dense.size + 1) kept
        pure (out.1, max (cache.insert dense.size value).size out.2)).map Prod.fst =
          (evaluateTable headEq decodeRoot (rest.map ScheduledRow.row) (dense.push value)).map
            (fun table => roots.map (fun key => table[key]?))
      rw [← tail]
      cases evaluateScheduled headEq decodeRoot roots rest (dense.size + 1) kept <;> rfl

def evaluateChecked (roots : List Nat) (rows : List (ScheduledRow Head RootCode n)) :
    Option (List (Option (Verdict Head n)) × Nat) :=
  if validSchedule roots rows then evaluateScheduled headEq decodeRoot roots rows 0 ∅ else none

theorem evaluateChecked_agrees (roots : List Nat) (rows : List (ScheduledRow Head RootCode n))
    (valid : validSchedule roots rows = true) :
    (evaluateChecked headEq decodeRoot roots rows).map Prod.fst =
      (evaluateTable headEq decodeRoot (rows.map ScheduledRow.row) #[]).map
        (fun table => roots.map (fun key => table[key]?)) := by
  simpa [evaluateChecked, valid] using
    evaluateScheduled_agrees headEq decodeRoot roots rows ((validSchedule_iff roots rows).mp valid)
      #[] ∅ (by simp)

def evaluateStreaming (roots : List Nat) (rows : List (ConversionRow Head RootCode n)) :
    Option (List (Option (Verdict Head n)) × Nat) :=
  evaluateScheduled headEq decodeRoot roots (scheduleFrom roots 0 rows).1 0 ∅

theorem evaluateStreaming_agrees (roots : List Nat) (rows : List (ConversionRow Head RootCode n)) :
    (evaluateStreaming headEq decodeRoot roots rows).map Prod.fst =
      (evaluateTable headEq decodeRoot rows #[]).map (fun table => roots.map (fun key => table[key]?)) := by
  obtain ⟨original, safe, _⟩ := scheduleFrom_spec roots 0 rows
  simpa [evaluateStreaming, original] using
    evaluateScheduled_agrees headEq decodeRoot roots (scheduleFrom roots 0 rows).1 safe #[] ∅ (by simp)

private def emptyRoot {scope : Nat} (code : Empty) : Verdict Unit scope := nomatch code
private abbrev TestRow := ScheduledRow Unit (fun _ => Empty) 2

example : (evaluateChecked (· = ·) @emptyRoot [2, 0, 2]
    ([⟨.refl (.var 0), []⟩, ⟨.refl (.var 1), []⟩,
      ⟨.symm 1, [1]⟩] : List TestRow)).map Prod.fst =
    some [some (some (.var 1, .var 1)), some (some (.var 0, .var 0)),
      some (some (.var 1, .var 1))] := by
  rw [evaluateChecked_agrees]
  · rfl
  · exact (validSchedule_iff ..).mpr (by simp [Safe, required, references])

example : ¬ Safe [2] ([⟨.refl (.var 0), [0]⟩, ⟨.trans 0 0, []⟩,
    ⟨.symm 1, [1]⟩] : List TestRow) := by
  intro safe
  exact safe.1 0 (by simp) (by simp [required, references])

example : (evaluateChecked (· = ·) @emptyRoot [2, 4]
    ([⟨.refl (.var 0), []⟩, ⟨.refl (.var 1), []⟩,
      ⟨.trans 0 1, [0, 1]⟩] : List TestRow)).map Prod.fst =
    some [some none, none] := by
  rw [evaluateChecked_agrees]
  · rfl
  · exact (validSchedule_iff ..).mpr (by simp [Safe, required, references])

example : (evaluateChecked (· = ·) @emptyRoot []
    ([⟨.symm 0, []⟩] : List TestRow)).map Prod.fst = none := by
  rw [evaluateChecked_agrees]
  · rfl
  · exact (validSchedule_iff ..).mpr (by simp [Safe])

end StructuralConversionCode.ConversionRow
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
