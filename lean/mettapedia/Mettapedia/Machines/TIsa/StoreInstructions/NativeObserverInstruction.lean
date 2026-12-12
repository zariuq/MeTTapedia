module

public import Mettapedia.Machines.TIsa.StoreInstructions.ObserverTape
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverScratch
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeEqualityObserver
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverBlock

@[expose] public section

/-!
# Instructions of a native observation tape

Quantified guards and collection borrow the same occurrence
window. Equality reads a second root directly. A collection
selects its own mask bank; a scalar observer writes none.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverInstruction

open NativeArenaGeometry (Region)
open NativeObserverSelect (Mode)
open IndexedGuard (Query)
open X86PlacedScalar (Code)

inductive Instruction (n b : ℕ) where
  | check (lhs : Fin n) (query : Query)
  | equal (lhs rhs : Fin n)
  | collect (lhs : Fin n) (destination : Fin b)

variable {n b oc : ℕ}

def Instruction.op : Instruction n b → ObserverTape.Op n
  | .check lhs query => ⟨lhs, .check query⟩
  | .equal lhs rhs => ⟨lhs, .equal rhs⟩
  | .collect lhs _ => ⟨lhs, .collect⟩

def Instruction.bank : Instruction n b → Option (Fin b)
  | .collect _ destination => some destination
  | _ => none

def count {n : ℕ} : List (ObserverTape.Op n) → ℕ
  | [] => 0
  | first :: rest => match first.kind with
    | .collect => 1 + count rest
    | _ => count rest

def allocate (source : List (ObserverTape.Op n)) (first : ℕ) (enough : first + count source ≤ b) :
    List (Instruction n b) :=
  match source with
  | [] => []
  | op :: tail => match kind : op.kind with
    | .check q => .check op.lhs q :: allocate tail first (by simpa [count, kind] using enough)
    | .equal rhs => .equal op.lhs rhs :: allocate tail first (by simpa [count, kind] using enough)
    | .collect => .collect op.lhs ⟨first, by simp only [count, kind] at enough; omega⟩ ::
        allocate tail (first + 1) (by simpa [count, kind, Nat.add_assoc] using enough)

theorem allocate_exact (source : List (ObserverTape.Op n)) (first : ℕ) (enough : first + count source ≤ b) :
    (allocate source first enough).map Instruction.op = source := by
  induction source generalizing first with
  | nil => rfl
  | cons op tail ih =>
    rcases op with ⟨lhs, kind⟩
    cases kind <;> simp [allocate, Instruction.op, ih]

theorem allocate_banks (source : List (ObserverTape.Op n)) (first : ℕ) (enough : first + count source ≤ b) :
    ((allocate source first enough).filterMap Instruction.bank).map Fin.val = List.range' first (count source) := by
  induction source generalizing first with
  | nil => rfl
  | cons op tail ih =>
    rcases op with ⟨lhs, kind⟩
    cases kind with
    | check q => simp only [allocate, Instruction.bank, List.filterMap_cons, count, ih]
    | equal rhs => simp only [allocate, Instruction.bank, List.filterMap_cons, count, ih]
    | collect =>
      simp only [allocate, Instruction.bank, List.filterMap_cons, List.map_cons, ih, count, Nat.add_comm 1, List.range'_succ]

abbrev Banks (b capacity : ℕ) := Fin b → Region capacity

def equality (mode : Mode) (lhs rhs offset count start next exhausted malformed : ℕ) : List ℕ :=
  NativeObserverSelect.emit mode lhs offset count ++ NativeEqualityObserver.emit rhs (start + mode.size) next exhausted malformed

def emit (banks : Banks b oc) (mode : Mode) (offset count : ℕ) (instruction : Instruction n b)
    (start next exhausted malformed : ℕ) : List ℕ :=
  match instruction with
  | .check lhs query => NativeObserverBlock.emit mode lhs.val offset count (.check query) start next exhausted malformed
  | .equal lhs rhs => equality mode lhs.val rhs.val offset count start next exhausted malformed
  | .collect lhs output => NativeMaskOutput.emit ((banks output).atWord 0) ++
      NativeObserverBlock.emit mode lhs.val offset count .collect (start + 20) next exhausted malformed

def finish (mode : Mode) (start : ℕ) : Instruction n b → ℕ
  | .check _ q => NativeGuardRegion.endAt q (start + mode.size)
  | .equal .. => NativeEqualityObserver.endAt (start + mode.size)
  | .collect .. => NativeCollectRegion.endAt (start + 20 + mode.size)

theorem emit_end (banks : Banks b oc) (mode : Mode) (offset count : ℕ) (instruction : Instruction n b)
    (start next exhausted malformed : ℕ) :
    start + (emit banks mode offset count instruction start next exhausted malformed).length = finish mode start instruction := by
  cases instruction
  · exact NativeObserverBlock.emit_end _ _ _ _ _ _ _ _ _
  · simp only [emit, equality, List.length_append, ← Nat.add_assoc, NativeObserverSelect.emit_size,
      NativeEqualityObserver.emit_end, finish]
  · simp only [emit, List.length_append, ← Nat.add_assoc, NativeMaskOutput.emit_size, NativeObserverBlock.emit_end]
    rfl

theorem start_le_finish (mode : Mode) (start : ℕ) (instruction : Instruction n b) : start ≤ finish mode start instruction := by
  cases instruction with
  | check _ query => exact (Nat.le_add_right _ _).trans (NativeObserverBlock.Observer.start_le_end (.check query) _)
  | equal _ _ => exact (Nat.le_add_right _ _).trans (NativeEqualityObserver.start_le_end _)
  | collect _ _ =>
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (NativeObserverBlock.Observer.start_le_end .collect _)

def Placed (image : NativeImage.View) (banks : Banks b oc) (mode : Mode) (offset count start next exhausted malformed : ℕ) :
    Instruction n b → Prop
  | .check lhs q => NativeObserverBlock.Placed image mode lhs.val offset count (.check q) start next exhausted malformed
  | .equal lhs rhs => NativeObserverSelect.Placed image start lhs.val offset count mode ∧
      NativeEqualityObserver.Placed image rhs.val (start + mode.size) next exhausted malformed
  | .collect lhs output => NativeMaskOutput.Placed image start ((banks output).atWord 0) ∧
      NativeObserverBlock.Placed image mode lhs.val offset count .collect (start + 20) next exhausted malformed

theorem placed_of_emitted (image : NativeImage.View) (banks : Banks b oc) (mode : Mode) (offset count : ℕ)
    (instruction : Instruction n b) (start next exhausted malformed : ℕ)
    (extent : finish mode start instruction ≤ image.size) (target : next ≤ image.size)
    (lack : exhausted ≤ image.size) (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (bytes : Code image start (emit banks mode offset count instruction start next exhausted malformed)) :
    Placed image banks mode offset count start next exhausted malformed instruction := by
  cases instruction with
  | check lhs query => exact NativeObserverBlock.placed_of_emitted image _ _ _ _ (.check query) _ _ _ _ extent target lack bad short bytes
  | equal lhs rhs =>
    obtain ⟨selection, test⟩ := NativeWords.code_append (show Code image start (NativeObserverSelect.emit mode lhs.val offset count ++ _) from bytes)
    rw [NativeObserverSelect.emit_size] at test
    exact ⟨NativeObserverSelect.placed_of_emitted image _ _ _ _ _ ((NativeEqualityObserver.start_le_end _).trans extent) selection,
      NativeEqualityObserver.placed_of_emitted image _ _ _ _ _ extent target lack bad short test⟩
  | collect lhs destination =>
    obtain ⟨pointer, gather⟩ := NativeWords.code_append (show Code image start (NativeMaskOutput.emit ((banks destination).atWord 0) ++ _) from bytes)
    rw [NativeMaskOutput.emit_size] at gather
    have space : start + 20 ≤ image.size :=
      ((Nat.le_add_right _ mode.size).trans (NativeObserverBlock.Observer.start_le_end .collect _)).trans extent
    exact ⟨NativeMaskOutput.placed_of_emitted image _ _ space pointer,
      NativeObserverBlock.placed_of_emitted image _ _ _ _ .collect _ _ _ _ extent target lack bad short gather⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverInstruction

end
