module

public import Mettapedia.Machines.TIsa.PreparedWordGuards

/-! A native expression word names a backing record and its visible start.
Projection advances the word. Escape or another consumer may read its fields. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.PreparedSequenceViews

structure View where
  record : Fin (2^32)
  start : Fin (2^29)

def encode (view : View) : Word :=
  .ofNat 64 (view.start.val * 2^35 + 8 * view.record.val + 3)

def recordBytes (word : Word) : Word :=
  Shift.rightUnsigned.evaluate (Shift.left.evaluate word 29) 29

def recordIndex (word : Word) : Nat := (recordBytes word).toNat / 8

def start (word : Word) : Nat :=
  (Shift.rightUnsigned.evaluate word 35).toNat

theorem toNat_encode (view : View) :
    (encode view).toNat = view.start.val * 2^35 + 8 * view.record.val + 3 := by
  rw [encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have position := view.start.isLt
  have backing := view.record.isLt
  norm_num at position backing ⊢
  omega

theorem recordBytes_exact (word : Word) : (recordBytes word).toNat = word.toNat % 2^35 := by
  simp only [recordBytes, Shift.evaluate, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, show (2^64 : Nat) = 2^29 * 2^35 by decide,
    Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide)]

private theorem recordBytes_encode (view : View) : (recordBytes (encode view)).toNat = 8 * view.record.val + 3 := by
  have backing := view.record.isLt
  rw [recordBytes_exact, toNat_encode]
  norm_num at backing ⊢
  omega

theorem recordIndex_encode (view : View) : recordIndex (encode view) = view.record.val := by
  rw [recordIndex, recordBytes_encode]
  omega

theorem tag_encode (view : View) : (encode view).toNat % 8 = 3 := by
  rw [toNat_encode]
  norm_num
  omega

theorem start_encode (view : View) : start (encode view) = view.start.val := by
  have backing := view.record.isLt
  simp only [start, Shift.evaluate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_encode]
  norm_num at backing ⊢
  omega

/-- `length` comes from the record header. The emitted addition is guarded
both by presence of a head and by available bits in the start field. -/
def next? (word : Word) (length : Nat) : Option Word :=
  if start word < length ∧ start word + 1 < 2^29 then
    some (Binary.add.evaluate word (.ofNat 64 (2^35)))
  else none

def View.advance (view : View) (fits : view.start.val + 1 < 2^29) : View :=
  ⟨view.record, ⟨view.start.val + 1, fits⟩⟩

theorem next_encode (view : View) (length : Nat)
    (nonempty : view.start.val < length) (fits : view.start.val + 1 < 2^29) :
    next? (encode view) length = some (encode (view.advance fits)) := by
  simp only [next?, start_encode, nonempty, fits, and_self, ite_true, Option.some.injEq, Binary.evaluate]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_encode, toNat_encode]
  have backing := view.record.isLt
  simp only [View.advance, BitVec.toNat_ofNat]
  norm_num at backing fits ⊢
  omega

theorem next_refuses_empty (view : View) (length : Nat) (empty : length ≤ view.start.val) :
    next? (encode view) length = none := by
  simp [next?, start_encode, Nat.not_lt_of_ge empty]

theorem next_refuses_overflow (view : View) (length : Nat) (full : 2^29 ≤ view.start.val + 1) :
    next? (encode view) length = none := by
  rw [next?, start_encode, ite_eq_right (fun accepted => Nat.not_lt_of_ge full accepted.2)]

def read {Element : Type} (heap : Nat → List Element) (word : Word) : List Element :=
  (heap (recordIndex word)).drop (start word)

def head? {Element : Type} (heap : Nat → List Element) (word : Word) : Option Element :=
  (heap (recordIndex word))[start word]?

def length {Element : Type} (heap : Nat → List Element) (word : Word) : Nat :=
  (heap (recordIndex word)).length - start word

theorem head_exact {Element : Type} (heap : Nat → List Element) (word : Word) :
    head? heap word = (read heap word).head? := by
  simp only [head?, read, List.head?_drop]

theorem length_exact {Element : Type} (heap : Nat → List Element) (word : Word) :
    length heap word = (read heap word).length := by
  rw [length, read, List.length_drop]

theorem tail_exact {Element : Type} (heap : Nat → List Element) (view : View)
    (nonempty : view.start.val < (heap view.record.val).length) (fits : view.start.val + 1 < 2^29) :
    (next? (encode view) (heap view.record.val).length).map (read heap) =
      some (read heap (encode view)).tail := by
  rw [next_encode view _ nonempty fits]
  simp only [read, recordIndex_encode, start_encode, View.advance, Option.map_some, List.drop_add_one_eq_tail_drop]

private theorem tail?_by_length {Element : Type} (items : List Element) :
    items.tail? = if 0 < items.length then some items.tail else none := by
  cases items <;> simp [List.tail?]

theorem tail_option_exact {Element : Type} (heap : Nat → List Element) (view : View)
    (fits : view.start.val + 1 < 2^29) :
    (next? (encode view) (heap view.record.val).length).map (read heap) = (read heap (encode view)).tail? := by
  rw [tail?_by_length, ← length_exact, length, recordIndex_encode, start_encode]
  by_cases present : view.start.val < (heap view.record.val).length
  · rw [ite_eq_left (Nat.sub_pos_iff_lt.mpr present), tail_exact heap view present fits]
  · rw [ite_eq_right (fun nonempty => present (Nat.sub_pos_iff_lt.mp nonempty)),
      next_refuses_empty view _ (Nat.le_of_not_gt present)]
    rfl

/-- Forwarding changes the record address, while both words still select
the same fields from the record copied by the collector. -/
theorem read_after_move {Element : Type} (before after : Nat → List Element)
    (view : View) (moved : Fin (2^32)) (copied : after moved.val = before view.record.val) :
    read after (encode { view with record := moved }) = read before (encode view) := by
  simp only [read, recordIndex_encode, start_encode, copied]

/-- Counts element writes for materializing every successive tail. The
packed walk above advances the word without an element write. A returned
suffix has its own output length given by `length_exact`. -/
def eagerWrites : Nat → Nat
  | 0 => 0
  | count + 1 => count + eagerWrites count

theorem eagerWrites_exact (count : Nat) : 2 * eagerWrites count + count = count * count := by
  induction count with
  | zero => rfl
  | succ count previous =>
      simp only [eagerWrites, Nat.mul_succ, Nat.succ_mul]
      omega

theorem nonzero_window_keeps_first :
    let heap := fun _ : Nat => [10, 20, 30]
    (next? (encode ⟨0, 0⟩) 3).bind (head? heap) = some 20 := by decide

theorem empty_window_refuses_head :
    head? (fun _ : Nat => [10, 20, 30]) (encode ⟨0, 3⟩) = none := by decide

end Mettapedia.Machines.TIsa.PreparedSequenceViews
