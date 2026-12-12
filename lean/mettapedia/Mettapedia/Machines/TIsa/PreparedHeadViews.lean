module

public import Mettapedia.Machines.TIsa.PreparedPrefixRecords

/-! A native head view stores the visible length, the first element, and an
index into the retained inputs. Projection and publication read different
parts of the packet. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.PreparedHeadViews

open PreparedPrefixRecords (headerLength isPrepended)

def header (length : Fin (2^32)) : Word := .ofNat 64 (2^61 + length.val)

private theorem toNat_header (length : Fin (2^32)) :
    (header length).toNat = 2^61 + length.val := by
  rw [header, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have fits := length.isLt
  norm_num at fits ⊢
  omega

theorem header_length (length : Fin (2^32)) : headerLength (header length) = length.val := by
  simp only [headerLength, Shift.evaluate, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, show (2^64 : Nat) = 2^32 * 2^32 by decide,
    Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide), toNat_header]
  have fits := length.isLt
  norm_num at fits ⊢
  omega

theorem header_is_not_prepended (length : Fin (2^32)) : isPrepended (header length) = false := by
  simp only [isPrepended, Shift.evaluate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_header]
  have fits := length.isLt
  have below : 2^61 + length.val < 2^62 := by norm_num at fits ⊢; omega
  rw [Nat.div_eq_of_lt below]
  rfl

def ownerWord (index : Fin (2^32)) : Word := .ofNat 64 (2 * index.val)

private theorem toNat_ownerWord (index : Fin (2^32)) : (ownerWord index).toNat = 2 * index.val := by
  rw [ownerWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have fits := index.isLt
  norm_num at fits ⊢
  omega

def ownerIndex (encoded : Word) : Nat :=
  (Shift.rightUnsigned.evaluate encoded 1).toNat

theorem owner_exact (index : Fin (2^32)) : ownerIndex (ownerWord index) = index.val := by
  simp [ownerIndex, Shift.evaluate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ownerWord]

/-- Collection follows an expression word's odd tag. The owner index is a
scalar in the packet and therefore stays unchanged. -/
theorem owner_is_scalar (index : Fin (2^32)) : (ownerWord index).toNat % 2 = 0 := by
  rw [toNat_ownerWord]
  omega

structure Packet (Element : Type) where
  sizeWord : Word
  first : Element
  inputWord : Word

def borrow {Element : Type} (owner : Fin (2^32)) (first second : Element)
    (rest : List Element) (fits : rest.length + 2 < 2^32) : Packet Element :=
  ⟨header ⟨(first :: second :: rest).length, by simpa [Nat.add_assoc] using fits⟩, first, ownerWord owner⟩

inductive Operation where
  | size | head | tail | publish

inductive Observation (Element : Type) where
  | size (count : Nat)
  | first (item : Element)
  | value (items : List Element)

def Operation.admitted : Operation → Bool
  | .tail => false
  | _ => true

def observe {Element : Type} (packet : Packet Element) (inputs : Nat → Option (List Element)) :
    Operation → Option (Observation Element)
  | .size => some (.size (headerLength packet.sizeWord))
  | .head => some (.first packet.first)
  | .publish => (inputs (ownerIndex packet.inputWord)).map Observation.value
  | .tail => none

def observeFull {Element : Type} (fields : List Element) : Operation → Option (Observation Element)
  | .size => some (.size fields.length)
  | .head => fields.head?.map Observation.first
  | .publish => some (.value fields)
  | .tail => fields.tail?.map Observation.value

theorem admitted_read {Element : Type} (inputs : Nat → Option (List Element))
    (owner : Fin (2^32)) (first second : Element) (rest : List Element) (fits : rest.length + 2 < 2^32)
    (retained : inputs owner.val = some (first :: second :: rest))
    (operation : Operation) (allowed : operation.admitted = true) :
    observe (borrow owner first second rest fits) inputs operation =
      observeFull (first :: second :: rest) operation := by
  cases operation <;> simp_all [Operation.admitted, observe, observeFull, borrow, header_length, owner_exact]

theorem tail_asks_for_full_input {Element : Type} (packet : Packet Element)
    (inputs : Nat → Option (List Element)) : observe packet inputs .tail = none := rfl

/-- The native record occupies three words. For an ordinary full record,
each additional unobserved element still consumes one word. -/
theorem words_skipped (unobserved : Nat) :
    3 + unobserved = (0 :: 1 :: List.replicate unobserved (2 : Nat)).length + 1 := by
  simp; omega

structure SlotMove where
  parameter : Nat
  localSlot : Nat

def stage {Value : Type} (inputs : Array Value) (order : Array Nat) : Array (Option Value) :=
  order.map fun index => inputs[index]?

def choose {Value : Type} (staged : Array (Option Value)) (move : SlotMove) : Option (Nat × Value) :=
  (staged[move.parameter]?.join).map fun value => (move.localSlot, value)

def seed {Value : Type} (inputs : Array Value) (order : Array Nat) (move : SlotMove) : Option (Nat × Value) :=
  (order[move.parameter]?.bind (fun index => inputs[index]?)).map fun value => (move.localSlot, value)

theorem seed_moves {Value : Type} (inputs : Array Value) (order : Array Nat) (moves : List SlotMove) :
    moves.mapM (seed inputs order) = moves.mapM (choose (stage inputs order)) := by
  have individual (move : SlotMove) : seed inputs order move = choose (stage inputs order) move := by
    simp only [seed, choose, stage, Array.getElem?_map]
    cases order[move.parameter]? <;> rfl
  rw [show seed inputs order = choose (stage inputs order) from funext individual]

end Mettapedia.Machines.TIsa.PreparedHeadViews
