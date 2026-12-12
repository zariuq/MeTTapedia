module

public import Mettapedia.Machines.TIsa.PreparedSequenceViews

/-! An ordinary expression can prepend one element by retaining a second
edge to its previously visible tail. The header records the logical length. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.PreparedPrefixRecords

open PreparedSequenceViews (View)

def header (length : Fin (2^32)) : Word := .ofNat 64 (2^62 + length.val)

def headerLength (word : Word) : Nat :=
  (Shift.rightUnsigned.evaluate (Shift.left.evaluate word 32) 32).toNat

def isPrepended (word : Word) : Bool :=
  (Shift.rightUnsigned.evaluate word 62).toNat != 0

private theorem toNat_header (length : Fin (2^32)) :
    (header length).toNat = 2^62 + length.val := by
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

theorem header_is_prepended (length : Fin (2^32)) : isPrepended (header length) = true := by
  simp only [isPrepended, Shift.evaluate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_header]
  have fits := length.isLt
  have flag : (2^62 + length.val) / 2^62 = 1 := by
    norm_num at fits ⊢
    omega
  rw [flag]
  rfl

def dataHead (word : Word) : Bool :=
  (Shift.rightUnsigned.evaluate (Shift.left.evaluate word 62) 62).toNat != 1

theorem dataHead_exact (word : Word) : dataHead word = (word.toNat % 4 != 1) := by
  simp only [dataHead, Shift.evaluate, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, show (2^64 : Nat) = 2^62 * 4 by decide,
    Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide)]

theorem dataHead_keeps_expression (view : View) : dataHead (PreparedSequenceViews.encode view) = true := by
  have bits : (PreparedSequenceViews.encode view).toNat % 4 = 3 := by
    rw [PreparedSequenceViews.toNat_encode]
    norm_num
    omega
  simp [dataHead_exact, bits]

theorem dataHead_keeps_nominal (index : Fin (2^32)) :
    dataHead (PreparedWordGuards.Nominal.encode index) = true := by
  have bits : (PreparedWordGuards.Nominal.encode index).toNat % 4 = 3 := by
    rw [PreparedWordGuards.Nominal.toNat_encode]
    omega
  simp [dataHead_exact, bits]

/-- A word that names an authored symbol still needs the call policy. -/
theorem dataHead_defers_symbol (index : Fin (2^32)) :
    dataHead (.ofNat 64 (8 * index.val + 1)) = false := by
  have size := index.isLt
  have fits : 8 * index.val + 1 < 2^64 := by
    norm_num at size ⊢
    omega
  rw [dataHead_exact, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have bits : (8 * index.val + 1) % 4 = 1 := by omega
  simp [bits]

inductive Record (Element : Type) where
  | flat (fields : List Element)
  | before (entry : Word) (first : Element) (tail : View)

abbrev Heap (Element : Type) := Nat → Option (Record Element)

inductive Reads {Element : Type} (heap : Heap Element) : View → List Element → Prop where
  | flat (view : View) (fields : List Element)
      (stored : heap view.record.val = some (.flat fields))
      (inBounds : view.start.val ≤ fields.length) : Reads heap view (fields.drop view.start.val)
  | before (place : Fin (2^32)) (entry : Word) (first : Element) (tail : View) (fields : List Element)
      (stored : heap place.val = some (.before entry first tail))
      (flag : isPrepended entry = true) (length : headerLength entry = fields.length + 1)
      (retained : Reads heap tail fields) : Reads heap ⟨place, 0⟩ (first :: fields)

def pop? {Element : Type} (heap : Heap Element) (view : View) : Option (Element × View) :=
  match heap view.record.val with
  | some (.flat fields) =>
      if fits : view.start.val + 1 < 2^29 then
        fields[view.start.val]?.map (fun first => (first, view.advance fits))
      else none
  | some (.before entry first tail) =>
      if view.start.val = 0 && isPrepended entry then some (first, tail) else none
  | none => none

theorem pop_exact {Element : Type} {heap : Heap Element} {view : View} {fields : List Element}
    (reading : Reads heap view fields)
    (advance : view.start.val + 1 < 2^29) :
    match fields with
    | [] => pop? heap view = none
    | first :: rest => ∃ tail, pop? heap view = some (first, tail) ∧ Reads heap tail rest := by
  cases reading with
  | flat view fields stored inBounds =>
      have selected : fields[view.start.val]? = (fields.drop view.start.val).head? := by
        rw [List.head?_drop]
      have shape : pop? heap view =
          (fields.drop view.start.val).head?.map (fun first => (first, view.advance advance)) := by
        rw [pop?, stored]
        change (if fits : view.start.val + 1 < 2^29 then
          fields[view.start.val]?.map (fun first => (first, view.advance fits)) else none) = _
        rw [dite_eq_left advance, selected]
      cases output : fields.drop view.start.val with
      | nil => simp [shape, output]
      | cons first rest =>
          have reaches : view.start.val + 1 ≤ fields.length := by
            have count := congrArg List.length output
            simp only [List.length_drop, List.length_cons] at count
            omega
          refine ⟨view.advance advance, ?_, ?_⟩
          · simp [shape, output]
          · have tail := Reads.flat (view.advance advance) fields stored reaches
            change Reads heap (view.advance advance) (fields.drop (view.start.val + 1)) at tail
            simpa only [List.drop_add_one_eq_tail_drop, output, List.tail_cons] using tail
  | before place entry first tail fields stored flag _ retained =>
      exact ⟨tail, by simp [pop?, stored, flag], retained⟩

def install {Element : Type} (heap : Heap Element) (address : Nat) (cell : Record Element) : Heap Element :=
  fun index => if index = address then some cell else heap index

theorem retains_reads {Element : Type} {heap : Heap Element} {view : View} {fields : List Element}
    (reading : Reads heap view fields) (address : Nat) (vacant : heap address = none) (cell : Record Element) :
    Reads (install heap address cell) view fields := by
  have kept (index : Nat) (previous : Record Element) (stored : heap index = some previous) :
      install heap address cell index = some previous := by
    have elsewhere : index ≠ address := by
      intro same
      rw [same, vacant] at stored
      cases stored
    simp [install, elsewhere, stored]
  induction reading with
  | flat view fields stored inBounds => exact .flat view fields (kept _ _ stored) inBounds
  | before place entry first tail fields stored flag length _ ih =>
      exact .before place entry first tail fields (kept _ _ stored) flag length ih

/-- Allocate one new header with two edges. The old view continues to read
the same sequence, and taking the new tail returns that very view. -/
theorem prepend_exact {Element : Type} {heap : Heap Element} {view : View} {fields : List Element}
    (reading : Reads heap view fields) (address : Fin (2^32)) (vacant : heap address.val = none)
    (first : Element) (fits : fields.length + 1 < 2^32) :
    let entry := header ⟨fields.length + 1, fits⟩
    let after := install heap address.val (.before entry first view)
    Reads after ⟨address, 0⟩ (first :: fields) ∧ Reads after view fields ∧
      pop? after ⟨address, 0⟩ = some (first, view) := by
  dsimp only
  let encoded := header ⟨fields.length + 1, fits⟩
  have retained := retains_reads reading address.val vacant (Record.before encoded first view)
  exact ⟨.before address encoded first view fields (by simp [install, encoded]) (header_is_prepended _)
      (header_length _) retained,
    retained, by simp [pop?, install, header_is_prepended]⟩

def relocate (move : Fin (2^32) → Fin (2^32)) (view : View) : View :=
  { view with record := move view.record }

def Record.forward {Element : Type} (move : Fin (2^32) → Fin (2^32)) : Record Element → Record Element
  | .flat fields => .flat fields
  | .before entry first tail => .before entry first (relocate move tail)

/-- Relocation can change every backing address. Forwarding the tail edge
and copying the fields leaves the visible prefix and tail in the same order. -/
theorem reads_after_forward {Element : Type} {before after : Heap Element}
    (move : Fin (2^32) → Fin (2^32))
    (forwarded : ∀ place cell, before place.val = some cell → after (move place).val = some (cell.forward move))
    {view : View} {fields : List Element} (reading : Reads before view fields) :
    Reads after (relocate move view) fields := by
  induction reading with
  | flat view fields stored inBounds =>
      exact .flat (relocate move view) fields (forwarded _ _ stored) inBounds
  | before place entry first tail fields stored flag length _ ih =>
      exact .before (move place) entry first (relocate move tail) fields (forwarded _ _ stored) flag length ih

theorem flat_empty_has_no_head :
    pop? (fun index => if index = 0 then some (Record.flat ([] : List Nat)) else none) ⟨0, 0⟩ = none := by
  decide

end Mettapedia.Machines.TIsa.PreparedPrefixRecords
