module

public import Mettapedia.Machines.TIsa.CodeBlocks
public import Mettapedia.Machines.TIsa.NativeImage
public import Mettapedia.Data.List.OptionMapMReflection

/-! # Exact block placement in a native image

A range read preserves the address and order of each encoded byte. The caller
chooses the encoding, so comparing source words requires a separate injectivity
hypothesis if different words can encode the same byte.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.NativeImage

theorem readRange?_eq_some_iff (view : View) (start : Nat) (bytes : List Byte) :
    readRange? view start bytes.length = some bytes ↔ CodeBlocks.Bytes view.read start bytes := by
  rw [readRange?, Mettapedia.Data.List.option_mapM_iff_forall₂, List.forall₂_iff_get]
  constructor
  · intro ⟨_, each⟩ i inside
    simpa only [List.get_eq_getElem, List.getElem_range] using each i (by simpa using inside) inside
  · intro present
    exact ⟨List.length_range, fun i _ inside => by simpa only [List.get_eq_getElem, List.getElem_range] using present i inside⟩

/-- At this address the range reader succeeds with exactly these encoded bytes. -/
def EncodedAt {α : Type} (view : View) (encode : α → Byte) (start : Nat) (words : List α) : Prop :=
  readRange? view start words.length = some (words.map encode)

theorem encodedAt_iff_bytes {α : Type} (view : View) (encode : α → Byte) (start : Nat) (words : List α) :
    EncodedAt view encode start words ↔ CodeBlocks.Bytes view.read start (words.map encode) := by
  simpa only [EncodedAt, List.length_map] using readRange?_eq_some_iff view start (words.map encode)

theorem encodedAt_iff_points {α : Type} (view : View) (encode : α → Byte) (start : Nat) (words : List α) :
    EncodedAt view encode start words ↔
      ∀ (i : Nat) (h : i < words.length), view.read (start + i) = some (encode words[i]) := by
  rw [encodedAt_iff_bytes]
  simp only [CodeBlocks.Bytes, List.length_map, List.getElem_map]

theorem encodedAt_splits {α : Type} (view : View) (encode : α → Byte) :
    CodeBlocks.Splits (EncodedAt view encode) := by
  intro start left right present
  rw [encodedAt_iff_bytes, List.map_append] at present
  obtain ⟨first, last⟩ := CodeBlocks.Bytes.splits view.read start _ _ present
  exact ⟨(encodedAt_iff_bytes ..).mpr first, (encodedAt_iff_bytes ..).mpr (by simpa using last)⟩

theorem encodedAt_glues {α : Type} (view : View) (encode : α → Byte) :
    CodeBlocks.Glues (EncodedAt view encode) := by
  intro start left right first last
  rw [encodedAt_iff_bytes, List.map_append]
  apply CodeBlocks.Bytes.glues view.read
  · exact (encodedAt_iff_bytes ..).mp first
  · simpa only [List.length_map] using (encodedAt_iff_bytes ..).mp last

theorem encodedAt_blocks {α : Type} (view : View) (encode : α → Byte) (start : Nat)
    (blocks : List (List α)) (tail : List α) :
    EncodedAt view encode start (blocks.foldr List.append tail) ↔
      CodeBlocks.Along (EncodedAt view encode) start blocks (fun cursor => EncodedAt view encode cursor tail) :=
  CodeBlocks.emitted_iff_along (encodedAt_splits view encode) (encodedAt_glues view encode) blocks tail start

/-- The finite view containing precisely a given byte list tests the prefix relation. -/
theorem encodedAt_ofArray_iff {α : Type} (bytes : List Byte) (encode : α → Byte) (words : List α) :
    EncodedAt (View.ofArray bytes.toArray) encode 0 words ↔ (words.map encode).IsPrefix bytes := by
  rw [encodedAt_iff_bytes, List.prefix_iff_getElem?]
  simp only [CodeBlocks.Bytes, View.ofArray, Nat.zero_add, List.getElem?_toArray]

/-- Every image containing one emission also contains the other at the same
entry exactly when the second byte sequence is a prefix of the first. -/
theorem encodedAt_imp_iff_prefix {α β : Type} (emit : α → Byte) (other : β → Byte)
    (left : List α) (right : List β) :
    (∀ view start, EncodedAt view emit start left → EncodedAt view other start right) ↔
      (right.map other).IsPrefix (left.map emit) := by
  constructor
  · intro preserves
    have self := (encodedAt_ofArray_iff (left.map emit) emit left).mpr ⟨[], List.append_nil _⟩
    exact (encodedAt_ofArray_iff _ _ _).mp (preserves _ 0 self)
  · rintro ⟨tail, joined⟩ view start installed
    rw [encodedAt_iff_bytes, ← joined] at installed
    exact (encodedAt_iff_bytes ..).mpr ((CodeBlocks.Bytes.splits view.read start _ _ installed).1)

/-- Image observations identify instructions up to equality of emitted bytes. -/
theorem encodedAt_iff_all_views {α β : Type} (emit : α → Byte) (other : β → Byte)
    (left : List α) (right : List β) :
    (∀ view start, EncodedAt view emit start left ↔ EncodedAt view other start right) ↔
      left.map emit = right.map other := by
  constructor
  · intro agree
    have forward := (encodedAt_imp_iff_prefix emit other left right).mp fun v s => (agree v s).mp
    have backward := (encodedAt_imp_iff_prefix other emit right left).mp fun v s => (agree v s).mpr
    exact backward.eq_of_length_le forward.length_le
  · intro equal view start
    simp only [encodedAt_iff_bytes, equal]

example (view : View) (start : Nat) :
    EncodedAt view (BitVec.ofNat 8) start [257] ↔ EncodedAt view (BitVec.ofNat 8) start [1] :=
  (encodedAt_iff_all_views _ _ _ _).mpr (by decide) view start

example : ¬ ∀ view start, EncodedAt view (BitVec.ofNat 8) start [1, 2] →
    EncodedAt view (BitVec.ofNat 8) start [2] := by
  intro implies
  obtain ⟨tail, equal⟩ := (encodedAt_imp_iff_prefix _ _ _ _).mp implies
  have wrong : (2 : Byte) = 1 := List.cons.inj equal |>.1
  exact (by decide : (2 : Byte) ≠ 1) wrong

end Mettapedia.Machines.TIsa.NativeImage
