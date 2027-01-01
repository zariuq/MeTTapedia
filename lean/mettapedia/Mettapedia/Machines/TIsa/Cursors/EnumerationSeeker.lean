module

public import Mettapedia.Machines.TIsa.Cursors.PostingSeeker
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingEnumeration

/-!
# The loop that fetches the occurrences drains the window's seeker

`NativePostingEnumeration` has a loop of 109 bytes around the same cursor. For each posting it
looks up the occurrence that the ordinal names, and jumps back. Its theorem says that it
visits the entries of the window from the position on. If the ordinals strictly ascend, these
are the drain of the window's seeker from the bound that the position stands for, so what is
proved of drains holds of this loop too: it visits exactly the ordinals that the bound admits,
in ascending order, and entered at `gt` of an ordinal it visits the rest.

The statement is that theorem read through `entries_drain`. The windows of an index that is
built from a store ascend as is asked here (`built_ascends`). On a window that does not, the
loop still visits every entry, but no drain of any seeker looks like that
(`EnumerationExamples.visits_two_before_zero`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart footprint)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches)
open StoreInstructions
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header Ready positionBytes)
open NativeOccurrenceFrame (Placement)
open NativePostingVisit (Observation)
open PackedOccurrences (Codes)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-- **The 109 bytes visit the drain.** With `m` ordinals left, the loop leaves after
`19 m + 5` instructions, and 18 instructions into round `i` it is at the visit of entry `i` of
`Seeker.drain b`, with the occurrence that this ordinal names. What is asked of the bytes does
not say that `done` lies outside of them. The machine is at `done` at the count given, and has
left the loop if `done` is another place than the loop's own bytes. -/
theorem enumeration_drains {V : Type*} (codes : Codes V) (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout} {bucket capacity : ℕ}
    {image : NativeImage.View} {base : BitVec 48} (header : Header) (region : Region capacity) (window : Window index bucket)
    (layout : Placement packed) {start done invalid : ℕ} (code : NativePostingVisit.Placed layout image start done invalid)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (separate : layout.Apart (positionBytes header)) {pos : ℕ} {before : Native} (point : At image before base start)
    (controls : Controls before) (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (snapshot : layout.Ready before) {answers : List (ℕ × V)}
    (meaning : NativePostingEnumeration.decode codes packed (window.entries.toList.drop pos) = some answers)
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (stands : StandsFor (ordinals window) pos b) :
    letI : OtherOpcodeHandlers := NativePostingEnumeration.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ (after : Native) (visits : List (Word × Native)),
      (fetches (19 * ((postings window ascends).drain b).length + 5)).run before = .ok () after ∧
      Frame NativePostingVisit.clobbers (positionBytes header) before after ∧
      visits.map (fun visit => visit.1.toNat) = (postings window ascends).drain b ∧
      List.Forall₂ (fun (word, state) (id, value) => Observation codes layout word state id value) visits answers ∧
      (∀ i : ℕ, ∀ inside : i < visits.length,
        (fetches (19 * i + 18)).run before = .ok () (visits[i]'inside).2) ∧
      Ready header region window window.count after ∧ layout.Ready after ∧ Nonempty (At image after base done) := by
  obtain ⟨after, visits, ran, frame, entries, observed, times, atEnd, kept, finish⟩ :=
    NativePostingEnumeration.fetched codes other extra vector header region window layout code safe outside separate pos
      point controls cursor one ready snapshot meaning
  have length : ((postings window ascends).drain b).length = window.count - pos := by
    rw [postings_drain window ascends stands, List.length_drop, ordinals_length]
  refine ⟨after, visits, length ▸ ran, frame, ?_, observed, times, atEnd, kept, finish⟩
  rw [← entries_drain window ascends stands, ← entries, List.map_map]
  rfl

end Mettapedia.Machines.TIsa.Cursors
