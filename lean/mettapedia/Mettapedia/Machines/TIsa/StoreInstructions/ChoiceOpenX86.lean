module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceOpenMemory
public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutX86

/-! Fetched native placement of a new choice, then publication of its extents. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Controls CodeApart Reads footprint Encoding)
open NativeStores (Write Native)
open ChoiceSegment (Segment push)
open PackedOccurrences (Codes)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {Frame : Type} {stackSlots recordSlots : Nat}
variable {layout : Layout stackSlots recordSlots} {seg : Segment Frame}

def arenaEncoding : Encoding := .direct 3 (by decide) (by decide)
def stackEncoding : Encoding := .direct 2 (by decide) (by decide)

def payloadAddress (site : OpenSite layout seg) : BitVec 48 := (layout.arena.cell site.payload).address
def handleAddress (site : OpenSite layout seg) : BitVec 48 := (layout.handles.cell site.handle).address

def headerUpdates (layout : Layout stackSlots recordSlots) (seg : Segment Frame) :
    List (Write layout.header.pointer) :=
  [⟨8, 8, layout.header.cell 1, word (seg.records.length + 1)⟩,
   ⟨7, 0, layout.header.cell 0, word (seg.active.length + 1)⟩]

def openWrites (site : OpenSite layout seg) : Finset Nat :=
  footprint (payloadAddress site) ∪
    (footprint (handleAddress site) ∪ NativeStores.written (headerUpdates layout seg))

def openEmit (site : OpenSite layout seg) : List Nat :=
  arenaEncoding.bytes 10 (BitVec.ofNat 32 (WordRegion.offset site.payload)) ++
    (stackEncoding.bytes 9 (BitVec.ofNat 32 (WordRegion.offset site.handle)) ++
      NativeStores.emitted storeEncoding (headerUpdates layout seg))

theorem open_size (site : OpenSite layout seg) : (openEmit site).length = 28 := rfl

structure OpenPlaced (image : NativeImage.View) (site : OpenSite layout seg) (start : Nat) : Prop where
  extent : start + 28 ≤ image.size
  arena : Code image start (arenaEncoding.bytes 10 (BitVec.ofNat 32 (WordRegion.offset site.payload)))
  handles : Code image (start + 7) (stackEncoding.bytes 9 (BitVec.ofNat 32 (WordRegion.offset site.handle)))
  header : NativeStores.Checked storeEncoding image (start + 14) (headerUpdates layout seg)

theorem open_placed_of_emitted (image : NativeImage.View) (site : OpenSite layout seg) (start : Nat)
    (room : start + 28 ≤ image.size) (placed : Code image start (openEmit site)) :
    OpenPlaced image site start := by
  obtain ⟨arena, more⟩ := NativeWords.code_append (show Code image start
    (arenaEncoding.bytes 10 (BitVec.ofNat 32 (WordRegion.offset site.payload)) ++ _) from placed)
  obtain ⟨handle, header⟩ := NativeWords.code_append more
  exact ⟨room, arena, handle, NativeStores.checked_of_emitted storeEncoding image _ _ room header⟩

structure OpenReady (layout : Layout stackSlots recordSlots) (seg : Segment Frame) (code : Word)
    (before : Native) : Prop where
  arena : lookup before 3 = some layout.arena.pointer
  handles : lookup before 2 = some layout.handles.pointer
  header : lookup before 6 = some layout.header.pointer
  payload : lookup before 10 = some code
  handle : lookup before 9 = some (word seg.records.length)
  endWord : lookup before 8 = some (word (seg.records.length + 1))
  depth : lookup before 7 = some (word (seg.active.length + 1))

private theorem apart_header {n : Nat} {bank : WordRegion.Region n}
    (separated : Aside layout.header bank) (i : Fin n) :
    Disjoint (footprint (bank.cell i).address) (NativeStores.written (headerUpdates layout seg)) := by
  apply NativeStores.apart_written
  intro changed member
  simp only [headerUpdates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (separated.bytes 1 i).symm
  · exact (separated.bytes 0 i).symm

theorem open_exact {codec : Codes Frame} (site : OpenSite layout seg) (valid : seg.Valid)
    (frame : Frame) (packed : Word) (encoded : codec.encode frame = some packed)
    (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : Nat} {before : Native}
    (memory : Represents (read before) layout codec seg)
    (point : At image before base start) (controls : Controls before) (code : OpenPlaced image site start)
    (ready : OpenReady layout seg packed before) (apart : CodeApart image base (openWrites site)) :
    letI : OtherOpcodeHandlers := other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 4).run before = .ok () after ∧
      X86StateFrame.Frame {.rip} (openWrites site) before after ∧
      Represents (read after) layout codec (push seg frame) ∧ (push seg frame).Valid ∧
      ChoiceSegment.view (push seg frame) = frame :: ChoiceSegment.view seg ∧
      Nonempty (At image after base (start + 28)) := by
  let : OtherOpcodeHandlers := other
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨a, one, arenaFrame, writtenFrame, ⟨atHandle⟩⟩ :=
    X86PlacedMemory.stores other vector point controls arenaEncoding 10 _ layout.arena.pointer packed
      (layout.arena.cell site.payload) ready.arena ready.payload (by change start + 7 ≤ image.size; omega)
      code.arena (apart.mono Finset.subset_union_left)
  obtain ⟨b, two, stackFrame, writtenHandle, ⟨atHeader⟩⟩ :=
    X86PlacedMemory.stores other vector atHandle (controls.transport arenaFrame (by decide))
      stackEncoding 9 _ layout.handles.pointer (word seg.records.length) (layout.handles.cell site.handle)
      ((arenaFrame.lookup 2 (by decide)).trans ready.handles) ((arenaFrame.lookup 9 (by decide)).trans ready.handle)
      (by change start + 14 ≤ image.size; omega) code.handles
      ((apart.mono Finset.subset_union_right).mono Finset.subset_union_left)
  have reserved := arenaFrame.trans stackFrame
  have separated : NativeStores.Separate (headerUpdates layout seg) := by
    refine .cons ?_ (.cons (by simp) .nil)
    intro item onList
    obtain rfl := List.mem_singleton.mp onList
    exact layout.header.separate_words (by decide)
  obtain ⟨after, headerRun, headerFrame, values, stop⟩ :=
    NativeStores.fetched other vector storeEncoding (headerUpdates layout seg) atHeader
      (controls.transport reserved (by decide)) code.header
      ((reserved.lookup 6 (by decide)).trans ready.header) (by
        intro item inside
        simp only [headerUpdates, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl
        · exact (reserved.lookup 8 (by decide)).trans ready.endWord
        · exact (reserved.lookup 7 (by decide)).trans ready.depth)
      separated ((apart.mono Finset.subset_union_right).mono Finset.subset_union_right)
  have effect : X86StateFrame.Frame {.rip} (openWrites site) before after :=
    (reserved.trans headerFrame).mono (by simp) (by simp [openWrites, payloadAddress, handleAddress, Finset.union_assoc])
  have keptFrame := (writtenFrame.preserved stackFrame (site.separated.bytes _ _).symm).preserved
    headerFrame (apart_header layout.separateArena site.payload)
  have keptHandle := writtenHandle.preserved headerFrame (apart_header layout.separateHandles site.handle)
  refine ⟨after, X86FuelPrefix.fetches_then 2 2 before b after
      (X86FuelPrefix.fetches_then 1 1 before a b one two) headerRun, effect,
    memory.after_open site frame packed encoded ?_ ?_ keptHandle keptFrame ?_ ?_,
    ChoiceSegment.push_valid valid frame, ChoiceSegment.push_view valid frame, stop⟩
  · exact values ⟨7, 0, layout.header.cell 0, word (seg.active.length + 1)⟩
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact values ⟨8, 8, layout.header.cell 1, word (seg.records.length + 1)⟩ List.mem_cons_self
  · intro i value earlier old
    exact Reads.preserved old effect (Finset.disjoint_union_right.mpr ⟨site.separated.bytes i site.payload,
      Finset.disjoint_union_right.mpr ⟨layout.handles.separate_words earlier, apart_header layout.separateHandles i⟩⟩)
  · intro i value earlier old
    exact Reads.preserved old effect (Finset.disjoint_union_right.mpr ⟨layout.arena.separate_words earlier,
      Finset.disjoint_union_right.mpr ⟨(site.separated.bytes site.handle i).symm, apart_header layout.separateArena i⟩⟩)

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.X86
