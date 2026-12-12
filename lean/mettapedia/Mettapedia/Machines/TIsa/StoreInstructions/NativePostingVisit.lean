module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterLiterals
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeOccurrenceFrame

/-!
# Fetch an occurrence named by the posting cursor

The posting's word flows directly to the bounded
occurrence lookup. The lookup returns the original
identity and term cells. Directory registers are reloaded;
the cursor position and the two arrays remain resident.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingVisit

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open X86PlacedScalar (Code Jump jumpDelta)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header Ready positionBytes)
open NativeOccurrenceFrame (Placement)
open NativePackedOccurrence (identity termCode)
open PackedOccurrences (Codes)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout} {keyIndex cap : ℕ}

def setup (layout : Placement packed) : List NativeRegisterLiterals.Literal :=
  [⟨7, layout.header.header⟩, ⟨2, layout.header.directory.pointer⟩]

def emitOffer (layout : Placement packed) (start done invalid : ℕ) : List ℕ :=
  NativePostingCursor.emit start done ++ (NativeRegisterLiterals.emit (setup layout) ++
    NativeCandidateLookup.emit 10 layout.header.countOffset (start + 74) invalid)

theorem offer_size (layout : Placement packed) (start done invalid : ℕ) :
    (emitOffer layout start done invalid).length = 104 := rfl

def emit (layout : Placement packed) (start done invalid : ℕ) : List ℕ :=
  emitOffer layout start done invalid ++ X86UnconditionalJump.Block.code (jumpDelta (start + 104) start)

theorem emit_size (layout : Placement packed) (start done invalid : ℕ) :
    (emit layout start done invalid).length = 109 := rfl

structure Offered (layout : Placement packed) (image : NativeImage.View) (start done invalid : ℕ) : Prop where
  cursor : NativePostingCursor.Placed image start done
  setup : Code image (start + 54) (NativeRegisterLiterals.emit (setup layout))
  lookup : NativeCandidateLookup.Checked image (start + 74) invalid 10 layout.header.countOffset

structure Placed (layout : Placement packed) (image : NativeImage.View) (start done invalid : ℕ) : Prop extends
    Offered layout image start done invalid where
  backEdge : Jump image (start + 104) start

theorem offered_of_emitted (layout : Placement packed) (image : NativeImage.View) (start done invalid : ℕ)
    (extent : start + 104 ≤ image.size) (finished : done ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (code : Code image start (emitOffer layout start done invalid)) :
    Offered layout image start done invalid := by
  obtain ⟨cursor, rest⟩ := NativeWords.code_append (show Code image start (NativePostingCursor.emit start done ++ _) from code)
  rw [NativePostingCursor.emit_size] at rest
  obtain ⟨setupBytes, lookup⟩ := NativeWords.code_append rest
  exact ⟨NativePostingCursor.placed_of_emitted image start done (by omega) finished short cursor, setupBytes,
    NativeCandidateLookup.checked_of_emitted image 10 layout.header.countOffset _ invalid extent bad short lookup⟩

theorem placed_of_emitted (layout : Placement packed) (image : NativeImage.View) (start done invalid : ℕ)
    (extent : start + 109 ≤ image.size) (finished : done ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (code : Code image start (emit layout start done invalid)) :
    Placed layout image start done invalid := by
  obtain ⟨forward, back⟩ := NativeWords.code_append (show Code image start (emitOffer layout start done invalid ++ _) from code)
  rw [offer_size] at back
  refine ⟨offered_of_emitted layout image start done invalid (by omega) finished bad short forward, ⟨extent, by omega, ?_, back⟩⟩
  unfold jumpDelta
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  omega

abbrev setupRegs : Finset Register := {.rdi, .rdx, .rip}
abbrev clobbers : Finset Register := NativePostingCursor.clobbers ∪ (setupRegs ∪ NativeCandidateLookup.clobbers)
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset NativePostingCursor.clobbers_data (Finset.union_subset (by decide) NativeCandidateLookup.clobbers_data)
theorem keeps_cursor : key (6 : Fin 16) ∉ clobbers := by decide
theorem keeps_one : key (13 : Fin 16) ∉ clobbers := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

structure Observation {V : Type*} (codes : Codes V) (layout : Placement packed) (ordinal : Word)
    (state : Native) (id : ℕ) (value : V) : Prop where
  atOrdinal : PackedOccurrences.at? codes packed ordinal.toNat = some (id, value)
  read : ∃ i : Fin packed.occurrences.size,
    i.val = ordinal.toNat ∧ lookup state 7 = some (layout.banks i).pointer ∧
      (identity (layout.banks i)).ReadsId state id ∧
      Reads state (termCode (layout.banks i)).cell.address (packed.occurrences[i.val]).2 ∧
      codes.decode (packed.occurrences[i.val]).2 = some value

theorem fetched_offer {V : Type*} (codes : Codes V) (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48} {start done invalid pos : ℕ} {before : Native}
    (header : Header) (region : Region cap) (window : Window index keyIndex) (layout : Placement packed)
    (point : At image before base start) (controls : Controls before) (code : Offered layout image start done invalid)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (snapshot : layout.Ready before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin cap, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (separate : layout.Apart (positionBytes header))
    (inside : pos < window.count) (id : ℕ) (value : V)
    (found : PackedOccurrences.at? codes packed (window.entries[pos]'(window.length.symm ▸ inside)).toNat = some (id, value)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ visited,
      (X86FuelPrefix.fetches 18).run before = .ok () visited ∧
      X86StateFrame.Frame clobbers (positionBytes header) before visited ∧
      Observation codes layout (window.entries[pos]'(window.length.symm ▸ inside)) visited id value ∧
      lookup visited 10 = some (window.entries[pos]'(window.length.symm ▸ inside)) ∧
      Ready header region window (pos + 1) visited ∧ layout.Ready visited ∧ Nonempty (At image visited base (start + 104)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨selected, selectedRun, selectedFrame, hit⟩ :=
    NativePostingCursor.fetched other extra vector header region window point controls code.cursor cursor one ready safe outside
  rw [NativePostingCursor.cost, if_pos inside] at selectedRun
  rw [NativePostingCursor.writes, if_pos inside] at selectedFrame
  unfold NativePostingCursor.Reached at hit
  rw [dif_pos inside] at hit
  obtain ⟨ordinal, nextCursor, ⟨atSetup⟩⟩ := hit
  have setupRoom : start + 54 + 20 ≤ image.size := by have := code.lookup.extent; omega
  obtain ⟨loaded, reload, restoreFrame, restored, ⟨atRead⟩⟩ :=
    NativeRegisterLiterals.fetched other extra vector atSetup (setup layout) setupRoom code.setup (fun _ => none)
      (NativeRegisterCopies.Ready.empty selected)
  have registerFrame : X86StateFrame.Frame setupRegs ∅ selected loaded :=
    restoreFrame.mono (by simp only [setup, NativeRegisterLiterals.clobbers, X86Immediate32.writes,
      Finset.union_subset_iff, Finset.empty_subset, and_true]; decide) (Finset.Subset.refl _)
  have prelude : X86StateFrame.Frame (NativePostingCursor.clobbers ∪ setupRegs) (positionBytes header) before loaded := by
    simpa only [Finset.union_empty] using selectedFrame.trans registerFrame
  let readied := layout.Prepared (snapshot.kept prelude separate)
  obtain ⟨visited, i, visiting, lookupFrame, reported, pointer, original, term, decoded, atBody⟩ :=
    NativePackedOccurrence.fetched codes other extra vector (show At image loaded base (start + 74) from atRead)
      (controls.transport prelude (Finset.union_subset NativePostingCursor.clobbers_data (by decide)))
      readied (restored 7 _ rfl) (restored 2 _ rfl) 10 (by decide) _
      ((registerFrame.lookup 10 (by decide)).trans ordinal) code.lookup id value found
  have resumeFrame : X86StateFrame.Frame (setupRegs ∪ NativeCandidateLookup.clobbers) ∅ selected visited := by
    simpa only [Finset.union_empty] using registerFrame.trans lookupFrame
  have all : X86StateFrame.Frame clobbers (positionBytes header) before visited := by
    simpa only [Finset.union_empty] using selectedFrame.trans resumeFrame
  have preserved := nextCursor.kept resumeFrame (by intro; simp) (by intro; simp)
  have startRun := X86FuelPrefix.fetches_then 10 2 before selected loaded selectedRun reload
  have throughVisit := X86FuelPrefix.fetches_then 12 6 before loaded visited startRun visiting
  exact ⟨visited, throughVisit, all, ⟨found, i, reported, pointer, original, term, decoded⟩,
    (resumeFrame.lookup 10 (by decide)).trans ordinal, preserved, snapshot.kept all separate, atBody⟩

theorem fetched {V : Type*} (codes : Codes V) (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48} {start done invalid pos : ℕ} {before : Native}
    (header : Header) (region : Region cap) (window : Window index keyIndex) (layout : Placement packed)
    (point : At image before base start) (controls : Controls before) (code : Placed layout image start done invalid)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (snapshot : layout.Ready before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin cap, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (separate : layout.Apart (positionBytes header))
    (inside : pos < window.count) (id : ℕ) (value : V)
    (found : PackedOccurrences.at? codes packed (window.entries[pos]'(window.length.symm ▸ inside)).toNat = some (id, value)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after visited,
      (X86FuelPrefix.fetches 19).run before = .ok () after ∧
      (X86FuelPrefix.fetches 18).run before = .ok () visited ∧
      X86StateFrame.Frame clobbers (positionBytes header) before after ∧
      Observation codes layout (window.entries[pos]'(window.length.symm ▸ inside)) visited id value ∧
      Ready header region window (pos + 1) after ∧ layout.Ready after ∧ Nonempty (At image after base start) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨visited, ran, frame, observation, _, cursorReady, occurrenceReady, ⟨atBody⟩⟩ :=
    fetched_offer codes other extra vector header region window layout point controls code.toOffered cursor one ready snapshot
      safe outside separate inside id value found
  obtain ⟨after, hopped, jumped, endpoint⟩ := X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase other)
    extra vector atBody code.backEdge
  have jumpFrame := X86StateFrame.registerOnly jumped
  have linked : X86StateFrame.Frame clobbers (positionBytes header) before after :=
    (frame.trans jumpFrame).mono (by decide) (by simp)
  have occurrenceAfter := snapshot.kept linked separate
  exact ⟨after, visited, X86FuelPrefix.fetches_then 18 1 before visited after ran hopped, ran, linked, observation,
    cursorReady.kept jumpFrame (by intro; simp) (by intro; simp), occurrenceAfter, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingVisit
