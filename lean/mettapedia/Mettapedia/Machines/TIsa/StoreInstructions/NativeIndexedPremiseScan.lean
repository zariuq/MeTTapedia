module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingOpen
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingEnumeration

/-!
# The fetched packed scan refines symbolic candidate selection

The scanner initializes its private cursor from the
directory, visits each qualifying occurrence through the
original occurrence array, and exhausts the window. Its
native order is posting order. The permutation statement
compares that order with the plain symbolic filter.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeIndexedPremiseScan

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window Resident)
open NativePostingCursor (Header Ready positionBytes)
open NativePostingOpen (Directory pairAt)
open NativeOccurrenceFrame (Placement)
open NativePostingVisit (Observation)
open PackedOccurrences (Codes)
open Derivation.FirstOrderTerms (Head)
open Derivation.SymbolicIndex (compatible)
open Derivation (Store)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout} {queryKey cap dirCap : ℕ}

def emit (layout : Placement packed) (start done invalid : ℕ) : List ℕ :=
  NativePostingOpen.emit ++ NativePostingVisit.emit layout (start + 39) done invalid

theorem emit_size (layout : Placement packed) (start done invalid : ℕ) :
    (emit layout start done invalid).length = 148 := rfl

structure Placed (layout : Placement packed) (image : NativeImage.View) (start done invalid : ℕ) : Prop where
  opening : NativePostingOpen.Placed image start
  scan : NativePostingVisit.Placed layout image (start + 39) done invalid

theorem placed_of_emitted (layout : Placement packed) (image : NativeImage.View) (start done invalid : ℕ)
    (extent : start + 148 ≤ image.size) (finished : done ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (code : Code image start (emit layout start done invalid)) :
    Placed layout image start done invalid := by
  obtain ⟨first, rest⟩ := NativeWords.code_append (show Code image start
    (NativePostingOpen.emit ++ NativePostingVisit.emit layout (start + 39) done invalid) from code)
  rw [NativePostingOpen.emit_size] at rest
  exact ⟨NativePostingOpen.placed_of_emitted image start (by omega) first,
    NativePostingVisit.placed_of_emitted layout image (start + 39) done invalid extent finished bad short rest⟩

abbrev clobbers := NativePostingOpen.clobbers ∪ NativePostingVisit.clobbers
noncomputable abbrev handlers := X86IndexedAddress.handlers

theorem pair_in {area : Region dirCap} {state : Native} (directory : Directory area index state)
    (window : Window index queryKey) : 2 * queryKey + 2 ≤ dirCap := by
  have live := (Array.getElem?_eq_some_iff.mp window.located).1
  have capacity := directory.fits
  omega

theorem decoded_window {V : Type*} (codes : Codes V) (window : Window index queryKey) {answers : List (ℕ × V)}
    (found : PackedIndex.candidates codes packed index queryKey = some answers) :
    NativePostingEnumeration.decode codes packed window.entries.toList = some answers := by
  unfold PackedIndex.candidates at found
  rw [window.key_read] at found
  simpa only [NativePostingEnumeration.decode, List.mapM_map, Function.comp_def] using found

variable {σ : LPSignature} {K : Type*} [BEq K] [Hashable K] [LawfulBEq K]

omit [Hashable K] in
theorem solved_occurrence_is_visited (queryCode : Head σ → K) (width : ℕ) (source : Store (Term σ))
    (pattern : Term σ) {answers : List (ℕ × Term σ)}
    (indexed : answers.Perm (source.occurrences.filter fun e => compatible queryCode width pattern e.2))
    {id : ℕ} {value : Term σ} (occurs : (id, value) ∈ source.occurrences)
    (solution : Subst σ) (equal : solution.applyTerm pattern = solution.applyTerm value) :
    (id, value) ∈ answers :=
  indexed.mem_iff.mpr (List.mem_filter.mpr
    ⟨occurs, Derivation.SymbolicIndex.compatible_of_unified queryCode width pattern value solution equal⟩)

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid : ℕ} {before : Native}
    (queryCode : Head σ → K) (width : ℕ) (codes : Codes (Term σ)) (source : Store (Term σ))
    (packedStore : PackedOccurrences.pack codes source = some packed)
    (queries : List (Term σ)) (pattern : Term σ) (query : queries[queryKey]? = some pattern)
    (packedIndex : IndexedPremisePostings.pack queryCode width source queries = some index)
    (window : Window index queryKey) (layout : Placement packed) (header : Header) (region : Region cap) (directory : Region dirCap)
    (resident : Resident region index before) (dirReady : Directory directory index before) (dataReady : layout.Ready before)
    (point : At image before base start) (controls : Controls before) (code : Placed layout image start done invalid)
    (directoryPointer : lookup before 7 = some (pairAt directory queryKey (pair_in dirReady window)).pointer)
    (cursorPointer : lookup before 6 = some header.pointer) (basePointer : lookup before 2 = some region.pointer)
    (zero : lookup before 12 = some 0) (one : lookup before 13 = some 1)
    (openSafe : CodeApart image base (NativeStores.written (NativePostingOpen.writes header region window)))
    (scanSafe : CodeApart image base (positionBytes header))
    (keepPostings : ∀ i : Fin cap, Disjoint (footprint ((region.wordCell i).cell 0).address)
      (NativeStores.written (NativePostingOpen.writes header region window)))
    (scanPostings : ∀ i : Fin cap, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (keepOccurrences : layout.Apart (NativeStores.written (NativePostingOpen.writes header region window)))
    (scanOccurrences : layout.Apart (positionBytes header)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ (after : Native) (visits : List (Word × Native)) (answers : List (ℕ × Term σ)),
      (X86FuelPrefix.fetches (6 + (19 * window.count + 5))).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (NativeStores.written (NativePostingOpen.writes header region window) ∪ positionBytes header)
        before after ∧
      visits.map Prod.fst = window.entries.toList ∧
      List.Forall₂ (fun (word, state) (identity, value) => Observation codes layout word state identity value) visits answers ∧
      (∀ i : ℕ, ∀ h : i < visits.length,
        (X86FuelPrefix.fetches (6 + (19 * i + 18))).run before = .ok () (visits[i]'h).2) ∧
      answers.Perm (source.occurrences.filter fun e => compatible queryCode width pattern e.2) ∧
      Ready header region window window.count after ∧ layout.Ready after ∧ Nonempty (At image after base done) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨answers, candidates, same⟩ := IndexedPremisePostings.candidates queryCode width codes packedStore packedIndex query
  have decoded := decoded_window codes window candidates
  obtain ⟨inside, offset, count⟩ := dirReady.entry window
  obtain ⟨opened, ran, frame, ready, ⟨atScan⟩⟩ :=
    NativePostingOpen.fetched other extra vector window region (pairAt directory queryKey inside) header point controls code.opening
      directoryPointer cursorPointer basePointer zero offset count resident openSafe keepPostings
  obtain ⟨after, visits, scanned, changed, ordinals, trace, positions, stopped, recovered, endpoint⟩ :=
    NativePostingEnumeration.fetched codes other extra vector header region window layout code.scan scanSafe scanPostings scanOccurrences
      0 atScan (controls.transport frame NativePostingOpen.clobbers_data) ((frame.lookup 6 (by decide)).trans cursorPointer)
      ((frame.lookup 13 (by decide)).trans one) ready (dataReady.kept frame keepOccurrences)
      (by simpa only [List.drop_zero] using decoded)
  refine ⟨after, visits, answers, ?_, frame.trans changed, ?_, trace, ?_, same, stopped, recovered, endpoint⟩
  · have scanRun : (X86FuelPrefix.fetches (19 * window.count + 5)).run opened = .ok () after := by
      simpa only [Nat.sub_zero] using scanned
    exact X86FuelPrefix.fetches_then 6 (19 * window.count + 5) before opened after ran scanRun
  · simpa only [List.drop_zero] using ordinals
  · intro i h
    exact X86FuelPrefix.fetches_then 6 (19 * i + 18) before opened (visits[i]'h).2 ran (positions i h)

end Mettapedia.Machines.TIsa.StoreInstructions.NativeIndexedPremiseScan
