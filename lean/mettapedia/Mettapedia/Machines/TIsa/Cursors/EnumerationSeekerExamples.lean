module

public import Mettapedia.Machines.TIsa.Cursors.EnumerationSeeker
public import Mettapedia.Machines.TIsa.Cursors.MappedState

/-!
# The loop of 109 bytes on a small store

A store of three occurrences, (7, 42), (9, 43) and (12, 44), and a window of two postings.

* `visits_zero_and_two`: the window lists the first and the third occurrence. The loop visits
  the ordinals 0 and 2 and leaves after 43 instructions. So the premises of
  `NativePostingEnumeration.fetched` and of `enumeration_drains` can be met.
* `visits_two_before_zero`, a negative example: the window lists the third before the first.
  The loop visits 2 and then 0, and this is no drain of any seeker. So `enumeration_drains`
  needs ordinals that ascend.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.EnumerationExamples

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (footprint)
open X86FuelPrefix (fetches)
open StoreInstructions
open StoreInstructions.ChoiceCutMemory.Examples (mapped)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header positionBytes)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

def header : Header := ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def region : Region 2 := ⟨8192, by decide, X86CanonicalSpan.area_low _ _ (by decide)⟩

/-- One key with the two postings `a` and `b`. -/
def index (a b : Word) : PackedIndex.Layout := ⟨#[(0, 2)], #[a, b]⟩
def window (a b : Word) : Window (index a b) 0 := ⟨0, 2, rfl, le_refl 2⟩

def packed : PackedOccurrences.Layout := ⟨3, #[(7, 42), (9, 43), (12, 44)], 13⟩
def countWord : WordRegion.Region 1 := ⟨9216, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def directory : WordRegion.Region 3 := ⟨10240, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩

def bank (i : Fin 3) : WordRegion.Region 2 :=
  ⟨12288 + 16 * BitVec.ofNat 64 i.val, by revert i; decide,
    X86CanonicalSpan.area_low _ _ (by revert i; decide), by decide⟩

/-- Where the store's count, its directory and its three occurrences are. -/
def layout : NativeOccurrenceFrame.Placement packed := ⟨⟨directory, 9216, _, countWord.cell 0⟩, bank⟩

/-- The loop's bytes, the place where it leaves, and the place for an invalid ordinal. -/
def code : Array (BitVec 8) :=
  ((NativePostingVisit.emit layout 0 109 110 ++ [0x90, 0x90]).map (BitVec.ofNat 8)).toArray

theorem code_placed : NativePostingVisit.Placed layout (.ofArray code) 0 109 110 :=
  NativePostingVisit.placed_of_emitted layout _ 0 109 110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The header, the store's count, its directory, and its three occurrences. -/
def stationary : List (ℕ × Word) :=
  [(4096, 0), (4104, 2), (4112, 8192), (9216, 3), (10240, 12288), (10248, 12304), (10256, 12320),
    (12288, 7), (12296, 42), (12304, 9), (12312, 43), (12320, 12), (12328, 44)]

def words (a b : Word) : List (ℕ × Word) := (8192, a) :: (8200, b) :: stationary

def machine (a b : Word) : Native := mapped code (words a b) [(6, 4096), (13, 1)]

variable (a b : Word)

private theorem separate : Distinct code (words a b) :=
  distinct_of_words _ _ (by simp [words, stationary]) (by simp [words, stationary])

private theorem reads {location : ℕ} {value : Word} (listed : (location, value) ∈ stationary) {cell : BitVec 48}
    (geometry : ∀ i : Fin 8, X86WriteWords.physicalAddress cell i.val = location + i.val) :
    X86PlacedMemory.Reads (machine a b) cell value :=
  mapped_reads code _ _ (separate a b) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)) geometry

theorem ready : NativePostingCursor.Ready header region (window a b) 0 (machine a b) :=
  ⟨Nat.zero_le _, reads a b (location := 4096) (by decide) (by decide +kernel),
    reads a b (location := 4104) (by decide : (4104, (2 : Word)) ∈ stationary) (by decide +kernel),
    reads a b (location := 4112) (by decide : (4112, (8192 : Word)) ∈ stationary) (by decide +kernel),
    ⟨⟨le_refl 2, fun i => mapped_reads code _ _ (separate a b) (location := 8192 + 8 * i.val)
      ((Fin.forall_fin_two.mpr ⟨by simp [words, index], by simp [words, index]⟩ :
        ∀ i : Fin 2, (8192 + 8 * i.val, (index a b).postings[i]) ∈ words a b) i)
      ((by decide +kernel : ∀ (i : Fin 2) (j : Fin 8), X86WriteWords.physicalAddress
        ((region.wordCell i).cell 0).address j.val = 8192 + 8 * i.val + j.val) i)⟩⟩⟩

theorem stored : layout.Ready (machine a b) :=
  ⟨⟨reads a b (location := 9216) (by decide) (by decide +kernel), fun i => reads a b
      ((by decide +kernel : ∀ i : Fin 3, (10240 + 8 * i.val, (bank i).pointer) ∈ stationary) i)
      ((by decide +kernel : ∀ (i : Fin 3) (j : Fin 8), X86WriteWords.physicalAddress
        (directory.cell i).address j.val = 10240 + 8 * i.val + j.val) i)⟩,
    fun i => reads a b
      ((by decide +kernel : ∀ i : Fin 3, (12288 + 16 * i.val, (packed.occurrences[i]).1) ∈ stationary) i)
      ((by decide +kernel : ∀ (i : Fin 3) (j : Fin 8), X86WriteWords.physicalAddress
        ((bank i).cell 0).address j.val = 12288 + 16 * i.val + j.val) i),
    fun i => reads a b
      ((by decide +kernel : ∀ i : Fin 3, (12296 + 16 * i.val, (packed.occurrences[i]).2) ∈ stationary) i)
      ((by decide +kernel : ∀ (i : Fin 3) (j : Fin 8), X86WriteWords.physicalAddress
        ((bank i).cell 1).address j.val = 12296 + 16 * i.val + j.val) i)⟩

private theorem codeAway : X86PlacedMemory.CodeApart (.ofArray code) codeBase (positionBytes header) :=
  code_apart code _ (by decide +kernel) fun byte written =>
    .inl ((by decide +kernel : ∀ byte ∈ positionBytes header, byte < 32768) byte written)

private theorem postingsAway : ∀ i : Fin 2, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header) := by
  decide +kernel

private theorem storeAway : layout.Apart (positionBytes header) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The loop on the small store**: it visits the ordinals 0 and 2, with the occurrences
(7, 42) and (12, 44), and leaves after 43 instructions. -/
theorem visits_zero_and_two (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingEnumeration.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ (after : Native) (visits : List (Word × Native)),
      (fetches 43).run (machine 0 2) = .ok () after ∧ visits.map (fun visit => visit.1.toNat) = [0, 2] ∧
      List.Forall₂ (fun (word, state) (id, value) =>
        NativePostingVisit.Observation PackedIndex.Examples.wordCodes layout word state id value) visits
        [(7, 42), (12, 44)] ∧
      Nonempty (At (.ofArray code) after codeBase 109) := by
  obtain ⟨point⟩ := mapped_at code (words 0 2) [(6, 4096), (13, 1)] (separate 0 2) (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls code (words 0 2) [(6, 4096), (13, 1)]
  have listed : ordinals (window 0 2) = [0, 2] := by decide +kernel
  have ascends : (ordinals (window 0 2)).Pairwise (· < ·) := by rw [listed]; decide
  have drain : (postings (window 0 2) ascends).drain .all = [0, 2] :=
    (postings_drain (window 0 2) ascends (standsFor_all _)).trans (by rw [listed]; rfl)
  obtain ⟨after, visits, ran, _, visited, observed, _, _, _, finish⟩ := enumeration_drains PackedIndex.Examples.wordCodes
    other extra vector header region (window 0 2) layout code_placed codeAway postingsAway storeAway point controls
    (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl) (ready 0 2) (stored 0 2) (answers := [(7, 42), (12, 44)])
    (by decide +kernel) ascends (standsFor_all _)
  rw [drain] at ran visited
  exact ⟨after, visits, ran, visited, observed, finish⟩

/-- Negative: the window lists 2 before 0. The loop visits them in this order and leaves after
as many instructions, and no seeker has such a drain. -/
theorem visits_two_before_zero (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingEnumeration.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ (after : Native) (visits : List (Word × Native)),
      (fetches 43).run (machine 2 0) = .ok () after ∧ visits.map (fun visit => visit.1.toNat) = [2, 0] ∧
      Nonempty (At (.ofArray code) after codeBase 109) ∧
      ¬ ∃ (S : Seeker ℕ) (b : Bound ℕ), S.drain b = visits.map fun visit => visit.1.toNat := by
  obtain ⟨point⟩ := mapped_at code (words 2 0) [(6, 4096), (13, 1)] (separate 2 0) (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls code (words 2 0) [(6, 4096), (13, 1)]
  obtain ⟨after, visits, ran, _, entries, _, _, _, _, finish⟩ := NativePostingEnumeration.fetched
    PackedIndex.Examples.wordCodes other extra vector header region (window 2 0) layout code_placed codeAway postingsAway
    storeAway 0 point controls (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl) (ready 2 0) (stored 2 0)
    (answers := [(12, 44), (7, 42)]) (by decide +kernel)
  have visited : visits.map (fun visit => visit.1.toNat) = [2, 0] := by
    have same := congrArg (List.map BitVec.toNat) entries
    rw [List.map_map] at same
    exact same.trans (by decide +kernel)
  exact ⟨after, visits, ran, visited, finish, fun drained => by
    rw [visited] at drained
    exact absurd ((drains_iff_ascends _).mp drained) (by decide)⟩

end Mettapedia.Machines.TIsa.Cursors.EnumerationExamples
