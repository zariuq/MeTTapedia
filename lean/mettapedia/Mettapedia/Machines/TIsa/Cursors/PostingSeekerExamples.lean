module

public import Mettapedia.Machines.TIsa.Cursors.MappedState
public import Mettapedia.Machines.TIsa.Cursors.PostingSeeker

/-!
# The posting loop on small windows

The same 59 bytes are placed at address 32768 and run on several windows. The cursor's
header is at address 4096 and the postings are at 8192.

* `reads_three`: on the window `[3, 5, 9]` the loop offers 3, 5 and 9 after 10, 21 and 32
  instructions and leaves after 38. So the premises of `loop_drains` can be met.
* `resumes_after_five`: a machine whose position word is 2 stands at `gt 5`. Entered there,
  the loop offers 9 and leaves.

Negative examples:

* `offers_one_twice`: on the window `[1, 1]` the same loop offers 1 twice, and no seeker of
  numbers drains like that. So `loop_drains` needs the ordinals to strictly ascend. The run
  itself is the general theorem with the pairs (ordinal, position) as labels.
* `register_is_ambiguous`: after the first of those two answers `r10` fits both pairs. Only
  together with the header does it fit one.
* `changed_window_repeats`: the header still says position 2, but the window is now
  `[3, 4, 5]`. The loop offers 5, which the reader of `[3, 5, 9]` had already read.
* `stuck_never_leaves`: the bytes of a loop whose exit without an answer is the place of
  the jump back. On the empty window the machine is at the start again and again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.Examples

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart footprint)
open X86FuelPrefix (fetches)
open StoreInstructions
open StoreInstructions.ChoiceCutMemory.Examples (mapped)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header Ready positionBytes)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-! ## The bytes -/

/-- The loop's bytes, and behind them the place where it leaves. -/
def code : Array (BitVec 8) := ((emitLoop 0 59 ++ [0x90]).map (BitVec.ofNat 8)).toArray

theorem loop_bytes : emitLoop 0 59 =
    [0x48, 0x8b, 0x8e, 0, 0, 0, 0, 0x4c, 0x8b, 0x86, 8, 0, 0, 0, 0x48, 0x8b, 0x96, 16, 0, 0, 0,
     0x4c, 0x39, 0xc1, 0x0f, 0x83, 29, 0, 0, 0,
     0x4c, 0x8d, 0x14, 0xca, 0x49, 0x8b, 0x82, 0, 0, 0, 0,
     0x4c, 0x01, 0xe9, 0x48, 0x89, 0x8e, 0, 0, 0, 0, 0x49, 0x89, 0xc2,
     0xe9, 0xc5, 0xff, 0xff, 0xff] := by
  decide +kernel

theorem loop_placed : LoopPlaced (.ofArray code) 0 59 :=
  loopPlaced_of_emitted _ 0 59 (by decide +kernel) (by decide +kernel) (.inr le_rfl) (by decide +kernel) (by decide +kernel)

/-! ## The memory -/

def header : Header := ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩

def region : Region 3 := ⟨8192, by decide, X86CanonicalSpan.area_low _ _ (by decide)⟩

/-- An index with one window, which is all of the postings. -/
def index (entries : List Word) : PackedIndex.Layout :=
  ⟨#[(0, BitVec.ofNat 64 entries.length)], entries.toArray⟩

def window (entries : List Word) (small : entries.length ≤ 3) : Window (index entries) 0 :=
  ⟨0, BitVec.ofNat 64 entries.length, rfl, by
    change 0 + (BitVec.ofNat 64 entries.length).toNat ≤ entries.toArray.size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.size_toArray, Nat.zero_add]⟩

theorem window_count (entries : List Word) (small : entries.length ≤ 3) :
    (window entries small).count = entries.length := by
  change (BitVec.ofNat 64 entries.length).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem window_entries (entries : List Word) (small : entries.length ≤ 3) :
    (window entries small).entries = entries.toArray := by
  unfold NativePostingWindow.Window.entries
  rw [window_count, show (window entries small).offset = 0 from rfl, Nat.zero_add]
  exact Array.extract_eq_self_of_le (by simp [index])

theorem window_ordinals (entries : List Word) (small : entries.length ≤ 3) :
    ordinals (window entries small) = entries.map BitVec.toNat := by
  rw [ordinals, window_entries]

/-- The header's three words and the postings. -/
def words (pos : ℕ) (entries : List Word) : List (ℕ × Word) :=
  [(4096, BitVec.ofNat 64 pos), (4104, BitVec.ofNat 64 entries.length), (4112, 8192)] ++
    List.ofFn fun i : Fin entries.length => (8192 + 8 * i.val, entries[i])

/-- The words lie apart from each other and from the code, whatever they say. -/
theorem words_distinct (bytes : Array (BitVec 8)) (pos : ℕ) {entries : List Word} (small : entries.length ≤ 3) :
    Distinct bytes (words pos entries) := by
  apply distinct_of_words
  · intro w member
    rcases List.mem_append.mp member with front | posting
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
      rcases front with rfl | rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp posting
      have := i.isLt
      dsimp only
      omega
  · refine List.pairwise_append.mpr ⟨by simp, List.pairwise_ofFn.mpr fun i j earlier => ?_, fun v front w posting => ?_⟩
    · have : i.val < j.val := earlier
      dsimp only
      omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp posting
      simp only [List.mem_cons, List.not_mem_nil, or_false] at front
      rcases front with rfl | rfl | rfl <;> dsimp only <;> omega

/-- The machine at the first of the bytes, with the reader at position `pos`. -/
def machine (bytes : Array (BitVec 8)) (pos : ℕ) (entries : List Word) : Native :=
  mapped bytes (words pos entries) [(6, 4096), (13, 1)]

private theorem header_places : ∀ (i : Fin 3) (j : Fin 8),
    X86WriteWords.physicalAddress (header.cell i).address j.val = 4096 + 8 * i.val + j.val := by
  decide +kernel

private theorem region_places : ∀ (i : Fin 3) (j : Fin 8),
    X86WriteWords.physicalAddress ((region.wordCell i).cell 0).address j.val = 8192 + 8 * i.val + j.val := by
  decide +kernel

theorem apart (bytes : Array (BitVec 8)) (short : bytes.size < 2 ^ 31) :
    CodeApart (.ofArray bytes) codeBase (positionBytes header) :=
  code_apart bytes _ (by omega) fun byte written =>
    .inl ((by decide +kernel : ∀ byte ∈ positionBytes header, byte < 32768) byte written)

theorem outside : ∀ i : Fin 3,
    Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header) := by
  decide +kernel

/-- Whatever the registers hold, the header and the postings are in memory. -/
theorem words_ready (bytes : Array (BitVec 8)) (registers : List (Fin 16 × Word)) (pos : ℕ) (entries : List Word)
    (small : entries.length ≤ 3) (within : pos ≤ entries.length) :
    Ready header region (window entries small) pos (mapped bytes (words pos entries) registers) := by
  have field (i : Fin 3) (value : Word) (listed : (4096 + 8 * i.val, value) ∈ words pos entries) :
      X86PlacedMemory.Reads (mapped bytes (words pos entries) registers) (header.cell i).address value :=
    mapped_reads bytes _ _ (words_distinct bytes pos small) listed (header_places i)
  have first : region.atWord (window entries small).offset = 8192 := by
    change region.atWord 0 = 8192
    decide +kernel
  refine ⟨(window_count entries small).symm ▸ within, field 0 _ (List.mem_append_left _ (.head _)),
    field 1 _ (List.mem_append_left _ (.tail _ (.head _))),
    first ▸ field 2 _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))),
    ⟨⟨by simpa [index] using small, fun i => ?_⟩⟩⟩
  have bound : i.val < entries.length := by simpa [index] using i.isLt
  refine mapped_reads bytes _ _ (words_distinct bytes pos small) ?_ (region_places ⟨i.val, bound.trans_le small⟩)
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨i.val, bound⟩, rfl⟩)

theorem machine_stands {K : Type*} [LinearOrder K] {labels : List K} {b : Bound K} {bytes : Array (BitVec 8)} {pos : ℕ}
    {entries : List Word} (stands : StandsFor labels pos b) (small : entries.length ≤ 3) (within : pos ≤ entries.length) :
    Stands header region (window entries small) labels b (machine bytes pos entries) :=
  ⟨mapped_lookup _ _ _ rfl, mapped_lookup _ _ _ rfl, pos, stands, words_ready bytes _ pos entries small within⟩

/-! ## The runs -/

/-- The loop on a window with strictly ascending entries, from the position that stands for
`b`: the statement of `loop_drains` with the drain written as a list. -/
theorem machine_drains (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {pos : ℕ} {entries : List Word} {b : Bound ℕ} (small : entries.length ≤ 3) (within : pos ≤ entries.length)
    (ascends : (entries.map BitVec.toNat).Pairwise (· < ·))
    (stands : StandsFor (entries.map BitVec.toNat) pos b) {n : ℕ} (count : n ≤ ((entries.map BitVec.toNat).drop pos).length) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (11 * n + if n < ((entries.map BitVec.toNat).drop pos).length then 10 else 5)).run
        (machine code pos entries) = .ok () state ∧
      match ((entries.map BitVec.toNat).drop pos)[n]? with
      | some k => Holds state 10 k ∧ Nonempty (At (.ofArray code) state codeBase 54)
      | none => Nonempty (At (.ofArray code) state codeBase 59) := by
  obtain ⟨point⟩ := mapped_at code (words pos entries) [(6, 4096), (13, 1)] (words_distinct code pos small)
    (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls code (words pos entries) [(6, 4096), (13, 1)]
  have listed := window_ordinals entries small
  rw [← listed] at ascends stands
  have drain := postings_drain (window entries small) ascends stands
  rw [← listed, ← drain] at count ⊢
  obtain ⟨state, ran, _, reached⟩ := loop_drains other extra vector header region (window entries small) point controls
    loop_placed (apart code (by decide +kernel)) outside ascends (machine_stands stands small within) count
  refine ⟨state, ran, ?_⟩
  cases entry : ((postings (window entries small) ascends).drain b)[n]? with
  | none => rw [entry] at reached; exact reached
  | some k => rw [entry] at reached; exact ⟨reached.1, reached.2.2⟩

/-- Positive: the whole window `[3, 5, 9]`. -/
theorem reads_three (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    (∃ state, (fetches 10).run (machine code 0 [3, 5, 9]) = .ok () state ∧ Holds state 10 3) ∧
    (∃ state, (fetches 21).run (machine code 0 [3, 5, 9]) = .ok () state ∧ Holds state 10 5) ∧
    (∃ state, (fetches 32).run (machine code 0 [3, 5, 9]) = .ok () state ∧ Holds state 10 9) ∧
    ∃ state, (fetches 38).run (machine code 0 [3, 5, 9]) = .ok () state ∧ Nonempty (At (.ofArray code) state codeBase 59) := by
  have run := fun n => machine_drains (n := n) other extra vector (pos := 0) (entries := [3, 5, 9]) (b := .all)
    (by decide) (by decide) (by decide) (standsFor_all _)
  obtain ⟨first, ran, held, _⟩ := run 0 (by decide)
  obtain ⟨second, ran', held', _⟩ := run 1 (by decide)
  obtain ⟨third, ran'', held'', _⟩ := run 2 (by decide)
  obtain ⟨last, done, left⟩ := run 3 (by decide)
  exact ⟨⟨first, ran, held⟩, ⟨second, ran', held'⟩, ⟨third, ran'', held''⟩, last, done, left⟩

/-- Positive: from the position word 2 alone the loop offers what is left after 5. -/
theorem resumes_after_five (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    (∃ state, (fetches 10).run (machine code 2 [3, 5, 9]) = .ok () state ∧ Holds state 10 9) ∧
    ∃ state, (fetches 16).run (machine code 2 [3, 5, 9]) = .ok () state ∧ Nonempty (At (.ofArray code) state codeBase 59) := by
  have run := fun n => machine_drains (n := n) other extra vector (pos := 2) (entries := [3, 5, 9]) (b := .gt 5)
    (by decide) (by decide) (by decide) (by unfold StandsFor; decide)
  obtain ⟨first, ran, held, _⟩ := run 0 (by decide)
  obtain ⟨last, done, left⟩ := run 1 (by decide)
  exact ⟨⟨first, ran, held⟩, last, done, left⟩

/-- Negative: the reader had read 5 at position 1 of `[3, 5, 9]` and its header says 2. If
the window has become `[3, 4, 5]`, the next answer is 5 again. -/
theorem changed_window_repeats (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 10).run (machine code 2 [3, 4, 5]) = .ok () state ∧ Holds state 10 5 := by
  obtain ⟨state, ran, held, _⟩ := machine_drains (n := 0) other extra vector (pos := 2) (entries := [3, 4, 5]) (b := .gt 4)
    (by decide) (by decide) (by decide) (by unfold StandsFor; decide) (by decide)
  exact ⟨state, ran, held⟩

/-! ## Two equal entries -/

/-- The labels of the window `[1, 1]`: the pairs (ordinal, position). -/
def tags : List (ℕ ×ₗ ℕ) := occurrences [1, 1]

/-- The loop on `[1, 1]`: its searches 0 and 1 offer the pairs (1, 0) and (1, 1). -/
theorem tagged_run (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {n : ℕ} (inside : n < 2) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (11 * n + 10)).run (machine code 0 [1, 1]) = .ok () state ∧
      Offers header region (window [1, 1] (by decide)) tags (toLex (1, n)) state := by
  obtain ⟨point⟩ := mapped_at code (words 0 [1, 1]) [(6, 4096), (13, 1)] (words_distinct code 0 (by decide)) (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls code (words 0 [1, 1]) [(6, 4096), (13, 1)]
  have ascends : tags.Pairwise (· < ·) := by decide
  have drain : (ofSorted tags (ascends.imp le_of_lt)).drain .all = tags :=
    (drain_of_standsFor ascends (standsFor_all tags)).trans List.drop_zero
  obtain ⟨state, ran, _, reached⟩ := loop_drains_labels (n := n) other extra vector header region
    (window [1, 1] (by decide)) point controls loop_placed (apart code (by decide +kernel)) outside ascends (by decide)
    (machine_stands (standsFor_all tags) (by decide) (by decide))
    (by rw [drain]; exact le_of_lt inside)
  rw [drain, ite_eq_left (show n < tags.length from inside)] at ran
  have entry : tags[n]? = some (toLex (1, n)) := by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
  rw [drain, entry] at reached
  exact ⟨state, ran, reached.1⟩

private theorem tagged_holds {n : ℕ} {state : Native}
    (offered : Offers header region (window [1, 1] (by decide)) tags (toLex (1, n)) state) : Holds state 10 1 := by
  obtain ⟨pos, inside, _, word, _⟩ := offered
  refine ⟨_, word, ?_⟩
  have ones : ∀ i : Fin 2, ([1, 1] : List Word)[i] = 1 := by decide
  have bound : pos < 2 := by simpa [window_count] using inside
  simp only [window_entries, List.getElem_toArray]
  exact congrArg BitVec.toNat (ones ⟨pos, bound⟩)

/-- Negative: on `[1, 1]` the loop offers 1 after 10 and again after 21 instructions, and no
seeker of numbers drains like that. -/
theorem offers_one_twice (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    (∃ state, (fetches 10).run (machine code 0 [1, 1]) = .ok () state ∧ Holds state 10 1) ∧
    (∃ state, (fetches 21).run (machine code 0 [1, 1]) = .ok () state ∧ Holds state 10 1) ∧
    ¬ ∃ (S : Seeker ℕ) (b : Bound ℕ), S.drain b = ordinals (window [1, 1] (by decide)) := by
  obtain ⟨first, ran, offered⟩ := tagged_run other extra vector (n := 0) (by decide)
  obtain ⟨second, ran', offered'⟩ := tagged_run other extra vector (n := 1) (by decide)
  refine ⟨⟨first, ran, tagged_holds offered⟩, ⟨second, ran', tagged_holds offered'⟩, ?_⟩
  rw [window_ordinals]
  exact Controls.repeated_entry.2.2

/-- Negative: after the first answer `r10` holds an entry that fits both labels, so `r10`
alone does not tell which one was offered. With the header only the first fits. -/
theorem register_is_ambiguous (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 10).run (machine code 0 [1, 1]) = .ok () state ∧
      (∀ k ∈ tags, ∃ i : ℕ, tags[i]? = some k ∧ lookup state 10 = ([1, 1] : List Word)[i]?) ∧
      ∀ k, Offers header region (window [1, 1] (by decide)) tags k state ↔ k = toLex (1, 0) := by
  obtain ⟨state, ran, offered⟩ := tagged_run other extra vector (n := 0) (by decide)
  obtain ⟨word, held, one⟩ := tagged_holds offered
  obtain rfl : word = 1 := BitVec.eq_of_toNat_eq one
  refine ⟨state, ran, fun k member => ?_, fun k => ⟨fun other => other.unique offered, fun same => same ▸ offered⟩⟩
  rcases (show k = toLex (1, 0) ∨ k = toLex (1, 1) by simpa [tags, occurrences] using member) with rfl | rfl
  · exact ⟨0, by decide, held⟩
  · exact ⟨1, by decide, held⟩

/-! ## A loop without a way out -/

/-- The loop's bytes with the exit for the end of the window at the jump back. -/
def stuck : Array (BitVec 8) := ((emitLoop 0 54).map (BitVec.ofNat 8)).toArray

/-- Negative: these bytes satisfy what `NativePostingCursor.fetched` asks of the cursor's
bytes, but they are not a `LoopPlaced`, and on the empty window they never leave. -/
theorem stuck_never_leaves (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (rounds : ℕ) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    NativePostingCursor.Placed (.ofArray stuck) 0 54 ∧ ¬ LoopPlaced (.ofArray stuck) 0 54 ∧
      ∃ state, (fetches (6 * rounds)).run (machine stuck 0 []) = .ok () state ∧
        Nonempty (At (.ofArray stuck) state codeBase 0) := by
  have placed : NativePostingCursor.Placed (.ofArray stuck) 0 54 :=
    NativePostingCursor.placed_of_emitted _ 0 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨point⟩ := mapped_at stuck (words 0 []) [(6, 4096), (13, 1)] (words_distinct stuck 0 (by decide)) (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls stuck (words 0 []) [(6, 4096), (13, 1)]
  obtain ⟨state, ran, _, back⟩ := Controls.overlapping_exit_never_leaves other extra vector header region
    (window [] (by decide)) point controls placed (by decide +kernel) (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl)
    (words_ready stuck _ 0 [] (by decide) le_rfl) (apart stuck (by decide +kernel)) outside rounds
  exact ⟨placed, fun loop => loop.apart rfl, state, ran, back⟩

end Mettapedia.Machines.TIsa.Cursors.Examples
