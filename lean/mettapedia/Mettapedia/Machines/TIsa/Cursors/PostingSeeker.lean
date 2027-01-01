module

public import Mettapedia.Machines.TIsa.Cursors.SortedPositions
public import Mettapedia.Machines.TIsa.Cursors.SeekLoop
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor

/-!
# The posting cursor's bytes search a seeker

`NativePostingCursor.emit` is 54 bytes of x86 that step through an index window: one run
offers the entry at the position kept in the cursor's header and advances the position.
Here that run is one search of a `Seeker`, so the theorems about seekers hold of the
bytes.

* `postings`: a window whose ordinals strictly ascend is a seeker of its ordinals.
  `built_ascends`: the windows of an index built from a store are of this kind.
* `fetched_seek`: let the header's position stand for the bound `b`. One run offers in
  `r10` the least ordinal of the window that `b` admits, and the position then stands for
  `gt` of it; or it leaves by the other exit, exactly when the search answers nothing.
  It takes `NativePostingCursor.cost` instructions, 10 or 5, and writes no byte outside
  `NativePostingCursor.writes`, which is the position word or nothing.
* `loop_drains`: the bytes with a jump back to their start (59 bytes) offer the entries of
  `Seeker.drain` one after the other, entry `n` after `11 n + 10` instructions, and leave
  the loop after `11 m + 5` when there are `m` entries.
* `loop_reads_iff`: the converse. At the end of search number `n` control is at the exit
  for answers with `k` in `r10` exactly when `k` is entry `n` of the drain.
* `loop_resumes`: entered with the header's position standing for `gt x`, where `x` is any
  ordinal that a drain has offered, the loop offers exactly the rest of that drain.

**What this does not say.** The run reads the entry at the position that is in the header.
It answers a search at `b` only because that position already stands for `b`; to bring the
header to a bound that the caller chooses, such as "from the key `k` on", is a search that
these bytes do not make and whose cost is not counted here. And the window is one window:
the same postings in the same order for the whole drain, also across an interruption. If
it changes, a kept position means something else (`Controls.changed_list`).

**Windows that do not strictly ascend.** `fetched_label`, `postingCode_searches` and
`loop_drains_labels` take the keys from a list of labels, one for each position, and ask
only that the labels strictly ascend. Every window is therefore a seeker of its positions
(`List.range`), and a window that ascends weakly, with repeated ordinals, is a seeker of
the pairs (ordinal, position) (`occurrences`). It is a seeker of the ordinals themselves
only if they strictly ascend: `ordinals_drain_iff`. The bytes are the same in all cases.
What the caller may take as the answer is not: with repeated ordinals `r10` alone does not
tell which label was offered, and the answer is `r10` together with the header (`Offers`).

`postingCode_searches` allows any code between two runs, through `SeekCode.drains`,
`SeekCode.reads_iff` and `SeekCode.resumes`; `Stands.kept` says what that code must leave
alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart footprint)
open X86PlacedScalar (Code Jump jumpDelta)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches)
open StoreInstructions
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header Ready Placed positionBytes)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

variable {index : PackedIndex.Layout} {bucket capacity : ℕ}

/-- The register holds the number `k`. -/
def Holds (state : Native) (register : Fin 16) (k : ℕ) : Prop :=
  ∃ word, lookup state register = some word ∧ word.toNat = k

theorem Holds.unique {state : Native} {register : Fin 16} {k l : ℕ}
    (first : Holds state register k) (second : Holds state register l) : k = l := by
  obtain ⟨_, here, rfl⟩ := first
  obtain ⟨_, there, rfl⟩ := second
  exact congrArg BitVec.toNat (Option.some.inj (here.symm.trans there))

/-- A word in memory is determined by its eight bytes. -/
theorem reads_unique {state : Native} {cell : BitVec 48} {v w : Word}
    (first : X86PlacedMemory.Reads state cell v) (second : X86PlacedMemory.Reads state cell w) : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have same := Option.some.inj ((first (i / 8) (by omega)).symm.trans (second (i / 8) (by omega)))
  have bit := congrArg (fun byte => byte.getLsbD (i % 8)) same
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt, Nat.div_add_mod] using bit

/-! ## The window as a seeker -/

/-- The ordinals of a window, in the window's order. -/
def ordinals (window : Window index bucket) : List ℕ := window.entries.toList.map BitVec.toNat

/-- They are the posting list that the directory gives for the window's key. -/
theorem ordinals_denoted (window : Window index bucket) :
    PackedIndex.get? index bucket = some (ordinals window) := window.key_read

@[simp] theorem ordinals_length (window : Window index bucket) : (ordinals window).length = window.count := by
  rw [ordinals, List.length_map, Array.length_toList, window.length]

theorem ordinals_getElem (window : Window index bucket) {i : ℕ} (inside : i < window.count) :
    (ordinals window)[i]'((ordinals_length window).symm ▸ inside) =
      (window.entries[i]'(window.length.symm ▸ inside)).toNat := by
  simp [ordinals]

/-- **A window whose ordinals strictly ascend is a seeker** whose keys are its ordinals. -/
def postings (window : Window index bucket) (ascends : (ordinals window).Pairwise (· < ·)) : Seeker ℕ :=
  ofSorted (ordinals window) (ascends.imp le_of_lt)

@[simp] theorem postings_keys (window : Window index bucket) (ascends : (ordinals window).Pairwise (· < ·)) :
    (postings window ascends).keys = (ordinals window).toFinset := rfl

/-- Reading a window from its front is a drain of some seeker of numbers only if its
ordinals strictly ascend. -/
theorem ordinals_drain_iff (window : Window index bucket) :
    (∃ (S : Seeker ℕ) (b : Bound ℕ), S.drain b = ordinals window) ↔ (ordinals window).Pairwise (· < ·) :=
  drains_iff_ascends (ordinals window)

/-- **The windows of an index that is built from a store strictly ascend**, because the
positions of a key are collected in the order of the store. So they are all seekers of
their ordinals. -/
theorem built_ascends {V : Type*} {n : ℕ} (classify : V → Fin n) (store : Derivation.Store V)
    (built : PackedIndex.pack (PackedIndex.fromKeys classify store) = some index) (window : Window index bucket) :
    (ordinals window).Pairwise (· < ·) := by
  have listed : (PackedIndex.fromKeys classify store)[bucket]? = some (ordinals window) :=
    (PackedIndex.get_exact built bucket).symm.trans (ordinals_denoted window)
  simp only [PackedIndex.fromKeys, List.getElem?_map, Derivation.OccurrencePostings.bucket_group,
    Option.map_eq_some_iff] at listed
  obtain ⟨_, _, same⟩ := listed
  have positions : (store.occurrences.zipIdx.map Prod.snd).Pairwise (· < ·) := by
    rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  exact same ▸ positions.sublist (List.filter_sublist.map _)

/-- The drain from the bound that a position stands for is the rest of the window. -/
theorem postings_drain (window : Window index bucket) (ascends : (ordinals window).Pairwise (· < ·))
    {pos : ℕ} {b : Bound ℕ} (stands : StandsFor (ordinals window) pos b) :
    (postings window ascends).drain b = (ordinals window).drop pos :=
  drain_of_standsFor ascends stands

/-- The same for a loop that is stated by the entries it visits, as
`NativePostingEnumeration.fetched` is: the entries from the position on are the drain. -/
theorem entries_drain (window : Window index bucket) (ascends : (ordinals window).Pairwise (· < ·))
    {pos : ℕ} {b : Bound ℕ} (stands : StandsFor (ordinals window) pos b) :
    (window.entries.toList.drop pos).map BitVec.toNat = (postings window ascends).drain b := by
  rw [postings_drain window ascends stands, ordinals, List.map_drop]

/-! ## One run of the bytes is one search -/

section OneRun

variable {K : Type*} [LinearOrder K]

/-- A run costs 10 instructions if the bound admits a label and 5 if it admits none. -/
theorem cost_of_standsFor (window : Window index bucket) {labels : List K} (covers : labels.length = window.count)
    {pos : ℕ} {b : Bound K} (stands : StandsFor labels pos b) :
    NativePostingCursor.cost window pos = if ∃ k ∈ labels, b.admits k then 10 else 5 := by
  have answered : (∃ k ∈ labels, b.admits k) ↔ pos < window.count := by
    constructor
    · rintro ⟨k, member, admitted⟩
      obtain ⟨i, within, rfl⟩ := List.getElem_of_mem member
      exact covers ▸ ((stands i within).mp admitted).trans_lt within
    · intro inside
      have within : pos < labels.length := covers.symm ▸ inside
      exact ⟨labels[pos], List.getElem_mem within, (stands pos within).mpr le_rfl⟩
  simp only [answered, NativePostingCursor.cost]

/-- **One run of the cursor's bytes is one search**, for any labels of the window's
positions that strictly ascend. The position in the header stands for the bound `b` among
the labels. The search answers the label of that position; the run offers the position's
entry in `r10`, and the next position stands for `gt` of the label. If the search answers
nothing the position is the end of the window, and the run leaves at `finished` with the
header unchanged. -/
theorem fetched_label (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished pos : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before) (code : Placed image start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    {labels : List K} (ascends : labels.Pairwise (· < ·)) (covers : labels.length = window.count)
    {b : Bound K} (stands : StandsFor labels pos b) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (NativePostingCursor.cost window pos)).run before = .ok () after ∧
      Frame NativePostingCursor.clobbers (NativePostingCursor.writes header window pos) before after ∧
      match (ofSorted labels (ascends.imp le_of_lt)).seek b with
      | some k => ∃ inside : pos < window.count, labels[pos]'(covers.symm ▸ inside) = k ∧
          lookup after 10 = some (window.entries[pos]'(window.length.symm ▸ inside)) ∧
          StandsFor labels (pos + 1) (.gt k) ∧ Ready header region window (pos + 1) after ∧
          Nonempty (At image after base (start + 54))
      | none => pos = window.count ∧ Ready header region window pos after ∧
          Nonempty (At image after base finished) := by
  obtain ⟨after, ran, frame, reached⟩ := NativePostingCursor.fetched other extra vector header region window
    point controls code cursor one ready safe outside
  refine ⟨after, ran, frame, ?_⟩
  rw [seek_of_standsFor (ascends.imp le_of_lt) stands]
  unfold NativePostingCursor.Reached at reached
  by_cases inside : pos < window.count
  · rw [dite_eq_left inside] at reached
    have within : pos < labels.length := covers.symm ▸ inside
    rw [List.getElem?_eq_getElem within]
    exact ⟨inside, rfl, reached.1, StandsFor.next ascends within, reached.2⟩
  · rw [dite_eq_right inside] at reached
    rw [List.getElem?_eq_none (by omega)]
    exact reached

/-- **One run of the cursor's bytes is one search of the window's seeker.** Let the ordinals
strictly ascend and let the header's position stand for the bound `b`. After
`NativePostingCursor.cost` instructions, 10 or 5, either `r10` holds the least ordinal that
`b` admits, the position stands for `gt` of it and control is behind the bytes; or no
ordinal is admitted, the header is as it was and control is at `finished`. Only the
registers `clobbers` and the bytes `writes` may differ. The bound is not an input of the
run: it is what the position in the header means. The caller can tell the two outcomes
apart if `finished` is not the place behind the bytes. -/
theorem fetched_seek (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished pos : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before) (code : Placed image start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (stands : StandsFor (ordinals window) pos b) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (NativePostingCursor.cost window pos)).run before = .ok () after ∧
      Frame NativePostingCursor.clobbers (NativePostingCursor.writes header window pos) before after ∧
      match (postings window ascends).seek b with
      | some k => Holds after 10 k ∧ StandsFor (ordinals window) (pos + 1) (.gt k) ∧
          Ready header region window (pos + 1) after ∧ Nonempty (At image after base (start + 54))
      | none => Ready header region window pos after ∧ Nonempty (At image after base finished) := by
  obtain ⟨after, ran, frame, reached⟩ := fetched_label other extra vector header region window point controls code
    cursor one ready safe outside ascends (ordinals_length window) stands
  refine ⟨after, ran, frame, ?_⟩
  unfold postings
  cases answer : (ofSorted (ordinals window) (ascends.imp le_of_lt)).seek b with
  | none => rw [answer] at reached; exact reached.2
  | some k =>
    rw [answer] at reached
    obtain ⟨inside, same, offered, next, moved, atFound⟩ := reached
    exact ⟨⟨_, offered, (ordinals_getElem window inside).symm.trans same⟩, next, moved, atFound⟩

end OneRun

/-! ## The cursor as search code -/

section Code

variable {K : Type*}

/-- The reader in the machine, at the bound `b`: the position word of the header stands for
`b` among the labels. The other two words of the header and the two registers are the same
for every bound. -/
structure Stands [LinearOrder K] (header : Header) (region : Region capacity) (window : Window index bucket)
    (labels : List K) (b : Bound K) (state : Native) : Prop where
  cursor : lookup state 6 = some header.pointer
  one : lookup state 13 = some 1
  position : ∃ pos, StandsFor labels pos b ∧ Ready header region window pos state

/-- The answer `k` as the caller finds it: the header's position is just behind the position
that `k` labels, and `r10` holds the window's entry there. The header belongs to the answer
because equal entries at two positions have different labels. -/
def Offers (header : Header) (region : Region capacity) (window : Window index bucket) (labels : List K)
    (k : K) (state : Native) : Prop :=
  ∃ pos, ∃ inside : pos < window.count, labels[pos]? = some k ∧
    lookup state 10 = some (window.entries[pos]'(window.length.symm ▸ inside)) ∧
    Ready header region window (pos + 1) state

/-- No state offers two labels, because the header's position word is one number. -/
theorem Offers.unique {header : Header} {region : Region capacity} {window : Window index bucket} {labels : List K}
    {k l : K} {state : Native} (first : Offers header region window labels k state)
    (second : Offers header region window labels l state) : k = l := by
  obtain ⟨p, pInside, pLabel, _, pReady⟩ := first
  obtain ⟨q, qInside, qLabel, _, qReady⟩ := second
  have same := congrArg BitVec.toNat (reads_unique pReady.position qReady.position)
  have small : window.count < 2 ^ 64 := window.countWord.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same
  obtain rfl : p = q := by omega
  exact Option.some.inj (pLabel.symm.trans qLabel)

/-- When the ordinals are the labels, the offered key itself is in `r10`. -/
theorem Offers.holds {header : Header} {region : Region capacity} {window : Window index bucket} {k : ℕ}
    {state : Native} (offered : Offers header region window (ordinals window) k state) : Holds state 10 k := by
  obtain ⟨pos, inside, label, word, _⟩ := offered
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp label
  exact ⟨_, word, (ordinals_getElem window inside).symm.trans same⟩

variable [LinearOrder K]

/-- **What the code between two runs must leave alone**: `rsi`, `r13`, the three words of the
header and the postings. Then the reader stays where it stands. -/
theorem Stands.kept {header : Header} {region : Region capacity} {window : Window index bucket}
    {labels : List K} {b : Bound K} {before after : Native} {registers : Finset Register} {bytes : Finset ℕ}
    (stands : Stands header region window labels b before) (frame : Frame registers bytes before after)
    (rsi : key 6 ∉ registers) (r13 : key 13 ∉ registers)
    (fields : ∀ i : Fin 3, Disjoint (footprint (header.cell i).address) bytes)
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) bytes) :
    Stands header region window labels b after := by
  obtain ⟨cursor, one, pos, means, ready⟩ := stands
  exact ⟨(frame.lookup 6 rsi).trans cursor, (frame.lookup 13 r13).trans one, pos, means, ready.kept frame fields outside⟩

/-- The posting cursor's bytes at `start`, as search code over the labels. -/
noncomputable def postingCode (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (image : NativeImage.View) (base : BitVec 48) (start finished : ℕ)
    (header : Header) (region : Region capacity) (window : Window index bucket) (labels : List K) : SeekCode K where
  opcodes := NativePostingCursor.handlers other extra
  vectors := vector
  image := image
  base := base
  entry := start
  found := start + 54
  ended := finished
  stands := Stands header region window labels
  offers := Offers header region window labels
  cost b := if ∃ k ∈ labels, b.admits k then 10 else 5
  registers := NativePostingCursor.clobbers
  bytes := positionBytes header

/-- What a run costs, read off the search. -/
theorem postingCode_cost (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (image : NativeImage.View) (base : BitVec 48) (start finished : ℕ)
    (header : Header) (region : Region capacity) (window : Window index bucket)
    {labels : List K} (ascends : labels.Pairwise (· ≤ ·)) (b : Bound K) :
    (postingCode other extra vector image base start finished header region window labels).cost b =
      if ((ofSorted labels ascends).seek b).isSome then 10 else 5 := by
  have answered := (ofSorted labels ascends).seek_isSome_iff b
  simp only [ofSorted_keys, List.mem_toFinset] at answered
  change (if ∃ k ∈ labels, b.admits k then 10 else 5) = _
  simp only [answered]

/-- **The posting cursor's bytes search the seeker of the labels.** -/
theorem postingCode_searches (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (code : Placed image start finished) (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    {labels : List K} (ascends : labels.Pairwise (· < ·)) (covers : labels.length = window.count) :
    (postingCode other extra vector image base start finished header region window labels).Searches
      (ofSorted labels (ascends.imp le_of_lt)) := by
  rintro b before ⟨⟨point⟩, ⟨controls⟩⟩ ⟨cursor, one, pos, means, ready⟩
  obtain ⟨after, ran, frame, reached⟩ := fetched_label other extra vector header region window point controls code
    cursor one ready safe outside ascends covers means
  have price : (postingCode other extra vector image base start finished header region window labels).cost b =
      NativePostingCursor.cost window pos := (cost_of_standsFor window covers means).symm
  have known : Nonempty (Controls after) := ⟨controls.transport frame NativePostingCursor.clobbers_data⟩
  have rsi := (frame.lookup 6 (by decide)).trans cursor
  have r13 := (frame.lookup 13 (by decide)).trans one
  refine ⟨after, ⟨?_, frame.mono (Finset.Subset.refl _) ?_⟩, ?_⟩
  · rw [price]
    exact ran
  · unfold NativePostingCursor.writes
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  · cases answer : (ofSorted labels (ascends.imp le_of_lt)).seek b with
    | none =>
      rw [answer] at reached
      exact ⟨⟨b, answer, rsi, r13, pos, means, reached.2.1⟩, reached.2.2, known⟩
    | some k =>
      rw [answer] at reached
      obtain ⟨inside, same, offered, next, moved, atFound⟩ := reached
      exact ⟨⟨pos, inside, same ▸ List.getElem?_eq_getElem _, offered, moved⟩,
        ⟨rsi, r13, pos + 1, next, moved⟩, atFound, known⟩

/-- The caller can read the outcome if the two exits are different places. -/
theorem postingCode_legible (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} (base : BitVec 48) {start finished : ℕ}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (code : Placed image start finished) (apart : finished ≠ start + 54) (labels : List K) :
    (postingCode other extra vector image base start finished header region window labels).Legible where
  foundInside := code.extent
  endedInside := code.bound.2.1
  apart := apart.symm
  single _ _ _ := Offers.unique

end Code

/-! ## The loop -/

/-- The cursor's bytes with a jump back to their start: a program that reads a window to
its end and hands each entry over at the jump. -/
def emitLoop (start finished : ℕ) : List ℕ :=
  NativePostingCursor.emit start finished ++ X86UnconditionalJump.Block.code (jumpDelta (start + 54) start)

theorem emitLoop_size (start finished : ℕ) : (emitLoop start finished).length = 59 := rfl

/-- The loop's bytes in an image, with the place where it leaves outside of them. If
`finished` were the place behind the cursor's bytes, the loop would run from its end into
the jump back and never leave: `Controls.overlapping_exit_never_leaves`. -/
structure LoopPlaced (image : NativeImage.View) (start finished : ℕ) : Prop where
  step : Placed image start finished
  back : Jump image (start + 54) start
  leaves : finished < start ∨ start + 59 ≤ finished

theorem LoopPlaced.apart {image : NativeImage.View} {start finished : ℕ} (code : LoopPlaced image start finished) :
    finished ≠ start + 54 := by
  have := code.leaves
  omega

theorem loopPlaced_of_emitted (image : NativeImage.View) (start finished : ℕ) (extent : start + 59 ≤ image.size)
    (target : finished ≤ image.size) (leaves : finished < start ∨ start + 59 ≤ finished) (short : image.size < 2 ^ 31)
    (code : Code image start (emitLoop start finished)) : LoopPlaced image start finished := by
  obtain ⟨step, back⟩ := NativeWords.code_append (show Code image start (NativePostingCursor.emit start finished ++ _) from code)
  rw [NativePostingCursor.emit_size] at back
  refine ⟨NativePostingCursor.placed_of_emitted image start finished (by omega) target short step,
    ⟨by omega, by omega, ?_, back⟩, leaves⟩
  unfold jumpDelta
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  omega

section Loop

variable {K : Type*} [LinearOrder K]

/-- The jump back is a pause of one instruction. -/
theorem loop_returns (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (back : Jump image (start + 54) start) (labels : List K) :
    (postingCode other extra vector image base start finished header region window labels).Returns fun _ => 1 := by
  rintro k before ⟨⟨point⟩, ⟨controls⟩⟩ _ stands
  obtain ⟨after, ran, jumped, atStart⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase other) extra vector point back
  have frame := X86StateFrame.registerOnly jumped
  have narrow : ({.rip} : Finset Register) ⊆ NativePostingCursor.clobbers := by decide
  exact ⟨after, ⟨ran, frame.mono narrow (Finset.empty_subset _)⟩,
    stands.kept frame (by decide) (by decide) (by intro; simp) (by intro; simp),
    atStart, ⟨controls.transport frame (by decide)⟩⟩

/-- **The loop drains the seeker of the labels.** Let the reader stand at `b`. The loop's
search number `n`, counted from 0, ends after `11 n + 10` instructions; `r10` then holds
the window's entry at the position that entry `n` of `Seeker.drain b` labels, and the
reader stands at `gt` of that label. After the last of `m` entries the next search ends
after `11 m + 5` instructions at `finished`. On the way nothing changes but the cursor's
registers and the position word. -/
theorem loop_drains_labels (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before) (code : LoopPlaced image start finished)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    {labels : List K} (ascends : labels.Pairwise (· < ·)) (covers : labels.length = window.count) {b : Bound K}
    (stands : Stands header region window labels b before)
    {n : ℕ} (within : n ≤ ((ofSorted labels (ascends.imp le_of_lt)).drain b).length) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state,
      (fetches (11 * n + if n < ((ofSorted labels (ascends.imp le_of_lt)).drain b).length then 10 else 5)).run before =
        .ok () state ∧
      Frame NativePostingCursor.clobbers (positionBytes header) before state ∧
      match ((ofSorted labels (ascends.imp le_of_lt)).drain b)[n]? with
      | some k => Offers header region window labels k state ∧ Stands header region window labels (.gt k) state ∧
          Nonempty (At image state base (start + 54))
      | none => Nonempty (At image state base finished) := by
  obtain ⟨state, ⟨ran, frame⟩, reached⟩ := SeekCode.drains
    (postingCode_searches other extra vector header region window code.step safe outside ascends covers)
    (loop_returns other extra vector header region window code.back labels) ⟨⟨point⟩, ⟨controls⟩⟩ stands within
  rw [SeekCode.clock_uniform _ _ (postingCode_cost other extra vector image base start finished header region window
    (ascends.imp le_of_lt)) b within] at ran
  refine ⟨state, ran, frame, ?_⟩
  cases entry : ((ofSorted labels (ascends.imp le_of_lt)).drain b)[n]? with
  | none => rw [entry] at reached; exact reached.2.1
  | some k => rw [entry] at reached; exact ⟨reached.1, reached.2.1, reached.2.2.1⟩

end Loop

/-! ## The loop on the ordinals -/

/-- **The loop drains the window's seeker.** Let the reader stand at `b`. The loop's search
number `n`, counted from 0, ends after `11 n + 10` instructions with entry `n` of
`Seeker.drain b` in `r10` and the reader at `gt` of it. After the last of `m` entries the
next search ends after `11 m + 5` instructions at `finished`. On the way nothing changes
but the cursor's registers and the position word. -/
theorem loop_drains (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before) (code : LoopPlaced image start finished)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ}
    (stands : Stands header region window (ordinals window) b before)
    {n : ℕ} (within : n ≤ ((postings window ascends).drain b).length) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state,
      (fetches (11 * n + if n < ((postings window ascends).drain b).length then 10 else 5)).run before = .ok () state ∧
      Frame NativePostingCursor.clobbers (positionBytes header) before state ∧
      match ((postings window ascends).drain b)[n]? with
      | some k => Holds state 10 k ∧ Stands header region window (ordinals window) (.gt k) state ∧
          Nonempty (At image state base (start + 54))
      | none => Nonempty (At image state base finished) := by
  obtain ⟨state, ran, frame, reached⟩ := loop_drains_labels other extra vector header region window point controls code
    safe outside ascends (ordinals_length window) stands within
  refine ⟨state, ran, frame, ?_⟩
  unfold postings
  cases entry : ((ofSorted (ordinals window) (ascends.imp le_of_lt)).drain b)[n]? with
  | none => rw [entry] at reached; exact reached
  | some k => rw [entry] at reached; exact ⟨reached.1.holds, reached.2⟩

/-- **What the loop hands over is the drain and nothing else.** Take the machine at the end
of search number `n`. Control is at the exit for answers with `k` in `r10` exactly when `k`
is entry `n` of the drain. With `Seeker.mem_drain` and `Seeker.drain_pairwise` the keys
handed over are exactly the ordinals that `b` admits, each once and in ascending order. -/
theorem loop_reads_iff (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before state : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before) (code : LoopPlaced image start finished)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ}
    (stands : Stands header region window (ordinals window) b before)
    {n : ℕ} (within : n ≤ ((postings window ascends).drain b).length)
    (ran : letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
      letI : VectorOpcodeHandlers := vector
      (fetches (11 * n + if n < ((postings window ascends).drain b).length then 10 else 5)).run before = .ok () state)
    (k : ℕ) :
    Nonempty (At image state base (start + 54)) ∧ Holds state 10 k ↔ ((postings window ascends).drain b)[n]? = some k := by
  let : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨there, run, frame, reached⟩ := loop_drains other extra vector header region window point controls code safe
    outside ascends stands within
  obtain rfl := X86FuelPrefix.fetches_deterministic _ before state there ran run
  cases entry : ((postings window ascends).drain b)[n]? with
  | some l =>
    rw [entry] at reached
    constructor
    · exact fun ⟨_, held⟩ => congrArg some (reached.1.unique held)
    · rintro same
      cases same
      exact ⟨reached.2.2, reached.1⟩
  | none =>
    rw [entry] at reached
    refine ⟨fun ⟨atFound, _⟩ => ?_, fun impossible => (by cases impossible)⟩
    exact absurd (at_unique atFound reached code.step.extent code.step.bound.2.1) code.apart.symm

/-- **The loop resumes from the last ordinal alone.** Let a drain from `b` have begun with
`pre` and then `x`. From any state in which the header's position stands for `gt x`, the
loop offers the rest of that drain, and nothing twice. The state may be another machine's,
as long as the window in its memory is the same. -/
theorem loop_resumes (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before) (code : LoopPlaced image start finished)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} {pre post : List ℕ} {x : ℕ}
    (split : (postings window ascends).drain b = pre ++ x :: post)
    (stands : Stands header region window (ordinals window) (.gt x) before)
    {n : ℕ} (within : n ≤ post.length) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (11 * n + if n < post.length then 10 else 5)).run before = .ok () state ∧
      Frame NativePostingCursor.clobbers (positionBytes header) before state ∧
      match post[n]? with
      | some k => Holds state 10 k ∧ Stands header region window (ordinals window) (.gt k) state ∧
          Nonempty (At image state base (start + 54))
      | none => Nonempty (At image state base finished) := by
  have rest := (postings window ascends).drain_resume b pre post x split
  have run := loop_drains (n := n) other extra vector header region window point controls code safe outside ascends
    stands (rest.symm ▸ within)
  rwa [rest] at run

namespace Controls

/-- Negative: if the exit without an answer is the place of the jump back, the loop never
leaves. Once the window is read to its end, the machine is back at `start` after every 6
instructions, with the header as it was. -/
theorem overlapping_exit_never_leaves (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    (code : Placed image start (start + 54)) (back : Jump image (start + 54) start)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window window.count before) (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (rounds : ℕ) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (6 * rounds)).run before = .ok () after ∧
      Ready header region window window.count after ∧ Nonempty (At image after base start) := by
  let : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
  let : VectorOpcodeHandlers := vector
  induction rounds generalizing before with
  | zero => exact ⟨before, X86FuelPrefix.fetches_zero before, ready, ⟨point⟩⟩
  | succ rounds ih =>
    obtain ⟨last, ran, frame, reached⟩ := NativePostingCursor.fetched other extra vector header region window
      point controls code cursor one ready safe outside
    unfold NativePostingCursor.Reached at reached
    rw [dite_eq_right (lt_irrefl window.count)] at reached
    rw [NativePostingCursor.cost, ite_eq_right (lt_irrefl window.count)] at ran
    obtain ⟨_, kept, ⟨atJump⟩⟩ := reached
    obtain ⟨again, hopped, jumped, ⟨atStart⟩⟩ :=
      X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase other) extra vector atJump back
    have onward := X86StateFrame.registerOnly jumped
    obtain ⟨after, rest, finally_⟩ := ih atStart
      ((controls.transport frame NativePostingCursor.clobbers_data).transport onward (by decide))
      ((onward.lookup 6 (by decide)).trans ((frame.lookup 6 (by decide)).trans cursor))
      ((onward.lookup 13 (by decide)).trans ((frame.lookup 13 (by decide)).trans one))
      (kept.kept onward (by intro; simp) (by intro; simp))
    refine ⟨after, ?_, finally_⟩
    rw [show 6 * (rounds + 1) = 5 + 1 + 6 * rounds by ring]
    exact X86FuelPrefix.fetches_then _ _ before again after
      (X86FuelPrefix.fetches_then 5 1 before last again ran hopped) rest

end Controls

end Mettapedia.Machines.TIsa.Cursors
