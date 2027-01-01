module

public import Mettapedia.Machines.TIsa.Cursors.PostingSearch
public import Mettapedia.Machines.TIsa.Cursors.PostingSeekerExamples

/-!
# Searches on small windows

The 139 bytes of a search are placed at address 32768 and run on windows of two and three
entries, with the key in `r9`. The memory is that of `PostingSeekerExamples`.

* `finds_next`: on `[3, 5, 9]` the search at `ge 4` offers 5, at `gt 5` it offers 9, at
  `all` it offers 3, and at `gt 9` it leaves without an answer. The position word is 3 at
  the start of each run, the end of the window: the search does not depend on it. The runs
  take 39, 39, 38 and 35 instructions; the bound of `searchCost_le` is 40.
* `resumes_after_three`: a reader that has kept nothing but the answer 3 is offered 5 and 9.
* `changed_window_is_searched`: the reader had read 5 from `[3, 5, 9]` and the window is now
  `[3, 4, 5]`. The search at `gt 5` reports the end. Going on from the kept position would
  offer 5 again (`changed_window_repeats`).

Negative examples:

* `unsorted_window_is_missed`: on `[2, 1]` the search at `ge 2` reports the end, although 2
  is in the window. So `fetched_search` needs the order of the entries. A window of one
  entry has none to break (`ascends_of_short`).
* `reentered_never_leaves`: a drain whose place for the end is its own entry. On the empty
  window it is there after every 11 instructions, and never leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.Examples

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86FuelPrefix (fetches)
open StoreInstructions
open StoreInstructions.ChoiceCutMemory.Examples (mapped)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-- The search's bytes, the place behind them, and the place for no answer. -/
def searchBytes (condition : Comparison) : Array (BitVec 8) :=
  ((emitSearch condition 0 140 ++ [0x90, 0x90]).map (BitVec.ofNat 8)).toArray

theorem search_bytes : emitSearch .lessUnsigned 0 140 =
    [0x40, 0xb9, 0, 0, 0, 0, 0x4c, 0x8b, 0x86, 8, 0, 0, 0, 0x48, 0x8b, 0x96, 16, 0, 0, 0,
     0x4c, 0x39, 0xc1, 0x0f, 0x83, 0x31, 0, 0, 0,
     0x48, 0x89, 0xc8, 0x4c, 0x01, 0xc0, 0x48, 0xc1, 0xe8, 1, 0x4c, 0x8d, 0x14, 0xc2, 0x4d, 0x8b, 0x9a, 0, 0, 0, 0,
     0x4d, 0x39, 0xcb, 0x0f, 0x83, 0x0b, 0, 0, 0,
     0x48, 0x89, 0xc1, 0x4c, 0x01, 0xe9, 0xe9, 0xce, 0xff, 0xff, 0xff,
     0x49, 0x89, 0xc0, 0xe9, 0xc6, 0xff, 0xff, 0xff,
     0x48, 0x89, 0x8e, 0, 0, 0, 0] ++ NativePostingCursor.emit 85 140 := by
  decide +kernel

theorem search_placed (condition : Comparison) : SearchPlaced (.ofArray (searchBytes condition)) condition 0 140 := by
  cases condition <;>
    exact searchPlaced_of_emitted _ _ 0 140 (by decide +kernel) (by decide +kernel) (.inr (by decide)) (by decide +kernel)
      (by decide +kernel)

/-- The machine at the first of the bytes, with the key in `r9`. -/
def searching (bytes : Array (BitVec 8)) (key : Word) (pos : ℕ) (entries : List Word) : Native :=
  mapped bytes (words pos entries) [(6, 4096), (13, 1), (9, key)]

/-- `fetched_search` on a small window, with the answer read off the list of its entries. -/
theorem searches (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {condition : Comparison} {key : Word} {b : Bound ℕ} (tests : Tests condition key b) {pos : ℕ} {entries : List Word}
    (small : entries.length ≤ 3) (within : pos ≤ entries.length)
    (ascends : (entries.map BitVec.toNat).Pairwise (· < ·)) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (searchCost (window entries small) b)).run (searching (searchBytes condition) key pos entries) =
        .ok () state ∧
      match (entries.map BitVec.toNat).find? fun k => decide (b.admits k) with
      | some k => Holds state 10 k ∧ Nonempty (At (.ofArray (searchBytes condition)) state codeBase 139)
      | none => Nonempty (At (.ofArray (searchBytes condition)) state codeBase 140) := by
  have short : (searchBytes condition).size = 141 := by cases condition <;> rfl
  obtain ⟨point⟩ := mapped_at (searchBytes condition) (words pos entries) [(6, 4096), (13, 1), (9, key)]
    (words_distinct _ pos small) (by rw [short]; decide)
  obtain ⟨controls⟩ := mapped_controls (searchBytes condition) (words pos entries) [(6, 4096), (13, 1), (9, key)]
  have listed := window_ordinals entries small
  have ascending : (ordinals (window entries small)).Pairwise (· < ·) := listed ▸ ascends
  obtain ⟨_, state, ran, _, reached⟩ := fetched_search other extra vector header region (window entries small) point controls
    (search_placed condition) (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl)
    (installed_of_ready (words_ready _ _ pos entries small within)) (apart _ (by rw [short]; decide)) outside
    ascending tests
  refine ⟨state, ran, ?_⟩
  rw [← listed]
  change match (ordinals (window entries small)).find? (fun k => decide (b.admits k)) with
    | some k => _
    | none => _
  unfold postings ofSorted at reached
  dsimp only at reached
  cases answer : (ordinals (window entries small)).find? (fun k => decide (b.admits k)) with
  | none => rw [answer] at reached; exact reached.2
  | some k => rw [answer] at reached; exact ⟨reached.1, reached.2.2⟩

/-- Positive: four bounds on `[3, 5, 9]`, each from a header that stands at the end. -/
theorem finds_next (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    (∃ state, (fetches 39).run (searching (searchBytes .lessUnsigned) 4 3 [3, 5, 9]) = .ok () state ∧ Holds state 10 5) ∧
    (∃ state, (fetches 39).run (searching (searchBytes .lessEqualUnsigned) 5 3 [3, 5, 9]) = .ok () state ∧
      Holds state 10 9) ∧
    (∃ state, (fetches 38).run (searching (searchBytes .lessUnsigned) 0 3 [3, 5, 9]) = .ok () state ∧ Holds state 10 3) ∧
    ∃ state, (fetches 35).run (searching (searchBytes .lessEqualUnsigned) 9 3 [3, 5, 9]) = .ok () state ∧
      Nonempty (At (.ofArray (searchBytes .lessEqualUnsigned)) state codeBase 140) := by
  obtain ⟨four, ran, held, _⟩ := searches other extra vector (b := .ge 4) (tests_ge 4) (pos := 3) (entries := [3, 5, 9])
    (by decide) (by decide) (by decide)
  obtain ⟨five, ran', held', _⟩ := searches other extra vector (b := .gt 5) (tests_gt 5) (pos := 3) (entries := [3, 5, 9])
    (by decide) (by decide) (by decide)
  obtain ⟨all, ran'', held'', _⟩ := searches other extra vector tests_all (pos := 3) (entries := [3, 5, 9])
    (by decide) (by decide) (by decide)
  obtain ⟨last, done, left⟩ := searches other extra vector (b := .gt 9) (tests_gt 9) (pos := 3) (entries := [3, 5, 9])
    (by decide) (by decide) (by decide)
  rw [show searchCost (window [3, 5, 9] (by decide)) (.ge 4) = 39 by decide +kernel] at ran
  rw [show searchCost (window [3, 5, 9] (by decide)) (.gt 5) = 39 by decide +kernel] at ran'
  rw [show searchCost (window [3, 5, 9] (by decide)) .all = 38 by decide +kernel] at ran''
  rw [show searchCost (window [3, 5, 9] (by decide)) (.gt 9) = 35 by decide +kernel] at done
  exact ⟨⟨four, ran, held⟩, ⟨five, ran', held'⟩, ⟨all, ran'', held''⟩, last, done, left⟩

/-- Positive: the reader had read 5 from `[3, 5, 9]`, its header says 2, and the window has
become `[3, 4, 5]`. The search from the key finds that nothing is left. -/
theorem changed_window_is_searched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 35).run (searching (searchBytes .lessEqualUnsigned) 5 2 [3, 4, 5]) = .ok () state ∧
      Nonempty (At (.ofArray (searchBytes .lessEqualUnsigned)) state codeBase 140) := by
  obtain ⟨last, done, left⟩ := searches other extra vector (b := .gt 5) (tests_gt 5) (pos := 2) (entries := [3, 4, 5])
    (by decide) (by decide) (by decide)
  rw [show searchCost (window [3, 4, 5] (by decide)) (.gt 5) = 35 by decide +kernel] at done
  exact ⟨last, done, left⟩

/-- Negative: on `[2, 1]` the search at `ge 2` leaves without an answer after 23
instructions, although the window holds 2. -/
theorem unsorted_window_is_missed (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    2 ∈ ordinals (window [2, 1] (by decide)) ∧
      ∃ state, (fetches 23).run (searching (searchBytes .lessUnsigned) 2 0 [2, 1]) = .ok () state ∧
        Nonempty (At (.ofArray (searchBytes .lessUnsigned)) state codeBase 140) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  refine ⟨by rw [window_ordinals]; decide, ?_⟩
  obtain ⟨point⟩ := mapped_at (searchBytes .lessUnsigned) (words 0 [2, 1]) [(6, 4096), (13, 1), (9, 2)]
    (words_distinct _ 0 (by decide)) (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls (searchBytes .lessUnsigned) (words 0 [2, 1]) [(6, 4096), (13, 1), (9, 2)]
  have away := apart (searchBytes .lessUnsigned) (by decide +kernel)
  obtain ⟨there, findRun, findFrame, ready, ⟨atStep⟩⟩ := fetched_find other extra vector header region
    (window [2, 1] (by decide)) point controls (search_placed .lessUnsigned).find (mapped_lookup _ _ _ rfl)
    (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl) (installed_of_ready (words_ready _ _ 0 [2, 1] (by decide)
      (by decide))) away outside (b := .ge 2) (tests_ge 2)
  rw [show boundary (window [2, 1] (by decide)) (.ge 2) = 2 by decide +kernel] at ready
  rw [show findCost (window [2, 1] (by decide)) (.ge 2) = 18 by decide +kernel] at findRun
  obtain ⟨last, stepRun, _, reached⟩ := NativePostingCursor.fetched (X86Shift.linkedHandlers other) extra vector header
    region (window [2, 1] (by decide)) atStep (controls.transport findFrame searchClobbers_data)
    (search_placed .lessUnsigned).step ((findFrame.lookup 6 (by decide)).trans (mapped_lookup _ _ _ rfl))
    ((findFrame.lookup 13 (by decide)).trans (mapped_lookup _ _ _ rfl)) ready away outside
  have done : ¬ 2 < (window [2, 1] (by decide)).count := by rw [window_count]; decide
  rw [NativePostingCursor.cost, ite_eq_right done] at stepRun
  unfold NativePostingCursor.Reached at reached
  rw [dite_eq_right done] at reached
  exact ⟨last, X86FuelPrefix.fetches_then 18 5 _ there last findRun stepRun, reached.2.2⟩

/-! ## Going on from the last answer -/

/-- The bytes that go on behind the key in `r9`, and behind them the place where they leave. -/
def drainBytes : Array (BitVec 8) := ((emitDrain .lessEqualUnsigned 0 144 ++ [0x90]).map (BitVec.ofNat 8)).toArray

theorem drain_placed : DrainPlaced (.ofArray drainBytes) .lessEqualUnsigned 0 144 :=
  drainPlaced_of_emitted _ _ 0 144 (by decide +kernel) (by decide +kernel) (.inr le_rfl) (by decide +kernel)
    (by decide +kernel)

/-- Positive: a reader of `[3, 5, 9]` that has kept only the answer 3 is offered 5 and 9.
Finding the position takes 29 instructions; then the loop goes on as before. -/
theorem resumes_after_three (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    (∃ state, (fetches 39).run (searching drainBytes 3 0 [3, 5, 9]) = .ok () state ∧ Holds state 10 5) ∧
    (∃ state, (fetches 50).run (searching drainBytes 3 0 [3, 5, 9]) = .ok () state ∧ Holds state 10 9) ∧
    ∃ state, (fetches 56).run (searching drainBytes 3 0 [3, 5, 9]) = .ok () state ∧
      Nonempty (At (.ofArray drainBytes) state codeBase 144) := by
  obtain ⟨point⟩ := mapped_at drainBytes (words 0 [3, 5, 9]) [(6, 4096), (13, 1), (9, 3)] (words_distinct _ 0 (by decide))
    (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls drainBytes (words 0 [3, 5, 9]) [(6, 4096), (13, 1), (9, 3)]
  have ascends : (ordinals (window [3, 5, 9] (by decide))).Pairwise (· < ·) := by rw [window_ordinals]; decide
  have split : (postings (window [3, 5, 9] (by decide)) ascends).drain .all = [] ++ 3 :: [5, 9] :=
    (postings_drain _ ascends (standsFor_all _)).trans (by rw [window_ordinals]; rfl)
  have run := fun n => resumes_from_answer (n := n) other extra vector header region (window [3, 5, 9] (by decide)) point
    controls drain_placed (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl)
    (installed_of_ready (words_ready _ _ 0 [3, 5, 9] (by decide) (by decide)))
    (apart _ (by decide +kernel)) outside ascends split ⟨3, mapped_lookup _ _ _ rfl, rfl⟩
  rw [show findCost (window [3, 5, 9] (by decide)) (.gt 3) = 29 by decide +kernel] at run
  obtain ⟨five, ran, _, held, _⟩ := run 0 (by decide)
  obtain ⟨nine, ran', _, held', _⟩ := run 1 (by decide)
  obtain ⟨last, done, _, left⟩ := run 2 (by decide)
  exact ⟨⟨five, ran, held⟩, ⟨nine, ran', held'⟩, last, done, left⟩

/-! ## A drain without a way out -/

/-- The drain's bytes with their own entry as the place where they leave. -/
def reentering : Array (BitVec 8) := ((emitDrain .lessUnsigned 0 0).map (BitVec.ofNat 8)).toArray

/-- Negative: the loop in these bytes has its exit outside of itself, but the drain is not a
`DrainPlaced`, and on the empty window it never leaves. -/
theorem reentered_never_leaves (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (rounds : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    LoopPlaced (.ofArray reentering) 85 0 ∧ ¬ DrainPlaced (.ofArray reentering) .lessUnsigned 0 0 ∧
      ∃ state, (fetches (11 * rounds)).run (searching reentering 0 0 []) = .ok () state ∧
        Nonempty (At (.ofArray reentering) state codeBase 0) := by
  have find : FindPlaced (.ofArray reentering) .lessUnsigned 0 :=
    findPlaced_of_emitted _ _ 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have loop : LoopPlaced (.ofArray reentering) 85 0 :=
    loopPlaced_of_emitted _ 85 0 (by decide +kernel) (by decide +kernel) (.inl (by decide)) (by decide +kernel)
      (by decide +kernel)
  obtain ⟨point⟩ := mapped_at reentering (words 0 []) [(6, 4096), (13, 1), (9, 0)] (words_distinct _ 0 (by decide))
    (by decide +kernel)
  obtain ⟨controls⟩ := mapped_controls reentering (words 0 []) [(6, 4096), (13, 1), (9, 0)]
  have empty : ordinals (window [] (by decide)) = [] := window_ordinals [] (by decide)
  have ascends : (ordinals (window [] (by decide))).Pairwise (· < ·) := empty ▸ .nil
  have nothing : (postings (window [] (by decide)) ascends).seek .all = none :=
    (seek_of_standsFor _ (standsFor_all _)).trans (by rw [empty]; rfl)
  obtain ⟨state, ran, back⟩ := Controls.exit_at_entry_never_leaves other extra vector header region (window [] (by decide))
    point controls find loop.step (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl) (mapped_lookup _ _ _ rfl)
    (installed_of_ready (words_ready _ _ 0 [] (by decide) le_rfl)) (apart _ (by decide +kernel)) outside ascends
    tests_all nothing rounds
  rw [show searchCost (window [] (by decide)) .all = 11 by decide +kernel] at ran
  refine ⟨loop, fun placed => ?_, state, ran, back⟩
  rcases placed.leaves with before | behind
  · exact absurd before (by decide)
  · exact absurd behind (by decide)

end Mettapedia.Machines.TIsa.Cursors.Examples
