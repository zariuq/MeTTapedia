module

public import Mettapedia.Machines.TIsa.Cursors.JoinInBytes
public import Mettapedia.Machines.TIsa.Cursors.MappedState

/-!
# Intersections of small windows

Two windows of one index, with their headers at 4096 and 4128 and the postings of both at
8192. The code is at 32768. The position words of the headers are arbitrary numbers `px` and
`py` in every example, because nothing depends on them.

* `hands_over_five_and_nine`: on `[3, 5, 9]` and `[4, 5, 9]` the loop hands over 5 after 168
  and 9 after 223 instructions, and leaves after 230. The first answer takes three changes of
  side: 3 is brought to the second window, 4 back to the first, 5 to the second.
* `goes_on_after_five`: a machine that is called at `gt 5`, with nothing kept but the 5, is
  handed 9.
* `windows_apart`: on `[1, 2, 3]` and `[7, 8, 9]` one call finds in 119 instructions and two
  changes of side that there is nothing.
* `join_costs_less`: on the 128 ordinals from 0 to 127 and `[5, 300]` the whole drain costs 398
  instructions, and the walk through the first window 1413. The two windows cut the ordinals
  into four blocks, and there are four changes of side.

Negative examples:

* `repeated_in_the_first`: on `[1, 1]` and `[1, 1, 1]` the loop hands over 1 twice. The
  intersection of the two sets has one key, so the first window has to ascend strictly for
  `intersection_drains`. The join of the two bags has six pairs, so the loop is not that
  either (`Controls.three_observations`).
* `exit_inside_never_leaves`: the windows of `windows_apart`, and the bytes with their second
  entry as the place for no answer. The machine is there again and again.
* `short_costs_more`: on the three entries of `windows_apart` a call costs more than the walk,
  although it changes sides only twice. So `callCost_lt_walk` needs the length.
* `interleaved_costs_more`: on `[1, 3, 5]` and `[2, 4, 6]` every key is brought to the other
  window.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.PairExamples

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

/-! ## The memory: two windows of one index -/

def headerX : Header := ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def headerY : Header := ⟨4128, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def region : Region 6 := ⟨8192, by decide, X86CanonicalSpan.area_low _ _ (by decide)⟩

/-- Two lists of at most three entries, so that the region holds both. -/
structure Small (xs ys : List Word) : Prop where
  first : xs.length ≤ 3
  second : ys.length ≤ 3

variable (xs ys : List Word) (small : Small xs ys)

/-- One index with two keys; the postings of the second stand behind those of the first. -/
def index : PackedIndex.Layout :=
  ⟨#[(0, BitVec.ofNat 64 xs.length), (BitVec.ofNat 64 xs.length, BitVec.ofNat 64 ys.length)], (xs ++ ys).toArray⟩

def windowX : Window (index xs ys) 0 :=
  ⟨0, BitVec.ofNat 64 xs.length, rfl, by
    have := small.first
    change 0 + (BitVec.ofNat 64 xs.length).toNat ≤ (xs ++ ys).toArray.size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.size_toArray, List.length_append]
    omega⟩

def windowY : Window (index xs ys) 1 :=
  ⟨BitVec.ofNat 64 xs.length, BitVec.ofNat 64 ys.length, rfl, by
    have := small.first
    have := small.second
    change (BitVec.ofNat 64 xs.length).toNat + (BitVec.ofNat 64 ys.length).toNat ≤ (xs ++ ys).toArray.size
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      List.size_toArray, List.length_append]⟩

theorem ordinalsX : ordinals (windowX xs ys small) = xs.map BitVec.toNat := by
  have := small.first
  have count : (windowX xs ys small).count = xs.length := by
    change (BitVec.ofNat 64 xs.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold ordinals NativePostingWindow.Window.entries
  rw [count, show (windowX xs ys small).offset = 0 from rfl, Nat.zero_add]
  simp [index, List.extract]

theorem ordinalsY : ordinals (windowY xs ys small) = ys.map BitVec.toNat := by
  have := small.first
  have := small.second
  have count : (windowY xs ys small).count = ys.length := by
    change (BitVec.ofNat 64 ys.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offset : (windowY xs ys small).offset = xs.length := by
    change (BitVec.ofNat 64 xs.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold ordinals NativePostingWindow.Window.entries
  rw [count, offset]
  simp [index, List.extract]

def x : Place := ⟨headerX, region, windowX xs ys small⟩
def y : Place := ⟨headerY, region, windowY xs ys small⟩

/-- The two headers with any position words, and the postings. -/
def words (px py : ℕ) : List (ℕ × Word) :=
  [(4096, BitVec.ofNat 64 px), (4104, BitVec.ofNat 64 xs.length), (4112, 8192),
    (4128, BitVec.ofNat 64 py), (4136, BitVec.ofNat 64 ys.length), (4144, 8192 + BitVec.ofNat 64 (8 * xs.length))] ++
    List.ofFn fun i : Fin (xs ++ ys).length => (8192 + 8 * i.val, (xs ++ ys)[i])

/-- The machine at the first of the bytes, with the key in `r9`. -/
def machine (bytes : Array (BitVec 8)) (key : Word) (px py : ℕ) : Native :=
  mapped bytes (words xs ys px py) [(3, 4096), (14, 4128), (13, 1), (9, key)]

private theorem headerX_places : ∀ (i : Fin 3) (j : Fin 8),
    X86WriteWords.physicalAddress (headerX.cell i).address j.val = 4096 + 8 * i.val + j.val := by
  decide +kernel

private theorem headerY_places : ∀ (i : Fin 3) (j : Fin 8),
    X86WriteWords.physicalAddress (headerY.cell i).address j.val = 4128 + 8 * i.val + j.val := by
  decide +kernel

private theorem region_places : ∀ (i : Fin 6) (j : Fin 8),
    X86WriteWords.physicalAddress ((region.wordCell i).cell 0).address j.val = 8192 + 8 * i.val + j.val := by
  decide +kernel

include small in
private theorem total : (xs ++ ys).length ≤ 6 := by
  have := small.first
  have := small.second
  rw [List.length_append]
  omega

include small in
/-- The words are in the two headers and in the six places for postings. -/
theorem words_where {px py : ℕ} {w : ℕ × Word} (member : w ∈ words xs ys px py) :
    4096 ≤ w.1 ∧ w.1 + 8 ≤ 4120 ∨ 4128 ≤ w.1 ∧ w.1 + 8 ≤ 4152 ∨ 8192 ≤ w.1 ∧ w.1 + 8 ≤ 8240 := by
  have few := total xs ys small
  rcases List.mem_append.mp member with front | posting
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
    rcases front with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp posting
    have := i.isLt
    dsimp only
    omega

theorem words_apart (px py : ℕ) :
    (words xs ys px py).Pairwise fun v w => v.1 + 8 ≤ w.1 ∨ w.1 + 8 ≤ v.1 := by
  refine List.pairwise_append.mpr ⟨by simp, List.pairwise_ofFn.mpr fun i j earlier => ?_, fun v front w posting => ?_⟩
  · have : i.val < j.val := earlier
    dsimp only
    omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp posting
    simp only [List.mem_cons, List.not_mem_nil, or_false] at front
    rcases front with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

include small in
theorem distinct (bytes : Array (BitVec 8)) (px py : ℕ) : Distinct bytes (words xs ys px py) :=
  distinct_of_words _ _ (fun w member => by have := words_where xs ys small member; omega) (words_apart xs ys px py)

section Installed

variable {bytes : Array (BitVec 8)} {data : List (ℕ × Word)} (registers : List (Fin 16 × Word)) {px py : ℕ}

include small in
private theorem resident (separate : Distinct bytes data) (listed : ∀ w ∈ words xs ys px py, w ∈ data) :
    NativePostingWindow.Resident region (index xs ys) (mapped bytes data registers) := by
  have few := total xs ys small
  refine ⟨⟨by simpa [index] using few, fun i => ?_⟩⟩
  have bound : i.val < (xs ++ ys).length := by simpa [index] using i.isLt
  refine mapped_reads bytes _ _ separate (listed _ ?_) (region_places ⟨i.val, bound.trans_le few⟩)
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨i.val, bound⟩, rfl⟩)

/-- The two windows are in every memory that has these words, whatever else it has. -/
theorem installed (separate : Distinct bytes data) (listed : ∀ w ∈ words xs ys px py, w ∈ data) :
    (x xs ys small).Holds (mapped bytes data registers) ∧ (y xs ys small).Holds (mapped bytes data registers) := by
  have fieldX (i : Fin 3) (value : Word) (here : (4096 + 8 * i.val, value) ∈ words xs ys px py) :
      X86PlacedMemory.Reads (mapped bytes data registers) (headerX.cell i).address value :=
    mapped_reads bytes _ _ separate (listed _ here) (headerX_places i)
  have fieldY (i : Fin 3) (value : Word) (here : (4128 + 8 * i.val, value) ∈ words xs ys px py) :
      X86PlacedMemory.Reads (mapped bytes data registers) (headerY.cell i).address value :=
    mapped_reads bytes _ _ separate (listed _ here) (headerY_places i)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fieldX 1 _ (List.mem_append_left _ (.tail _ (.head _)))
  · have first : region.atWord (windowX xs ys small).offset = 8192 := by
      change region.atWord 0 = 8192
      decide +kernel
    exact first.symm ▸ fieldX 2 _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  · exact resident xs ys small registers separate listed
  · exact fieldY 1 _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · have second : region.atWord (windowY xs ys small).offset = 8192 + BitVec.ofNat 64 (8 * xs.length) := by
      have offset : (windowY xs ys small).offset = xs.length := by
        have := small.first
        change (BitVec.ofNat 64 xs.length).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [offset]
      rfl
    exact second.symm ▸ fieldY 2 _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact resident xs ys small registers separate listed

end Installed

/-- What the caller has to prepare is there, whatever the position words say. -/
theorem called (bytes : Array (BitVec 8)) (short : 32768 + bytes.size < 2 ^ 47) {condition : Comparison} {key : Word}
    {b : Bound ℕ} (tests : Tests condition key b) (px py : ℕ) :
    Called (.ofArray bytes) codeBase condition 0 (x xs ys small) (y xs ys small) b (machine xs ys bytes key px py) := by
  have separate := distinct xs ys small bytes px py
  obtain ⟨first, second⟩ := installed xs ys small [(3, 4096), (14, 4128), (13, 1), (9, key)] separate fun _ member => member
  exact ⟨mapped_at bytes _ _ separate short, mapped_controls bytes _ _, mapped_lookup _ _ _ rfl, mapped_lookup _ _ _ rfl,
    mapped_lookup _ _ _ rfl, ⟨key, mapped_lookup _ _ _ rfl, tests⟩, first, second⟩

theorem beside (bytes : Array (BitVec 8)) (short : 32768 + bytes.size < 2 ^ 47) :
    Beside (.ofArray bytes) codeBase (x xs ys small) (y xs ys small) where
  codeFirst := code_apart bytes _ short fun byte written =>
    .inl ((by decide +kernel : ∀ byte ∈ positionBytes headerX, byte < 32768) byte written)
  codeSecond := code_apart bytes _ short fun byte written =>
    .inl ((by decide +kernel : ∀ byte ∈ positionBytes headerY, byte < 32768) byte written)
  ownFirst := (by decide +kernel : ∀ i : Fin 6,
    Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes headerX))
  ownSecond := (by decide +kernel : ∀ i : Fin 6,
    Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes headerY))
  firstSpared := ⟨(by decide +kernel : ∀ i : Fin 3, Disjoint (footprint (headerX.cell i).address) (positionBytes headerY)),
    (by decide +kernel : ∀ i : Fin 6, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes headerY))⟩
  secondSpared := ⟨(by decide +kernel : ∀ i : Fin 3, Disjoint (footprint (headerY.cell i).address) (positionBytes headerX)),
    (by decide +kernel : ∀ i : Fin 6, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes headerX))⟩

/-! ## The bytes -/

def loopBytes (condition : Comparison) : Array (BitVec 8) :=
  ((emitMeetLoop condition 0 458 ++ [0x90]).map (BitVec.ofNat 8)).toArray

theorem loopBytes_size (condition : Comparison) : (loopBytes condition).size = 459 := by
  simp [loopBytes, emitMeetLoop_size]

theorem loop_placed (condition : Comparison) : MeetLoop (.ofArray (loopBytes condition)) condition 0 458 := by
  have size : (NativeImage.View.ofArray (loopBytes condition)).size = 459 := loopBytes_size condition
  exact meetLoop_of_emitted _ _ 0 458 (by omega) (by omega) (.inr le_rfl) (by omega)
    (code_in_list [] (emitMeetLoop condition 0 458) [0x90])

def callBytes : Array (BitVec 8) :=
  ((emitMeet .lessUnsigned 0 454 ++ [0x90, 0x90]).map (BitVec.ofNat 8)).toArray

theorem callBytes_size : callBytes.size = 455 := by simp [callBytes, emitMeet_size]

theorem call_placed : MeetPlaced (.ofArray callBytes) .lessUnsigned 0 454 :=
  have size : (NativeImage.View.ofArray callBytes).size = 455 := callBytes_size
  ⟨meetBytes_of_emitted _ _ 0 454 (by omega) (by omega) (by omega) (code_in_list [] (emitMeet .lessUnsigned 0 454) [0x90, 0x90]),
    .inr (by decide)⟩

/-! ## `[3, 5, 9]` and `[4, 5, 9]` -/

theorem small_a : Small [3, 5, 9] [4, 5, 9] := ⟨by decide, by decide⟩

theorem ascends_a : (ordinals (x [3, 5, 9] [4, 5, 9] small_a).window).Pairwise (· < ·) :=
  (ordinalsX [3, 5, 9] [4, 5, 9] small_a).symm ▸ (by decide : ([3, 5, 9] : List ℕ).Pairwise (· < ·))

theorem sorted_a : (ordinals (y [3, 5, 9] [4, 5, 9] small_a).window).Pairwise (· ≤ ·) :=
  (ordinalsY [3, 5, 9] [4, 5, 9] small_a).symm ▸ (by decide : ([4, 5, 9] : List ℕ).Pairwise (· ≤ ·))

theorem drain_a (b : Bound ℕ) : (bothWindows ascends_a sorted_a).drain b =
    ([3, 5, 9] : List ℕ).filter fun k => decide (k ∈ ([4, 5, 9] : List ℕ) ∧ b.admits k) := by
  rw [bothWindows_drain, show ordinals (x [3, 5, 9] [4, 5, 9] small_a).window = [3, 5, 9] from ordinalsX _ _ small_a,
    show ordinals (y [3, 5, 9] [4, 5, 9] small_a).window = [4, 5, 9] from ordinalsY _ _ small_a]

/-- The three changes of side of the first answer. -/
theorem changes_a : changesAt ascends_a sorted_a .all = [(.second, 3), (.first, 4), (.second, 5)] := by
  rw [changesAt, turnsAt, changes_of_some _ _ _ (k := 3) (by decide +kernel),
    chase_of_back_some (v := 4) (l := 5) (by decide +kernel) (by decide) (by decide +kernel), ite_eq_right (by decide),
    chase_of_hit (by decide +kernel)]
  rfl

theorem changes_a_five : changesAt ascends_a sorted_a (.gt 5) = [(.second, 9)] := by
  rw [changesAt, turnsAt, changes_of_some _ _ _ (k := 9) (by decide +kernel), chase_of_hit (by decide +kernel)]
  rfl

theorem changes_a_nine : changesAt ascends_a sorted_a (.gt 9) = [] := by
  rw [changesAt, turnsAt, changes_of_none _ _ _ (by decide +kernel)]

theorem costs_a : drainCost ascends_a sorted_a .all 0 = 168 ∧ drainCost ascends_a sorted_a .all 1 = 223 ∧
    drainCost ascends_a sorted_a .all 2 = 230 := by
  have first : nextCost (ordinals_labelled ascends_a) sorted_a (Labelling.same.lift .all) = 139 := by
    rw [nextCost, show turnsAt (ordinals_labelled ascends_a) sorted_a (Labelling.same.lift .all) = _ from changes_a]
    decide +kernel
  have second : nextCost (ordinals_labelled ascends_a) sorted_a (.gt 5) = 54 := by
    rw [nextCost, show turnsAt (ordinals_labelled ascends_a) sorted_a (.gt 5) = _ from changes_a_five]
    decide +kernel
  have third : nextCost (ordinals_labelled ascends_a) sorted_a (.gt 9) = 6 := by
    rw [nextCost, show turnsAt (ordinals_labelled ascends_a) sorted_a (.gt 9) = _ from changes_a_nine]
    decide +kernel
  have found : findCost (x [3, 5, 9] [4, 5, 9] small_a).window .all = 28 := by decide +kernel
  have answers : (bothWindows ascends_a sorted_a).drain .all = [5, 9] := (drain_a .all).trans (by decide)
  simp only [drainCost, meetClock, answers, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.sum_cons,
    List.sum_nil, first, second, third, found]
  decide

/-- Positive: the loop on `[3, 5, 9]` and `[4, 5, 9]` from the front. -/
theorem hands_over_five_and_nine (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    let before := machine [3, 5, 9] [4, 5, 9] (loopBytes .lessUnsigned) 0 px py
    HandsOver other extra vector (.ofArray (loopBytes .lessUnsigned)) codeBase 0 168 before 5 ∧
      HandsOver other extra vector (.ofArray (loopBytes .lessUnsigned)) codeBase 0 223 before 9 ∧
      ∃ state, (fetches 230).run before = .ok () state ∧
        Nonempty (At (.ofArray (loopBytes .lessUnsigned)) state codeBase 458) := by
  have short : 32768 + (loopBytes .lessUnsigned).size < 2 ^ 47 := by rw [loopBytes_size]; decide
  have ready := called [3, 5, 9] [4, 5, 9] small_a (loopBytes .lessUnsigned) short tests_all px py
  have apart := beside [3, 5, 9] [4, 5, 9] small_a (loopBytes .lessUnsigned) short
  have answers : (bothWindows ascends_a sorted_a).drain .all = [5, 9] := (drain_a .all).trans (by decide)
  have handed := fun n within k =>
    handsOver_iff ascends_a sorted_a other extra vector apart (loop_placed .lessUnsigned) ready (n := n) within k
  have five := (handed 0 (Nat.zero_le _) 5).mpr (by rw [answers]; rfl)
  have nine := (handed 1 (by rw [answers]; decide) 9).mpr (by rw [answers]; rfl)
  obtain ⟨state, ran, _, reached⟩ := intersection_drains ascends_a sorted_a other extra vector apart (loop_placed .lessUnsigned) ready
    (n := 2) (by rw [answers]; decide)
  rw [costs_a.1] at five
  rw [costs_a.2.1] at nine
  rw [costs_a.2.2] at ran
  rw [answers] at reached
  exact ⟨five, nine, state, ran, reached⟩

/-- Positive: called at `gt 5` with the `≤` in the bytes, a machine that has kept only the
answer 5 is handed 9. -/
theorem goes_on_after_five (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    HandsOver other extra vector (.ofArray (loopBytes .lessEqualUnsigned)) codeBase 0
      (drainCost ascends_a sorted_a (.gt 5) 0) (machine [3, 5, 9] [4, 5, 9] (loopBytes .lessEqualUnsigned) 5 px py) 9 := by
  have short : 32768 + (loopBytes .lessEqualUnsigned).size < 2 ^ 47 := by rw [loopBytes_size]; decide
  have split : (bothWindows ascends_a sorted_a).drain .all = [] ++ 5 :: [9] := (drain_a .all).trans (by decide)
  exact (handsOver_resumes ascends_a sorted_a other extra vector
    (beside [3, 5, 9] [4, 5, 9] small_a (loopBytes .lessEqualUnsigned) short) (loop_placed .lessEqualUnsigned) split
    (called [3, 5, 9] [4, 5, 9] small_a (loopBytes .lessEqualUnsigned) short (b := .gt 5) (tests_gt 5) px py)
    (n := 0) (Nat.zero_le _) 9).mpr rfl

/-! ## `[1, 2, 3]` and `[7, 8, 9]` -/

theorem small_b : Small [1, 2, 3] [7, 8, 9] := ⟨by decide, by decide⟩

theorem ascends_b : (ordinals (x [1, 2, 3] [7, 8, 9] small_b).window).Pairwise (· < ·) :=
  (ordinalsX [1, 2, 3] [7, 8, 9] small_b).symm ▸ (by decide : ([1, 2, 3] : List ℕ).Pairwise (· < ·))

theorem sorted_b : (ordinals (y [1, 2, 3] [7, 8, 9] small_b).window).Pairwise (· ≤ ·) :=
  (ordinalsY [1, 2, 3] [7, 8, 9] small_b).symm ▸ (by decide : ([7, 8, 9] : List ℕ).Pairwise (· ≤ ·))

/-- 1 is brought to the second window, 7 back to the first, which has nothing from there on. -/
theorem changes_b : changesAt ascends_b sorted_b .all = [(.second, 1), (.first, 7)] := by
  rw [changesAt, turnsAt, changes_of_some _ _ _ (k := 1) (by decide +kernel),
    chase_of_back_none (v := 7) (by decide +kernel) (by decide) (by decide +kernel)]
  rfl

theorem cost_b : callCost ascends_b sorted_b .all = 119 := by
  rw [callCost, nextCost, show turnsAt (ordinals_labelled ascends_b) sorted_b .all = _ from changes_b]
  decide +kernel

theorem nothing_b : (bothWindows ascends_b sorted_b).seek .all = none := by
  rw [← SeekCode.drain_head, bothWindows_drain,
    show ordinals (x [1, 2, 3] [7, 8, 9] small_b).window = [1, 2, 3] from ordinalsX _ _ small_b,
    show ordinals (y [1, 2, 3] [7, 8, 9] small_b).window = [7, 8, 9] from ordinalsY _ _ small_b]
  decide

/-- Positive: one call on two windows that lie apart. -/
theorem windows_apart (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 119).run (machine [1, 2, 3] [7, 8, 9] callBytes 0 px py) = .ok () state ∧
      Nonempty (At (.ofArray callBytes) state codeBase 454) := by
  have short : 32768 + callBytes.size < 2 ^ 47 := by rw [callBytes_size]; decide
  obtain ⟨⟨point⟩, ⟨controls⟩, rbx, r14, one, ⟨key, held, tests⟩, first, second⟩ :=
    called [1, 2, 3] [7, 8, 9] small_b callBytes short (condition := .lessUnsigned) tests_all px py
  obtain ⟨_, state, ran, _, reached⟩ := fetched_intersection other extra vector
    (beside [1, 2, 3] [7, 8, 9] small_b callBytes short) call_placed ascends_b sorted_b point controls rbx r14 one held tests
    first second
  rw [cost_b] at ran
  rw [nothing_b] at reached
  exact ⟨state, ran, reached⟩

/-- The bytes of one call, with their own second entry as the place for no answer. -/
def stuckBytes : Array (BitVec 8) :=
  ((emitMeet .lessUnsigned 0 88 ++ [0x90]).map (BitVec.ofNat 8)).toArray

/-- Negative: called on the same two windows, these bytes do not leave. After any number of
instructions there is a later time at which control is at their second entry once more. -/
theorem exit_inside_never_leaves (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py rounds : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ count state, rounds ≤ count ∧
      (fetches count).run (machine [1, 2, 3] [7, 8, 9] stuckBytes 0 px py) = .ok () state ∧
      Nonempty (At (.ofArray stuckBytes) state codeBase 88) := by
  have length : stuckBytes.size = 454 := by simp [stuckBytes, emitMeet_size]
  have size : (NativeImage.View.ofArray stuckBytes).size = 454 := length
  have short : 32768 + stuckBytes.size < 2 ^ 47 := by rw [length]; decide
  have bytes : MeetBytes (.ofArray stuckBytes) .lessUnsigned 0 (0 + 88) :=
    meetBytes_of_emitted _ _ 0 88 (by omega) (by omega) (by omega) (code_in_list [] (emitMeet .lessUnsigned 0 88) [0x90])
  have apart := beside [1, 2, 3] [7, 8, 9] small_b stuckBytes short
  obtain ⟨⟨point⟩, ⟨controls⟩, rbx, r14, one, ⟨key, held, tests⟩, first, second⟩ :=
    called [1, 2, 3] [7, 8, 9] small_b stuckBytes short (condition := .lessUnsigned) tests_all px py
  obtain ⟨there, ran, frame, stands, ⟨atEntry⟩⟩ := prelude_fetched other extra vector apart bytes
    (ordinals_labelled ascends_b) point controls rbx r14 one held tests first second
  obtain ⟨count, state, many, rest, finish⟩ := Controls.exit_inside_never_leaves other extra vector apart bytes
    (ordinals_labelled ascends_b) sorted_b atEntry (controls.transport frame turnClobbers_data) stands
    ((common_same _ _ .all).trans nothing_b) rounds
  exact ⟨findCost (x [1, 2, 3] [7, 8, 9] small_b).window .all + 1 + count, state, many.trans (Nat.le_add_left _ _),
    @X86FuelPrefix.fetches_then (searchHandlers other extra) vector _ count _ there state ran rest, finish⟩

/-! ## Repeated ordinals -/

theorem small_c : Small [1, 1] [1, 1, 1] := ⟨by decide, by decide⟩

theorem sorted_c : (ordinals (x [1, 1] [1, 1, 1] small_c).window).Pairwise (· ≤ ·) :=
  (ordinalsX [1, 1] [1, 1, 1] small_c).symm ▸ (by decide : ([1, 1] : List ℕ).Pairwise (· ≤ ·))

theorem sorted_c' : (ordinals (y [1, 1] [1, 1, 1] small_c).window).Pairwise (· ≤ ·) :=
  (ordinalsY [1, 1] [1, 1, 1] small_c).symm ▸ (by decide : ([1, 1, 1] : List ℕ).Pairwise (· ≤ ·))

/-- Negative: with a repeated ordinal in the first window the loop hands it over twice, and
then leaves. No drain of the intersection of the two sets looks like that. -/
theorem repeated_in_the_first (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    let answers := (shared (occurrences_labelled sorted_c) sorted_c').drain .all
    let count := meetClock (occurrences_labelled sorted_c) sorted_c' .all answers
    let before := machine [1, 1] [1, 1, 1] (loopBytes .lessUnsigned) 0 px py
    HandsOver other extra vector (.ofArray (loopBytes .lessUnsigned)) codeBase 0 (count 0) before 1 ∧
      HandsOver other extra vector (.ofArray (loopBytes .lessUnsigned)) codeBase 0 (count 1) before 1 ∧
      ¬ ∃ (S : Seeker ℕ) (b : Bound ℕ), S.drain b = [1, 1] := by
  have short : 32768 + (loopBytes .lessUnsigned).size < 2 ^ 47 := by rw [loopBytes_size]; decide
  have ready := called [1, 1] [1, 1, 1] small_c (loopBytes .lessUnsigned) short tests_all px py
  have apart := beside [1, 1] [1, 1, 1] small_c (loopBytes .lessUnsigned) short
  have answers : (shared (occurrences_labelled sorted_c) sorted_c').drain (Labelling.tagged.lift .all) =
      [toLex (1, 0), toLex (1, 1)] := by
    rw [shared_drain, show ordinals (x [1, 1] [1, 1, 1] small_c).window = [1, 1] from ordinalsX _ _ small_c,
      show ordinals (y [1, 1] [1, 1, 1] small_c).window = [1, 1, 1] from ordinalsY _ _ small_c]
    decide
  have run := fun n within => meet_drains (n := n) other extra vector apart (loop_placed .lessUnsigned) (occurrences_labelled sorted_c)
    sorted_c' ready within
  have value {k : ℕ ×ₗ ℕ} (one : Labelling.tagged.value k = 1) {state : Native}
      (offered : Offers headerX region (x [1, 1] [1, 1, 1] small_c).window
        (occurrences (ordinals (x [1, 1] [1, 1, 1] small_c).window)) k state) : Holds state 10 1 := by
    obtain ⟨pos, inside, label, word, _⟩ := offered
    refine ⟨_, word, ?_⟩
    have within : pos < (occurrences (ordinals (x [1, 1] [1, 1, 1] small_c).window)).length := by
      rw [occurrences_length, ordinals_length]; exact inside
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp label
    rw [← ordinals_getElem _ inside, ← (occurrences_labelled sorted_c).value within]
    exact one
  refine ⟨?_, ?_, Controls.repeated_entry.2.2⟩
  · obtain ⟨state, ran, _, reached⟩ := run 0 (Nat.zero_le _)
    rw [answers] at reached
    exact ⟨state, ran, reached.2.2, value rfl reached.1⟩
  · obtain ⟨state, ran, _, reached⟩ := run 1 (by rw [answers]; decide)
    rw [answers] at reached
    exact ⟨state, ran, reached.2.2, value rfl reached.1⟩

/-! ## What a join costs beside a walk -/

/-- The ordinals from 0 to 127 under one key, and 5 and 300 under another. -/
def longIndex : PackedIndex.Layout :=
  ⟨#[(0, 128), (128, 2)], ((List.range 128 ++ [5, 300]).map (BitVec.ofNat 64)).toArray⟩

def longRegion : Region 130 := ⟨8192, by decide, X86CanonicalSpan.area_low _ _ (by decide)⟩
def longX : Place := ⟨headerX, longRegion, (⟨0, 128, rfl, by decide +kernel⟩ : Window longIndex 0)⟩
def longY : Place := ⟨headerY, longRegion, (⟨128, 2, rfl, by decide +kernel⟩ : Window longIndex 1)⟩

theorem ordinals_long : ordinals longX.window = List.range 128 := by decide +kernel
theorem ordinals_two : ordinals longY.window = [5, 300] := by decide +kernel
theorem ascends_long : (ordinals longX.window).Pairwise (· < ·) := ordinals_long ▸ List.pairwise_lt_range

theorem sorted_two : (ordinals longY.window).Pairwise (· ≤ ·) :=
  ordinals_two ▸ (by decide : ([5, 300] : List ℕ).Pairwise (· ≤ ·))

theorem drain_long : (bothWindows ascends_long sorted_two).drain .all = [5] := by
  rw [bothWindows_drain, ordinals_long, ordinals_two]
  decide +kernel

/-- 0 is brought to the second window, and 5 back to the first, which has it. -/
theorem changes_long : changesAt ascends_long sorted_two .all = [(.second, 0), (.first, 5)] := by
  rw [changesAt, turnsAt, changes_of_some _ _ _ (k := 0) (by decide +kernel),
    chase_of_back_some (v := 5) (l := 5) (by decide +kernel) (by decide) (by decide +kernel), ite_eq_left (by decide)]
  rfl

/-- 6 is brought to the second window, and 300 back to the first, which ends before it. -/
theorem changes_long_five : changesAt ascends_long sorted_two (.gt 5) = [(.second, 6), (.first, 300)] := by
  rw [changesAt, turnsAt, changes_of_some _ _ _ (k := 6) (by decide +kernel),
    chase_of_back_none (v := 300) (by decide +kernel) (by decide) (by decide +kernel)]
  rfl

/-- The blocks into which the two windows cut the ordinals: before 5, 5 itself, from 6 to 299,
and from 300 on. -/
def blocks (k : ℕ) : Fin 4 := if k < 5 then 0 else if k = 5 then 1 else if k < 300 then 2 else 3

theorem blocks_ordered : Monotone blocks := by
  intro k l order
  unfold blocks
  split_ifs <;> first | decide | omega

theorem blocks_part : ∀ k ∈ ordinals longX.window, ∀ l ∈ ordinals longY.window, blocks k = blocks l → k = l := by
  rw [ordinals_long, ordinals_two]
  decide +kernel

/-- Positive: the premises of `drainCost_lt_walk` can be met. There the whole drain costs 398
instructions, and the walk through the first window 1413. -/
theorem join_costs_less : drainCost ascends_long sorted_two .all 1 < walkCost longX ∧
    drainCost ascends_long sorted_two .all 1 = 398 ∧ walkCost longX = 1413 := by
  have one : ((bothWindows ascends_long sorted_two).drain .all).length = 1 := by rw [drain_long]; rfl
  refine ⟨?_, ?_, by decide⟩
  · have less := drainCost_lt_walk ascends_long sorted_two blocks_ordered blocks_part (b := .all) (by rw [one]; decide +kernel)
    rwa [one] at less
  · have first : nextCost (ordinals_labelled ascends_long) sorted_two (Labelling.same.lift .all) = 151 := by
      rw [nextCost, show turnsAt (ordinals_labelled ascends_long) sorted_two (Labelling.same.lift .all) = _ from changes_long]
      decide +kernel
    have second : nextCost (ordinals_labelled ascends_long) sorted_two (.gt 5) = 151 := by
      rw [nextCost, show turnsAt (ordinals_labelled ascends_long) sorted_two (.gt 5) = _ from changes_long_five]
      decide +kernel
    have found : findCost longX.window .all = 94 := by decide +kernel
    simp only [drainCost, meetClock, drain_long, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.sum_cons, List.sum_nil, first, second, found]
    decide

/-- Negative: on three entries the call costs 119 instructions and the walk 38, although the
first window lies below the second. -/
theorem short_costs_more : callCost ascends_b sorted_b .all = 119 ∧ walkCost (x [1, 2, 3] [7, 8, 9] small_b) = 38 :=
  ⟨cost_b, by decide⟩

theorem small_d : Small [1, 3, 5] [2, 4, 6] := ⟨by decide, by decide⟩

theorem ascends_d : (ordinals (x [1, 3, 5] [2, 4, 6] small_d).window).Pairwise (· < ·) :=
  (ordinalsX [1, 3, 5] [2, 4, 6] small_d).symm ▸ (by decide : ([1, 3, 5] : List ℕ).Pairwise (· < ·))

theorem sorted_d : (ordinals (y [1, 3, 5] [2, 4, 6] small_d).window).Pairwise (· ≤ ·) :=
  (ordinalsY [1, 3, 5] [2, 4, 6] small_d).symm ▸ (by decide : ([2, 4, 6] : List ℕ).Pairwise (· ≤ ·))

/-- Every key is brought to the other window. -/
theorem changes_d : changesAt ascends_d sorted_d .all =
    [(.second, 1), (.first, 2), (.second, 3), (.first, 4), (.second, 5), (.first, 6)] := by
  rw [changesAt, turnsAt, changes_of_some _ _ _ (k := 1) (by decide +kernel),
    chase_of_back_some (v := 2) (l := 3) (by decide +kernel) (by decide) (by decide +kernel), ite_eq_right (by decide),
    chase_of_back_some (v := 4) (l := 5) (by decide +kernel) (by decide) (by decide +kernel), ite_eq_right (by decide),
    chase_of_back_none (v := 6) (by decide +kernel) (by decide) (by decide +kernel)]
  rfl

/-- Negative: two windows of three entries that interleave. A call changes sides six times
and costs more than the walk through the first window. -/
theorem interleaved_costs_more : (changesAt ascends_d sorted_d .all).length = 6 ∧
    walkCost (x [1, 3, 5] [2, 4, 6] small_d) < callCost ascends_d sorted_d .all := by
  have six : (changesAt ascends_d sorted_d .all).length = 6 := by rw [changes_d]; rfl
  exact ⟨six, walkCost_lt_callCost ascends_d sorted_d (by rw [six]; decide)⟩

end Mettapedia.Machines.TIsa.Cursors.PairExamples
