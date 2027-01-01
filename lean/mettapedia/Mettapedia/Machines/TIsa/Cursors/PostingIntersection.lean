module

public import Mettapedia.Machines.TIsa.Cursors.AlternatingSearch
public import Mettapedia.Machines.TIsa.Cursors.PostingSearch

/-!
# The intersection of two windows, in bytes

453 bytes search two windows for the least ordinal that stands in both. They are made of the
search of `PostingSearch` and the step of `NativePostingCursor`, and they run as
`AlternatingSearch` describes: take a key of the first window to the second, search there from
this key on, take the answer back, until one window has the key that was brought to it.

* `fetched_intersection`: one call at `start` is one search of the algebra's `Seeker.inter` at
  a bound that the caller chooses, with a key in `r9` and the comparison in the bytes. The
  answer is in `r10`. `intersection_reads_iff`: the caller can read it off the machine.
* `next_fetched`: entered at `start + 88`, the same bytes search from where the first header
  stands, which is behind the last answer. This is the entry for the next answer of a drain.
* `turn_fetched`: one change of side. `chase_fetched`: all of them are `chase`, search by
  search. `meetCode_searches` packs this for `SeekCode`, so that `JoinInBytes` can read the
  theorems about joins off the bytes.

**What it costs.** `callCost` is the exact number of instructions. It is a function of the two
windows and the bound, because every search starts at the front of its window.
`callCost_le`: it is at most one `turnPrice` for each change of side and one more, and
`turnPrice` is `12 (log₂ n + 1) + 20` for the longer window's length `n`. The lengths enter
only through this logarithm. How often a call changes sides can be read off the two windows:
at most `m` times if the ordinals can be cut into `m` blocks that follow each other, none with
entries of both windows, unless all of them are one common ordinal (`callCost_le_of_cut`).

It is compared with the walk of `loop_drains` through the first window alone, 11 instructions
for each entry (`walk_fetched`). A call with `c` changes of side costs less than the walk as
soon as `c + 1` prices do (`callCost_lt_walk`; for a whole drain `drainCost_lt_walk`). A call
that changes sides as often as the first window has entries costs more than the walk
(`walkCost_lt_callCost`), as on `[1, 3, 5]` and `[2, 4, 6]`
(`PairExamples.interleaved_costs_more`). For near keys a step forward would cost less than
halving. Only halving is built here.

**What it computes** is the intersection of two sets of ordinals. A join of two bags is
another thing: it has a pair for every two equal entries, so it has to match the groups of
equal keys first and then take the product of the occurrences on both sides. `PostingBagJoin`
does this with the bytes below. The first window must ascend strictly for the intersection. If it ascends weakly, an ordinal that is repeated
there is answered once for each time (`Labelled`, `occurrences_labelled`,
`PairExamples.repeated_in_the_first`). In the second window repetitions do no harm.

**What it leaves alone.** Only the two position words are written. A frame compares the states
at the two ends of a run and does not speak of the time between them. No index arithmetic is
shared by the two windows: each search halves its own window, where the sum of the two ends
does not wrap.

**Where it leaves.** The place for no answer must lie outside the bytes (`MeetPlaced`,
`MeetLoop`). With an exit inside them a run without an answer can go on for ever:
`Controls.exit_inside_never_leaves`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart footprint)
open X86PlacedScalar (Code CompareBranch Jump registerCode jumpDelta)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches fetches_then)
open StoreInstructions
open NativeArenaGeometry (Region)
open NativePostingWindow (Window Resident)
open NativePostingCursor (Header Ready Placed positionBytes)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-! ## Two windows in memory -/

/-- A window with its header and the region of its postings. Two windows of one index share
the region. -/
structure Place where
  {capacity : ℕ}
  {index : PackedIndex.Layout}
  {bucket : ℕ}
  header : Header
  region : Region capacity
  window : Window index bucket

namespace Place

/-- The bytes of the header's position word. -/
def position (p : Place) : Finset ℕ := positionBytes p.header

/-- What a search of the window needs is in memory. -/
def Holds (p : Place) (state : Native) : Prop := Installed p.header p.region p.window state

/-- The header's position word says `pos`, and what a search needs is in memory. -/
def Reader (p : Place) (pos : ℕ) (state : Native) : Prop := Ready p.header p.region p.window pos state

/-- These bytes are neither the header's nor the postings'. -/
structure Spared (p : Place) (bytes : Finset ℕ) : Prop where
  header : ∀ i : Fin 3, Disjoint (footprint (p.header.cell i).address) bytes
  postings : ∀ i : Fin p.capacity, Disjoint (footprint ((p.region.wordCell i).cell 0).address) bytes

theorem Reader.holds {p : Place} {pos : ℕ} {state : Native} (reader : p.Reader pos state) : p.Holds state :=
  installed_of_ready reader

theorem Holds.kept {p : Place} {before after : Native} {registers : Finset Register} {bytes : Finset ℕ}
    (held : p.Holds before) (frame : Frame registers bytes before after) (spared : p.Spared bytes) : p.Holds after :=
  ⟨held.count.preserved frame (spared.header 1), held.address.preserved frame (spared.header 2),
    held.postings.kept frame spared.postings⟩

theorem Reader.kept {p : Place} {pos : ℕ} {before after : Native} {registers : Finset Register} {bytes : Finset ℕ}
    (reader : p.Reader pos before) (frame : Frame registers bytes before after) (spared : p.Spared bytes) :
    p.Reader pos after :=
  Ready.kept reader frame spared.header spared.postings

theorem Spared.empty (p : Place) : p.Spared ∅ := ⟨by intro; simp, by intro; simp⟩

end Place

/-- The two windows and the code lie apart, as far as the two position words are concerned,
which are all that the code writes. -/
structure Beside (image : NativeImage.View) (base : BitVec 48) (x y : Place) : Prop where
  codeFirst : CodeApart image base x.position
  codeSecond : CodeApart image base y.position
  ownFirst : ∀ i : Fin x.capacity, Disjoint (footprint ((x.region.wordCell i).cell 0).address) x.position
  ownSecond : ∀ i : Fin y.capacity, Disjoint (footprint ((y.region.wordCell i).cell 0).address) y.position
  firstSpared : x.Spared y.position
  secondSpared : y.Spared x.position

/-! ## A turn: take the key to the other window -/

abbrev turnClobbers : Finset Register := {.rcx, .r8, .rdx, .rax, .r9, .r10, .r11, .rsi, .rflags, .rip}
theorem turnClobbers_data : turnClobbers ⊆ dataRegisters := by decide

/-- 154 bytes: the key from `r10` to `r9`, the header's pointer from the register `h` to
`rsi`, the search at `ge` of the key, and the comparison of its answer with the key. -/
def emitTurn (h : Fin 16) (condition : Comparison) (turn rejected finished : ℕ) : List ℕ :=
  registerCode 0x89 10 9 ++ (registerCode 0x89 h 6 ++ (emitFind .lessUnsigned (turn + 6) ++
    (NativePostingCursor.emit (turn + 91) finished ++ NativeDecisions.compareBytes condition 10 9 (turn + 145) rejected)))

theorem emitTurn_size (h : Fin 16) (condition : Comparison) (turn rejected finished : ℕ) :
    (emitTurn h condition turn rejected finished).length = 154 := by
  cases condition <;> rfl

/-- Where a turn goes on: at `equal` if the window answers the key itself, at `greater` if it
answers a greater one, at `finished` if it answers nothing. -/
structure TurnPlaced (image : NativeImage.View) (h : Fin 16) (turn equal greater finished : ℕ) : Prop where
  bring : Code image turn (registerCode 0x89 10 9)
  select : Code image (turn + 3) (registerCode 0x89 h 6)
  find : FindPlaced image .lessUnsigned (turn + 6)
  step : Placed image (turn + 91) finished
  compare : CompareBranch image (turn + 145) equal .notEqual 10 9 ∧ greater = turn + 154 ∨
    CompareBranch image (turn + 145) greater .equal 10 9 ∧ equal = turn + 154

theorem turnPlaced_of_emitted (image : NativeImage.View) (h : Fin 16) {condition : Comparison}
    {turn equal greater rejected finished : ℕ} (extent : turn + 154 ≤ image.size) (target : finished ≤ image.size)
    (back : rejected ≤ image.size) (short : image.size < 2 ^ 31)
    (exits : condition = .notEqual ∧ rejected = equal ∧ greater = turn + 154 ∨
      condition = .equal ∧ rejected = greater ∧ equal = turn + 154)
    (code : Code image turn (emitTurn h condition turn rejected finished)) :
    TurnPlaced image h turn equal greater finished := by
  obtain ⟨bring, code⟩ := NativeWords.code_append (show Code image turn (_ ++ _) from code)
  obtain ⟨select, code⟩ := NativeWords.code_append (show Code image (turn + 3) (_ ++ _) from code)
  obtain ⟨find, code⟩ := NativeWords.code_append (show Code image (turn + 6) (_ ++ _) from code)
  rw [emitFind_size] at code
  obtain ⟨step, compare⟩ := NativeWords.code_append (show Code image (turn + 91) (_ ++ _) from code)
  rw [NativePostingCursor.emit_size] at compare
  have checked := NativeDecisions.compare_placed image condition 10 9 (turn + 145) rejected (by omega) back short compare
  refine ⟨bring, select, findPlaced_of_emitted image _ _ (by omega) short find,
    NativePostingCursor.placed_of_emitted image (turn + 91) finished (by omega) target short step, ?_⟩
  rcases exits with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨checked, rfl⟩
  · exact .inr ⟨checked, rfl⟩

/-- What a turn to the window with the value `v` costs: two moves, the search, and two more
instructions to compare the answer if there is one. -/
def turnCost (p : Place) (v : ℕ) : ℕ :=
  findCost p.window (.ge v) + if boundary p.window (.ge v) < p.window.count then 14 else 7

/-- **A turn costs a logarithm of the length of the window it goes to.** -/
theorem turnCost_le (p : Place) (v : ℕ) : turnCost p v ≤ 12 * (Nat.log 2 p.window.count + 1) + 20 := by
  have found := findCost_le p.window (.ge v)
  unfold turnCost
  split <;> omega

/-- Bringing a header to a bound costs at least 6 instructions, as on an empty window. -/
theorem le_findCost {index : PackedIndex.Layout} {bucket : ℕ} (window : Window index bucket) (b : Bound ℕ) :
    6 ≤ findCost window b := by
  have ends : 2 ≤ halvingCost (passed window b) 0 window.count := by
    rw [halvingCost]
    split
    · split <;> omega
    · exact le_rfl
  unfold findCost
  omega

/-- No turn costs less than 13 instructions. -/
theorem le_turnCost (p : Place) (v : ℕ) : 13 ≤ turnCost p v := by
  have found := le_findCost p.window (.ge v)
  unfold turnCost
  split <;> omega

/-- **One turn**, on a window whose entries may be in any order. The key `v` is in `r10` and
the header's pointer in `h`. With `m` the split of the window at `ge v`, the turn reads entry
`m` into `r10` and leaves the header's position behind it; or, if there is no such entry,
it goes to `finished`. -/
theorem turn_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (p : Place) {h : Fin 16} (kept : key h ∉ turnClobbers)
    {turn equal greater finished : ℕ} (code : TurnPlaced image h turn equal greater finished) {before : Native}
    (point : At image before base turn) (controls : Controls before)
    (source : lookup before h = some p.header.pointer) (one : lookup before 13 = some 1)
    {v : ℕ} (brought : Cursors.Holds before 10 v) (held : p.Holds before) (safe : CodeApart image base p.position)
    (own : ∀ i : Fin p.capacity, Disjoint (footprint ((p.region.wordCell i).cell 0).address) p.position) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (turnCost p v)).run before = .ok () after ∧ Frame turnClobbers p.position before after ∧
      if inside : boundary p.window (.ge v) < p.window.count then
        Cursors.Holds after 10 ((ordinals p.window)[boundary p.window (.ge v)]'((ordinals_length p.window).symm ▸ inside)) ∧
        p.Reader (boundary p.window (.ge v) + 1) after ∧
        Nonempty (At image after base
          (if (ordinals p.window)[boundary p.window (.ge v)]'((ordinals_length p.window).symm ▸ inside) = v
            then equal else greater))
      else p.Reader (boundary p.window (.ge v)) after ∧ Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.step.extent
  obtain ⟨word, r10, rfl⟩ := brought
  -- the two moves
  obtain ⟨moved, bringRun, bringFrame, r9, ⟨atSelect⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 10 9 word r10 code.bring
  have through := X86StateFrame.registerOnly bringFrame
  have hKept : key h ∉ ({key 9, .rip} : Finset Register) := fun member => kept (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with same | same <;> rw [same] <;> decide)
  obtain ⟨chosen, selectRun, selectFrame, rsi, ⟨atFind⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector atSelect (by omega) h 6 _
      ((through.lookup h hKept).trans source) code.select
  have throughMoves := through.trans (X86StateFrame.registerOnly selectFrame)
  -- the search
  obtain ⟨searched, searchRun, searchFrame, reached⟩ := fetched_probe other extra vector p.header p.region p.window atFind
    (controls.transport throughMoves (by decide)) code.find code.step rsi
    ((throughMoves.lookup 13 (by decide)).trans one)
    (((X86StateFrame.registerOnly selectFrame).lookup 9 (by decide)).trans r9)
    (Place.Holds.kept (p := p) held throughMoves (by simpa using Place.Spared.empty p)) safe own (tests_ge word)
  have throughSearch := throughMoves.trans searchFrame
  have sofar := fetches_then 2 _ before chosen searched (fetches_then 1 1 before moved chosen bringRun selectRun) searchRun
  unfold NativePostingCursor.Reached at reached
  by_cases inside : boundary p.window (.ge word.toNat) < p.window.count
  · rw [dite_eq_left inside] at reached
    rw [NativePostingCursor.cost, ite_eq_left inside] at sofar
    obtain ⟨answer, ready, ⟨atCompare⟩⟩ := reached
    have value := ordinals_getElem p.window inside
    have key9 : lookup searched 9 = some word := (searchFrame.lookup 9 (by decide)).trans
      (((X86StateFrame.registerOnly selectFrame).lookup 9 (by decide)).trans r9)
    -- the comparison
    have decided : ∃ after, (fetches 2).run searched = .ok () after ∧ RegisterFrame {.rflags, .rip} searched after ∧
        Nonempty (At image after base
          (if (ordinals p.window)[boundary p.window (.ge word.toNat)]'((ordinals_length p.window).symm ▸ inside) = word.toNat
            then equal else greater)) := by
      have same : (ordinals p.window)[boundary p.window (.ge word.toNat)]'((ordinals_length p.window).symm ▸ inside) =
          word.toNat ↔ p.window.entries[boundary p.window (.ge word.toNat)]'(p.window.length.symm ▸ inside) = word := by
        rw [value]
        exact ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
      rcases code.compare with ⟨branch, rfl⟩ | ⟨branch, rfl⟩
      · obtain ⟨after, ran, frame, there⟩ := X86PlacedScalar.compare_branch
          (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector atCompare .notEqual 10 9 branch _ _
          answer key9
        refine ⟨after, ran, frame, ?_⟩
        by_cases hit : p.window.entries[boundary p.window (.ge word.toNat)]'(p.window.length.symm ▸ inside) = word
        · rw [ite_eq_left (same.mpr hit)]
          simpa [Comparison.evaluate, hit] using there
        · rw [ite_eq_right (fun equal => hit (same.mp equal))]
          simpa [Comparison.evaluate, hit] using there
      · obtain ⟨after, ran, frame, there⟩ := X86PlacedScalar.compare_branch
          (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector atCompare .equal 10 9 branch _ _
          answer key9
        refine ⟨after, ran, frame, ?_⟩
        by_cases hit : p.window.entries[boundary p.window (.ge word.toNat)]'(p.window.length.symm ▸ inside) = word
        · rw [ite_eq_left (same.mpr hit)]
          simpa [Comparison.evaluate, hit] using there
        · rw [ite_eq_right (fun equal => hit (same.mp equal))]
          simpa [Comparison.evaluate, hit] using there
    obtain ⟨after, compareRun, compareFrame, finish⟩ := decided
    have onward := X86StateFrame.registerOnly compareFrame
    refine ⟨after, ?_, (throughSearch.trans onward).mono (by decide) (by simp [Place.position]), ?_⟩
    · rw [turnCost, ite_eq_left inside, show findCost p.window (.ge word.toNat) + 14 =
        2 + (findCost p.window (.ge word.toNat) + 10) + 2 by omega]
      exact fetches_then _ 2 before searched after sofar compareRun
    · rw [dite_eq_left inside]
      exact ⟨⟨_, (onward.lookup 10 (by decide)).trans answer, value.symm⟩,
        Place.Reader.kept (p := p) ready onward (Place.Spared.empty p), finish⟩
  · rw [dite_eq_right inside] at reached
    rw [NativePostingCursor.cost, ite_eq_right inside] at sofar
    refine ⟨searched, ?_, throughSearch.mono (by decide) (by simp [Place.position]), ?_⟩
    · rw [turnCost, ite_eq_right inside, show findCost p.window (.ge word.toNat) + 7 =
        2 + (findCost p.window (.ge word.toNat) + 5) by omega]
      exact sofar
    · rw [dite_eq_right inside]
      exact reached.2

/-! ## The labels of the first window -/

section Labels

variable {index : PackedIndex.Layout} {bucket : ℕ} {K : Type*} [LinearOrder K]

/-- Labels for the positions of a window that strictly ascend and whose values are the
window's ordinals. -/
structure Labelled (window : Window index bucket) (L : Labelling K ℕ) (labels : List K) : Prop where
  ascends : labels.Pairwise (· < ·)
  values : labels.map L.value = ordinals window

/-- Strictly ascending ordinals are their own labels. -/
theorem ordinals_labelled {window : Window index bucket} (ascends : (ordinals window).Pairwise (· < ·)) :
    Labelled window .same (ordinals window) :=
  ⟨ascends, List.map_id _⟩

/-- Weakly ascending ordinals are labelled by the pairs (ordinal, position). -/
theorem occurrences_labelled {window : Window index bucket} (sorted : (ordinals window).Pairwise (· ≤ ·)) :
    Labelled window .tagged (occurrences (ordinals window)) :=
  ⟨(occurrences_ascend_iff _).mpr sorted, occurrences_entries _⟩

variable {window : Window index bucket} {L : Labelling K ℕ} {labels : List K}

theorem Labelled.covers (labelled : Labelled window L labels) : labels.length = window.count := by
  have sizes := congrArg List.length labelled.values
  rwa [List.length_map, ordinals_length] at sizes

theorem Labelled.value (labelled : Labelled window L labels) {i : ℕ} (inside : i < labels.length)
    (within : i < (ordinals window).length) : L.value labels[i] = (ordinals window)[i] := by
  simp only [← labelled.values, List.getElem_map]

theorem Labelled.sorted (labelled : Labelled window L labels) : (ordinals window).Pairwise (· ≤ ·) := by
  rw [← labelled.values, List.pairwise_map]
  exact labelled.ascends.imp fun less => L.mono less.le

/-- The split of the window at a bound on ordinals is the position of that bound among the
labels. -/
theorem Labelled.standsFor (labelled : Labelled window L labels) (b : Bound ℕ) :
    StandsFor labels (boundary window b) (L.lift b) := by
  intro i inside
  have within : i < (ordinals window).length := by rw [ordinals_length, ← labelled.covers]; exact inside
  rw [L.admits_lift, labelled.value inside within]
  exact (standsFor_partition window labelled.sorted b).2 i within

theorem Labelled.seek (labelled : Labelled window L labels) (b : Bound ℕ) :
    (ofSorted labels (labelled.ascends.imp le_of_lt)).seek (L.lift b) = labels[boundary window b]? :=
  seek_of_standsFor _ (labelled.standsFor b)

/-- The entry at a label's position, as the word that the cursor reads. -/
theorem Labelled.word (labelled : Labelled window L labels) {i : ℕ} {k : K} (label : labels[i]? = some k)
    {state : Native} (held : Cursors.Holds state 10 (L.value k)) :
    ∃ inside : i < window.count, lookup state 10 = some (window.entries[i]'(window.length.symm ▸ inside)) := by
  obtain ⟨within, rfl⟩ := List.getElem?_eq_some_iff.mp label
  have inside : i < window.count := labelled.covers ▸ within
  obtain ⟨word, found, same⟩ := held
  refine ⟨inside, found.trans (congrArg some (BitVec.eq_of_toNat_eq ?_))⟩
  rw [same, labelled.value within ((ordinals_length window).symm ▸ inside), ordinals_getElem window inside]

end Labels

/-! ## The turns, until both windows agree -/

/-- The entry that a search at `ge a` answers is the first of its kind: the window is split at
the same place for `ge` of this entry. -/
theorem boundary_of_answer {index : PackedIndex.Layout} {bucket : ℕ} {window : Window index bucket}
    (sorted : (ordinals window).Pairwise (· ≤ ·)) {a v : ℕ}
    (answer : (ordinals window)[boundary window (.ge a)]? = some v) : boundary window (.ge v) = boundary window (.ge a) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp answer
  have low := standsFor_partition window sorted (.ge a)
  have high := standsFor_partition window sorted (.ge (ordinals window)[boundary window (.ge a)])
  refine StandsFor.unique high.2 (fun i within => ⟨fun reached => ?_, fun after => ?_⟩)
    ((ordinals_length window).symm ▸ high.1) ((ordinals_length window).symm ▸ low.1)
  · exact (low.2 i within).mp (((low.2 _ inside).mpr le_rfl).trans reached)
  · rcases after.eq_or_lt with same | further
    · exact le_of_eq (by simp only [same])
    · exact List.pairwise_iff_getElem.mp sorted _ i inside within further

section Turns

variable {K : Type*} [LinearOrder K]

/-- The reader of two windows in the machine, at the bound `b`: the first header's position
stands for `b` among the labels, and the second window can be searched. The second header's
position word plays no part. -/
structure PairStands (x y : Place) (labels : List K) (b : Bound K) (state : Native) : Prop where
  first : lookup state 3 = some x.header.pointer
  second : lookup state 14 = some y.header.pointer
  one : lookup state 13 = some 1
  position : ∃ pos, StandsFor labels pos b ∧ x.Reader pos state
  other : y.Holds state

/-- The two turns: from a key of the first window to the second one, and back. -/
structure PairPlaced (image : NativeImage.View) (toSecond toFirst found finished : ℕ) : Prop where
  second : TurnPlaced image 14 toSecond found toFirst finished
  first : TurnPlaced image 3 toFirst found toSecond finished

/-- The instructions of a change of side. -/
def sideCost (x y : Place) : Side × ℕ → ℕ
  | (.first, v) => turnCost x v
  | (.second, v) => turnCost y v

/-- **The turns are the chase.** The first window has just offered the label `k`; its value
is in `r10` and the first header's position is behind it. The run takes one turn for each
search of the chase and ends as the chase does: at `found` with the common label, and with
the second header behind the first place of its value in the second window; or at `finished`,
and then no common label is left. -/
theorem chase_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {x y : Place} (beside : Beside image base x y)
    {toSecond toFirst found finished : ℕ} (code : PairPlaced image toSecond toFirst found finished)
    {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {k : K} {pos : ℕ} (label : labels[pos]? = some k)
    {before : Native} (point : At image before base toSecond) (controls : Controls before)
    (rbx : lookup before 3 = some x.header.pointer) (r14 : lookup before 14 = some y.header.pointer)
    (one : lookup before 13 = some 1) (brought : Holds before 10 (L.value k)) (reader : x.Reader (pos + 1) before)
    (held : y.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    let searched := chase (ofSorted labels (labelled.ascends.imp le_of_lt)) (ofSorted (ordinals y.window) sorted) L k
    ∃ after, (fetches (searched.2.map (sideCost x y)).sum).run before = .ok () after ∧
      Frame turnClobbers (x.position ∪ y.position) before after ∧
      match searched.1 with
      | some z => Offers x.header x.region x.window labels z after ∧ PairStands x y labels (.gt z) after ∧
          Nonempty (At image after base found) ∧ y.Reader (boundary y.window (.ge (L.value z)) + 1) after
      | none => (∃ last, (common (ofSorted labels (labelled.ascends.imp le_of_lt)) (ofSorted (ordinals y.window) sorted) L).seek
            last = none ∧ PairStands x y labels last after) ∧ Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  dsimp only
  induction k using chase_induction (ofSorted labels (labelled.ascends.imp le_of_lt)) (ofSorted (ordinals y.window) sorted) L
    generalizing pos before with
  | step k ih =>
    have within := (List.getElem?_eq_some_iff.mp label).choose
    have member : k ∈ (ofSorted labels (labelled.ascends.imp le_of_lt)).keys :=
      List.mem_toFinset.mpr (List.mem_of_getElem? label)
    have next : StandsFor labels (pos + 1) (.gt k) := by
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp label
      exact StandsFor.next labelled.ascends within
    have asked : (ofSorted (ordinals y.window) sorted).seek (.ge (L.value k)) =
        (ordinals y.window)[boundary y.window (.ge (L.value k))]? :=
      seek_of_standsFor sorted (standsFor_partition y.window sorted _).2
    -- the turn to the second window
    obtain ⟨middle, ran, frame, reached⟩ := turn_fetched other extra vector y (h := 14) (by decide) code.second point
      controls r14 one brought held beside.codeSecond beside.ownSecond
    have rbx' := (frame.lookup 3 (by decide)).trans rbx
    have r14' := (frame.lookup 14 (by decide)).trans r14
    have one' := (frame.lookup 13 (by decide)).trans one
    have reader' := reader.kept frame beside.firstSpared
    have wide : Frame turnClobbers (x.position ∪ y.position) before middle :=
      frame.mono (Finset.Subset.refl _) Finset.subset_union_right
    by_cases inside : boundary y.window (.ge (L.value k)) < y.window.count
    · rw [dite_eq_left inside] at reached
      have place := List.getElem?_eq_getElem (l := ordinals y.window) ((ordinals_length y.window).symm ▸ inside)
      rw [place] at asked
      generalize (ordinals y.window)[boundary y.window (.ge (L.value k))]'((ordinals_length y.window).symm ▸ inside) = v
        at asked reached place
      obtain ⟨answer, moved, there⟩ := reached
      by_cases same : v = L.value k
      · -- the second window has the key
        subst same
        rw [ite_eq_left rfl] at there
        rw [chase_of_hit asked]
        obtain ⟨inFirst, word⟩ := labelled.word label answer
        exact ⟨middle, by simpa [sideCost] using ran, wide, ⟨pos, inFirst, label, word, reader'⟩,
          ⟨rbx', r14', one', ⟨_, next, reader'⟩, moved.holds⟩, there, moved⟩
      · -- it has a greater one: the turn back
        rw [ite_eq_right same] at there
        obtain ⟨atFirst⟩ := there
        have back := labelled.seek (.ge v)
        obtain ⟨last, ran', frame', reached'⟩ := turn_fetched other extra vector x (h := 3) (by decide) code.first atFirst
          (controls.transport frame turnClobbers_data) rbx' one' answer reader'.holds beside.codeFirst beside.ownFirst
        have rbx'' := (frame'.lookup 3 (by decide)).trans rbx'
        have r14'' := (frame'.lookup 14 (by decide)).trans r14'
        have one'' := (frame'.lookup 13 (by decide)).trans one'
        have other'' := moved.holds.kept frame' beside.secondSpared
        have onward : Frame turnClobbers (x.position ∪ y.position) middle last :=
          frame'.mono (Finset.Subset.refl _) Finset.subset_union_left
        have wide' : Frame turnClobbers (x.position ∪ y.position) before last := (wide.trans onward).mono (by simp) (by simp)
        have both := fetches_then _ _ before middle last ran ran'
        by_cases inside' : boundary x.window (.ge v) < x.window.count
        · rw [dite_eq_left inside'] at reached'
          obtain ⟨answer', moved', there'⟩ := reached'
          have reaches : boundary x.window (.ge v) < labels.length := labelled.covers.symm ▸ inside'
          have label' : labels[boundary x.window (.ge v)]? = some (labels[boundary x.window (.ge v)]'reaches) :=
            List.getElem?_eq_getElem reaches
          rw [← labelled.value reaches ((ordinals_length x.window).symm ▸ inside')] at answer' there'
          rw [label'] at back
          rw [chase_of_back_some asked same back]
          have next' := StandsFor.next labelled.ascends reaches
          generalize labels[boundary x.window (.ge v)]'reaches = l at label' back answer' there' next' ⊢
          by_cases hit : L.value l = v
          · rw [ite_eq_left hit] at there' ⊢
            obtain ⟨inFirst, word⟩ := labelled.word label' answer'
            refine ⟨last, by simpa [sideCost] using both, wide', ⟨_, inFirst, label', word, moved'⟩,
              ⟨rbx'', r14'', one'', ⟨_, next', moved'⟩, other''⟩, there', ?_⟩
            rw [hit, boundary_of_answer sorted place]
            exact moved.kept frame' beside.secondSpared
          · rw [ite_eq_right hit] at there' ⊢
            obtain ⟨atSecond⟩ := there'
            obtain ⟨after, rest, restFrame, outcome⟩ := ih v l asked same back label' atSecond
              ((controls.transport frame turnClobbers_data).transport frame' turnClobbers_data) rbx'' r14'' one'' answer'
              moved' other''
            refine ⟨after, ?_, (wide'.trans restFrame).mono (by simp) (by simp), outcome⟩
            rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← Nat.add_assoc]
            exact fetches_then _ _ before last after both rest
        · -- the first window has nothing from there on
          rw [dite_eq_right inside'] at reached'
          rw [List.getElem?_eq_none (by rw [labelled.covers]; omega)] at back
          rw [chase_of_back_none asked same back]
          exact ⟨last, by simpa [sideCost] using both, wide', ⟨L.lift (.ge v), common_seek_of_none _ _ _ back, rbx'', r14'',
            one'', ⟨_, labelled.standsFor (.ge v), reached'.1⟩, other''⟩, reached'.2⟩
    · -- the second window has nothing from the key on
      rw [dite_eq_right inside] at reached
      rw [List.getElem?_eq_none (by rw [ordinals_length]; omega)] at asked
      have nothing := chase_of_none (X := ofSorted labels (labelled.ascends.imp le_of_lt)) (L := L) asked
      have none_left := common_seek_gt_of_chase _ _ L member (congrArg Prod.fst nothing)
      rw [nothing]
      exact ⟨middle, by simpa [sideCost] using ran, wide, ⟨.gt k, none_left, rbx', r14', one', ⟨_, next, reader'⟩, reached.1.holds⟩,
        reached.2⟩

end Turns

/-! ## The bytes of one search for a common key -/

/-- 453 bytes. From `start`, the first 88 bring the first window's header to the bound that
the caller has put into `r9`. From `start + 88` on, one search from where that header
stands: a step of the first cursor, and the two turns. It leaves behind the last byte with
an answer, and at `finished` without one. -/
def emitMeet (condition : Comparison) (start finished : ℕ) : List ℕ :=
  registerCode 0x89 3 6 ++ (emitFind condition (start + 3) ++ (registerCode 0x89 3 6 ++
    (NativePostingCursor.emit (start + 91) finished ++
      (emitTurn 14 .notEqual (start + 145) (start + 453) finished ++
        emitTurn 3 .equal (start + 299) (start + 145) finished))))

theorem emitMeet_size (condition : Comparison) (start finished : ℕ) :
    (emitMeet condition start finished).length = 453 := by
  simp only [emitMeet, List.length_append, emitFind_size, NativePostingCursor.emit_size, emitTurn_size]
  rfl

/-- The bytes in an image, wherever the place for no answer lies. -/
structure MeetBytes (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  extent : start + 453 ≤ image.size
  select : Code image start (registerCode 0x89 3 6)
  find : FindPlaced image condition (start + 3)
  again : Code image (start + 88) (registerCode 0x89 3 6)
  step : Placed image (start + 91) finished
  turns : PairPlaced image (start + 145) (start + 299) (start + 453) finished

theorem meetBytes_of_emitted (image : NativeImage.View) (condition : Comparison) (start finished : ℕ)
    (extent : start + 453 ≤ image.size) (target : finished ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emitMeet condition start finished)) : MeetBytes image condition start finished := by
  obtain ⟨select, code⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  obtain ⟨find, code⟩ := NativeWords.code_append (show Code image (start + 3) (_ ++ _) from code)
  rw [emitFind_size] at code
  obtain ⟨again, code⟩ := NativeWords.code_append (show Code image (start + 88) (_ ++ _) from code)
  obtain ⟨step, code⟩ := NativeWords.code_append (show Code image (start + 91) (_ ++ _) from code)
  rw [NativePostingCursor.emit_size] at code
  obtain ⟨second, first⟩ := NativeWords.code_append (show Code image (start + 145) (_ ++ _) from code)
  rw [emitTurn_size] at first
  exact ⟨extent, select, findPlaced_of_emitted image condition _ (by omega) short find, again,
    NativePostingCursor.placed_of_emitted image (start + 91) finished (by omega) target short step,
    turnPlaced_of_emitted image 14 (by omega) target (by omega) short (.inl ⟨rfl, rfl, rfl⟩) second,
    turnPlaced_of_emitted image 3 (by omega) target (by omega) short (.inr ⟨rfl, rfl, rfl⟩) first⟩

/-- **A search for a common key**: the place for no answer lies outside the bytes and apart
from the place behind them, which is the exit with an answer. What an exit inside the bytes
can do is shown by `Controls.exit_inside_never_leaves`. -/
structure MeetPlaced (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  bytes : MeetBytes image condition start finished
  leaves : finished < start ∨ start + 453 < finished

section Meet

variable {K : Type*} [LinearOrder K]

/-- The first window as a seeker of its labels. -/
abbrev Labelled.seeker {index : PackedIndex.Layout} {bucket : ℕ} {window : Window index bucket} {L : Labelling K ℕ}
    {labels : List K} (labelled : Labelled window L labels) : Seeker K :=
  ofSorted labels (labelled.ascends.imp le_of_lt)

/-- The labels of the first window whose ordinal stands in the second one. -/
abbrev shared {x y : Place} {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) : Seeker K :=
  common labelled.seeker (ofSorted (ordinals y.window) sorted) L

/-- The searches after the first one that a search at `b` makes. -/
abbrev turnsAt {x y : Place} {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (b : Bound K) : List (Side × ℕ) :=
  changes labelled.seeker (ofSorted (ordinals y.window) sorted) L b

/-- **The exact count of one search from where the first header stands**: 11 instructions for
the step of the first cursor if it has an entry left and 6 if not, and the turns. -/
def nextCost {x y : Place} {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (b : Bound K) : ℕ :=
  (if (labelled.seeker.seek b).isSome then 11 else 6) + ((turnsAt labelled sorted b).map (sideCost x y)).sum

/-- **One search for a common key, from where the first header stands.** After `nextCost`
instructions the bytes have the least label past the bound whose ordinal stands in the
second window: the entry is in `r10`, the first header is just behind it, the second just
behind the first place of this ordinal in the second window, and control is behind the
bytes. Or there is none and control is at `finished`. -/
theorem next_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {x y : Place} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetBytes image condition start finished)
    {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {b : Bound K} {before : Native}
    (point : At image before base (start + 88)) (controls : Controls before) (stands : PairStands x y labels b before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (nextCost labelled sorted b)).run before = .ok () after ∧
      Frame turnClobbers (x.position ∪ y.position) before after ∧
      match (shared labelled sorted).seek b with
      | some z => Offers x.header x.region x.window labels z after ∧ PairStands x y labels (.gt z) after ∧
          Nonempty (At image after base (start + 453)) ∧ y.Reader (boundary y.window (.ge (L.value z)) + 1) after
      | none => (∃ last, (shared labelled sorted).seek last = none ∧ PairStands x y labels last after) ∧
          Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨rbx, r14, one, ⟨pos, means, reader⟩, held⟩ := stands
  obtain ⟨chosen, selectRun, selectFrame, rsi, ⟨atStep⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 3 6 _ rbx code.again
  have through := X86StateFrame.registerOnly selectFrame
  have rbx' := (through.lookup 3 (by decide)).trans rbx
  have r14' := (through.lookup 14 (by decide)).trans r14
  have one' := (through.lookup 13 (by decide)).trans one
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := fetched_label (X86Shift.linkedHandlers other) extra vector x.header
    x.region x.window atStep (controls.transport through (by decide)) code.step rsi one'
    (reader.kept through (Place.Spared.empty x)) beside.codeFirst beside.ownFirst labelled.ascends labelled.covers means
  have wrote : NativePostingCursor.writes x.header x.window pos ⊆ x.position := by
    unfold NativePostingCursor.writes
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  have narrow := stepFrame.mono (Finset.Subset.refl _) wrote
  have rbx'' := (narrow.lookup 3 (by decide)).trans rbx'
  have r14'' := (narrow.lookup 14 (by decide)).trans r14'
  have one'' := (narrow.lookup 13 (by decide)).trans one'
  have held' := (held.kept through (Place.Spared.empty y)).kept narrow beside.secondSpared
  have wide : Frame turnClobbers (x.position ∪ y.position) before stepped :=
    (through.trans narrow).mono (by decide) (by rw [Finset.empty_union]; exact Finset.subset_union_left)
  have sofar := fetches_then 1 _ before chosen stepped selectRun stepRun
  rw [← alternate_eq]
  change match labelled.seeker.seek b with | some k => _ | none => _ at reached
  cases answer : labelled.seeker.seek b with
  | none =>
    rw [answer] at reached
    obtain ⟨atEnd, ready, finish⟩ := reached
    rw [NativePostingCursor.cost, ite_eq_right (by omega)] at sofar
    refine ⟨stepped, ?_, wide, ⟨b, common_seek_of_none _ _ _ answer, rbx'', r14'', one'', ⟨pos, means, ready⟩, held'⟩, finish⟩
    rw [nextCost, answer, turnsAt, changes_of_none _ _ _ answer]
    exact sofar
  | some k =>
    rw [answer] at reached
    obtain ⟨inside, rfl, r10, next, moved, ⟨atTurn⟩⟩ := reached
    have within : pos < labels.length := labelled.covers.symm ▸ inside
    rw [NativePostingCursor.cost, ite_eq_left inside] at sofar
    have value : Holds stepped 10 (L.value labels[pos]) :=
      ⟨_, r10, by rw [labelled.value within ((ordinals_length x.window).symm ▸ inside), ordinals_getElem x.window inside]⟩
    obtain ⟨after, chaseRun, chaseFrame, outcome⟩ := chase_fetched other extra vector beside code.turns labelled sorted
      (List.getElem?_eq_getElem within) atTurn
      ((controls.transport through (by decide)).transport narrow NativePostingCursor.clobbers_data) rbx'' r14'' one'' value
      moved held'
    refine ⟨after, ?_, (wide.trans chaseFrame).mono (by simp) (by simp), outcome⟩
    rw [nextCost, answer, turnsAt, changes_of_some _ _ _ answer]
    exact fetches_then 11 _ before stepped after sofar chaseRun

/-- **From the first byte: the bound of the caller's choice.** The key is in `r9`, and the
comparison and the key test the bound `b` on ordinals. After `findCost + 1` instructions the
machine is at `start + 88` and the first header stands at `b`. -/
theorem prelude_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {x y : Place} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetBytes image condition start finished)
    {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels) {b : Bound ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before) (rbx : lookup before 3 = some x.header.pointer)
    (r14 : lookup before 14 = some y.header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (tests : Tests condition key b)
    (first : x.Holds before) (second : y.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (findCost x.window b + 1)).run before = .ok () after ∧
      Frame turnClobbers (x.position ∪ y.position) before after ∧
      PairStands x y labels (L.lift b) after ∧ Nonempty (At image after base (start + 88)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨chosen, selectRun, selectFrame, rsi, ⟨atFind⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 3 6 _ rbx code.select
  have through := X86StateFrame.registerOnly selectFrame
  obtain ⟨after, findRun, findFrame, ready, finish⟩ := fetched_find other extra vector x.header x.region x.window atFind
    (controls.transport through (by decide)) code.find rsi ((through.lookup 13 (by decide)).trans one)
    ((through.lookup 9 (by decide)).trans held) (first.kept through (Place.Spared.empty x)) beside.codeFirst beside.ownFirst
    tests
  refine ⟨after, ?_, (through.trans findFrame).mono (by decide)
      (by rw [Finset.empty_union]; exact Finset.subset_union_left),
    ⟨(findFrame.lookup 3 (by decide)).trans ((through.lookup 3 (by decide)).trans rbx),
      (findFrame.lookup 14 (by decide)).trans ((through.lookup 14 (by decide)).trans r14),
      (findFrame.lookup 13 (by decide)).trans ((through.lookup 13 (by decide)).trans one),
      ⟨_, labelled.standsFor b, ready⟩, (second.kept through (Place.Spared.empty y)).kept findFrame beside.secondSpared⟩, finish⟩
  rw [Nat.add_comm]
  exact fetches_then 1 _ before chosen after selectRun findRun

/-! ## The search and its loop, as search code -/

/-- The bytes from `start + 88` on, as search code for the shared labels. -/
noncomputable def meetCode (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (image : NativeImage.View) (base : BitVec 48) (start finished : ℕ) {x y : Place} {L : Labelling K ℕ} {labels : List K}
    (labelled : Labelled x.window L labels) (sorted : (ordinals y.window).Pairwise (· ≤ ·)) : SeekCode K where
  opcodes := searchHandlers other extra
  vectors := vector
  image := image
  base := base
  entry := start + 88
  found := start + 453
  ended := finished
  stands := PairStands x y labels
  offers := Offers x.header x.region x.window labels
  cost := nextCost labelled sorted
  registers := turnClobbers
  bytes := x.position ∪ y.position

/-- **The bytes search the seeker of the shared labels**: the entries of the first window
whose ordinal stands in the second one, each with its label. -/
theorem meetCode_searches (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {x y : Place} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetBytes image condition start finished)
    {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) :
    (meetCode other extra vector image base start finished labelled sorted).Searches (shared labelled sorted) := by
  rintro b before ⟨⟨point⟩, ⟨controls⟩⟩ stands
  obtain ⟨after, ran, frame, reached⟩ := next_fetched other extra vector beside code labelled sorted point controls stands
  have known : Nonempty (Controls after) := ⟨controls.transport frame turnClobbers_data⟩
  refine ⟨after, ⟨ran, frame⟩, ?_⟩
  cases answer : (shared labelled sorted).seek b with
  | none => rw [answer] at reached; exact ⟨reached.1, reached.2, known⟩
  | some z => rw [answer] at reached; exact ⟨reached.1, reached.2.1, reached.2.2.1, known⟩

/-- The bytes with a jump back from the exit with an answer to `start + 88`: 458 bytes. -/
def emitMeetLoop (condition : Comparison) (start finished : ℕ) : List ℕ :=
  emitMeet condition start finished ++ X86UnconditionalJump.Block.code (jumpDelta (start + 453) (start + 88))

theorem emitMeetLoop_size (condition : Comparison) (start finished : ℕ) :
    (emitMeetLoop condition start finished).length = 458 := by
  rw [emitMeetLoop, List.length_append, emitMeet_size]
  rfl

/-- The loop in an image, with the place where it leaves outside of all its bytes. -/
structure MeetLoop (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  bytes : MeetBytes image condition start finished
  back : Jump image (start + 453) (start + 88)
  leaves : finished < start ∨ start + 458 ≤ finished

theorem meetLoop_of_emitted (image : NativeImage.View) (condition : Comparison) (start finished : ℕ)
    (extent : start + 458 ≤ image.size) (target : finished ≤ image.size)
    (leaves : finished < start ∨ start + 458 ≤ finished) (short : image.size < 2 ^ 31)
    (code : Code image start (emitMeetLoop condition start finished)) : MeetLoop image condition start finished := by
  obtain ⟨bytes, back⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  rw [emitMeet_size] at back
  exact ⟨meetBytes_of_emitted image condition start finished (by omega) target short bytes,
    jumpPlaced_of_emitted (by omega) (by omega) short back, leaves⟩

/-- The jump back is a pause of one instruction. -/
theorem meet_returns (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {x y : Place} {start finished : ℕ}
    (back : Jump image (start + 453) (start + 88)) {L : Labelling K ℕ} {labels : List K}
    (labelled : Labelled x.window L labels) (sorted : (ordinals y.window).Pairwise (· ≤ ·)) :
    (meetCode other extra vector image base start finished labelled sorted).Returns fun _ => 1 := by
  rintro k before ⟨⟨point⟩, ⟨controls⟩⟩ _ ⟨rbx, r14, one, ⟨pos, means, reader⟩, held⟩
  obtain ⟨after, ran, jumped, there⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point back
  have frame := X86StateFrame.registerOnly jumped
  have narrow : ({.rip} : Finset Register) ⊆ turnClobbers := by decide
  exact ⟨after, ⟨ran, frame.mono narrow (Finset.empty_subset _)⟩,
    ⟨(frame.lookup 3 (by decide)).trans rbx, (frame.lookup 14 (by decide)).trans r14, (frame.lookup 13 (by decide)).trans one,
      ⟨pos, means, reader.kept frame (Place.Spared.empty x)⟩, held.kept frame (Place.Spared.empty y)⟩,
    there, ⟨controls.transport frame (by decide)⟩⟩

end Meet

/-! ## What it costs -/

/-- One search in either window, with the comparison of its answer, costs at most this. -/
def turnPrice (x y : Place) : ℕ := 12 * (Nat.log 2 (max x.window.count y.window.count) + 1) + 20

theorem sideCost_le (x y : Place) (turn : Side × ℕ) : sideCost x y turn ≤ turnPrice x y := by
  have first := Nat.log_mono_right (b := 2) (le_max_left x.window.count y.window.count)
  have second := Nat.log_mono_right (b := 2) (le_max_right x.window.count y.window.count)
  obtain ⟨side, v⟩ := turn
  unfold turnPrice
  cases side with
  | first => have paid := turnCost_le x v; change turnCost x v ≤ _; omega
  | second => have paid := turnCost_le y v; change turnCost y v ≤ _; omega

/-- **The cost of a search grows with its changes of side.** The lengths of the windows enter
only through their logarithm. -/
theorem nextCost_le {K : Type*} [LinearOrder K] {x y : Place} {L : Labelling K ℕ} {labels : List K}
    (labelled : Labelled x.window L labels) (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (b : Bound K) :
    nextCost labelled sorted b ≤ 11 + (turnsAt labelled sorted b).length * turnPrice x y := by
  have turns : ((turnsAt labelled sorted b).map (sideCost x y)).sum ≤ (turnsAt labelled sorted b).length * turnPrice x y := by
    have each := List.sum_le_length_nsmul ((turnsAt labelled sorted b).map (sideCost x y)) (turnPrice x y) (by
      intro cost member
      obtain ⟨turn, _, rfl⟩ := List.mem_map.mp member
      exact sideCost_le x y turn)
    simpa using each
  unfold nextCost
  split <;> omega

/-! ## The ordinals that stand in both windows -/

section Ordinals

variable {x y : Place}

/-- The algebra's intersection of the two windows, as sets of ordinals. The first window
strictly ascends. In the second an ordinal may be repeated: it is only asked whether it is
there. -/
abbrev bothWindows (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·)) :
    Seeker ℕ :=
  (postings x.window ascends).inter (ofSorted (ordinals y.window) sorted)

theorem mem_bothWindows (ascends : (ordinals x.window).Pairwise (· < ·))
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (k : ℕ) :
    k ∈ (bothWindows ascends sorted).keys ↔ k ∈ ordinals x.window ∧ k ∈ ordinals y.window := by
  simp

/-- The searches after the first one that a call at `b` makes, each on the other side than the
one before it. -/
abbrev changesAt (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))
    (b : Bound ℕ) : List (Side × ℕ) :=
  turnsAt (ordinals_labelled ascends) sorted b

/-- **The exact count of one call at `b`**: the first window's position is found, its cursor
makes a step, and each change of side costs its turn. It depends on the two windows and the
bound, not on where a reader was before. -/
def callCost (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))
    (b : Bound ℕ) : ℕ :=
  findCost x.window b + 1 + nextCost (ordinals_labelled ascends) sorted b

/-- **A call costs one price for each change of side and one more**, and the price is a
logarithm of the longer window. -/
theorem callCost_le (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))
    (b : Bound ℕ) : callCost ascends sorted b ≤ ((changesAt ascends sorted b).length + 1) * turnPrice x y := by
  have found := findCost_le x.window b
  have longer := Nat.log_mono_right (b := 2) (le_max_left x.window.count y.window.count)
  have turns : nextCost (ordinals_labelled ascends) sorted b ≤
      11 + (changesAt ascends sorted b).length * turnPrice x y := nextCost_le _ sorted b
  have price : findCost x.window b + 12 ≤ turnPrice x y := by unfold turnPrice; omega
  rw [Nat.add_mul, Nat.one_mul]
  unfold callCost
  omega

/-- **If the first window lies below the second, a call costs at most three prices**, however
long the two windows are. -/
theorem callCost_of_below (ascends : (ordinals x.window).Pairwise (· < ·))
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (apart : ∀ k ∈ ordinals x.window, ∀ l ∈ ordinals y.window, k < l)
    (b : Bound ℕ) : callCost ascends sorted b ≤ 3 * turnPrice x y := by
  have few := changes_of_below (ordinals_labelled ascends).seeker (ofSorted (ordinals y.window) sorted) .same
    (fun k held l other => apart k (List.mem_toFinset.mp held) l (List.mem_toFinset.mp other)) b
  exact (callCost_le ascends sorted b).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right few 1))

/-- A cut of the ordinals into blocks that follow each other, none with entries of both
windows, unless all of them are one ordinal that stands in both. -/
theorem cut_of_windows (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))
    {B : Type*} [PartialOrder B] {block : ℕ → B} (ordered : Monotone block)
    (parts : ∀ k ∈ ordinals x.window, ∀ l ∈ ordinals y.window, block k = block l → k = l) :
    Cut (postings x.window ascends) (ofSorted (ordinals y.window) sorted) .same block :=
  ⟨ordered, fun k held l other => parts k (List.mem_toFinset.mp held) l (List.mem_toFinset.mp other)⟩

/-- **With `m` blocks a call costs at most `m + 1` prices**, however long the windows are. -/
theorem callCost_le_of_cut (ascends : (ordinals x.window).Pairwise (· < ·))
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {m : ℕ} {block : ℕ → Fin m} (ordered : Monotone block)
    (parts : ∀ k ∈ ordinals x.window, ∀ l ∈ ordinals y.window, block k = block l → k = l) (b : Bound ℕ) :
    callCost ascends sorted b ≤ (m + 1) * turnPrice x y :=
  (callCost_le ascends sorted b).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right ((cut_of_windows ascends sorted ordered parts).changes_le b) 1))

/-- What the 59 bytes of `emitLoop` pay to walk through a whole window: 11 instructions for
each entry and 5 to see the end. -/
def walkCost (p : Place) : ℕ := 11 * p.window.count + 5

/-- **The walk**: entered with the header at the front, the loop of one window leaves after
`walkCost` instructions. On its way it hands over every entry of this window and compares it
with nothing. -/
theorem walk_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (p : Place) {start finished : ℕ} (code : LoopPlaced image start finished)
    {before : Native} (point : At image before base start) (controls : Controls before) (safe : CodeApart image base p.position)
    (own : ∀ i : Fin p.capacity, Disjoint (footprint ((p.region.wordCell i).cell 0).address) p.position)
    (ascends : (ordinals p.window).Pairwise (· < ·))
    (stands : Stands p.header p.region p.window (ordinals p.window) .all before) :
    letI : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (walkCost p)).run before = .ok () after ∧ Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := NativePostingCursor.handlers other extra
  let : VectorOpcodeHandlers := vector
  have whole : (postings p.window ascends).drain .all = ordinals p.window := postings_drain p.window ascends (standsFor_all _)
  obtain ⟨after, ran, _, reached⟩ := loop_drains (n := p.window.count) other extra vector p.header p.region p.window point
    controls code safe own ascends stands (by rw [whole, ordinals_length])
  rw [whole] at ran reached
  rw [ordinals_length, ite_eq_right (lt_irrefl _)] at ran
  rw [List.getElem?_eq_none (ordinals_length _).le] at reached
  exact ⟨after, ran, reached⟩

/-- **When a call beats a walk**: if it changes sides at most `c` times, as soon as `c + 1`
prices are below the walk through the first window. -/
theorem callCost_lt_walk (ascends : (ordinals x.window).Pairwise (· < ·))
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {b : Bound ℕ} {c : ℕ}
    (few : (changesAt ascends sorted b).length ≤ c) (long : (c + 1) * turnPrice x y < walkCost x) :
    callCost ascends sorted b < walkCost x :=
  ((callCost_le ascends sorted b).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right few 1))).trans_lt long

/-- **When it does not**: a call that changes sides at least as often as the first window has
entries costs more than the walk, however little each of its searches costs. -/
theorem walkCost_lt_callCost (ascends : (ordinals x.window).Pairwise (· < ·))
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {b : Bound ℕ}
    (many : x.window.count ≤ (changesAt ascends sorted b).length) : walkCost x < callCost ascends sorted b := by
  have found := le_findCost x.window b
  have paid : (changesAt ascends sorted b).length * 13 ≤ ((changesAt ascends sorted b).map (sideCost x y)).sum := by
    have each := List.length_nsmul_le_sum ((changesAt ascends sorted b).map (sideCost x y)) 13 (by
      intro cost member
      obtain ⟨⟨side, v⟩, _, rfl⟩ := List.mem_map.mp member
      cases side with
      | first => exact le_turnCost x v
      | second => exact le_turnCost y v)
    simpa using each
  have total : callCost ascends sorted b = findCost x.window b + 1 +
      ((if ((ordinals_labelled ascends).seeker.seek b).isSome then 11 else 6) +
        ((changesAt ascends sorted b).map (sideCost x y)).sum) := rfl
  rw [total]
  unfold walkCost
  split <;> omega

/-- **One call of the bytes is one search of the algebra's intersection, at a bound of the
caller's choice.** The caller has the two headers' pointers in `rbx` and `r14`, 1 in `r13`,
and the bound as the key in `r9` together with the comparison. After `callCost` instructions
`r10` holds the least ordinal that stands in both windows and that `b` admits, the reader
stands at `gt` of it, and control is behind the bytes; or there is no such ordinal and
control is at `finished`. Nothing is asked of the two headers' position words.

This is the intersection of two sets of ordinals. It is not the join of two bags, which has a
pair for every two equal entries: that join has to match the groups of equal keys first and
then take the product of the occurrences on both sides. The frame compares the states at the
two ends of the run. -/
theorem fetched_intersection (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetPlaced image condition start finished)
    (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))
    {before : Native} (point : At image before base start) (controls : Controls before)
    (rbx : lookup before 3 = some x.header.pointer) (r14 : lookup before 14 = some y.header.pointer)
    (one : lookup before 13 = some 1) {key : Word} (held : lookup before 9 = some key)
    {b : Bound ℕ} (tests : Tests condition key b) (first : x.Holds before) (second : y.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    callCost ascends sorted b ≤ ((changesAt ascends sorted b).length + 1) * turnPrice x y ∧
    ∃ after, (fetches (callCost ascends sorted b)).run before = .ok () after ∧
      Frame turnClobbers (x.position ∪ y.position) before after ∧
      match (bothWindows ascends sorted).seek b with
      | some k => Holds after 10 k ∧ PairStands x y (ordinals x.window) (.gt k) after ∧
          Nonempty (At image after base (start + 453))
      | none => Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  refine ⟨callCost_le ascends sorted b, ?_⟩
  obtain ⟨there, findRun, findFrame, stands, ⟨atNext⟩⟩ := prelude_fetched other extra vector beside code.bytes
    (ordinals_labelled ascends) point controls rbx r14 one held tests first second
  obtain ⟨after, ran, frame, reached⟩ := next_fetched other extra vector beside code.bytes (ordinals_labelled ascends) sorted
    atNext (controls.transport findFrame turnClobbers_data) stands
  refine ⟨after, fetches_then _ _ before there after findRun ran, (findFrame.trans frame).mono (by simp) (by simp), ?_⟩
  have same : (shared (ordinals_labelled ascends) sorted).seek (Labelling.same.lift b) = (bothWindows ascends sorted).seek b :=
    common_same _ _ b
  rw [same] at reached
  cases answer : (bothWindows ascends sorted).seek b with
  | none => rw [answer] at reached; exact reached.2
  | some k => rw [answer] at reached; exact ⟨reached.1.holds, reached.2.1, reached.2.2.1⟩

/-- **The caller can read the answer.** At the end of a call control is behind the bytes with
`k` in `r10` exactly when the intersection answers `k` at `b`. -/
theorem intersection_reads_iff (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetPlaced image condition start finished)
    (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))
    {before state : Native} (point : At image before base start) (controls : Controls before)
    (rbx : lookup before 3 = some x.header.pointer) (r14 : lookup before 14 = some y.header.pointer)
    (one : lookup before 13 = some 1) {key : Word} (held : lookup before 9 = some key)
    {b : Bound ℕ} (tests : Tests condition key b) (first : x.Holds before) (second : y.Holds before)
    (ran : letI : OtherOpcodeHandlers := searchHandlers other extra
      letI : VectorOpcodeHandlers := vector
      (fetches (callCost ascends sorted b)).run before = .ok () state) (k : ℕ) :
    Nonempty (At image state base (start + 453)) ∧ Holds state 10 k ↔ (bothWindows ascends sorted).seek b = some k := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨_, there, run, _, reached⟩ := fetched_intersection other extra vector beside code ascends sorted point controls rbx
    r14 one held tests first second
  obtain rfl := X86FuelPrefix.fetches_deterministic _ before state there ran run
  cases answer : (bothWindows ascends sorted).seek b with
  | some l =>
    rw [answer] at reached
    constructor
    · exact fun ⟨_, other⟩ => congrArg some (reached.1.unique other)
    · rintro same
      cases same
      exact ⟨reached.2.2, reached.1⟩
  | none =>
    rw [answer] at reached
    refine ⟨fun ⟨atFound, _⟩ => ?_, fun impossible => (by cases impossible)⟩
    have same := at_unique atFound reached code.bytes.extent code.bytes.step.bound.2.1
    have apart := code.leaves
    omega

end Ordinals

namespace Controls

/-- Negative: the same bytes with their own second entry, `start + 88`, as the place for no
answer. When nothing is left that stands in both windows, the machine is there at the charged
time, as `next_fetched` says, and searches again. So it never leaves: after any number of
instructions there is a later time at which it is there once more. -/
theorem exit_inside_never_leaves {K : Type*} [LinearOrder K] (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48} {x y : Place} (beside : Beside image base x y)
    {condition : Comparison} {start : ℕ} (code : MeetBytes image condition start (start + 88))
    {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {b : Bound K} {before : Native}
    (point : At image before base (start + 88)) (controls : Controls before) (stands : PairStands x y labels b before)
    (nothing : (shared labelled sorted).seek b = none) (rounds : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ count after, rounds ≤ count ∧ (fetches count).run before = .ok () after ∧
      Nonempty (At image after base (start + 88)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  induction rounds generalizing b before with
  | zero => exact ⟨0, before, le_rfl, X86FuelPrefix.fetches_zero before, ⟨point⟩⟩
  | succ rounds ih =>
    obtain ⟨again, ran, frame, reached⟩ := next_fetched other extra vector beside code labelled sorted point controls stands
    rw [nothing] at reached
    obtain ⟨⟨last, left, stands'⟩, ⟨atEntry⟩⟩ := reached
    obtain ⟨count, after, many, rest, finish⟩ := ih atEntry (controls.transport frame turnClobbers_data) stands' left
    have paid : 6 ≤ nextCost labelled sorted b := by unfold nextCost; split <;> omega
    exact ⟨nextCost labelled sorted b + count, after, by omega, fetches_then _ _ before again after ran rest, finish⟩

end Controls

end Mettapedia.Machines.TIsa.Cursors
