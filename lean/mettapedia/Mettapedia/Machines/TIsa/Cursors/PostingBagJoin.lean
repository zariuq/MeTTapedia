module

public import Mettapedia.Machines.TIsa.Cursors.BagJoin
public import Mettapedia.Machines.TIsa.Cursors.JoinInBytes
public import Mettapedia.Machines.TIsa.Cursors.ValueColumn

/-!
# The join of two bags, in bytes

657 bytes join two windows of keys, each with a column of values beside it. For every two
entries with the same key they hand over the pair of their values. They run in the way in which
the algebra's `bagJoin` is made: first a key that both windows hold, then the product of its two
groups.

The bytes have two entries.

* At `start + 144` begins the search for the first answer, at a bound on the keys that the
  caller chooses (`begin_fetched`).
* At `start` begins the search for the next answer, from the one that the machine holds
  (`advance_fetched`). Within a row only the second header makes a step. At the end of a row the
  first header makes one, and if its entry has the same key, the second header goes back to the
  first place of this key, with one store and without a search. Only at the end of a group are
  the two windows searched for the next common key, by the bytes of `PostingIntersection`.

A run from an entry to an exit is one search of `bagJoin`, and its count is exact: 21
instructions within a row, at most 36 from one row to the next, and at the end of a group the
changes of side besides (`advanceCost`, `beginCost`, `turnsCost`). With an answer the machine
holds what `Shown` says: the key in `rbp`, both headers just behind their entries, the start of
the group in `r12`, and the two values in `r8` and `r9`. `joinCode_searches` packs this for
`SeekCode`; `BagJoinInBytes` reads the theorems about drains off it, with the cost of a whole
join.

**What is asked.** The keys of both windows ascend. They may be repeated, on both sides: that is
what a join of bags is about. Without the order an answer can be missed
(`MatchExamples.unsorted_index_misses`), or the same answer can come again and again for ever
(`MatchExamples.unsorted_first_never_ends`). The code, the headers, the keys and the values lie apart
as far as the two position words are concerned, which are all that the bytes write
(`ColumnsBeside`).

**What is not said.** The theorems speak about the two ends of a search. They do not say where
control is in between, and a frame compares the states at the ends. The place for no answer must
lie outside the bytes (`JoinLoop`); what an exit inside them can do is shown by
`Controls.exit_inside_never_leaves`. No index arithmetic is shared by the two windows: each
halving stays in its own window, where the sum of the two ends does not wrap.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart Reads footprint)
open X86PlacedScalar (Code CompareBranch Jump registerCode jumpDelta)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches fetches_then)
open StoreInstructions
open NativePostingCursor (Placed)
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-! ## The bytes -/

/-- Stores go through `r14`, the second header, whose first word is its position. -/
def rewind : X86PlacedMemory.Encoding := .direct 14 (by decide) (by decide)

abbrev joinClobbers : Finset Register := {.rcx, .r8, .rdx, .rax, .r9, .r10, .r11, .rsi, .rbp, .r12, .rflags, .rip}
theorem joinClobbers_data : joinClobbers ⊆ dataRegisters := by decide

/-- 657 bytes with two entries.

At `start`, for the answer after the last one: a step of the second header (66 bytes); if its
entry is not the current key, a step of the first (78 bytes), and if that is the current key,
the second header goes back to the first place of the key, by one store.

At `start + 144`, for the first answer: the search for a common key of `emitMeet` (453 bytes),
which the step of the first header joins at `start + 289` when the key is a new one. The new key
goes to `rbp`, and the second header's position, which is behind the first place of the key, to
`r12` (10 bytes).

The last 50 bytes fetch the two values to `r8` and `r9`, and leave behind the last byte. Without
an answer the bytes leave for `finished`. -/
def emitJoin (condition : Comparison) (start finished : ℕ) : List ℕ :=
  registerCode 0x89 14 6 ++ (NativePostingCursor.emit (start + 3) (start + 66) ++
    (NativeDecisions.compareBytes .notEqual 10 5 (start + 57) (start + 607) ++
      (registerCode 0x89 3 6 ++ (NativePostingCursor.emit (start + 69) finished ++
        (NativeDecisions.compareBytes .equal 10 5 (start + 123) (start + 289) ++
          (rewind.bytes 12 0 ++ (X86UnconditionalJump.Block.code (jumpDelta (start + 139) (start + 607)) ++
            (emitMeet condition (start + 144) finished ++ (registerCode 0x89 10 5 ++
              (X86DataLoad.code true 12 14 0 ++ (emitValue 3 8 ++ emitValue 14 9)))))))))))

theorem emitJoin_size (condition : Comparison) (start finished : ℕ) :
    (emitJoin condition start finished).length = 657 := by
  have move (a b : Fin 16) : (registerCode 0x89 a b).length = 3 := rfl
  have store : (rewind.bytes 12 0).length = 7 := rfl
  have load : (X86DataLoad.code true 12 14 0).length = 7 := rfl
  have jump (a b : ℕ) : (X86UnconditionalJump.Block.code (jumpDelta a b)).length = 5 := rfl
  simp only [emitJoin, List.length_append, NativePostingCursor.emit_size, NativeDecisions.compare_size, emitMeet_size,
    emitValue_size, move, store, load, jump]

/-- The bytes in an image, wherever the place for no answer lies. -/
structure JoinBytes (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  extent : start + 657 ≤ image.size
  toSecond : Code image start (registerCode 0x89 14 6)
  along : Placed image (start + 3) (start + 66)
  same : CompareBranch image (start + 57) (start + 607) .notEqual 10 5
  toFirst : Code image (start + 66) (registerCode 0x89 3 6)
  down : Placed image (start + 69) finished
  again : CompareBranch image (start + 123) (start + 289) .equal 10 5
  rewound : Code image (start + 132) (rewind.bytes 12 0)
  joined : Jump image (start + 139) (start + 607)
  meet : MeetBytes image condition (start + 144) finished
  key : Code image (start + 597) (registerCode 0x89 10 5)
  group : Code image (start + 600) (X86DataLoad.code true 12 14 0)
  first : Code image (start + 607) (emitValue 3 8)
  second : Code image (start + 632) (emitValue 14 9)

theorem joinBytes_of_emitted (image : NativeImage.View) (condition : Comparison) (start finished : ℕ)
    (extent : start + 657 ≤ image.size) (target : finished ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emitJoin condition start finished)) : JoinBytes image condition start finished := by
  obtain ⟨toSecond, code⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  obtain ⟨along, code⟩ := NativeWords.code_append (show Code image (start + 3) (_ ++ _) from code)
  rw [NativePostingCursor.emit_size] at code
  obtain ⟨same, code⟩ := NativeWords.code_append (show Code image (start + 57) (_ ++ _) from code)
  rw [NativeDecisions.compare_size] at code
  obtain ⟨toFirst, code⟩ := NativeWords.code_append (show Code image (start + 66) (_ ++ _) from code)
  obtain ⟨down, code⟩ := NativeWords.code_append (show Code image (start + 69) (_ ++ _) from code)
  rw [NativePostingCursor.emit_size] at code
  obtain ⟨again, code⟩ := NativeWords.code_append (show Code image (start + 123) (_ ++ _) from code)
  rw [NativeDecisions.compare_size] at code
  obtain ⟨rewound, code⟩ := NativeWords.code_append (show Code image (start + 132) (_ ++ _) from code)
  obtain ⟨joined, code⟩ := NativeWords.code_append (show Code image (start + 139) (_ ++ _) from code)
  obtain ⟨meet, code⟩ := NativeWords.code_append (show Code image (start + 144) (_ ++ _) from code)
  rw [emitMeet_size] at code
  obtain ⟨key, code⟩ := NativeWords.code_append (show Code image (start + 597) (_ ++ _) from code)
  obtain ⟨group, code⟩ := NativeWords.code_append (show Code image (start + 600) (_ ++ _) from code)
  obtain ⟨first, second⟩ := NativeWords.code_append (show Code image (start + 607) (_ ++ _) from code)
  rw [emitValue_size] at second
  exact ⟨extent, toSecond, NativePostingCursor.placed_of_emitted image _ _ (by omega) (by omega) short along,
    NativeDecisions.compare_placed image _ _ _ _ _ (by omega) (by omega) short same, toFirst,
    NativePostingCursor.placed_of_emitted image _ _ (by omega) target short down,
    NativeDecisions.compare_placed image _ _ _ _ _ (by omega) (by omega) short again, rewound,
    jumpPlaced_of_emitted (by omega) (by omega) short joined,
    meetBytes_of_emitted image condition _ finished (by omega) target short meet, key, group, first, second⟩

/-! ## An answer in the machine -/

variable {x y : Place}

/-- The machine holds the answer `a`: the key is in `rbp`, both headers have just passed their
entry, and `r12` says where the second one goes for the next entry of the first window with the
same key. -/
structure Handed (x y : Place) (a : ℕ ×ₗ ℕ ×ₗ ℕ) (state : Native) : Prop where
  first : lookup state 3 = some x.header.pointer
  second : lookup state 14 = some y.header.pointer
  one : lookup state 13 = some 1
  key : Holds state 5 (ofLex a).1
  group : lookup state 12 = some (BitVec.ofNat 64 (boundary y.window (.ge (ofLex a).1) + 1))
  row : (ordinals x.window)[(positions a).1]? = some (ofLex a).1
  place : (ordinals y.window)[(positions a).2]? = some (ofLex a).1
  down : x.Reader ((positions a).1 + 1) state
  along : y.Reader ((positions a).2 + 1) state

/-- The same with the two values in `r8` and `r9`, and both columns in memory. -/
structure Shown (cx : Column x) (cy : Column y) (a : ℕ ×ₗ ℕ ×ₗ ℕ) (state : Native) : Prop where
  handed : Handed x y a state
  first : lookup state 8 = some (cx.values (positions a).1)
  second : lookup state 9 = some (cy.values (positions a).2)
  columnFirst : cx.Holds state
  columnSecond : cy.Holds state

/-- What a run of the bytes ends with: an answer at `found`, or none at `finished`. -/
def Outcome (cx : Column x) (cy : Column y) (image : NativeImage.View) (base : BitVec 48) (found finished : ℕ)
    (state : Native) : Option (ℕ ×ₗ ℕ ×ₗ ℕ) → Prop
  | some a => Shown cx cy a state ∧ Nonempty (At image state base found)
  | none => Nonempty (At image state base finished)

/-- The two windows, their columns and the code lie apart, as far as the two position words are
concerned, which are all that the code writes. -/
structure ColumnsBeside (image : NativeImage.View) (base : BitVec 48) (cx : Column x) (cy : Column y) : Prop where
  windows : Beside image base x y
  first : cx.Spared (x.position ∪ y.position)
  second : cy.Spared (x.position ∪ y.position)

theorem entry_inside {p : Place} {i k : ℕ} (entry : (ordinals p.window)[i]? = some k) : i < p.window.count := by
  have := (List.getElem?_eq_some_iff.mp entry).choose
  rwa [ordinals_length] at this

/-- The first place of a key in a window that has it. -/
theorem boundary_of_mem {p : Place} (sorted : (ordinals p.window).Pairwise (· ≤ ·)) {k : ℕ} (held : k ∈ ordinals p.window) :
    (ordinals p.window)[boundary p.window (.ge k)]? = some k ∧
      ∀ j, (ordinals p.window)[j]? = some k → boundary p.window (.ge k) ≤ j := by
  have split := (standsFor_partition p.window sorted (.ge k)).2
  have least (j : ℕ) (here : (ordinals p.window)[j]? = some k) : boundary p.window (.ge k) ≤ j := by
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp here
    exact (split j inside).mp (le_of_eq same.symm)
  obtain ⟨j, inside, same⟩ := List.getElem_of_mem held
  have before := least j (List.getElem?_eq_some_iff.mpr ⟨inside, same⟩)
  have within := before.trans_lt inside
  refine ⟨List.getElem?_eq_some_iff.mpr ⟨within, le_antisymm ?_ ((split _ within).mpr le_rfl)⟩, least⟩
  rcases before.eq_or_lt with here | earlier
  · exact le_of_eq ((by simp only [here] : (ordinals p.window)[boundary p.window (.ge k)] = (ordinals p.window)[j]).trans same)
  · exact same ▸ List.pairwise_iff_getElem.mp sorted _ j within inside earlier

/-- After its position word was written, and nothing else of it, the header stands at the new
position. -/
theorem Place.Holds.placed {p : Place} {before after : Native} {registers : Finset Register} (held : p.Holds before)
    (frame : Frame registers p.position before after)
    (own : ∀ i : Fin p.capacity, Disjoint (footprint ((p.region.wordCell i).cell 0).address) p.position)
    {pos : ℕ} (bounded : pos ≤ p.window.count) (position : Reads after (p.header.cell 0).address (BitVec.ofNat 64 pos)) :
    p.Reader pos after :=
  ⟨bounded, position, held.count.preserved frame (p.header.separate_words (by decide)),
    held.address.preserved frame (p.header.separate_words (by decide)), held.postings.kept frame own⟩

/-! ## The blocks -/

section Blocks

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
  {image : NativeImage.View} {base : BitVec 48} {condition : Comparison} {start finished : ℕ}

abbrev showClobbers : Finset Register := {.rcx, .rdx, .r8, .r9, .r10, .rip}

/-- The last 50 bytes: both values. -/
theorem values_fetched (code : JoinBytes image condition start finished) {cx : Column x} {cy : Column y}
    {a : ℕ ×ₗ ℕ ×ₗ ℕ} {before : Native} (point : At image before base (start + 607)) (controls : Controls before)
    (handed : Handed x y a before) (first : cx.Holds before) (second : cy.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 8).run before = .ok () after ∧ Frame showClobbers ∅ before after ∧
      Shown cx cy a after ∧ Nonempty (At image after base (start + 657)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨half, oneRun, oneFrame, one, ⟨atSecond⟩⟩ := value_fetched other extra vector x cx ⟨3, by decide, by decide⟩
    (by decide) (by decide) (d := 8) (by decide) (by omega) code.first point controls handed.first
    (entry_inside handed.row) handed.down first
  have oneWide : Frame showClobbers ∅ before half := oneFrame.mono (by decide) (Finset.Subset.refl _)
  obtain ⟨after, twoRun, twoFrame, two, finish⟩ := value_fetched other extra vector y cy ⟨14, by decide, by decide⟩
    (by decide) (by decide) (d := 9) (by decide) (by omega) code.second atSecond (controls.transport oneWide (by decide))
    ((oneWide.lookup 14 (by decide)).trans handed.second) (entry_inside handed.place)
    (handed.along.kept oneWide (Place.Spared.empty y)) (second.kept oneWide (Column.Spared.empty cy))
  have twoWide : Frame showClobbers ∅ half after := twoFrame.mono (by decide) (Finset.Subset.refl _)
  have whole : Frame showClobbers ∅ before after := (oneWide.trans twoWide).mono (by simp) (by simp)
  obtain ⟨word, held, same⟩ := handed.key
  exact ⟨after, fetches_then 4 4 before half after oneRun twoRun, whole,
    ⟨⟨(whole.lookup 3 (by decide)).trans handed.first, (whole.lookup 14 (by decide)).trans handed.second,
        (whole.lookup 13 (by decide)).trans handed.one, ⟨word, (whole.lookup 5 (by decide)).trans held, same⟩,
        (whole.lookup 12 (by decide)).trans handed.group, handed.row, handed.place,
        handed.down.kept whole (Place.Spared.empty x), handed.along.kept whole (Place.Spared.empty y)⟩,
      (twoFrame.lookup 8 (by decide)).trans one, two, first.kept whole (Column.Spared.empty cx),
      second.kept whole (Column.Spared.empty cy)⟩, finish⟩

/-- A new common key was found: it goes to `rbp`, the start of its group to `r12`, and both
values are fetched. -/
theorem landed_fetched (code : JoinBytes image condition start finished) (cx : Column x) (cy : Column y)
    (ySorted : (ordinals y.window).Pairwise (· ≤ ·)) {k i : ℕ} {before : Native}
    (point : At image before base (start + 597)) (controls : Controls before)
    (rbx : lookup before 3 = some x.header.pointer) (r14 : lookup before 14 = some y.header.pointer)
    (one : lookup before 13 = some 1) (answer : Holds before 10 k) (row : (ordinals x.window)[i]? = some k)
    (common : k ∈ ordinals y.window) (down : x.Reader (i + 1) before)
    (along : y.Reader (boundary y.window (.ge k) + 1) before) (first : cx.Holds before) (second : cy.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 10).run before = .ok () after ∧ Frame joinClobbers ∅ before after ∧
      Shown cx cy (paired k i (boundary y.window (.ge k))) after ∧ Nonempty (At image after base (start + 657)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨word, r10, same⟩ := answer
  obtain ⟨named, nameRun, nameFrame, rbp, ⟨atGroup⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 10 5 word r10 code.key
  have through := X86StateFrame.registerOnly nameFrame
  let loads : List (NativeLoads.Load ⟨14, by decide, by decide⟩ y.header.pointer) :=
    [⟨12, by decide, 0, y.header.cell 0, BitVec.ofNat 64 (boundary y.window (.ge k) + 1)⟩]
  have readable (op) (used : op ∈ loads) : Reads named op.cell.address op.value := by
    obtain rfl := List.mem_singleton.mp used
    exact along.position.preserved through (by simp)
  obtain ⟨kept, loadRun, loadFrame, fields, ⟨atValues⟩⟩ := NativeLoads.fetched (X86Shift.linkedHandlers other) extra vector
    atGroup (controls.transport through (by decide)) loads (show start + 597 + 3 + 7 ≤ image.size by omega) code.group
    ((through.lookup 14 (by decide)).trans r14) readable (List.pairwise_singleton _ _)
  change At image kept base (start + 607) at atValues
  change (fetches 1).run named = .ok () kept at loadRun
  have narrow : NativeLoads.clobbers loads ⊆ ({.r12, .rip} : Finset Register) := by
    simp only [loads, NativeLoads.clobbers, NativeWords.touched, NativeLoads.Load.wiring,
      Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have r12 : lookup kept 12 = some (BitVec.ofNat 64 (boundary y.window (.ge k) + 1)) := fields _ List.mem_cons_self
  have loadNarrow := loadFrame.mono narrow (Finset.Subset.refl _)
  have wide : Frame joinClobbers ∅ before kept := (through.trans loadNarrow).mono (by decide) (by simp)
  have handed : Handed x y (paired k i (boundary y.window (.ge k))) kept :=
    ⟨((through.trans loadNarrow).lookup 3 (by decide)).trans rbx, ((through.trans loadNarrow).lookup 14 (by decide)).trans r14,
      ((through.trans loadNarrow).lookup 13 (by decide)).trans one,
      ⟨word, (loadNarrow.lookup 5 (by decide)).trans rbp, same⟩, r12, row, (boundary_of_mem ySorted common).1,
      down.kept wide (Place.Spared.empty x), along.kept wide (Place.Spared.empty y)⟩
  obtain ⟨after, showRun, showFrame, shown, finish⟩ := values_fetched other extra vector code atValues
    (controls.transport wide joinClobbers_data) handed (first.kept wide (Column.Spared.empty cx))
    (second.kept wide (Column.Spared.empty cy))
  exact ⟨after, fetches_then 2 8 before kept after (fetches_then 1 1 before named kept nameRun loadRun) showRun,
    (wide.trans showFrame).mono (by decide) (by simp), shown, finish⟩

end Blocks

/-! ## The next answer on the two windows -/

section Answers

variable (xSorted : (ordinals x.window).Pairwise (· ≤ ·)) (ySorted : (ordinals y.window).Pairwise (· ≤ ·))

theorem mem_occurrences {keys : List ℕ} {k i : ℕ} : toLex (k, i) ∈ occurrences keys ↔ keys[i]? = some k := by
  rw [occurrences, List.mem_map]
  constructor
  · rintro ⟨⟨l, j⟩, member, same⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective same)
    exact List.mem_zipIdx_iff_getElem?.mp member
  · exact fun here => ⟨(k, i), List.mem_zipIdx_iff_getElem?.mpr here, rfl⟩

theorem occurrences_getElem? {keys : List ℕ} {k i : ℕ} (here : keys[i]? = some k) :
    (occurrences keys)[i]? = some (toLex (k, i)) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
  rw [List.getElem?_eq_getElem ((occurrences_length keys).symm ▸ inside), occurrences_getElem]

/-- The occurrences have the keys of the window. -/
theorem occurrences_values : (ofSorted (ordinals x.window) xSorted).keys =
    (occurrences_labelled xSorted).seeker.keys.image Labelling.tagged.value := by
  ext k
  rw [ofSorted_keys, ofSorted_keys, Finset.mem_image, List.mem_toFinset, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, here⟩
    exact ⟨toLex (k, i), List.mem_toFinset.mpr (mem_occurrences.mpr here), rfl⟩
  · rintro ⟨l, member, rfl⟩
    obtain ⟨⟨k, i⟩, rfl⟩ := toLex.surjective l
    exact ⟨i, mem_occurrences.mp (List.mem_toFinset.mp member)⟩

/-- **The next answer** is the next occurrence in the first window whose key stands in the
second, with the first place of this key there. -/
theorem bagJoin_seek {b : Bound (ℕ ×ₗ ℕ ×ₗ ℕ)} {c : Bound (ℕ ×ₗ ℕ)} {p : ℕ}
    (left : FromRow (ordinals x.window) (ordinals y.window) p b) (stands : StandsFor (occurrences (ordinals x.window)) p c) :
    (bagJoin (ordinals x.window) (ordinals y.window)).seek b =
      ((shared (occurrences_labelled xSorted) ySorted).seek c).map fun z =>
        paired (ofLex z).1 (ofLex z).2 (boundary y.window (.ge (ofLex z).1)) := by
  have admitted {i l : ℕ} (here : (ordinals x.window)[i]? = some l) : c.admits (toLex (l, i)) ↔ p ≤ i := by
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp (occurrences_getElem? here)
    rw [← same]
    exact stands i inside
  have member {i l : ℕ} (here : (ordinals x.window)[i]? = some l) (common : l ∈ ordinals y.window) :
      toLex (l, i) ∈ (shared (occurrences_labelled xSorted) ySorted).keys :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_occurrences.mpr here), List.mem_toFinset.mpr common⟩
  cases answer : (shared (occurrences_labelled xSorted) ySorted).seek c with
  | none =>
    exact seek_no_row left fun i reached l here common =>
      (shared (occurrences_labelled xSorted) ySorted).seek_none c answer _ (member here common) ((admitted here).mpr reached)
  | some z =>
    obtain ⟨⟨k, i⟩, rfl⟩ := toLex.surjective z
    have sz := (shared (occurrences_labelled xSorted) ySorted).seek_some c _ answer
    obtain ⟨labelled, common⟩ := Finset.mem_filter.mp sz.1
    have here := mem_occurrences.mp (List.mem_toFinset.mp labelled)
    obtain ⟨there, first⟩ := boundary_of_mem ySorted (List.mem_toFinset.mp common)
    refine seek_next_row xSorted left here there ((admitted here).mp sz.2.1) (fun i' reached earlier l entry both => ?_) first
    have least := sz.2.2 _ (member entry both) ((admitted entry).mpr reached)
    obtain ⟨iInside, same⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨jInside, other⟩ := List.getElem?_eq_some_iff.mp entry
    have earlier : i' < i := earlier
    have order := List.pairwise_iff_getElem.mp xSorted i' i jInside iInside earlier
    rcases Prod.Lex.toLex_le_toLex.mp least with less | ⟨_, before⟩
    · have less : k < l := less
      omega
    · have before : i ≤ i' := before
      omega

/-! ## What it costs -/

/-- The changes of side on the way to the next common key at `c`, and the ten instructions that
take it over, if there is one. -/
def turnsCost (c : Bound ℕ) : ℕ :=
  ((changes (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) .same c).map (sideCost x y)).sum +
    if (((ofSorted (ordinals x.window) xSorted).inter (ofSorted (ordinals y.window) ySorted)).seek c).isSome then 10 else 0

/-- From the end of a row on: 23 instructions if the next entry of the first window has the
same key, and else the step and the way to the next common key. -/
def downCost (k i : ℕ) : ℕ :=
  if (ordinals x.window)[i + 1]? = some k then 23
  else (if i + 1 < x.window.count then 13 else 6) + turnsCost xSorted ySorted (.gt k)

/-- **The exact count from one answer to the next.** Within a row it is 21, and at the end of a
row at most 36, unless the group of the key ends there. Only then the two windows are searched. -/
def advanceCost (a : ℕ ×ₗ ℕ ×ₗ ℕ) : ℕ :=
  if (ordinals y.window)[(positions a).2 + 1]? = some (ofLex a).1 then 21
  else (if (positions a).2 + 1 < y.window.count then 13 else 6) + downCost xSorted ySorted (ofLex a).1 (positions a).1

/-- **The exact count to the first answer** at `b`: the position of `b`, a step, and the way to
the next common key. -/
def beginCost (b : Bound ℕ) : ℕ :=
  findCost x.window b + 1 + (if boundary x.window b < x.window.count then 11 else 6) + turnsCost xSorted ySorted b

/-- Where the first window ends, no side is changed. -/
theorem turnsCost_of_none {c : Bound ℕ} (nothing : (ofSorted (ordinals x.window) xSorted).seek c = none) :
    turnsCost xSorted ySorted c = 0 := by
  have none_ : ((ofSorted (ordinals x.window) xSorted).inter (ofSorted (ordinals y.window) ySorted)).seek c = none := by
    rw [← common_same]
    exact common_seek_of_none _ _ _ nothing
  rw [turnsCost, changes_of_none _ _ _ nothing, none_]
  rfl

/-- Behind the last entry with the key `k` the first window stands at `gt k`. -/
theorem seek_after_key {k i : ℕ} (row : (ordinals x.window)[i]? = some k) (new : (ordinals x.window)[i + 1]? ≠ some k) :
    (ofSorted (ordinals x.window) xSorted).seek (.gt k) = (ordinals x.window)[i + 1]? := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp row
  refine seek_of_standsFor xSorted ((standsFor_next_iff xSorted inside).mpr fun more => ?_)
  refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp xSorted i (i + 1) inside more (Nat.lt_succ_self i)) fun same => new ?_
  rw [List.getElem?_eq_getElem more, ← same]

end Answers

/-! ## One run is one search -/

section Runs

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
  {image : NativeImage.View} {base : BitVec 48} {condition : Comparison} {start finished : ℕ} {cx : Column x} {cy : Column y}
  (xSorted : (ordinals x.window).Pairwise (· ≤ ·)) (ySorted : (ordinals y.window).Pairwise (· ≤ ·))

theorem joinBytes_wide {registers : Finset Register} {bytes : Finset ℕ} {before after : Native}
    (frame : Frame registers bytes before after) (few : registers ⊆ joinClobbers) (own : bytes ⊆ x.position ∪ y.position) :
    Frame joinClobbers (x.position ∪ y.position) before after := frame.mono few own

/-- **The way to the next common key**, from the entry `v` that the first header has just read.
It is the least one from the bound `c` on in the first window. -/
theorem turned_fetched (code : JoinBytes image condition start finished) (beside : ColumnsBeside image base cx cy)
    {v pos : ℕ} (here : (ordinals x.window)[pos]? = some v) {before : Native} (point : At image before base (start + 289))
    (controls : Controls before) (rbx : lookup before 3 = some x.header.pointer)
    (r14 : lookup before 14 = some y.header.pointer) (one : lookup before 13 = some 1) (brought : Holds before 10 v)
    (reader : x.Reader (pos + 1) before) (held : y.Holds before) (first : cx.Holds before) (second : cy.Holds before)
    {c : Bound ℕ} (asked : (ofSorted (ordinals x.window) xSorted).seek c = some v) {b : Bound (ℕ ×ₗ ℕ ×ₗ ℕ)}
    (left : FromRow (ordinals x.window) (ordinals y.window) pos b) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (turnsCost xSorted ySorted c)).run before = .ok () after ∧
      Frame joinClobbers (x.position ∪ y.position) before after ∧
      Outcome cx cy image base (start + 657) finished after ((bagJoin (ordinals x.window) (ordinals y.window)).seek b) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have labelled := occurrences_labelled xSorted
  have label := occurrences_getElem? here
  obtain ⟨middle, chaseRun, chaseFrame, outcome⟩ := chase_fetched other extra vector beside.windows code.meet.turns labelled
    ySorted label point controls rbx r14 one brought reader held
  -- the chase by occurrences is the chase by keys
  obtain ⟨searches, ends⟩ := chase_values (Y := ofSorted (ordinals y.window) ySorted) (occurrences_values xSorted) (toLex (v, pos))
  have stands : StandsFor (occurrences (ordinals x.window)) pos (.ge (toLex (v, pos))) := by
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp label
    intro i within
    rw [← same]
    constructor
    · intro reached
      by_contra earlier
      exact absurd reached (not_le_of_gt (List.pairwise_iff_getElem.mp labelled.ascends i pos within inside (by omega)))
    · intro after
      rcases after.eq_or_lt with rfl | later
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp labelled.ascends pos i inside within later)
  have found : (shared labelled ySorted).seek (.ge (toLex (v, pos))) =
      (chase labelled.seeker (ofSorted (ordinals y.window) ySorted) .tagged (toLex (v, pos))).1 := by
    rw [← alternate_eq, show labelled.seeker.seek (.ge (toLex (v, pos))) = some (toLex (v, pos)) from
      (seek_of_standsFor _ stands).trans label]
    rfl
  have keys : ((ofSorted (ordinals x.window) xSorted).inter (ofSorted (ordinals y.window) ySorted)).seek c =
      (chase labelled.seeker (ofSorted (ordinals y.window) ySorted) .tagged (toLex (v, pos))).1.map Labelling.tagged.value := by
    rw [← common_same, ← alternate_eq, asked]
    exact ends.symm
  have cost : turnsCost xSorted ySorted c =
      ((chase labelled.seeker (ofSorted (ordinals y.window) ySorted) .tagged (toLex (v, pos))).2.map (sideCost x y)).sum +
        if (chase labelled.seeker (ofSorted (ordinals y.window) ySorted) .tagged (toLex (v, pos))).1.isSome then 10 else 0 := by
    rw [turnsCost, changes_of_some _ _ _ asked, keys, Option.isSome_map, searches]
    rfl
  rw [bagJoin_seek xSorted ySorted left stands, found, cost]
  have wide := joinBytes_wide chaseFrame (by decide) (Finset.Subset.refl _)
  cases ended : (chase labelled.seeker (ofSorted (ordinals y.window) ySorted) .tagged (toLex (v, pos))).1 with
  | none =>
    rw [ended] at outcome
    exact ⟨middle, chaseRun, wide, outcome.2⟩
  | some z =>
    obtain ⟨⟨k, i⟩, rfl⟩ := toLex.surjective z
    rw [ended] at outcome
    obtain ⟨⟨i', inside, entry, word, ready⟩, stood, ⟨atLanding⟩, along⟩ := outcome
    obtain ⟨within, same⟩ := List.getElem?_eq_some_iff.mp entry
    rw [occurrences_getElem] at same
    obtain ⟨value, rfl⟩ := Prod.mk.inj (toLex.injective same)
    have row : (ordinals x.window)[i']? = some k :=
      List.getElem?_eq_some_iff.mpr ⟨(occurrences_length _).symm ▸ within, value⟩
    have member : toLex (k, i') ∈ (shared labelled ySorted).keys := by
      have := found.trans ended
      exact ((shared labelled ySorted).seek_some _ _ this).1
    have common : k ∈ ordinals y.window := List.mem_toFinset.mp (Finset.mem_filter.mp member).2
    have answer : Holds middle 10 k := ⟨_, word, by rw [← ordinals_getElem x.window inside]; exact value⟩
    obtain ⟨after, landRun, landFrame, shown, finish⟩ := landed_fetched other extra vector code cx cy ySorted atLanding
      (controls.transport wide joinClobbers_data) ((chaseFrame.lookup 3 (by decide)).trans rbx)
      ((chaseFrame.lookup 14 (by decide)).trans r14) ((chaseFrame.lookup 13 (by decide)).trans one) answer row common ready
      along (first.kept chaseFrame beside.first) (second.kept chaseFrame beside.second)
    exact ⟨after, fetches_then _ 10 before middle after chaseRun landRun,
      (wide.trans landFrame).mono (by simp) (by simp), shown, finish⟩

/-- **From the end of a row on.** The second window does not go on with the key `k`. If the first
one does, the second header goes back to the first place of the key; if not, the next common
key is searched. -/
theorem down_fetched (code : JoinBytes image condition start finished) (beside : ColumnsBeside image base cx cy) {k i : ℕ}
    {before : Native} (point : At image before base (start + 66)) (controls : Controls before)
    (rbx : lookup before 3 = some x.header.pointer) (r14 : lookup before 14 = some y.header.pointer)
    (one : lookup before 13 = some 1) (key : Holds before 5 k)
    (group : lookup before 12 = some (BitVec.ofNat 64 (boundary y.window (.ge k) + 1)))
    (row : (ordinals x.window)[i]? = some k) (common : k ∈ ordinals y.window) (down : x.Reader (i + 1) before)
    (held : y.Holds before) (first : cx.Holds before) (second : cy.Holds before) {b : Bound (ℕ ×ₗ ℕ ×ₗ ℕ)}
    (left : FromRow (ordinals x.window) (ordinals y.window) (i + 1) b) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (downCost xSorted ySorted k i)).run before = .ok () after ∧
      Frame joinClobbers (x.position ∪ y.position) before after ∧
      Outcome cx cy image base (start + 657) finished after ((bagJoin (ordinals x.window) (ordinals y.window)).seek b) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨there, least⟩ := boundary_of_mem ySorted common
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := step_fetched other extra vector x (h := 3) code.toFirst code.down point
    controls rbx one down beside.windows.codeFirst beside.windows.ownFirst
  have stepWide := joinBytes_wide (x := x) (y := y) stepFrame (by decide) Finset.subset_union_left
  have firstStepped := first.kept stepWide beside.first
  have secondStepped := second.kept stepWide beside.second
  cases entry : (ordinals x.window)[i + 1]? with
  | none =>
    rw [entry] at reached
    have short : ¬ i + 1 < x.window.count := by
      have := List.getElem?_eq_none_iff.mp entry
      rw [ordinals_length] at this
      omega
    have ended := seek_after_key xSorted row (by rw [entry]; simp)
    rw [entry] at ended
    refine ⟨stepped, ?_, stepWide, ?_⟩
    · rw [stepCost, ite_eq_right short] at stepRun
      rw [downCost, entry, ite_eq_right (by simp), ite_eq_right short, turnsCost_of_none xSorted ySorted ended]
      exact stepRun
    · rw [seek_no_row left fun i' after l here _ => ?_]
      · exact reached.2
      · have beyond := (List.getElem?_eq_some_iff.mp here).choose
        have := List.getElem?_eq_none_iff.mp entry
        omega
  | some v =>
    rw [entry] at reached
    obtain ⟨answer, moved, ⟨atTest⟩⟩ := reached
    have inside := entry_inside entry
    rw [stepCost, ite_eq_left inside] at stepRun
    have keyStepped : Holds stepped 5 k := by
      obtain ⟨word, here, same⟩ := key
      exact ⟨word, (stepFrame.lookup 5 (by decide)).trans here, same⟩
    obtain ⟨tested, testRun, testFrame, goes⟩ := equal_fetched other extra vector code.again atTest answer keyStepped
    have testWide := joinBytes_wide (x := x) (y := y) testFrame (by decide) (Finset.empty_subset _)
    have sofar := fetches_then 11 2 before stepped tested stepRun testRun
    have through := (stepWide.trans testWide).mono (by simp : _ ⊆ joinClobbers) (by simp : _ ⊆ x.position ∪ y.position)
    have rbx' := (testFrame.lookup 3 (by decide)).trans ((stepFrame.lookup 3 (by decide)).trans rbx)
    have r14' := (testFrame.lookup 14 (by decide)).trans ((stepFrame.lookup 14 (by decide)).trans r14)
    have one' := (testFrame.lookup 13 (by decide)).trans ((stepFrame.lookup 13 (by decide)).trans one)
    have moved' := moved.kept testFrame (Place.Spared.empty x)
    have held' := (held.kept stepFrame beside.windows.secondSpared).kept testFrame (Place.Spared.empty y)
    have first' := firstStepped.kept testFrame (Column.Spared.empty cx)
    have second' := secondStepped.kept testFrame (Column.Spared.empty cy)
    by_cases same : v = k
    · -- the same key once more: back to the start of its group
      subst same
      rw [ite_eq_left rfl] at goes
      obtain ⟨atStore⟩ := goes
      have r12' := (testFrame.lookup 12 (by decide)).trans ((stepFrame.lookup 12 (by decide)).trans group)
      obtain ⟨stored, storeRun, storeFrame, position, ⟨atJump⟩⟩ := X86PlacedMemory.stores (searchHandlers other extra) vector
        atStore (controls.transport through joinClobbers_data) rewind 12 0 y.header.pointer
        (BitVec.ofNat 64 (boundary y.window (.ge v) + 1)) (y.header.cell 0) r14' r12'
        (show start + 132 + 7 ≤ image.size by omega) code.rewound beside.windows.codeSecond
      have back : y.Reader (boundary y.window (.ge v) + 1) stored :=
        held'.placed storeFrame beside.windows.ownSecond (entry_inside there) position
      obtain ⟨hopped, jumpRun, jumped, ⟨atValues⟩⟩ := X86PlacedScalar.jump
        (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector atJump code.joined
      have jumpFrame := X86StateFrame.registerOnly jumped
      have tail : Frame {.rip} y.position tested hopped :=
        (storeFrame.trans jumpFrame).mono (by simp) (by simp [Place.position, NativePostingCursor.positionBytes])
      have tailWide := joinBytes_wide (x := x) (y := y) tail (by decide) Finset.subset_union_right
      have handed : Handed x y (paired v (i + 1) (boundary y.window (.ge v))) hopped := by
        obtain ⟨word, here, value⟩ := keyStepped
        exact ⟨(tail.lookup 3 (by decide)).trans rbx', (tail.lookup 14 (by decide)).trans r14',
          (tail.lookup 13 (by decide)).trans one', ⟨word, (tail.lookup 5 (by decide)).trans
            ((testFrame.lookup 5 (by decide)).trans here), value⟩, (tail.lookup 12 (by decide)).trans r12', entry, there,
          moved'.kept tail beside.windows.firstSpared, back.kept jumpFrame (Place.Spared.empty y)⟩
      obtain ⟨after, showRun, showFrame, shown, finish⟩ := values_fetched other extra vector code atValues
        ((controls.transport through joinClobbers_data).transport tailWide joinClobbers_data) handed
        (first'.kept tailWide beside.first) (second'.kept tailWide beside.second)
      refine ⟨after, ?_, (((through.trans tailWide).mono (by simp : _ ⊆ joinClobbers) (by simp : _ ⊆ x.position ∪ y.position)).trans
        showFrame).mono (by decide) (by simp), ?_⟩
      · rw [downCost, entry, ite_eq_left rfl]
        exact fetches_then 15 8 before hopped after (fetches_then 13 2 before tested hopped sofar
          (fetches_then 1 1 tested stored hopped storeRun jumpRun)) showRun
      · rw [seek_next_row xSorted left entry there le_rfl (fun i' after earlier => absurd after (by omega)) least]
        exact ⟨shown, finish⟩
    · -- a new key: the turns
      rw [ite_eq_right same] at goes
      obtain ⟨atTurn⟩ := goes
      have new : (ordinals x.window)[i + 1]? ≠ some k := by rw [entry]; exact fun equal => same (Option.some.inj equal)
      have answer' : Holds tested 10 v := by
        obtain ⟨word, here, value⟩ := answer
        exact ⟨word, (testFrame.lookup 10 (by decide)).trans here, value⟩
      obtain ⟨after, turnRun, turnFrame, outcome⟩ := turned_fetched other extra vector xSorted ySorted code beside entry atTurn
        (controls.transport through joinClobbers_data) rbx' r14' one' answer' moved' held' first' second'
        ((seek_after_key xSorted row new).trans entry) left
      refine ⟨after, ?_, (through.trans turnFrame).mono (by simp) (by simp), outcome⟩
      rw [downCost, ite_eq_right new, ite_eq_left inside]
      exact fetches_then 13 _ before tested after sofar turnRun

/-- **From one answer to the next.** One run of the bytes from `start`, in a machine that holds
the answer `a`, is one search of the join at `gt a`. -/
theorem advance_fetched (code : JoinBytes image condition start finished) (beside : ColumnsBeside image base cx cy)
    {a : ℕ ×ₗ ℕ ×ₗ ℕ} {before : Native} (point : At image before base start) (controls : Controls before)
    (shown : Shown cx cy a before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (advanceCost xSorted ySorted a)).run before = .ok () after ∧
      Frame joinClobbers (x.position ∪ y.position) before after ∧
      Outcome cx cy image base (start + 657) finished after
        ((bagJoin (ordinals x.window) (ordinals y.window)).seek (.gt a)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨⟨rbx, r14, one, key, group, row, place, down, along⟩, _, _, first, second⟩ := shown
  have row : (ordinals x.window)[i]? = some k := row
  have place : (ordinals y.window)[j]? = some k := place
  have down : x.Reader (i + 1) before := down
  have along : y.Reader (j + 1) before := along
  have common : k ∈ ordinals y.window := List.mem_of_getElem? place
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := step_fetched other extra vector y (h := 14) code.toSecond code.along point
    controls r14 one along beside.windows.codeSecond beside.windows.ownSecond
  have stepWide := joinBytes_wide (x := x) (y := y) stepFrame (by decide) Finset.subset_union_right
  have keyStepped : Holds stepped 5 k := by
    obtain ⟨word, here, same⟩ := key
    exact ⟨word, (stepFrame.lookup 5 (by decide)).trans here, same⟩
  have rbx' := (stepFrame.lookup 3 (by decide)).trans rbx
  have r14' := (stepFrame.lookup 14 (by decide)).trans r14
  have one' := (stepFrame.lookup 13 (by decide)).trans one
  have group' := (stepFrame.lookup 12 (by decide)).trans group
  have down' := down.kept stepFrame beside.windows.firstSpared
  have first' := first.kept stepWide beside.first
  have second' := second.kept stepWide beside.second
  cases entry : (ordinals y.window)[j + 1]? with
  | none =>
    rw [entry] at reached
    obtain ⟨moved, ⟨atRow⟩⟩ := reached
    have short : ¬ j + 1 < y.window.count := by
      have := List.getElem?_eq_none_iff.mp entry
      rw [ordinals_length] at this
      omega
    have ended : (ordinals y.window)[j + 1]? ≠ some k := by rw [entry]; simp
    obtain ⟨after, downRun, downFrame, outcome⟩ := down_fetched other extra vector xSorted ySorted code beside atRow
      (controls.transport stepWide joinClobbers_data) rbx' r14' one' keyStepped group' row common down' moved.holds first' second'
      (fromRow_of_ended xSorted ySorted row place ended)
    refine ⟨after, ?_, (stepWide.trans downFrame).mono (by simp) (by simp), outcome⟩
    rw [stepCost, ite_eq_right short] at stepRun
    change (fetches (if (ordinals y.window)[j + 1]? = some k then 21 else
      (if j + 1 < y.window.count then 13 else 6) + downCost xSorted ySorted k i)).run before = _
    rw [ite_eq_right ended, ite_eq_right short]
    exact fetches_then 6 _ before stepped after stepRun downRun
  | some v =>
    rw [entry] at reached
    obtain ⟨answer, moved, ⟨atTest⟩⟩ := reached
    have inside := entry_inside entry
    rw [stepCost, ite_eq_left inside] at stepRun
    obtain ⟨tested, testRun, testFrame, goes⟩ := different_fetched other extra vector code.same atTest answer keyStepped
    have testWide := joinBytes_wide (x := x) (y := y) testFrame (by decide) (Finset.empty_subset _)
    have sofar := fetches_then 11 2 before stepped tested stepRun testRun
    have through := (stepWide.trans testWide).mono (by simp : _ ⊆ joinClobbers) (by simp : _ ⊆ x.position ∪ y.position)
    have keyTested : Holds tested 5 k := by
      obtain ⟨word, here, same⟩ := keyStepped
      exact ⟨word, (testFrame.lookup 5 (by decide)).trans here, same⟩
    have rbx'' := (testFrame.lookup 3 (by decide)).trans rbx'
    have r14'' := (testFrame.lookup 14 (by decide)).trans r14'
    have one'' := (testFrame.lookup 13 (by decide)).trans one'
    have group'' := (testFrame.lookup 12 (by decide)).trans group'
    have down'' := down'.kept testFrame (Place.Spared.empty x)
    have moved' := moved.kept testFrame (Place.Spared.empty y)
    have first'' := first'.kept testFrame (Column.Spared.empty cx)
    have second'' := second'.kept testFrame (Column.Spared.empty cy)
    by_cases same : v = k
    · -- the row goes on
      subst same
      rw [ite_eq_left rfl] at goes
      obtain ⟨atValues⟩ := goes
      have handed : Handed x y (paired v i (j + 1)) tested :=
        ⟨rbx'', r14'', one'', keyTested, group'', row, entry, down'', moved'⟩
      obtain ⟨after, showRun, showFrame, shown, finish⟩ := values_fetched other extra vector code atValues
        (controls.transport through joinClobbers_data) handed first'' second''
      refine ⟨after, ?_, (through.trans showFrame).mono (by decide) (by simp), ?_⟩
      · change (fetches (if (ordinals y.window)[j + 1]? = some v then 21 else
          (if j + 1 < y.window.count then 13 else 6) + downCost xSorted ySorted v i)).run before = _
        rw [ite_eq_left entry]
        exact fetches_then 13 8 before tested after sofar showRun
      · rw [seek_same_row row entry]
        exact ⟨shown, finish⟩
    · -- the row is finished
      rw [ite_eq_right same] at goes
      obtain ⟨atRow⟩ := goes
      have ended : (ordinals y.window)[j + 1]? ≠ some k := by rw [entry]; exact fun equal => same (Option.some.inj equal)
      obtain ⟨after, downRun, downFrame, outcome⟩ := down_fetched other extra vector xSorted ySorted code beside atRow
        (controls.transport through joinClobbers_data) rbx'' r14'' one'' keyTested group'' row common down'' moved'.holds first''
        second'' (fromRow_of_ended xSorted ySorted row place ended)
      refine ⟨after, ?_, (through.trans downFrame).mono (by simp) (by simp), outcome⟩
      change (fetches (if (ordinals y.window)[j + 1]? = some k then 21 else
        (if j + 1 < y.window.count then 13 else 6) + downCost xSorted ySorted k i)).run before = _
      rw [ite_eq_right ended, ite_eq_left inside]
      exact fetches_then 13 _ before tested after sofar downRun

/-- **The first answer**, at a bound on keys that the caller chooses. One run of the bytes from
`start + 144` is one search of the join at this bound. -/
theorem begin_fetched (code : JoinBytes image condition start finished) (beside : ColumnsBeside image base cx cy)
    {b : Bound ℕ} {before : Native} (called : Called image base condition (start + 144) x y b before)
    (first : cx.Holds before) (second : cy.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (beginCost xSorted ySorted b)).run before = .ok () after ∧
      Frame joinClobbers (x.position ∪ y.position) before after ∧
      Outcome cx cy image base (start + 657) finished after
        ((bagJoin (ordinals x.window) (ordinals y.window)).seek (Labelling.answers.lift b)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨⟨point⟩, ⟨controls⟩, rbx, r14, one, ⟨key, held, tests⟩, firstHeld, secondHeld⟩ := called
  have labelled := occurrences_labelled xSorted
  obtain ⟨found, findRun, findFrame, ⟨rbx', r14', one', ⟨pos, means, reader⟩, held'⟩, ⟨atStep⟩⟩ := prelude_fetched other extra
    vector beside.windows code.meet labelled point controls rbx r14 one held tests firstHeld secondHeld
  have findWide := joinBytes_wide findFrame (by decide) (Finset.Subset.refl _)
  -- the position that was found is the split of the window
  obtain rfl : pos = boundary x.window b := by
    refine StandsFor.unique means (labelled.standsFor b) ?_ ?_
    · rw [labelled.covers]; exact reader.bounded
    · rw [labelled.covers]; exact (standsFor_partition x.window xSorted b).1
  have split := (standsFor_partition x.window xSorted b).2
  have left := fromRow_of_standsFor (ys := ordinals y.window) split
  have asked := seek_of_standsFor xSorted split
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := step_fetched other extra vector x (h := 3) (start := start + 144 + 88)
    code.meet.again code.meet.step atStep (controls.transport findWide joinClobbers_data) rbx' one' reader
    beside.windows.codeFirst beside.windows.ownFirst
  have stepWide := joinBytes_wide (x := x) (y := y) stepFrame (by decide) Finset.subset_union_left
  have through := (findWide.trans stepWide).mono (by simp : _ ⊆ joinClobbers) (by simp : _ ⊆ x.position ∪ y.position)
  have sofar := fetches_then _ _ before found stepped findRun stepRun
  cases entry : (ordinals x.window)[boundary x.window b]? with
  | none =>
    rw [entry] at reached asked
    have short : ¬ boundary x.window b < x.window.count := by
      have := List.getElem?_eq_none_iff.mp entry
      rw [ordinals_length] at this
      omega
    refine ⟨stepped, ?_, through, ?_⟩
    · rw [stepCost, ite_eq_right short] at sofar
      rw [beginCost, ite_eq_right short, turnsCost_of_none xSorted ySorted asked]
      exact sofar
    · rw [seek_no_row left fun i after l here _ => ?_]
      · exact reached.2
      · have beyond := (List.getElem?_eq_some_iff.mp here).choose
        have := List.getElem?_eq_none_iff.mp entry
        omega
  | some v =>
    rw [entry] at reached asked
    obtain ⟨answer, moved, ⟨atTurn⟩⟩ := reached
    have inside := entry_inside entry
    rw [stepCost, ite_eq_left inside] at sofar
    obtain ⟨after, turnRun, turnFrame, outcome⟩ := turned_fetched other extra vector xSorted ySorted code beside entry atTurn
      (controls.transport through joinClobbers_data) ((stepFrame.lookup 3 (by decide)).trans rbx')
      ((stepFrame.lookup 14 (by decide)).trans r14') ((stepFrame.lookup 13 (by decide)).trans one') answer moved
      (held'.kept stepFrame beside.windows.secondSpared) (first.kept through beside.first) (second.kept through beside.second)
      asked left
    refine ⟨after, ?_, (through.trans turnFrame).mono (by simp) (by simp), outcome⟩
    rw [beginCost, ite_eq_left inside]
    exact fetches_then _ _ before stepped after sofar turnRun

end Runs

/-! ## The loop -/

/-- The bytes with a jump back from the exit with an answer to `start`: 662 bytes. -/
def emitJoinLoop (condition : Comparison) (start finished : ℕ) : List ℕ :=
  emitJoin condition start finished ++ X86UnconditionalJump.Block.code (jumpDelta (start + 657) start)

theorem emitJoinLoop_size (condition : Comparison) (start finished : ℕ) :
    (emitJoinLoop condition start finished).length = 662 := by
  rw [emitJoinLoop, List.length_append, emitJoin_size]
  rfl

/-- The loop in an image, with the place where it leaves outside of all its bytes. -/
structure JoinLoop (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  bytes : JoinBytes image condition start finished
  back : Jump image (start + 657) start
  leaves : finished < start ∨ start + 662 ≤ finished

theorem joinLoop_of_emitted (image : NativeImage.View) (condition : Comparison) (start finished : ℕ)
    (extent : start + 662 ≤ image.size) (target : finished ≤ image.size)
    (leaves : finished < start ∨ start + 662 ≤ finished) (short : image.size < 2 ^ 31)
    (code : Code image start (emitJoinLoop condition start finished)) : JoinLoop image condition start finished := by
  obtain ⟨bytes, back⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  rw [emitJoin_size] at back
  exact ⟨joinBytes_of_emitted image condition start finished (by omega) target short bytes,
    jumpPlaced_of_emitted (by omega) (by omega) short back, leaves⟩

theorem Place.Reader.unique {p : Place} {i j : ℕ} {state : Native} (one : p.Reader i state) (two : p.Reader j state) : i = j := by
  have same := congrArg BitVec.toNat (reads_unique one.position two.position)
  have small := p.window.countWord.isLt
  have first := one.bounded
  have second := two.bounded
  unfold NativePostingWindow.Window.count at first second
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same

/-- A state holds one answer. -/
theorem Shown.unique {cx : Column x} {cy : Column y} {a b : ℕ ×ₗ ℕ ×ₗ ℕ} {state : Native} (one : Shown cx cy a state)
    (two : Shown cx cy b state) : a = b := by
  obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective b
  obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective s
  have down : i + 1 = i' + 1 := one.handed.down.unique two.handed.down
  have along : j + 1 = j' + 1 := one.handed.along.unique two.handed.along
  obtain rfl := Nat.succ.inj down
  obtain rfl := Nat.succ.inj along
  have first : (ordinals x.window)[i]? = some k := one.handed.row
  have second : (ordinals x.window)[i]? = some l := two.handed.row
  rw [Option.some.inj (first.symm.trans second)]

theorem Shown.kept {cx : Column x} {cy : Column y} {a : ℕ ×ₗ ℕ ×ₗ ℕ} {before after : Native} (shown : Shown cx cy a before)
    (frame : Frame {.rip} ∅ before after) : Shown cx cy a after := by
  obtain ⟨⟨rbx, r14, one, ⟨word, key, same⟩, group, row, place, down, along⟩, r8, r9, first, second⟩ := shown
  exact ⟨⟨(frame.lookup 3 (by decide)).trans rbx, (frame.lookup 14 (by decide)).trans r14, (frame.lookup 13 (by decide)).trans one,
      ⟨word, (frame.lookup 5 (by decide)).trans key, same⟩, (frame.lookup 12 (by decide)).trans group, row, place,
      down.kept frame (Place.Spared.empty x), along.kept frame (Place.Spared.empty y)⟩,
    (frame.lookup 8 (by decide)).trans r8, (frame.lookup 9 (by decide)).trans r9, first.kept frame (Column.Spared.empty cx),
    second.kept frame (Column.Spared.empty cy)⟩

section Loop

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
  (image : NativeImage.View) (base : BitVec 48) {condition : Comparison} (start finished : ℕ) (cx : Column x) (cy : Column y)
  (xSorted : (ordinals x.window).Pairwise (· ≤ ·)) (ySorted : (ordinals y.window).Pairwise (· ≤ ·))

/-- The bytes from `start` on, as search code for the join. The machine stands at `gt a` when it
holds the answer `a`. After the last answer it has left for `finished`, and nothing is said
about asking it once more. -/
noncomputable def joinCode : SeekCode (ℕ ×ₗ ℕ ×ₗ ℕ) where
  opcodes := searchHandlers other extra
  vectors := vector
  image := image
  base := base
  entry := start
  found := start + 657
  ended := finished
  stands b state := (∃ a, b = .gt a ∧ Shown cx cy a state) ∨
    (bagJoin (ordinals x.window) (ordinals y.window)).seek b = none ∧ Nonempty (At image state base finished)
  offers := Shown cx cy
  cost b := match b with
    | .gt a => advanceCost xSorted ySorted a
    | _ => 0
  registers := joinClobbers
  bytes := x.position ∪ y.position

variable {image base start finished cx cy}

/-- **The bytes search the join of the two bags.** -/
theorem joinCode_searches (code : JoinLoop image condition start finished) (beside : ColumnsBeside image base cx cy) :
    (joinCode other extra vector image base start finished cx cy xSorted ySorted).Searches
      (bagJoin (ordinals x.window) (ordinals y.window)) := by
  rintro b before ⟨⟨point⟩, ⟨controls⟩⟩ (⟨a, rfl, shown⟩ | ⟨_, gone⟩)
  · obtain ⟨after, ran, frame, outcome⟩ := advance_fetched other extra vector xSorted ySorted code.bytes beside point controls shown
    have known : Nonempty (Controls after) := ⟨controls.transport frame joinClobbers_data⟩
    refine ⟨after, ⟨ran, frame⟩, ?_⟩
    cases answer : (bagJoin (ordinals x.window) (ordinals y.window)).seek (.gt a) with
    | none => rw [answer] at outcome; exact ⟨⟨.gt a, answer, .inr ⟨answer, outcome⟩⟩, outcome, known⟩
    | some c => rw [answer] at outcome; exact ⟨outcome.1, .inl ⟨c, rfl, outcome.1⟩, outcome.2, known⟩
  · have inside : start ≤ image.size := by have := code.bytes.extent; omega
    have here : start = finished := at_unique (image := image) (state := before) (base := base) ⟨point⟩ gone inside
      code.bytes.down.bound.2.1
    have := code.leaves
    omega

/-- The jump back is a pause of one instruction. -/
theorem join_returns (back : Jump image (start + 657) start) :
    (joinCode other extra vector image base start finished cx cy xSorted ySorted).Returns fun _ => 1 := by
  rintro a before ⟨⟨point⟩, ⟨controls⟩⟩ shown _
  obtain ⟨after, ran, jumped, there⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point back
  have frame := X86StateFrame.registerOnly jumped
  have narrow : ({.rip} : Finset Register) ⊆ joinClobbers := by decide
  exact ⟨after, ⟨ran, frame.mono narrow (Finset.empty_subset _)⟩, .inl ⟨a, rfl, Shown.kept shown frame⟩, there,
    ⟨controls.transport frame (by decide)⟩⟩

end Loop

end Mettapedia.Machines.TIsa.Cursors
