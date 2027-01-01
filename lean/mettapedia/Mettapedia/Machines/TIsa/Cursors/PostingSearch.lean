module

public import Mettapedia.Machines.Cursor.IndexedIntersection
public import Mettapedia.Machines.TIsa.X86PlacedShift
public import Mettapedia.Machines.TIsa.Cursors.PostingSeeker

/-!
# A search at a bound of the caller's choice, in bytes

The posting cursor answers a search only at the bound that its header's position already
stands for. The 85 bytes of `emitFind` bring the header to the position of any other
bound, by halving the window, and pay for it. With the cursor's 54 bytes behind them they
are a whole search.

* `Tests`: the caller gives the bound as a comparison and a word in `r9`. An unsigned `<`
  with the key `k` stands for `ge k`, an unsigned `≤` for `gt k`, and `<` with 0 for `all`
  (`tests_ge`, `tests_gt`, `tests_all`). `exists_tests`: every bound on numbers can be
  given in this way.
* `fetched_find`: from any header, whatever its position word, the 85 bytes write the
  position at which `RelationalKeyRanges.binaryPartition` splits the window.
  `standsFor_partition`: if the ordinals weakly ascend, that position stands for the bound.
* `fetched_search`: if the ordinals strictly ascend, one run of the 139 bytes of
  `emitSearch` is one search of the window's seeker at the caller's bound. It offers the
  least admitted ordinal in `r10` and leaves the reader at `gt` of it, or it leaves by the
  other exit, exactly when the search answers nothing. `search_reads_iff`: the caller can
  read the answer off the machine.
* `searchCost_le`: a run takes at most `12 (log₂ n + 1) + 16` instructions on a window of
  `n` entries. `searchCost` is the exact number, a function of the window and the bound.
* `drains_from`: the 85 bytes with the loop behind them (144 bytes) drain the window from
  any bound. So a reader that has kept nothing but its last answer `x` goes on at `gt x`.

The search does not read the position word. It may be stale, or of another window; what
the search needs is the window's length, its address and its entries (`Installed`). The
answer is about the window as it is now.

Halving is used, not a step by step advance, because its cost is bounded by the logarithm
of the window's length for every key, near or far. An advance costs as many steps as there
are entries to pass. It is cheaper when the next key is only a few entries away, and it
would make a join as long as its longest window.

The place for no answer must lie outside the bytes and apart from the exit with an answer
(`SearchPlaced`, `DrainPlaced`). At the end of a run that says nothing, the machine is
where it should be also when that place is the entry, and it starts over:
`Controls.exit_at_entry_never_leaves`.

The middle is computed as `(lo + hi) / 2` in one register. The sum does not wrap, because
the window lies in a memory region of at most `2 ^ 47` bytes.

The two comparisons differ in one byte of the code. Finding the position needs entries that
ascend weakly; that the reader then stands at `gt` of the answer needs them to ascend
strictly, as for the cursor. On an unsorted window the search can miss a key that is there:
`Examples.unsorted_window_is_missed`.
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
open NativePostingCursor (Header Ready Placed positionBytes postingBase)
open MemoryBinding (Native)
open Mettapedia.GSLT.Dynamics.RelationalKeyRanges (binaryPartition binaryPartition_correct binaryPartition_comparisons_le)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

variable {index : PackedIndex.Layout} {bucket capacity : ℕ}

/-! ## The bound as a comparison -/

/-- The comparison of an entry with the key says whether the entry lies before the bound.
This is all that a search uses of its bound. -/
def Tests (condition : Comparison) (key : Word) (b : Bound ℕ) : Prop :=
  ∀ entry : Word, condition.evaluate entry key = !decide (b.admits entry.toNat)

theorem tests_ge (key : Word) : Tests .lessUnsigned key (.ge key.toNat) := by
  intro entry
  rw [← decide_not]
  exact decide_eq_decide.mpr (BitVec.lt_def.trans not_le.symm)

theorem tests_gt (key : Word) : Tests .lessEqualUnsigned key (.gt key.toNat) := by
  intro entry
  rw [← decide_not]
  exact decide_eq_decide.mpr (BitVec.le_def.trans not_lt.symm)

theorem tests_all : Tests .lessUnsigned 0 .all := by
  intro entry
  simp [Comparison.evaluate, BitVec.lt_def]

/-- **Every bound on numbers can be given to the search**, with one of the two comparisons.
A bound above all words admits no entry, like `gt` of the largest word. -/
theorem exists_tests (b : Bound ℕ) :
    ∃ key, Tests .lessUnsigned key b ∨ Tests .lessEqualUnsigned key b := by
  have above (k : ℕ) (large : 2 ^ 64 ≤ k) : ∀ entry : Word, entry.toNat < k := fun entry => entry.isLt.trans_le large
  have largest : ∀ entry : Word, Comparison.lessEqualUnsigned.evaluate entry (BitVec.allOnes 64) = true := by
    intro entry
    have := entry.isLt
    simp only [Comparison.evaluate, BitVec.le_def, BitVec.toNat_allOnes, decide_eq_true_eq]
    omega
  cases b with
  | all => exact ⟨0, .inl tests_all⟩
  | ge k =>
    rcases Nat.lt_or_ge k (2 ^ 64) with small | large
    · refine ⟨BitVec.ofNat 64 k, .inl ?_⟩
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using tests_ge (BitVec.ofNat 64 k)
    · refine ⟨BitVec.allOnes 64, .inr fun entry => ?_⟩
      rw [largest]
      simp [above k large entry]
  | gt k =>
    rcases Nat.lt_or_ge k (2 ^ 64) with small | large
    · refine ⟨BitVec.ofNat 64 k, .inr ?_⟩
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using tests_gt (BitVec.ofNat 64 k)
    · refine ⟨BitVec.allOnes 64, .inr fun entry => ?_⟩
      rw [largest]
      simp [(above k large entry).le]

/-! ## Where the halving ends, and what it costs -/

/-- Entry `i` of the window lies before the bound. -/
def passed (window : Window index bucket) (b : Bound ℕ) (i : ℕ) : Bool :=
  (ordinals window)[i]?.any fun k => !decide (b.admits k)

theorem passed_eq (window : Window index bucket) (b : Bound ℕ) {i : ℕ} (inside : i < window.count) :
    passed window b i = !decide (b.admits (window.entries[i]'(window.length.symm ▸ inside)).toNat) := by
  rw [passed, List.getElem?_eq_getElem ((ordinals_length window).symm ▸ inside), ordinals_getElem window inside]
  rfl

/-- The position at which the halving of the window ends. -/
def boundary (window : Window index bucket) (b : Bound ℕ) : ℕ :=
  (binaryPartition (passed window b) 0 window.count).1

/-- **On weakly ascending ordinals the halving ends at the position of the bound.** -/
theorem standsFor_partition (window : Window index bucket) (ascends : (ordinals window).Pairwise (· ≤ ·))
    (b : Bound ℕ) : boundary window b ≤ window.count ∧ StandsFor (ordinals window) (boundary window b) b := by
  have listed (i : ℕ) (inside : i < window.count) : i < (ordinals window).length :=
    (ordinals_length window).symm ▸ inside
  have value (i : ℕ) (inside : i < window.count) :
      passed window b i = !decide (b.admits ((ordinals window)[i]'(listed i inside))) := by
    rw [passed, List.getElem?_eq_getElem (listed i inside)]
    rfl
  obtain ⟨_, upper, before, after⟩ := binaryPartition_correct (passed window b) 0 window.count (by
    intro i j _ later inside
    rw [value i (later.trans_lt inside), value j inside]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro refused admitted
    rcases later.eq_or_lt with rfl | earlier
    · exact refused admitted
    · exact refused (Bound.admits_mono admitted
        (List.pairwise_iff_getElem.mp ascends i j (listed i (later.trans_lt inside)) (listed j inside) earlier)))
    (Nat.zero_le _)
  refine ⟨upper, fun i inside => ?_⟩
  have within : i < window.count := (ordinals_length window) ▸ inside
  constructor
  · intro admitted
    by_contra early
    have refused := before i (Nat.zero_le i) (Nat.lt_of_not_le early)
    rw [value i within] at refused
    simp [admitted] at refused
  · intro reached
    have accepted := after i reached within
    rw [value i within] at accepted
    simpa using accepted

/-- The instructions of the halving between `lo` and `hi`: 12 for a probe that raises the
lower end, 11 for one that lowers the upper end, and 2 to see that nothing is left. -/
def halvingCost (before : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    if before (lo + (hi - lo) / 2) then 12 + halvingCost before (lo + (hi - lo) / 2 + 1) hi
    else 11 + halvingCost before lo (lo + (hi - lo) / 2)
  else 2
termination_by hi - lo
decreasing_by all_goals omega

/-- At most 12 instructions for each comparison that `binaryPartition` counts. -/
theorem halvingCost_le (before : ℕ → Bool) (lo hi : ℕ) :
    halvingCost before lo hi ≤ 12 * (binaryPartition before lo hi).2 + 2 := by
  induction width : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ width ih =>
    rw [halvingCost, binaryPartition]
    split
    next active =>
      dsimp only
      split
      · have rest := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi rfl
        omega
      · have rest := ih (lo + (hi - lo) / 2 - lo) (by omega) lo (lo + (hi - lo) / 2) rfl
        omega
    next => simp

/-- What bringing the header to the bound costs. -/
def findCost (window : Window index bucket) (b : Bound ℕ) : ℕ :=
  halvingCost (passed window b) 0 window.count + 4

/-- What a whole search costs. -/
def searchCost (window : Window index bucket) (b : Bound ℕ) : ℕ :=
  findCost window b + if ∃ k ∈ ordinals window, b.admits k then 10 else 5

/-- **Finding the position costs a logarithm of the window's length**, for every bound. -/
theorem findCost_le (window : Window index bucket) (b : Bound ℕ) :
    findCost window b ≤ 12 * (Nat.log 2 window.count + 1) + 6 := by
  have probes := binaryPartition_comparisons_le (passed window b) 0 window.count (Nat.log 2 window.count + 1)
    (Nat.zero_le _) (by simpa using Nat.lt_pow_succ_log_self (by decide : 1 < 2) window.count)
  have paid := halvingCost_le (passed window b) 0 window.count
  unfold findCost
  omega

/-- **A search costs at most `12 (log₂ n + 1) + 16` instructions** on `n` entries. -/
theorem searchCost_le (window : Window index bucket) (b : Bound ℕ) :
    searchCost window b ≤ 12 * (Nat.log 2 window.count + 1) + 16 := by
  have found := findCost_le window b
  unfold searchCost
  split <;> omega

/-! ## The bytes -/

/-- The register `rax`, which holds the middle position, as a scaled index. -/
def middleReg : X86PreparedLea.Index := ⟨0, by decide⟩

/-- `rax := (rcx + r8) / 2`, then `r11 := entry rax`. -/
def emitProbe : List ℕ :=
  registerCode 0x89 1 0 ++ (registerCode (X86Arithmetic.opcode .add) 8 0 ++
    (X86PlacedShift.bytes .rightUnsigned 0 1 ++ NativeIndexedWord.loadToCode postingBase middleReg 11))

/-- `rcx := rax + 1`, and back. -/
def emitRaise (loop : ℕ) : List ℕ :=
  registerCode 0x89 0 1 ++ (registerCode (X86Arithmetic.opcode .add) 13 1 ++
    X86UnconditionalJump.Block.code (jumpDelta (loop + 45) loop))

/-- `r8 := rax`, and back. -/
def emitLower (loop : ℕ) : List ℕ :=
  registerCode 0x89 0 8 ++ X86UnconditionalJump.Block.code (jumpDelta (loop + 53) loop)

/-- The halving: while `rcx < r8`, compare the middle entry with the key in `r9`. -/
def emitHalving (condition : Comparison) (loop : ℕ) : List ℕ :=
  NativeDecisions.compareBytes .lessUnsigned 1 8 loop (loop + 58) ++ (emitProbe ++
    (NativeDecisions.compareBytes condition 11 9 (loop + 30) (loop + 50) ++ (emitRaise loop ++ emitLower loop)))

theorem emitHalving_size (condition : Comparison) (loop : ℕ) : (emitHalving condition loop).length = 58 := by
  cases condition <;> rfl

structure HalvingPlaced (image : NativeImage.View) (condition : Comparison) (loop : ℕ) : Prop where
  extent : loop + 58 ≤ image.size
  more : CompareBranch image loop (loop + 58) .lessUnsigned 1 8
  copy : Code image (loop + 9) (registerCode 0x89 1 0)
  sum : Code image (loop + 12) (registerCode (X86Arithmetic.opcode .add) 8 0)
  half : Code image (loop + 15) (X86PlacedShift.bytes .rightUnsigned 0 1)
  read : Code image (loop + 19) (NativeIndexedWord.loadToCode postingBase middleReg 11)
  test : CompareBranch image (loop + 30) (loop + 50) condition 11 9
  raise : Code image (loop + 39) (registerCode 0x89 0 1)
  next : Code image (loop + 42) (registerCode (X86Arithmetic.opcode .add) 13 1)
  raised : Jump image (loop + 45) loop
  lower : Code image (loop + 50) (registerCode 0x89 0 8)
  lowered : Jump image (loop + 53) loop

theorem jumpPlaced_of_emitted {image : NativeImage.View} {start target : ℕ} (extent : start + 5 ≤ image.size)
    (inside : target ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (X86UnconditionalJump.Block.code (jumpDelta start target))) : Jump image start target := by
  refine ⟨extent, inside, ?_, code⟩
  unfold jumpDelta
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  omega

theorem halvingPlaced_of_emitted (image : NativeImage.View) (condition : Comparison) (loop : ℕ)
    (extent : loop + 58 ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image loop (emitHalving condition loop)) : HalvingPlaced image condition loop := by
  obtain ⟨more, code⟩ := NativeWords.code_append (show Code image loop (_ ++ _) from code)
  rw [NativeDecisions.compare_size] at code
  obtain ⟨probe, code⟩ := NativeWords.code_append code
  obtain ⟨copy, probe⟩ := NativeWords.code_append (show Code image (loop + 9) (_ ++ _) from probe)
  obtain ⟨sum, probe⟩ := NativeWords.code_append probe
  obtain ⟨half, read⟩ := NativeWords.code_append probe
  obtain ⟨test, code⟩ := NativeWords.code_append (show Code image (loop + 30) (_ ++ _) from code)
  rw [NativeDecisions.compare_size] at code
  obtain ⟨raising, lowering⟩ := NativeWords.code_append code
  obtain ⟨raise, raising⟩ := NativeWords.code_append (show Code image (loop + 39) (_ ++ _) from raising)
  obtain ⟨next, raised⟩ := NativeWords.code_append raising
  obtain ⟨lower, lowered⟩ := NativeWords.code_append (show Code image (loop + 50) (_ ++ _) from lowering)
  exact ⟨extent, NativeDecisions.compare_placed image _ _ _ _ _ (by omega) extent short more, copy, sum, half, read,
    NativeDecisions.compare_placed image _ _ _ _ _ (by omega) (by omega) short test, raise, next,
    jumpPlaced_of_emitted (by omega) (by omega) short raised, lower, jumpPlaced_of_emitted (by omega) (by omega) short lowered⟩

/-! ## The halving runs -/

/-- The dispatch of the cursor's instructions, with the shift added. -/
noncomputable abbrev searchHandlers (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) : OtherOpcodeHandlers :=
  NativePostingCursor.handlers (X86Shift.linkedHandlers other) extra

abbrev probeClobbers : Finset Register := {.rax, .r10, .r11, .rflags, .rip}
abbrev halvingClobbers : Finset Register := {.rcx, .r8, .rax, .r10, .r11, .rflags, .rip}

private theorem middle_word {lo hi : ℕ} (active : lo < hi) (small : lo + hi < 2 ^ 64) :
    X86Shift.evaluate .rightUnsigned (BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) ((1 : BitVec 8).setWidth 6) =
      BitVec.ofNat 64 (lo + (hi - lo) / 2) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) >>> 1).toNat = _
  rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  omega

/-- The five instructions of a probe: `rax` is the middle position and `r11` the entry there. -/
private theorem probe_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {loop : ℕ} (region : Region capacity) (window : Window index bucket)
    {condition : Comparison} (code : HalvingPlaced image condition loop) {lo hi : ℕ} (active : lo < hi)
    (inside : hi ≤ window.count) (middle : lo + (hi - lo) / 2 < window.count) {before : Native}
    (point : At image before base (loop + 9)) (controls : Controls before)
    (low : lookup before 1 = some (BitVec.ofNat 64 lo)) (high : lookup before 8 = some (BitVec.ofNat 64 hi))
    (first : lookup before 2 = some (region.atWord window.offset)) (postings : Resident region index before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 5).run before = .ok () after ∧ Frame probeClobbers ∅ before after ∧
      lookup after 0 = some (BitVec.ofNat 64 (lo + (hi - lo) / 2)) ∧
      lookup after 11 = some (window.entries[lo + (hi - lo) / 2]'(window.length.symm ▸ middle)) ∧
      Nonempty (At image after base (loop + 30)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  have fits := (window.absolute middle).trans_le postings.words.fits
  have short := region.positive_room (by omega)
  have ends := window.within.trans postings.words.fits
  have wide : lo + hi < 2 ^ 64 := by
    change window.offset + window.count ≤ capacity at ends
    omega
  obtain ⟨copied, copyRun, copyFrame, copy, ⟨atSum⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 1 0 _ low code.copy
  have throughCopy := X86StateFrame.registerOnly copyFrame
  obtain ⟨summed, sumRun, sumFrame, sum, ⟨atHalf⟩⟩ :=
    X86PlacedArithmetic.executes (searchHandlers other extra) vector atSum (by omega) .add 8 0 _ _
      ((throughCopy.lookup 8 (by decide)).trans high) copy code.sum
  have added : X86Arithmetic.linkedHandlers (searchHandlers other extra) = searchHandlers other extra := rfl
  rw [added] at sumRun
  have throughSum := throughCopy.trans (X86StateFrame.registerOnly sumFrame)
  obtain ⟨halved, halfRun, halfFrame, half, ⟨atRead⟩⟩ :=
    X86PlacedShift.executes (searchHandlers other extra) vector atHalf (by omega) .rightUnsigned 0 1 _ sum code.half
  have shifted : X86Shift.linkedHandlers (searchHandlers other extra) = searchHandlers other extra := rfl
  rw [shifted] at halfRun
  rw [show X86Arithmetic.result .add (BitVec.ofNat 64 lo) (BitVec.ofNat 64 hi) = BitVec.ofNat 64 lo + BitVec.ofNat 64 hi from rfl,
    middle_word active wide] at half
  have throughHalf : Frame probeClobbers ∅ before halved :=
    (throughSum.trans (X86StateFrame.registerOnly halfFrame)).mono (by decide) (by simp)
  have noWrap : (BitVec.ofNat 64 (lo + (hi - lo) / 2)).toNat = lo + (hi - lo) / 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bound : window.offset + (BitVec.ofNat 64 (lo + (hi - lo) / 2)).toNat < capacity := noWrap.symm ▸ fits
  have stored : X86PlacedMemory.Reads halved
      ((region.wordCell ⟨window.offset + (BitVec.ofNat 64 (lo + (hi - lo) / 2)).toNat, bound⟩).cell 0).address
      (window.entries[lo + (hi - lo) / 2]'(window.length.symm ▸ middle)) := by
    have place : (⟨window.offset + (BitVec.ofNat 64 (lo + (hi - lo) / 2)).toNat, bound⟩ : Fin capacity) =
        ⟨window.offset + (lo + (hi - lo) / 2), fits⟩ := Fin.ext (congrArg (window.offset + ·) noWrap)
    rw [place]
    exact (postings.at_index window middle).preserved throughHalf (by simp)
  obtain ⟨after, readRun, readFrame, entry, atTest⟩ :=
    NativeIndexedWord.fetched_load_to (X86Shift.linkedHandlers other) extra vector atRead
      (controls.transport throughHalf (by decide)) (by omega) postingBase middleReg 11 (by decide) region window.offset _ _
      bound ((throughHalf.lookup 2 (by decide)).trans first) half stored code.read
  have rax : lookup after 0 = lookup halved 0 := readFrame.lookup 0 (by decide)
  refine ⟨after, ?_, (throughHalf.trans readFrame).mono (by decide) (by simp), rax.trans half, entry, atTest⟩
  exact fetches_then 3 2 before halved after (fetches_then 2 1 before summed halved
    (fetches_then 1 1 before copied summed copyRun sumRun) halfRun) readRun

/-- The three instructions that raise the lower end to behind the middle. -/
private theorem raise_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {loop : ℕ} {condition : Comparison}
    (code : HalvingPlaced image condition loop) {middle : ℕ} {before : Native}
    (point : At image before base (loop + 39)) (rax : lookup before 0 = some (BitVec.ofNat 64 middle))
    (one : lookup before 13 = some 1) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 3).run before = .ok () after ∧ Frame {.rcx, .rflags, .rip} ∅ before after ∧
      lookup after 1 = some (BitVec.ofNat 64 (middle + 1)) ∧ Nonempty (At image after base loop) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨copied, copyRun, copyFrame, copy, ⟨atNext⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 0 1 _ rax code.raise
  have throughCopy := X86StateFrame.registerOnly copyFrame
  obtain ⟨raised, raiseRun, raiseFrame, sum, ⟨atJump⟩⟩ :=
    X86PlacedArithmetic.executes (searchHandlers other extra) vector atNext (by omega) .add 13 1 _ 1
      ((throughCopy.lookup 13 (by decide)).trans one) copy code.next
  have added : X86Arithmetic.linkedHandlers (searchHandlers other extra) = searchHandlers other extra := rfl
  rw [added] at raiseRun
  obtain ⟨after, jumpRun, jumpFrame, back⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector atJump code.raised
  have onward := X86StateFrame.registerOnly jumpFrame
  refine ⟨after, fetches_then 2 1 before raised after (fetches_then 1 1 before copied raised copyRun raiseRun) jumpRun,
    ((throughCopy.trans (X86StateFrame.registerOnly raiseFrame)).trans onward).mono (by decide) (by simp), ?_, back⟩
  refine (onward.lookup 1 (by decide)).trans (sum.trans (congrArg some ?_))
  change BitVec.ofNat 64 middle + BitVec.ofNat 64 1 = _
  rw [BitVec.ofNat_add_ofNat]

/-- The two instructions that lower the upper end to the middle. -/
private theorem lower_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {loop : ℕ} {condition : Comparison}
    (code : HalvingPlaced image condition loop) {middle : ℕ} {before : Native}
    (point : At image before base (loop + 50)) (rax : lookup before 0 = some (BitVec.ofNat 64 middle)) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 2).run before = .ok () after ∧ Frame {.r8, .rip} ∅ before after ∧
      lookup after 8 = some (BitVec.ofNat 64 middle) ∧ Nonempty (At image after base loop) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨copied, copyRun, copyFrame, copy, ⟨atJump⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) 0 8 _ rax code.lower
  obtain ⟨after, jumpRun, jumpFrame, back⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector atJump code.lowered
  have onward := X86StateFrame.registerOnly jumpFrame
  exact ⟨after, fetches_then 1 1 before copied after copyRun jumpRun,
    ((X86StateFrame.registerOnly copyFrame).trans onward).mono (by decide) (by simp),
    (onward.lookup 8 (by decide)).trans copy, back⟩

/-- **The halving computes `binaryPartition`.** From `rcx = lo` and `r8 = hi` it leaves the
split of the window at the bound in `rcx`, after `halvingCost` instructions. The entries
may be in any order; what the split means depends on their order. -/
theorem halving_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {loop : ℕ} (region : Region capacity) (window : Window index bucket)
    {condition : Comparison} (code : HalvingPlaced image condition loop) {key : Word} {b : Bound ℕ}
    (tests : Tests condition key b) {lo hi : ℕ} (inside : hi ≤ window.count) {before : Native}
    (point : At image before base loop) (controls : Controls before)
    (low : lookup before 1 = some (BitVec.ofNat 64 lo)) (order : lo ≤ hi)
    (high : lookup before 8 = some (BitVec.ofNat 64 hi))
    (first : lookup before 2 = some (region.atWord window.offset)) (held : lookup before 9 = some key)
    (one : lookup before 13 = some 1) (postings : Resident region index before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (halvingCost (passed window b) lo hi)).run before = .ok () after ∧
      Frame halvingClobbers ∅ before after ∧
      lookup after 1 = some (BitVec.ofNat 64 (binaryPartition (passed window b) lo hi).1) ∧
      Nonempty (At image after base (loop + 58)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have small : window.count < 2 ^ 64 := window.countWord.isLt
  induction width : hi - lo using Nat.strong_induction_on generalizing lo hi before with
  | _ width ih =>
    obtain ⟨opened, openRun, openFrame, ⟨onward⟩⟩ :=
      X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point
        .lessUnsigned 1 8 code.more _ _ low high
    have compared : Comparison.evaluate .lessUnsigned (BitVec.ofNat 64 lo) (BitVec.ofNat 64 hi) = decide (lo < hi) := by
      refine decide_eq_decide.mpr (BitVec.lt_def.trans ?_)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [compared] at onward
    have through := X86StateFrame.registerOnly openFrame
    rw [halvingCost, binaryPartition]
    by_cases active : lo < hi
    · simp only [active, decide_true, ite_true] at onward ⊢
      have middle : lo + (hi - lo) / 2 < window.count := by omega
      obtain ⟨probed, probeRun, probeFrame, rax, entry, ⟨atTest⟩⟩ :=
        probe_fetched other extra vector region window code active inside middle onward
          (controls.transport through (by decide)) ((through.lookup 1 (by decide)).trans low)
          ((through.lookup 8 (by decide)).trans high) ((through.lookup 2 (by decide)).trans first)
          (postings.kept through (by intro; simp))
      have throughProbe := through.trans probeFrame
      obtain ⟨decided, testRun, testFrame, ⟨arm⟩⟩ :=
        X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector
          atTest condition 11 9 code.test _ _ entry ((throughProbe.lookup 9 (by decide)).trans held)
      have throughTest := throughProbe.trans (X86StateFrame.registerOnly testFrame)
      have verdict := (tests _).trans (passed_eq window b middle).symm
      rw [verdict] at arm
      have raxHeld : lookup decided 0 = some (BitVec.ofNat 64 (lo + (hi - lo) / 2)) :=
        ((X86StateFrame.registerOnly testFrame).lookup 0 (by decide)).trans rax
      have sofar := fetches_then 7 2 before probed decided (fetches_then 2 5 before opened probed openRun probeRun) testRun
      by_cases earlier : passed window b (lo + (hi - lo) / 2) = true
      · rw [earlier] at arm ⊢
        simp only [ite_true] at arm ⊢
        obtain ⟨back, raiseRun, raiseFrame, raised, ⟨atLoop⟩⟩ :=
          raise_fetched other extra vector code arm raxHeld ((throughTest.lookup 13 (by decide)).trans one)
        have round : Frame halvingClobbers ∅ before back :=
          (throughTest.trans raiseFrame).mono (by decide) (by simp)
        obtain ⟨after, rest, restFrame, found, finish⟩ := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) inside atLoop
          (controls.transport round (by decide)) raised (by omega)
          (((throughTest.trans raiseFrame).lookup 8 (by decide)).trans high) ((round.lookup 2 (by decide)).trans first)
          ((round.lookup 9 (by decide)).trans held) ((round.lookup 13 (by decide)).trans one)
          (postings.kept round (by intro; simp)) rfl
        exact ⟨after, fetches_then 12 _ before back after (fetches_then 9 3 before decided back sofar raiseRun) rest,
          (round.trans restFrame).mono (by decide) (by simp), found, finish⟩
      · rw [Bool.not_eq_true] at earlier
        rw [earlier] at arm ⊢
        simp only [Bool.false_eq_true, ite_false] at arm ⊢
        obtain ⟨back, lowerRun, lowerFrame, lowered, ⟨atLoop⟩⟩ := lower_fetched other extra vector code arm raxHeld
        have round : Frame halvingClobbers ∅ before back :=
          (throughTest.trans lowerFrame).mono (by decide) (by simp)
        obtain ⟨after, rest, restFrame, found, finish⟩ := ih (lo + (hi - lo) / 2 - lo) (by omega) (by omega) atLoop
          (controls.transport round (by decide)) (((throughTest.trans lowerFrame).lookup 1 (by decide)).trans low) (by omega)
          lowered ((round.lookup 2 (by decide)).trans first) ((round.lookup 9 (by decide)).trans held)
          ((round.lookup 13 (by decide)).trans one) (postings.kept round (by intro; simp)) rfl
        exact ⟨after, fetches_then 11 _ before back after (fetches_then 9 2 before decided back sofar lowerRun) rest,
          (round.trans restFrame).mono (by decide) (by simp), found, finish⟩
    · simp only [active, decide_false, Bool.false_eq_true, ite_false] at onward ⊢
      exact ⟨opened, openRun, through.mono (by decide) (by simp), (through.lookup 1 (by decide)).trans low, ⟨onward⟩⟩

/-! ## Bringing the header to a bound -/

/-- What a search needs in memory: the window's length and address in the header, and the
postings. The header's position word is not part of it. -/
structure Installed (header : Header) (region : Region capacity) (window : Window index bucket) (state : Native) : Prop where
  count : X86PlacedMemory.Reads state (header.cell 1).address window.countWord
  address : X86PlacedMemory.Reads state (header.cell 2).address (region.atWord window.offset)
  postings : Resident region index state

theorem installed_of_ready {header : Header} {region : Region capacity} {window : Window index bucket} {pos : ℕ}
    {state : Native} (ready : Ready header region window pos state) : Installed header region window state :=
  ⟨ready.count, ready.address, ready.postings⟩

/-- 85 bytes: `rcx := 0`, `r8` and `rdx` from the header, the halving, and `rcx` into the
header's position word. -/
def emitFind (condition : Comparison) (start : ℕ) : List ℕ :=
  X86Immediate32.code 1 0 ++ ((X86DataLoad.code true 8 6 8 ++ X86DataLoad.code true 2 6 16) ++
    (emitHalving condition (start + 20) ++ NativePostingCursor.save))

theorem emitFind_size (condition : Comparison) (start : ℕ) : (emitFind condition start).length = 85 := by
  cases condition <;> rfl

structure FindPlaced (image : NativeImage.View) (condition : Comparison) (start : ℕ) : Prop where
  extent : start + 85 ≤ image.size
  zero : Code image start (X86Immediate32.code 1 0)
  loads : Code image (start + 6) (X86DataLoad.code true 8 6 8 ++ X86DataLoad.code true 2 6 16)
  halving : HalvingPlaced image condition (start + 20)
  save : Code image (start + 78) NativePostingCursor.save

theorem findPlaced_of_emitted (image : NativeImage.View) (condition : Comparison) (start : ℕ)
    (extent : start + 85 ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emitFind condition start)) : FindPlaced image condition start := by
  obtain ⟨zero, code⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  rw [X86Immediate32.code_length] at code
  obtain ⟨loads, code⟩ := NativeWords.code_append code
  obtain ⟨halving, save⟩ := NativeWords.code_append (show Code image (start + 20) (_ ++ _) from code)
  rw [emitHalving_size] at save
  exact ⟨extent, zero, loads, halvingPlaced_of_emitted image condition _ (by omega) short halving, save⟩

private def countAndAddress (header : Header) (region : Region capacity) (window : Window index bucket) :
    List (NativeLoads.Load ⟨6, by decide, by decide⟩ header.pointer) :=
  [⟨8, by decide, 8, header.cell 1, window.countWord⟩, ⟨2, by decide, 16, header.cell 2, region.atWord window.offset⟩]

abbrev searchClobbers : Finset Register := {.rcx, .r8, .rdx, .rax, .r10, .r11, .rflags, .rip}
theorem searchClobbers_data : searchClobbers ⊆ dataRegisters := by decide

/-- **The 85 bytes write the split of the window at the bound into the header.** They ask
nothing of the position word that was there, and nothing of the order of the entries. -/
theorem fetched_find (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (code : FindPlaced image condition start)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    {b : Bound ℕ} (tests : Tests condition key b) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (findCost window b)).run before = .ok () after ∧
      Frame searchClobbers (positionBytes header) before after ∧
      Ready header region window (boundary window b) after ∧ Nonempty (At image after base (start + 85)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨cleared, zeroRun, zeroFrame, zero, ⟨atLoads⟩⟩ :=
    X86PlacedScalar.rex_immediate (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point
      (by omega) 1 0 code.zero
  have throughZero : Frame {.rcx, .rip} ∅ before cleared := X86StateFrame.registerOnly zeroFrame
  have readable (op) (used : op ∈ countAndAddress header region window) :
      X86PlacedMemory.Reads cleared op.cell.address op.value := by
    simp only [countAndAddress, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl
    · exact installed.count.preserved throughZero (by simp)
    · exact installed.address.preserved throughZero (by simp)
  obtain ⟨loaded, loadRun, loadFrame, fields, ⟨atLoop⟩⟩ :=
    NativeLoads.fetched (X86Shift.linkedHandlers other) extra vector atLoads (controls.transport throughZero (by decide))
      (countAndAddress header region window) (show start + 6 + 14 ≤ image.size by omega) code.loads
      ((throughZero.lookup 6 (by decide)).trans cursor) readable (by simp [countAndAddress])
  change At image loaded base (start + 20) at atLoop
  change (fetches 2).run cleared = .ok () loaded at loadRun
  have narrow : NativeLoads.clobbers (countAndAddress header region window) ⊆ ({.r8, .rdx, .rip} : Finset Register) := by
    simp only [countAndAddress, NativeLoads.clobbers, NativeWords.touched, NativeLoads.Load.wiring,
      Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have throughLoads := throughZero.trans (loadFrame.mono narrow (Finset.Subset.refl _))
  have countRead : lookup loaded 8 = some (BitVec.ofNat 64 window.count) :=
    (fields _ List.mem_cons_self).trans (congrArg some (by
      simp [NativePostingWindow.Window.count]))
  have addressRead : lookup loaded 2 = some (region.atWord window.offset) :=
    fields _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have rcx : lookup loaded 1 = some (BitVec.ofNat 64 0) :=
    ((loadFrame.mono narrow (Finset.Subset.refl _)).lookup 1 (by decide)).trans zero
  obtain ⟨found, halvingRun, halvingFrame, split, ⟨atSave⟩⟩ := halving_fetched other extra vector region window code.halving
    tests le_rfl atLoop (controls.transport throughLoads (by decide)) rcx (Nat.zero_le _) countRead addressRead
    ((throughLoads.lookup 9 (by decide)).trans held) ((throughLoads.lookup 13 (by decide)).trans one)
    (installed.postings.kept throughLoads (by intro; simp))
  have throughHalving := throughLoads.trans halvingFrame
  obtain ⟨after, saveRun, saveFrame, position, finish⟩ :=
    X86PlacedMemory.stores (searchHandlers other extra) vector atSave (controls.transport throughHalving (by decide))
      NativePostingCursor.frameEncoding 1 0 header.pointer (BitVec.ofNat 64 (boundary window b)) (header.cell 0)
      ((throughHalving.lookup 6 (by decide)).trans cursor) split (show start + 85 ≤ image.size from extent) code.save safe
  have whole : Frame searchClobbers (positionBytes header) before after :=
    (throughHalving.trans saveFrame).mono (by decide) (by simp [positionBytes])
  have bounded : boundary window b ≤ window.count :=
    (Mettapedia.Machines.Cursor.IndexedIntersection.partition_bounds (passed window b) 0 window.count (Nat.zero_le _)).2
  refine ⟨after, ?_, whole, ⟨bounded, position, ?_, ?_, installed.postings.kept whole outside⟩, finish⟩
  · rw [findCost, show halvingCost (passed window b) 0 window.count + 4 =
      1 + 2 + halvingCost (passed window b) 0 window.count + 1 by omega]
    exact fetches_then _ 1 before found after (fetches_then 3 _ before loaded found
      (fetches_then 1 2 before cleared loaded zeroRun loadRun) halvingRun) saveRun
  · exact installed.count.preserved whole (header.separate_words (by decide))
  · exact installed.address.preserved whole (header.separate_words (by decide))

/-! ## The whole search -/

/-- 139 bytes: bring the header to the bound, then one step of the cursor. -/
def emitSearch (condition : Comparison) (start finished : ℕ) : List ℕ :=
  emitFind condition start ++ NativePostingCursor.emit (start + 85) finished

theorem emitSearch_size (condition : Comparison) (start finished : ℕ) :
    (emitSearch condition start finished).length = 139 := by
  cases condition <;> rfl

/-- The search's bytes in an image, with the place for no answer outside of them and apart
from the place behind them, which is the exit with an answer. -/
structure SearchPlaced (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  find : FindPlaced image condition start
  step : Placed image (start + 85) finished
  leaves : finished < start ∨ start + 139 < finished

theorem searchPlaced_of_emitted (image : NativeImage.View) (condition : Comparison) (start finished : ℕ)
    (extent : start + 139 ≤ image.size) (target : finished ≤ image.size)
    (leaves : finished < start ∨ start + 139 < finished) (short : image.size < 2 ^ 31)
    (code : Code image start (emitSearch condition start finished)) : SearchPlaced image condition start finished := by
  obtain ⟨find, step⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  rw [emitFind_size] at step
  exact ⟨findPlaced_of_emitted image condition start (by omega) short find,
    NativePostingCursor.placed_of_emitted image (start + 85) finished (by omega) target short step, leaves⟩

/-- What the 139 bytes do on any window, in whatever order its entries are: they read the
entry at which the halving has split the window, and leave the header's position behind it.
`NativePostingCursor.Reached` says it for the position `boundary window b`. -/
theorem fetched_probe (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (find : FindPlaced image condition start) (step : Placed image (start + 85) finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    {b : Bound ℕ} (tests : Tests condition key b) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (findCost window b + NativePostingCursor.cost window (boundary window b))).run before = .ok () after ∧
      Frame searchClobbers (positionBytes header) before after ∧
      NativePostingCursor.Reached header region window (boundary window b) image base (start + 85) finished after := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨there, findRun, findFrame, ready, ⟨atStep⟩⟩ := fetched_find other extra vector header region window point controls
    find cursor one held installed safe outside tests
  obtain ⟨after, stepRun, stepFrame, reached⟩ := NativePostingCursor.fetched (X86Shift.linkedHandlers other) extra vector
    header region window atStep (controls.transport findFrame searchClobbers_data) step
    ((findFrame.lookup 6 (by decide)).trans cursor) ((findFrame.lookup 13 (by decide)).trans one) ready safe outside
  have wrote : NativePostingCursor.writes header window (boundary window b) ⊆ positionBytes header := by
    unfold NativePostingCursor.writes
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  exact ⟨after, fetches_then _ _ before there after findRun stepRun,
    (findFrame.trans stepFrame).mono (by decide) (Finset.union_subset (Finset.Subset.refl _) wrote), reached⟩

/-- What the 139 bytes do, wherever the place for no answer lies. A caller can use the run
as a search only if that place is apart from the bytes: `fetched_search`,
`Controls.exit_at_entry_never_leaves`. -/
theorem fetched_find_step (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (find : FindPlaced image condition start) (step : Placed image (start + 85) finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (tests : Tests condition key b) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (searchCost window b)).run before = .ok () after ∧
      Frame searchClobbers (positionBytes header) before after ∧
      match (postings window ascends).seek b with
      | some k => Holds after 10 k ∧ Stands header region window (ordinals window) (.gt k) after ∧
          Nonempty (At image after base (start + 139))
      | none => Stands header region window (ordinals window) b after ∧ Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨there, findRun, findFrame, ready, ⟨atStep⟩⟩ := fetched_find other extra vector header region window point controls
    find cursor one held installed safe outside tests
  have means := (standsFor_partition window (ascends.imp le_of_lt) b).2
  have rsi := (findFrame.lookup 6 (by decide)).trans cursor
  have r13 := (findFrame.lookup 13 (by decide)).trans one
  obtain ⟨after, stepRun, stepFrame, reached⟩ := fetched_seek (X86Shift.linkedHandlers other) extra vector header region window
    atStep (controls.transport findFrame searchClobbers_data) step rsi r13 ready safe outside ascends means
  have wrote : NativePostingCursor.writes header window (boundary window b) ⊆ positionBytes header := by
    unfold NativePostingCursor.writes
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  have rsi' := (stepFrame.lookup 6 (by decide)).trans rsi
  have r13' := (stepFrame.lookup 13 (by decide)).trans r13
  refine ⟨after, ?_, (findFrame.trans stepFrame).mono (by decide) (Finset.union_subset (Finset.Subset.refl _) wrote), ?_⟩
  · rw [searchCost, ← cost_of_standsFor window (ordinals_length window) means]
    exact fetches_then _ _ before there after findRun stepRun
  · cases answer : (postings window ascends).seek b with
    | none =>
      rw [answer] at reached
      exact ⟨⟨rsi', r13', _, means, reached.1⟩, reached.2⟩
    | some k =>
      rw [answer] at reached
      exact ⟨reached.1, ⟨rsi', r13', _, reached.2.1, reached.2.2.1⟩, reached.2.2.2⟩

/-- **One run of the 139 bytes is one search of the window's seeker, at a bound of the
caller's choice.** The caller puts the key into `r9` and has chosen the comparison so that
together they test the bound `b`. The ordinals strictly ascend. After `searchCost window b`
instructions, at most `12 (log₂ n + 1) + 16` on `n` entries, either `r10` holds the least
ordinal that `b` admits and the reader stands at `gt` of it, or no ordinal is admitted and
control is at `finished`. Nothing is asked of the header's position word, so the reader
need not have been anywhere before. Only the registers `searchClobbers` and the position
word may differ. -/
theorem fetched_search (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (code : SearchPlaced image condition start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (tests : Tests condition key b) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    searchCost window b ≤ 12 * (Nat.log 2 window.count + 1) + 16 ∧
    ∃ after, (fetches (searchCost window b)).run before = .ok () after ∧
      Frame searchClobbers (positionBytes header) before after ∧
      match (postings window ascends).seek b with
      | some k => Holds after 10 k ∧ Stands header region window (ordinals window) (.gt k) after ∧
          Nonempty (At image after base (start + 139))
      | none => Stands header region window (ordinals window) b after ∧ Nonempty (At image after base finished) := by
  exact ⟨searchCost_le window b, fetched_find_step other extra vector header region window point controls code.find code.step
    cursor one held installed safe outside ascends tests⟩

/-- **The caller can read the answer.** At the end of the run control is at the exit for
answers with `k` in `r10` exactly when the search at `b` answers `k`. -/
theorem search_reads_iff (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before state : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (code : SearchPlaced image condition start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (tests : Tests condition key b)
    (ran : letI : OtherOpcodeHandlers := searchHandlers other extra
      letI : VectorOpcodeHandlers := vector
      (fetches (searchCost window b)).run before = .ok () state) (k : ℕ) :
    Nonempty (At image state base (start + 139)) ∧ Holds state 10 k ↔ (postings window ascends).seek b = some k := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨_, there, run, _, reached⟩ := fetched_search other extra vector header region window point controls code cursor one
    held installed safe outside ascends tests
  obtain rfl := X86FuelPrefix.fetches_deterministic _ before state there ran run
  cases answer : (postings window ascends).seek b with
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
    have same := at_unique atFound reached.2 code.step.extent code.step.bound.2.1
    have apart := code.leaves
    omega

/-! ## Draining from any bound -/

/-- 144 bytes: bring the header to the bound, then the loop. -/
def emitDrain (condition : Comparison) (start finished : ℕ) : List ℕ :=
  emitFind condition start ++ emitLoop (start + 85) finished

theorem emitDrain_size (condition : Comparison) (start finished : ℕ) :
    (emitDrain condition start finished).length = 144 := by
  cases condition <;> rfl

/-- The drain's bytes in an image, with the place where they leave outside of all of them,
also of the 85 bytes in front of the loop. -/
structure DrainPlaced (image : NativeImage.View) (condition : Comparison) (start finished : ℕ) : Prop where
  find : FindPlaced image condition start
  loop : LoopPlaced image (start + 85) finished
  leaves : finished < start ∨ start + 144 ≤ finished

theorem drainPlaced_of_emitted (image : NativeImage.View) (condition : Comparison) (start finished : ℕ)
    (extent : start + 144 ≤ image.size) (target : finished ≤ image.size)
    (leaves : finished < start ∨ start + 144 ≤ finished) (short : image.size < 2 ^ 31)
    (code : Code image start (emitDrain condition start finished)) : DrainPlaced image condition start finished := by
  obtain ⟨find, loop⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  rw [emitFind_size] at loop
  exact ⟨findPlaced_of_emitted image condition start (by omega) short find,
    loopPlaced_of_emitted image (start + 85) finished (by omega) target (by omega) short loop, leaves⟩

/-- **The 144 bytes drain the window from any bound.** The position is found once, at a
price of at most `12 (log₂ n + 1) + 6` instructions (`findCost_le`), and then the loop
offers the entries of `Seeker.drain b` one after the other. -/
theorem drains_from (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (code : DrainPlaced image condition start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (tests : Tests condition key b)
    {n : ℕ} (within : n ≤ ((postings window ascends).drain b).length) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (findCost window b +
        (11 * n + if n < ((postings window ascends).drain b).length then 10 else 5))).run before = .ok () state ∧
      Frame searchClobbers (positionBytes header) before state ∧
      match ((postings window ascends).drain b)[n]? with
      | some k => Holds state 10 k ∧ Stands header region window (ordinals window) (.gt k) state ∧
          Nonempty (At image state base (start + 139))
      | none => Nonempty (At image state base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨there, findRun, findFrame, ready, ⟨atLoop⟩⟩ := fetched_find other extra vector header region window point controls
    code.find cursor one held installed safe outside tests
  have means := (standsFor_partition window (ascends.imp le_of_lt) b).2
  obtain ⟨state, loopRun, loopFrame, reached⟩ := loop_drains (X86Shift.linkedHandlers other) extra vector header region window
    atLoop (controls.transport findFrame searchClobbers_data) code.loop safe outside ascends
    ⟨(findFrame.lookup 6 (by decide)).trans cursor, (findFrame.lookup 13 (by decide)).trans one, _, means, ready⟩ within
  exact ⟨state, fetches_then _ _ before there state findRun loopRun,
    (findFrame.trans loopFrame).mono (by decide) (by simp), reached⟩

/-- **A reader that has kept nothing but its last answer goes on from there.** Let a drain
have begun with `pre` and then `x`. The caller puts `x` into `r9` and enters the 144 bytes
whose comparison is `≤`. The loop offers the rest of the drain. No position was kept: the
header's position word may hold anything. -/
theorem resumes_from_answer (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    (code : DrainPlaced image .lessEqualUnsigned start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (installed : Installed header region window before) (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} {pre post : List ℕ} {x : ℕ}
    (split : (postings window ascends).drain b = pre ++ x :: post) (kept : Holds before 9 x)
    {n : ℕ} (within : n ≤ post.length) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (findCost window (.gt x) + (11 * n + if n < post.length then 10 else 5))).run before = .ok () state ∧
      Frame searchClobbers (positionBytes header) before state ∧
      match post[n]? with
      | some k => Holds state 10 k ∧ Stands header region window (ordinals window) (.gt k) state ∧
          Nonempty (At image state base (start + 139))
      | none => Nonempty (At image state base finished) := by
  obtain ⟨key, held, rfl⟩ := kept
  have rest := (postings window ascends).drain_resume b pre post key.toNat split
  have run := drains_from (n := n) other extra vector header region window point controls code cursor one held installed safe
    outside ascends (tests_gt key) (rest.symm ▸ within)
  rwa [rest] at run

namespace Controls

/-- Negative: the same bytes with their own entry as the place for no answer. When the
search has no answer, the machine is at `finished` at the charged time, as it should be,
and starts over. It never leaves. That the exit lies outside the loop alone does not help:
the entry is in front of the loop. -/
theorem exit_at_entry_never_leaves (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index bucket)
    (point : At image before base start) (controls : Controls before)
    {condition : Comparison} (find : FindPlaced image condition start) (step : Placed image (start + 85) start)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    {key : Word} (held : lookup before 9 = some key) (installed : Installed header region window before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (ascends : (ordinals window).Pairwise (· < ·)) {b : Bound ℕ} (tests : Tests condition key b)
    (nothing : (postings window ascends).seek b = none) (rounds : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (searchCost window b * rounds)).run before = .ok () after ∧ Nonempty (At image after base start) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  induction rounds generalizing before with
  | zero => exact ⟨before, X86FuelPrefix.fetches_zero before, ⟨point⟩⟩
  | succ rounds ih =>
    obtain ⟨again, ran, frame, reached⟩ := fetched_find_step other extra vector header region window point controls find step
      cursor one held installed safe outside ascends tests
    rw [nothing] at reached
    obtain ⟨⟨rsi, r13, _, _, ready⟩, ⟨atStart⟩⟩ := reached
    obtain ⟨after, rest, finish⟩ := ih atStart (controls.transport frame searchClobbers_data) rsi r13
      ((frame.lookup 9 (by decide)).trans held) (installed_of_ready ready)
    exact ⟨after, by rw [Nat.mul_succ, Nat.add_comm]; exact fetches_then _ _ before again after ran rest, finish⟩

end Controls

end Mettapedia.Machines.TIsa.Cursors
