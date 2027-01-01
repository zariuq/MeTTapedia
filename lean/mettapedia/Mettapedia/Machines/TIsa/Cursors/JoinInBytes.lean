module

public import Mettapedia.Machines.TIsa.Cursors.PostingIntersection

/-!
# What the algebra says of a join, for the bytes

`PostingIntersection` shows that a run of its bytes is a search of `Seeker.inter`. So what is
proved of seekers holds of the loop of 458 bytes. This module says it in one place. Nothing
here is a second proof: each theorem reads one of the algebra's off the run.

| the algebra | the bytes |
|---|---|
| `Seeker.drain` | `intersection_drains`: search number `n` ends with entry `n` of the drain |
| its converse at the machine | `handsOver_iff` |
| `Seeker.mem_drain` | `handsOver_exactly`: what is handed over are the ordinals that stand in both windows and that the bound admits |
| `Seeker.drain_pairwise` | `handsOver_ascending`: in ascending order, so none twice |
| `Seeker.drain_resume` | `handsOver_resumes`: from the last answer alone, in any machine |
| `Seeker.interDrainSeeks_le` | `drainSearches_le`, `drainCost_le`: at most two searches for each ordinal of the first window and one more, each at the price of a logarithm |
| `Cut.drainSearches_le` | `drainCost_le_of_cut`: one price for each block into which the two windows cut the ordinals, one for each answer, and two more; `drainCost_lt_walk`: when this is less than a walk |

The set is the intersection of the two sets of ordinals. A join of two bags is another thing:
it has a pair for every two equal entries, so it has to match the groups of equal keys first
and then take the product of the occurrences on both sides. That is `BagJoinInBytes`.

The first window has to ascend strictly for this. If it ascends only weakly, the loop hands
over each of its entries whose ordinal stands in the second window, a repeated one as often
as it is there: `meet_drains` with the labels of `occurrences_labelled`. In the second window
repetitions change nothing.

The windows are the same from the first instruction to the last, also across an
interruption. The states are compared at the ends of the searches; what happens in between
is not said.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches fetches_then)
open StoreInstructions
open MemoryBinding (Native)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-! ## The call -/

/-- What the caller of the bytes prepares: control at the first byte, the two headers'
pointers in `rbx` and `r14`, 1 in `r13`, a key in `r9` that tests the bound together with the
comparison in the bytes, and the two windows in memory. The position words may hold
anything. -/
structure Called (image : NativeImage.View) (base : BitVec 48) (condition : Comparison) (start : ℕ) (x y : Place)
    (b : Bound ℕ) (state : Native) : Prop where
  point : Nonempty (At image state base start)
  controls : Nonempty (Controls state)
  rbx : lookup state 3 = some x.header.pointer
  r14 : lookup state 14 = some y.header.pointer
  one : lookup state 13 = some 1
  key : ∃ key, lookup state 9 = some key ∧ Tests condition key b
  first : x.Holds state
  second : y.Holds state

variable {x y : Place}

/-! ## The loop, for any labels of the first window -/

section Labels

variable {K : Type*} [LinearOrder K]

/-- The drain of the shared labels, written as a list: the labels of the first window, in
their order, that the bound admits and whose ordinal stands in the second window. -/
theorem shared_drain {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (b : Bound K) :
    (shared labelled sorted).drain b = labels.filter fun k => decide (L.value k ∈ ordinals y.window ∧ b.admits k) := by
  refine ((shared labelled sorted).drain_pairwise b).eq_of_mem_iff (labelled.ascends.filter _) fun k => ?_
  rw [Seeker.mem_drain, common_keys, Finset.mem_filter, ofSorted_keys, ofSorted_keys, List.mem_toFinset, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq, and_assoc]

/-- **The exact count up to the end of search number `n`**, counted from 0: the position is
found once, there is a search at the bound and one at `gt` of each answer so far, and a jump
between any two. -/
def meetClock {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) (b : Bound ℕ) (answers : List K) (n : ℕ) : ℕ :=
  findCost x.window b + 1 +
    (((L.lift b :: answers.map .gt).take (n + 1)).map (nextCost labelled sorted)).sum + n

/-- **The loop drains the seeker of the shared labels**: the entries of the first window
whose ordinal stands in the second one, each with its label. The first window ascends
weakly; with the pairs (ordinal, position) as labels a repeated ordinal is handed over once
for each time it stands there. -/
theorem meet_drains (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetLoop image condition start finished)
    {L : Labelling K ℕ} {labels : List K} (labelled : Labelled x.window L labels)
    (sorted : (ordinals y.window).Pairwise (· ≤ ·)) {b : Bound ℕ} {before : Native}
    (called : Called image base condition start x y b before)
    {n : ℕ} (within : n ≤ ((shared labelled sorted).drain (L.lift b)).length) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (meetClock labelled sorted b ((shared labelled sorted).drain (L.lift b)) n)).run before =
        .ok () state ∧
      Frame turnClobbers (x.position ∪ y.position) before state ∧
      match ((shared labelled sorted).drain (L.lift b))[n]? with
      | some k => Offers x.header x.region x.window labels k state ∧ PairStands x y labels (.gt k) state ∧
          Nonempty (At image state base (start + 453))
      | none => Nonempty (At image state base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨⟨point⟩, ⟨controls⟩, rbx, r14, one, ⟨key, held, tests⟩, first, second⟩ := called
  obtain ⟨there, findRun, findFrame, stands, atNext⟩ := prelude_fetched other extra vector beside code.bytes labelled point
    controls rbx r14 one held tests first second
  obtain ⟨state, ⟨ran, frame⟩, reached⟩ := SeekCode.drains
    (meetCode_searches other extra vector beside code.bytes labelled sorted)
    (meet_returns other extra vector code.back labelled sorted)
    ⟨atNext, ⟨controls.transport findFrame turnClobbers_data⟩⟩ stands within
  have loopFrame : Frame turnClobbers (x.position ∪ y.position) there state := frame
  refine ⟨state, ?_, (findFrame.trans loopFrame).mono (by simp) (by simp), ?_⟩
  · have pauses : (((((shared labelled sorted).drain (L.lift b)).take n)).map fun _ => 1).sum = n := by
      simp [within]
    have split := fetches_then _ _ before there state findRun ran
    rw [SeekCode.clock, pauses, ← Nat.add_assoc] at split
    exact split
  · cases entry : ((shared labelled sorted).drain (L.lift b))[n]? with
    | none => rw [entry] at reached; exact reached.2.1
    | some k => rw [entry] at reached; exact ⟨reached.1, reached.2.1, reached.2.2.1⟩

end Labels

/-! ## The loop on ordinals -/

section Ordinals

variable (ascends : (ordinals x.window).Pairwise (· < ·)) (sorted : (ordinals y.window).Pairwise (· ≤ ·))

/-- The drain of the intersection, written as a list. -/
theorem bothWindows_drain (b : Bound ℕ) :
    (bothWindows ascends sorted).drain b =
      (ordinals x.window).filter fun k => decide (k ∈ ordinals y.window ∧ b.admits k) :=
  (common_same_drain _ _ b).symm.trans (shared_drain (ordinals_labelled ascends) sorted b)

/-- The exact count of a drain of the intersection up to the end of its search number `n`. -/
def drainCost (b : Bound ℕ) (n : ℕ) : ℕ :=
  meetClock (ordinals_labelled ascends) sorted b ((bothWindows ascends sorted).drain b) n

/-- **The loop drains the algebra's intersection.** Search number `n`, counted from 0, ends
after `drainCost b n` instructions with entry `n` of `(X.inter Y).drain b` in `r10`, and the
search after the last entry ends at `finished`. -/
theorem intersection_drains (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (beside : Beside image base x y)
    {condition : Comparison} {start finished : ℕ} (code : MeetLoop image condition start finished)
    {b : Bound ℕ} {before : Native} (called : Called image base condition start x y b before)
    {n : ℕ} (within : n ≤ ((bothWindows ascends sorted).drain b).length) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (drainCost ascends sorted b n)).run before = .ok () state ∧
      Frame turnClobbers (x.position ∪ y.position) before state ∧
      match ((bothWindows ascends sorted).drain b)[n]? with
      | some k => Holds state 10 k ∧ PairStands x y (ordinals x.window) (.gt k) state ∧
          Nonempty (At image state base (start + 453))
      | none => Nonempty (At image state base finished) := by
  have same : (shared (ordinals_labelled ascends) sorted).drain (Labelling.same.lift b) =
      (bothWindows ascends sorted).drain b := common_same_drain _ _ b
  obtain ⟨state, ran, frame, reached⟩ := meet_drains (n := n) other extra vector beside code (ordinals_labelled ascends) sorted
    called (same.symm ▸ within)
  rw [same] at ran reached
  refine ⟨state, ran, frame, ?_⟩
  cases entry : ((bothWindows ascends sorted).drain b)[n]? with
  | none => rw [entry] at reached; exact reached
  | some k => rw [entry] at reached; exact ⟨reached.1.holds, reached.2⟩

/-- After `count` instructions control is at the exit for answers, with `k` in `r10`. -/
def HandsOver (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (image : NativeImage.View) (base : BitVec 48) (start count : ℕ) (before : Native) (k : ℕ) : Prop :=
  letI : OtherOpcodeHandlers := searchHandlers other extra
  letI : VectorOpcodeHandlers := vector
  ∃ state, (fetches count).run before = .ok () state ∧ Nonempty (At image state base (start + 453)) ∧ Holds state 10 k

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
  {image : NativeImage.View} {base : BitVec 48} (beside : Beside image base x y)
  {condition : Comparison} {start finished : ℕ} (code : MeetLoop image condition start finished)
  {b : Bound ℕ} {before : Native} (called : Called image base condition start x y b before)

include beside code called

/-- **At the end of search number `n` the loop hands over `k` exactly when `k` is entry `n` of
the drain.** -/
theorem handsOver_iff {n : ℕ} (within : n ≤ ((bothWindows ascends sorted).drain b).length) (k : ℕ) :
    HandsOver other extra vector image base start (drainCost ascends sorted b n) before k ↔
      ((bothWindows ascends sorted).drain b)[n]? = some k := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨there, run, _, reached⟩ := intersection_drains ascends sorted other extra vector beside code called within
  constructor
  · rintro ⟨state, ran, atFound, held⟩
    obtain rfl := X86FuelPrefix.fetches_deterministic _ before state there ran run
    cases entry : ((bothWindows ascends sorted).drain b)[n]? with
    | some l => rw [entry] at reached; exact congrArg some (reached.1.unique held)
    | none =>
      rw [entry] at reached
      have same := at_unique atFound reached code.bytes.extent code.bytes.step.bound.2.1
      have apart := code.leaves
      omega
  · intro entry
    rw [entry] at reached
    exact ⟨there, run, reached.2.2, reached.1⟩

/-- **What the loop hands over are exactly the ordinals that stand in both windows** and that
the bound admits (`Seeker.mem_drain`). -/
theorem handsOver_exactly (k : ℕ) :
    (∃ n ≤ ((bothWindows ascends sorted).drain b).length,
        HandsOver other extra vector image base start (drainCost ascends sorted b n) before k) ↔
      (k ∈ ordinals x.window ∧ k ∈ ordinals y.window) ∧ b.admits k := by
  rw [← mem_bothWindows ascends sorted k, ← (bothWindows ascends sorted).mem_drain b k, List.mem_iff_getElem?]
  constructor
  · rintro ⟨n, within, handed⟩
    exact ⟨n, (handsOver_iff ascends sorted other extra vector beside code called within k).mp handed⟩
  · rintro ⟨n, entry⟩
    have within := le_of_lt (List.getElem?_eq_some_iff.mp entry).choose
    exact ⟨n, within, (handsOver_iff ascends sorted other extra vector beside code called within k).mpr entry⟩

/-- **What is handed over later is larger**, so nothing is handed over twice
(`Seeker.drain_pairwise`). -/
theorem handsOver_ascending {m n : ℕ} (earlier : m < n) (within : n ≤ ((bothWindows ascends sorted).drain b).length)
    {l k : ℕ} (first : HandsOver other extra vector image base start (drainCost ascends sorted b m) before l)
    (second : HandsOver other extra vector image base start (drainCost ascends sorted b n) before k) : l < k := by
  obtain ⟨mInside, rfl⟩ := List.getElem?_eq_some_iff.mp
    ((handsOver_iff ascends sorted other extra vector beside code called (earlier.le.trans within) l).mp first)
  obtain ⟨nInside, rfl⟩ := List.getElem?_eq_some_iff.mp
    ((handsOver_iff ascends sorted other extra vector beside code called within k).mp second)
  exact List.pairwise_iff_getElem.mp ((bothWindows ascends sorted).drain_pairwise b) m n mInside nInside earlier

omit called in
/-- **The loop goes on from the last answer alone** (`Seeker.drain_resume`). Let the drain from
`b` have begun with `pre` and then `last`. Any machine that is called at `gt last`, with the
same two windows, is handed the rest of the drain. Neither position word is needed. -/
theorem handsOver_resumes {pre post : List ℕ} {last : ℕ}
    (split : (bothWindows ascends sorted).drain b = pre ++ last :: post) {again : Native}
    (called : Called image base condition start x y (.gt last) again) {n : ℕ} (within : n ≤ post.length) (k : ℕ) :
    HandsOver other extra vector image base start (drainCost ascends sorted (.gt last) n) again k ↔ post[n]? = some k := by
  have rest := (bothWindows ascends sorted).drain_resume b pre post last split
  have handed := handsOver_iff ascends sorted other extra vector beside code called (n := n) (rest.symm ▸ within) k
  rwa [rest] at handed

omit beside code called

/-- **A whole drain costs one price for each of its searches and one more.** The searches are
at most those of the algebra's leapfrog, hence at most two for each ordinal of the first
window that `b` admits, and one more (`Seeker.interDrainSeeks_le`). -/
theorem drainCost_le (b : Bound ℕ) :
    drainCost ascends sorted b ((bothWindows ascends sorted).drain b).length ≤
        (drainSearches (postings x.window ascends) (ofSorted (ordinals y.window) sorted) b + 1) * (turnPrice x y + 1) ∧
      drainSearches (postings x.window ascends) (ofSorted (ordinals y.window) sorted) b ≤
        2 * ((postings x.window ascends).keys.filter b.admits).card + 1 := by
  refine ⟨?_, (drainSearches_le _ _ b).2⟩
  have found := findCost_le x.window b
  have longer := Nat.log_mono_right (b := 2) (le_max_left x.window.count y.window.count)
  have price : findCost x.window b + 12 ≤ turnPrice x y := by unfold turnPrice; omega
  -- each search costs at most its price, and there is at least one for each answer
  have each (bounds : List (Bound ℕ)) :
      (bounds.map (nextCost (ordinals_labelled ascends) sorted)).sum ≤
          (bounds.map fun c => (changesAt ascends sorted c).length + 1).sum * turnPrice x y ∧
        bounds.length ≤ (bounds.map fun c => (changesAt ascends sorted c).length + 1).sum := by
    induction bounds with
    | nil => simp
    | cons c rest ih =>
      have one : nextCost (ordinals_labelled ascends) sorted c ≤ 11 + (changesAt ascends sorted c).length * turnPrice x y :=
        nextCost_le _ sorted c
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨paid, searches⟩ := each (b :: ((bothWindows ascends sorted).drain b).map .gt)
  have total : (((Labelling.same.lift b :: ((bothWindows ascends sorted).drain b).map .gt).take
      (((bothWindows ascends sorted).drain b).length + 1)).map (nextCost (ordinals_labelled ascends) sorted)).sum ≤
      drainSearches (postings x.window ascends) (ofSorted (ordinals y.window) sorted) b * turnPrice x y := by
    rw [List.take_of_length_le (by simp)]
    exact paid
  have answers : ((bothWindows ascends sorted).drain b).length + 1 ≤
      drainSearches (postings x.window ascends) (ofSorted (ordinals y.window) sorted) b := by
    rw [List.length_cons, List.length_map] at searches
    exact searches
  unfold drainCost meetClock
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- **What a whole drain costs, read off the two windows.** Let the ordinals be cut into `m`
blocks that follow each other, none with entries of both windows, unless all of them are one
common ordinal. Then a whole drain costs at most one price for each block, one for each
answer, and two more. The lengths of the windows enter only through the logarithm in the
price. -/
theorem drainCost_le_of_cut {m : ℕ} {block : ℕ → Fin m} (ordered : Monotone block)
    (parts : ∀ k ∈ ordinals x.window, ∀ l ∈ ordinals y.window, block k = block l → k = l) (b : Bound ℕ) :
    drainCost ascends sorted b ((bothWindows ascends sorted).drain b).length ≤
      (m + ((bothWindows ascends sorted).drain b).length + 2) * (turnPrice x y + 1) := by
  have few : drainSearches (postings x.window ascends) (ofSorted (ordinals y.window) sorted) b ≤
      m + ((bothWindows ascends sorted).drain b).length + 1 := (cut_of_windows ascends sorted ordered parts).drainSearches_le b
  exact (drainCost_le ascends sorted b).1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right few 1))

/-- **When the whole join costs less than a walk** through the first window, which only hands
over that window's entries and compares them with nothing (`walk_fetched`). -/
theorem drainCost_lt_walk {m : ℕ} {block : ℕ → Fin m} (ordered : Monotone block)
    (parts : ∀ k ∈ ordinals x.window, ∀ l ∈ ordinals y.window, block k = block l → k = l) {b : Bound ℕ}
    (long : (m + ((bothWindows ascends sorted).drain b).length + 2) * (turnPrice x y + 1) < walkCost x) :
    drainCost ascends sorted b ((bothWindows ascends sorted).drain b).length < walkCost x :=
  (drainCost_le_of_cut ascends sorted ordered parts b).trans_lt long

end Ordinals

end Mettapedia.Machines.TIsa.Cursors
