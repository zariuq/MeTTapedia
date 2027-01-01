module

public import Mettapedia.Machines.TIsa.Cursors.PostingBagJoin

/-!
# What the algebra says of the join of two bags, for the bytes

`PostingBagJoin` shows that a run of its bytes is a search of `bagJoin`. So what is proved of
seekers holds of the loop of 662 bytes, and this module says it in one place.

| the algebra | the bytes |
|---|---|
| `Seeker.drain` | `join_drains`: search number `n` ends with answer number `n` of the drain, and the one after the last answer at `finished` |
| its converse at the machine | `handsPair_iff`: the two words in `r8` and `r9` are the values of answer number `n`, and of nothing else |
| `Seeker.mem_drain`, `bagJoin_perm` | `joined_values_perm`: as a bag, the pairs of words are the nested loop over the two lists of records |
| `Seeker.drain_resume` | `join_resumes`: from an answer that the machine holds, whoever found it |
| `Cut.drain`, `drainSearches_le` | `joinClock_le`, `joinClock_le_of_cut`, `joinClock_le_of_keys`: what a whole join costs |

**What a whole join costs.** `joinClock` is the exact count. It is at most one `turnPrice` for
each change of side between the two windows and one more, and 47 instructions for each answer and
10 more. The price is a logarithm of the longer window. The number of changes of side can be read
off the two windows: at most `m` with a cut of the keys into `m` blocks, and never more than twice
the number of different keys in the first window. So repeated keys cost no further search: a group
of `g` entries against one of `h` is found once, and then costs a constant for each of its `g h`
answers.

Between two searches the loop makes one jump. A caller who puts other code in its place gets the
same drain if this code returns to `start` and leaves alone what `Shown` names
(`SeekCode.Returns`).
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

variable {x y : Place}

/-! ## The call and the drain -/

/-- What the caller of the join prepares: what he prepares for the intersection (`Called`), with
control at the second entry of the bytes, and the two columns of values. -/
structure JoinCalled (image : NativeImage.View) (base : BitVec 48) (condition : Comparison) (start : ℕ) (cx : Column x)
    (cy : Column y) (b : Bound ℕ) (state : Native) : Prop where
  called : Called image base condition (start + 144) x y b state
  first : cx.Holds state
  second : cy.Holds state

section Drain

variable (xSorted : (ordinals x.window).Pairwise (· ≤ ·)) (ySorted : (ordinals y.window).Pairwise (· ≤ ·))

/-- The answers of the join from the bound `b` on keys on, in the order in which they come. -/
abbrev answersFrom (x y : Place) (b : Bound ℕ) : List (ℕ ×ₗ ℕ ×ₗ ℕ) :=
  (bagJoin (ordinals x.window) (ordinals y.window)).drain (Labelling.answers.lift b)

/-- **The exact count up to the end of search number `n`**, counted from 0: the first search, and
for each answer so far the jump back and the way to the next one. -/
def joinClock (b : Bound ℕ) (n : ℕ) : ℕ :=
  beginCost xSorted ySorted b + (((answersFrom x y b).take n).map fun a => 1 + advanceCost xSorted ySorted a).sum

private theorem clock_from_answer (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (image : NativeImage.View) (base : BitVec 48) (start finished : ℕ) (cx : Column x) (cy : Column y)
    (a : ℕ ×ₗ ℕ ×ₗ ℕ) (keys : List (ℕ ×ₗ ℕ ×ₗ ℕ)) {n : ℕ} (within : n ≤ keys.length) :
    1 + (joinCode other extra vector image base start finished cx cy xSorted ySorted).clock (fun _ => 1) (.gt a) keys n =
      (((a :: keys).take (n + 1)).map fun a => 1 + advanceCost xSorted ySorted a).sum := by
  have bounds : (.gt a :: keys.map .gt : List (Bound (ℕ ×ₗ ℕ ×ₗ ℕ))) = (a :: keys).map .gt := rfl
  have costs : (joinCode other extra vector image base start finished cx cy xSorted ySorted).cost ∘ Bound.gt =
      advanceCost xSorted ySorted := rfl
  have length : ((a :: keys).take (n + 1)).length = n + 1 := by
    rw [List.length_take, List.length_cons]
    omega
  have pauses : ((keys.take n).map fun _ => 1).sum = n := by simp [within]
  rw [SeekCode.clock, bounds, ← List.map_take, List.map_map, costs, pauses, List.sum_map_add, List.map_const', List.sum_replicate,
    length, smul_eq_mul]
  omega

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
  {image : NativeImage.View} {base : BitVec 48} {condition : Comparison} {start finished : ℕ} {cx : Column x} {cy : Column y}

/-- **The loop drains the join.** Search number `n`, counted from 0, ends after `joinClock b n`
instructions with answer number `n` in the machine, and the search after the last answer ends
at `finished`. -/
theorem join_drains (code : JoinLoop image condition start finished) (beside : ColumnsBeside image base cx cy) {b : Bound ℕ}
    {before : Native} (called : JoinCalled image base condition start cx cy b before) {n : ℕ}
    (within : n ≤ (answersFrom x y b).length) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (joinClock xSorted ySorted b n)).run before = .ok () state ∧
      Frame joinClobbers (x.position ∪ y.position) before state ∧
      Outcome cx cy image base (start + 657) finished state (answersFrom x y b)[n]? := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨controls⟩ := called.called.controls
  obtain ⟨held, ran, frame, outcome⟩ := begin_fetched other extra vector xSorted ySorted code.bytes beside called.called
    called.first called.second
  cases n with
  | zero =>
    refine ⟨held, ?_, frame, ?_⟩
    · rw [joinClock, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      exact ran
    · rw [SeekCode.drain_head]
      exact outcome
  | succ n =>
    cases answer : (bagJoin (ordinals x.window) (ordinals y.window)).seek (Labelling.answers.lift b) with
    | none =>
      rw [answersFrom, Seeker.drain_of_none _ answer] at within
      exact absurd within (Nat.not_succ_le_zero n)
    | some a =>
      rw [answer] at outcome
      have rest : answersFrom x y b = a :: (bagJoin (ordinals x.window) (ordinals y.window)).drain (.gt a) :=
        Seeker.drain_of_some _ answer
      rw [rest] at within
      have few := Nat.le_of_succ_le_succ within
      obtain ⟨back, ⟨pauseRun, pauseFrame⟩, stands, arrived⟩ := join_returns other extra vector xSorted ySorted
        (finished := finished) code.back a held ⟨outcome.2, ⟨controls.transport frame joinClobbers_data⟩⟩ outcome.1
        (.inl ⟨a, rfl, outcome.1⟩)
      obtain ⟨state, ⟨loopRun, loopFrame⟩, reached⟩ := SeekCode.drains (n := n)
        (joinCode_searches other extra vector xSorted ySorted code beside) (join_returns other extra vector xSorted ySorted code.back)
        arrived stands few
      have loopRun : (fetches _).run back = .ok () state := loopRun
      have pauseRun : (fetches 1).run held = .ok () back := pauseRun
      have pauseFrame : Frame joinClobbers (x.position ∪ y.position) held back := pauseFrame
      have loopFrame : Frame joinClobbers (x.position ∪ y.position) back state := loopFrame
      refine ⟨state, ?_, ((frame.trans pauseFrame).trans loopFrame).mono (by simp) (by simp), ?_⟩
      · rw [joinClock, rest, ← clock_from_answer xSorted ySorted other extra vector image base start finished cx cy a _ few]
        exact fetches_then _ _ before held state ran (fetches_then 1 _ held back state pauseRun loopRun)
      · rw [rest, List.getElem?_cons_succ]
        cases entry : ((bagJoin (ordinals x.window) (ordinals y.window)).drain (.gt a))[n]? with
        | none => rw [entry] at reached; exact reached.2.1
        | some c => rw [entry] at reached; exact ⟨reached.1, reached.2.2.1⟩

/-- **The loop goes on from the last answer** (`Seeker.drain_resume`). Let the drain have begun with
`pre` and then `a`. Any machine that holds the answer `a` at the first entry of the bytes is
handed the rest, at exact counts. Holding an answer is what `Shown` says: the key, the two
positions, and the start of the group, which is a function of the key. Who found the answer, and
when, plays no part. -/
theorem join_resumes (code : JoinLoop image condition start finished) (beside : ColumnsBeside image base cx cy) {b : Bound ℕ}
    {pre post : List (ℕ ×ₗ ℕ ×ₗ ℕ)} {a : ℕ ×ₗ ℕ ×ₗ ℕ} (split : answersFrom x y b = pre ++ a :: post) {again : Native}
    (point : Nonempty (At image again base start)) (controls : Nonempty (Controls again)) (shown : Shown cx cy a again)
    {n : ℕ} (within : n ≤ post.length) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches (advanceCost xSorted ySorted a +
        ((post.take n).map fun c => 1 + advanceCost xSorted ySorted c).sum)).run again = .ok () state ∧
      Outcome cx cy image base (start + 657) finished state post[n]? := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨state, ⟨ran, _⟩, reached⟩ := SeekCode.resumes (joinCode_searches other extra vector xSorted ySorted code beside)
    (join_returns other extra vector xSorted ySorted code.back) split ⟨point, controls⟩ (.inl ⟨a, rfl, shown⟩) within
  have count := clock_from_answer xSorted ySorted other extra vector image base start finished cx cy a post within
  rw [List.take_succ_cons, List.map_cons, List.sum_cons] at count
  have ran : (fetches _).run again = .ok () state := ran
  rw [show (joinCode other extra vector image base start finished cx cy xSorted ySorted).clock (fun _ => 1) (.gt a) post n =
    advanceCost xSorted ySorted a + ((post.take n).map fun c => 1 + advanceCost xSorted ySorted c).sum by omega] at ran
  refine ⟨state, ran, ?_⟩
  cases entry : post[n]? with
  | none => rw [entry] at reached; exact reached.2.1
  | some c => rw [entry] at reached; exact ⟨reached.1, reached.2.2.1⟩

/-! ## What is handed over -/

/-- After `count` instructions control is at the exit for answers, with the word `u` in `r8` and
the word `w` in `r9`. -/
def HandsPair (image : NativeImage.View) (base : BitVec 48) (start count : ℕ) (before : Native) (pair : Word × Word) : Prop :=
  letI : OtherOpcodeHandlers := searchHandlers other extra
  letI : VectorOpcodeHandlers := vector
  ∃ state, (fetches count).run before = .ok () state ∧ Nonempty (At image state base (start + 657)) ∧
    lookup state 8 = some pair.1 ∧ lookup state 9 = some pair.2

/-- The two values of an answer. -/
def valuesOf (cx : Column x) (cy : Column y) (a : ℕ ×ₗ ℕ ×ₗ ℕ) : Word × Word :=
  (cx.values (positions a).1, cy.values (positions a).2)

/-- **At the end of search number `n` the loop hands over exactly the values of answer number
`n`**, and nothing after the last one. -/
theorem handsPair_iff (code : JoinLoop image condition start finished) (beside : ColumnsBeside image base cx cy) {b : Bound ℕ}
    {before : Native} (called : JoinCalled image base condition start cx cy b before) {n : ℕ}
    (within : n ≤ (answersFrom x y b).length) (pair : Word × Word) :
    HandsPair other extra vector image base start (joinClock xSorted ySorted b n) before pair ↔
      ((answersFrom x y b).map (valuesOf cx cy))[n]? = some pair := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨there, run, _, outcome⟩ := join_drains xSorted ySorted other extra vector code beside called within
  rw [List.getElem?_map]
  constructor
  · rintro ⟨state, ran, atFound, one, two⟩
    obtain rfl := X86FuelPrefix.fetches_deterministic _ before state there ran run
    cases entry : (answersFrom x y b)[n]? with
    | some a =>
      rw [entry] at outcome
      exact congrArg some (Prod.ext (Option.some.inj (outcome.1.first.symm.trans one))
        (Option.some.inj (outcome.1.second.symm.trans two)))
    | none =>
      rw [entry] at outcome
      have extent := code.bytes.extent
      have here := at_unique atFound outcome (by omega) code.bytes.down.bound.2.1
      have apart := code.leaves
      omega
  · intro entry
    obtain ⟨a, here, rfl⟩ := Option.map_eq_some_iff.mp entry
    rw [here] at outcome
    exact ⟨there, run, outcome.2, outcome.1.first, outcome.1.second⟩

end Drain

/-- The records of a window and its column: the key and the value of each entry. -/
def Column.records {p : Place} (c : Column p) : List (ℕ × Word) := (ordinals p.window).zipIdx.map fun e => (e.1, c.values e.2)

theorem Column.records_keys {p : Place} (c : Column p) : c.records.map Prod.fst = ordinals p.window := by
  simp [Column.records, Function.comp_def]

/-- **The bag that the loop hands over.** From the front, the pairs of values are those of the
nested loop over the two lists of records: for each record of the first window, each record of the
second with the same key. Each pair comes as often as it stands there. -/
theorem joined_values_perm (cx : Column x) (cy : Column y) :
    ((answersFrom x y .all).map (valuesOf cx cy)).Perm
      (cx.records.flatMap fun r => (cy.records.filter fun s => decide (r.1 = s.1)).map fun s => (r.2, s.2)) := by
  have join := bagJoin_perm cx.records cy.records Prod.fst Prod.fst fun r s => (r.2, s.2)
  rw [cx.records_keys, cy.records_keys] at join
  refine List.Perm.trans (List.Perm.of_eq ?_) join
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun a member => ?_
  obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨first, second⟩ := mem_bagJoin.mp ((Seeker.mem_drain _ _ _).mp member).1
  simp [Column.records, valuesOf, positions, first, second]

/-! ## What a whole drain costs -/

section Cost

variable (xSorted : (ordinals x.window).Pairwise (· ≤ ·)) (ySorted : (ordinals y.window).Pairwise (· ≤ ·))

/-- The keys that both windows hold. -/
abbrev commonKeys : Seeker ℕ := (ofSorted (ordinals x.window) xSorted).inter (ofSorted (ordinals y.window) ySorted)

/-- They are the keys of the answers. -/
theorem commonKeys_values : (commonKeys xSorted ySorted).keys =
    (bagJoin (ordinals x.window) (ordinals y.window)).keys.image Labelling.answers.value := by
  ext k
  rw [Seeker.inter_keys, Finset.mem_inter, ofSorted_keys, ofSorted_keys, List.mem_toFinset, List.mem_toFinset, Finset.mem_image]
  constructor
  · rintro ⟨first, second⟩
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp first
    obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp second
    exact ⟨paired k i j, mem_bagJoin.mpr ⟨here, there⟩, rfl⟩
  · rintro ⟨a, member, rfl⟩
    obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
    obtain ⟨here, there⟩ := mem_bagJoin.mp member
    exact ⟨List.mem_of_getElem? here, List.mem_of_getElem? there⟩

/-- From one answer to the next: at most 36 instructions beside the search for a new key. -/
theorem advanceCost_le (a : ℕ ×ₗ ℕ ×ₗ ℕ) :
    advanceCost xSorted ySorted a ≤ 36 + turnsCost xSorted ySorted (.gt (ofLex a).1) := by
  unfold advanceCost downCost
  split_ifs <;> omega

/-- If the next answer has the same key, there is no such search. -/
theorem advanceCost_same {a c : ℕ ×ₗ ℕ ×ₗ ℕ} (held : a ∈ (bagJoin (ordinals x.window) (ordinals y.window)).keys)
    (next : (bagJoin (ordinals x.window) (ordinals y.window)).seek (.gt a) = some c) (same : (ofLex c).1 = (ofLex a).1) :
    advanceCost xSorted ySorted a ≤ 36 := by
  obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨⟨l, t⟩, rfl⟩ := toLex.surjective c
  obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective t
  obtain rfl : l = k := same
  obtain ⟨here, there⟩ := mem_bagJoin.mp held
  obtain ⟨member, admitted, _⟩ := Seeker.seek_some _ _ _ next
  obtain ⟨first, second⟩ := mem_bagJoin.mp member
  change (if (ordinals y.window)[j + 1]? = some l then 21 else
    (if j + 1 < y.window.count then 13 else 6) + downCost xSorted ySorted l i) ≤ 36
  by_cases row : (ordinals y.window)[j + 1]? = some l
  · rw [ite_eq_left row]
    omega
  · -- the answer is in a later row, so the next entry of the first window has the same key
    have later := (fromRow_of_ended xSorted ySorted here there row l i' j' first second).mp admitted
    have again : (ordinals x.window)[i + 1]? = some l := by
      obtain ⟨iInside, rfl⟩ := List.getElem?_eq_some_iff.mp here
      obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp first
      have between : i + 1 < (ordinals x.window).length := by omega
      refine List.getElem?_eq_some_iff.mpr ⟨between, le_antisymm ?_
        (List.pairwise_iff_getElem.mp xSorted i (i + 1) iInside between (Nat.lt_succ_self i))⟩
      rcases later.eq_or_lt with last | further
      · exact le_of_eq ((by simp only [last] : (ordinals x.window)[i + 1] = (ordinals x.window)[i']).trans equal)
      · exact equal ▸ List.pairwise_iff_getElem.mp xSorted (i + 1) i' between inside further
    rw [ite_eq_right row, downCost, ite_eq_left again]
    split <;> omega

/-- If it has another key, that is the next common key. -/
theorem commonKeys_next {a c : ℕ ×ₗ ℕ ×ₗ ℕ}
    (next : (bagJoin (ordinals x.window) (ordinals y.window)).seek (.gt a) = some c) (new : (ofLex c).1 ≠ (ofLex a).1) :
    (commonKeys xSorted ySorted).seek (.gt (ofLex a).1) = some (ofLex c).1 := by
  obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨⟨l, t⟩, rfl⟩ := toLex.surjective c
  obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective t
  obtain ⟨member, admitted, least⟩ := Seeker.seek_some _ _ _ next
  have less : k < l := by
    rcases paired_lt.mp admitted with less | ⟨same, _⟩
    · exact less
    · exact absurd same.symm new
  refine seek_eq_some _ ?_ less fun m held beyond => ?_
  · rw [commonKeys_values]
    exact Finset.mem_image_of_mem Labelling.answers.value member
  · rw [commonKeys_values] at held
    obtain ⟨e, inside, rfl⟩ := Finset.mem_image.mp held
    obtain ⟨⟨m, u⟩, rfl⟩ := toLex.surjective e
    obtain ⟨⟨p, q⟩, rfl⟩ := toLex.surjective u
    have beyond : k < m := beyond
    change l ≤ m
    rcases paired_le.mp (least (paired m p q) inside (paired_lt.mpr (.inl beyond))) with before | ⟨equal, _⟩
    · exact before.le
    · exact equal.le

/-- What the searches for common keys cost, from the bound `c` on: the first one, and one after
each common key. -/
def groupsCost (c : Bound ℕ) : ℕ :=
  ((c :: ((commonKeys xSorted ySorted).drain c).map .gt).map (turnsCost xSorted ySorted)).sum

theorem turnsCost_le_groupsCost (c : Bound ℕ) : turnsCost xSorted ySorted c ≤ groupsCost xSorted ySorted c := by
  rw [groupsCost, List.map_cons, List.sum_cons]
  exact Nat.le_add_right _ _

theorem groupsCost_of_some {c : Bound ℕ} {k : ℕ} (next : (commonKeys xSorted ySorted).seek c = some k) :
    groupsCost xSorted ySorted c = turnsCost xSorted ySorted c + groupsCost xSorted ySorted (.gt k) := by
  rw [groupsCost, Seeker.drain_of_some _ next, List.map_cons, List.sum_cons, List.map_cons]
  rfl

/-- **After an answer**: 37 instructions for this and each later answer, and the searches for the
common keys behind it. -/
theorem answers_cost {a : ℕ ×ₗ ℕ ×ₗ ℕ} (held : a ∈ (bagJoin (ordinals x.window) (ordinals y.window)).keys) :
    ((a :: (bagJoin (ordinals x.window) (ordinals y.window)).drain (.gt a)).map fun c => 1 + advanceCost xSorted ySorted c).sum ≤
      37 * (a :: (bagJoin (ordinals x.window) (ordinals y.window)).drain (.gt a)).length +
        groupsCost xSorted ySorted (.gt (ofLex a).1) := by
  suffices claim : ∀ b : Bound (ℕ ×ₗ ℕ ×ₗ ℕ), ∀ a ∈ (bagJoin (ordinals x.window) (ordinals y.window)).keys, b = .gt a →
      ((a :: (bagJoin (ordinals x.window) (ordinals y.window)).drain (.gt a)).map fun c =>
        1 + advanceCost xSorted ySorted c).sum ≤
        37 * (a :: (bagJoin (ordinals x.window) (ordinals y.window)).drain (.gt a)).length +
          groupsCost xSorted ySorted (.gt (ofLex a).1) from claim _ a held rfl
  intro b
  induction b using Seeker.bound_induction (bagJoin (ordinals x.window) (ordinals y.window)) with
  | step b ih =>
    rintro a held rfl
    have one := advanceCost_le xSorted ySorted a
    have search := turnsCost_le_groupsCost xSorted ySorted (.gt (ofLex a).1)
    cases next : (bagJoin (ordinals x.window) (ordinals y.window)).seek (.gt a) with
    | none =>
      rw [Seeker.drain_of_none _ next]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      omega
    | some c =>
      have rest := ih c next c (Seeker.seek_some _ _ _ next).1 rfl
      rw [Seeker.drain_of_some _ next]
      rw [List.map_cons, List.sum_cons, List.length_cons]
      by_cases same : (ofLex c).1 = (ofLex a).1
      · have few := advanceCost_same xSorted ySorted held next same
        rw [same] at rest
        omega
      · rw [groupsCost_of_some xSorted ySorted (commonKeys_next xSorted ySorted next same)]
        omega

/-- The searches for common keys, priced by their changes of side. -/
theorem groupsCost_le (c : Bound ℕ) : groupsCost xSorted ySorted c ≤
    (drainBrought (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) c).length * turnPrice x y +
      10 * (((commonKeys xSorted ySorted).drain c).length + 1) := by
  have each (bounds : List (Bound ℕ)) : (bounds.map (turnsCost xSorted ySorted)).sum ≤
      (bounds.flatMap fun c => (changes (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) .same c).map
        Prod.snd).length * turnPrice x y + 10 * bounds.length := by
    induction bounds with
    | nil => simp
    | cons c rest ih =>
      have turns : ((changes (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) .same c).map
          (sideCost x y)).sum ≤
          (changes (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) .same c).length * turnPrice x y := by
        have each := List.sum_le_length_nsmul ((changes (ofSorted (ordinals x.window) xSorted)
          (ofSorted (ordinals y.window) ySorted) .same c).map (sideCost x y)) (turnPrice x y) (by
            intro cost member
            obtain ⟨turn, _, rfl⟩ := List.mem_map.mp member
            exact sideCost_le x y turn)
        simpa using each
      have one : turnsCost xSorted ySorted c ≤
          (changes (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) .same c).length * turnPrice x y +
            10 := by
        unfold turnsCost
        split <;> omega
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul]
      omega
  have whole := each (c :: ((commonKeys xSorted ySorted).drain c).map .gt)
  rw [List.length_cons, List.length_map] at whole
  exact whole

/-- There are no more common keys than answers. -/
theorem commonKeys_length_le (b : Bound ℕ) : ((commonKeys xSorted ySorted).drain b).length ≤ (answersFrom x y b).length := by
  rw [Seeker.drain_length, Seeker.drain_length, commonKeys_values, Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card fun a member => ?_)
  obtain ⟨held, admitted⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨held, (Labelling.answers.admits_lift b a).mpr admitted⟩

/-- **What a whole join costs**: one price for each change of side between the two windows and one
more, and a constant for each answer. The lengths of the windows enter only through the
logarithm in the price. -/
theorem joinClock_le (b : Bound ℕ) : joinClock xSorted ySorted b (answersFrom x y b).length ≤
    ((drainBrought (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) b).length + 1) * turnPrice x y +
      47 * (answersFrom x y b).length + 10 := by
  have found := findCost_le x.window b
  have longer := Nat.log_mono_right (b := 2) (le_max_left x.window.count y.window.count)
  have price : findCost x.window b + 12 ≤ turnPrice x y := by unfold turnPrice; omega
  have searches := groupsCost_le xSorted ySorted b
  have few := commonKeys_length_le xSorted ySorted b
  have start : beginCost xSorted ySorted b ≤ findCost x.window b + 12 + turnsCost xSorted ySorted b := by
    unfold beginCost
    split <;> omega
  have total : joinClock xSorted ySorted b (answersFrom x y b).length ≤
      findCost x.window b + 12 + 37 * (answersFrom x y b).length + groupsCost xSorted ySorted b := by
    rw [joinClock, List.take_length]
    cases first : (bagJoin (ordinals x.window) (ordinals y.window)).seek (Labelling.answers.lift b) with
    | none =>
      have search := turnsCost_le_groupsCost xSorted ySorted b
      rw [answersFrom, Seeker.drain_of_none _ first]
      simp only [List.map_nil, List.sum_nil, List.length_nil]
      omega
    | some a =>
      have rest := answers_cost xSorted ySorted (Seeker.seek_some _ _ _ first).1
      have next : (commonKeys xSorted ySorted).seek b = some (ofLex a).1 := by
        rw [seek_value (commonKeys_values xSorted ySorted) b, first]
        rfl
      rw [groupsCost_of_some xSorted ySorted next, answersFrom, Seeker.drain_of_some _ first]
      omega
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Read off the two windows**: with a cut of the keys into `m` blocks that follow each other,
none with entries of both windows unless all of them are one common key, the price is paid at
most `m + 1` times. -/
theorem joinClock_le_of_cut {m : ℕ} {block : ℕ → Fin m} (ordered : Monotone block)
    (parts : ∀ k ∈ ordinals x.window, ∀ l ∈ ordinals y.window, block k = block l → k = l) (b : Bound ℕ) :
    joinClock xSorted ySorted b (answersFrom x y b).length ≤
      (m + 1) * turnPrice x y + 47 * (answersFrom x y b).length + 10 := by
  have cut : Cut (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) .same block :=
    ⟨ordered, fun k held l other => parts k (List.mem_toFinset.mp held) l (List.mem_toFinset.mp other)⟩
  have few : (drainBrought (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) b).length ≤ m := by
    simpa using List.Nodup.length_le_card ((cut.drain b).1.imp ne_of_lt)
  have price := Nat.mul_le_mul_right (turnPrice x y) (Nat.add_le_add_right few 1)
  have whole := joinClock_le xSorted ySorted b
  omega

/-- **For any two windows** the price is paid at most twice for each different key of the first
one, and once more. -/
theorem joinClock_le_of_keys (b : Bound ℕ) : joinClock xSorted ySorted b (answersFrom x y b).length ≤
    (2 * ((ordinals x.window).toFinset.filter b.admits).card + 1) * turnPrice x y + 47 * (answersFrom x y b).length + 10 := by
  have searches := (drainSearches_le (ofSorted (ordinals x.window) xSorted) (ofSorted (ordinals y.window) ySorted) b).2
  rw [drainSearches_eq, ofSorted_keys] at searches
  have price := Nat.mul_le_mul_right (turnPrice x y) (show (drainBrought (ofSorted (ordinals x.window) xSorted)
    (ofSorted (ordinals y.window) ySorted) b).length + 1 ≤ 2 * ((ordinals x.window).toFinset.filter b.admits).card + 1 by omega)
  have whole := joinClock_le xSorted ySorted b
  omega

end Cost

end Mettapedia.Machines.TIsa.Cursors
