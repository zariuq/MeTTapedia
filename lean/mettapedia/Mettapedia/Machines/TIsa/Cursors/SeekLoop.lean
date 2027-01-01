module

public import Mettapedia.Machines.Step.Seeker
public import Mettapedia.Machines.TIsa.X86PlacedMemory

/-!
# Fetched code that searches a seeker, and the loop around it

A `SeekCode` is placed code as its caller sees it: an entry, an exit taken with an
answer and an exit taken without one, how the machine holds the reader's bound, and how
it holds an answer. `SeekCode.Searches S` says that one run from the entry is one search
of the seeker `S` at the bound the reader stands at: it leaves at `found` with the least
admitted key and the reader past it, or at `ended` when no key is admitted. The reader has
to stand at the bound already. Bringing it to a bound of the caller's choice is a search
of another kind, which this contract neither contains nor prices.

`SeekCode.Returns` is the other half of a loop: whatever runs from `found` comes back to
the entry and leaves the reader where it stood.

* `SeekCode.drains`: such a loop drains the seeker. Its search number `n`, counted from 0,
  ends after a known number of instructions and offers entry `n` of `Seeker.drain`; the
  search after the last entry leaves at `ended`. So the loop makes `Seeker.drainSeeks`
  searches.
* `SeekCode.reads_iff`: the converse. If the outcome can be read off the machine
  (`Legible`: the exits are different places and no state offers two keys), then what the
  caller reads at the end of search number `n` is entry `n` of the drain and nothing else.
  Hence `SeekCode.reads_admitted_iff` and `SeekCode.reads_ascend`: the keys that are read
  are exactly the keys that the seeker holds and the bound admits, in ascending order.
* `SeekCode.resumes`: a loop that is started where another one offered `x` offers what was
  left of that drain. Nothing is asked of the machine but that it stands at `gt x`, in the
  same seeker.
* `SeekCode.clock_uniform`: the instruction counts when all searches with an answer cost
  the same.

The order and the choice of the keys come from the laws of `Seeker`; the code enters only
through `Searches`. The theorems speak of the machine at the ends of the searches. A frame
compares two such states, so it does not exclude that a byte is changed and put back in
between, or that other code is visited on the way. The unit of cost is one fetched and
executed instruction, not a time.

Negative example: `Controls.overlapping_exits`. Five bytes that only jump satisfy
`Searches` both for the empty index and for the index `{0}`, once their two exits are the
same place.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution
open X86RegisterRefinement (State)
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches)
open Step (Bound Seeker)
attribute [local instance] X86Memory.ordinary

/-- A machine is at one place of an image at a time. -/
theorem at_unique {image : NativeImage.View} {state : State} {base : BitVec 48} {i j : ℕ}
    (first : Nonempty (At image state base i)) (second : Nonempty (At image state base j))
    (iInside : i ≤ image.size) (jInside : j ≤ image.size) : i = j := by
  obtain ⟨here⟩ := first
  obtain ⟨there⟩ := second
  have numbers := congrArg BitVec.toInt (Option.some.inj (here.rip.symm.trans there.rip))
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    here.location i iInside, here.location j jInside] at numbers
  omega

/-- Placed code that searches an ordered index, as its caller sees it. -/
structure SeekCode (K : Type*) where
  /-- The machine's dispatch of the opcodes. -/
  opcodes : OtherOpcodeHandlers
  vectors : VectorOpcodeHandlers
  image : NativeImage.View
  base : BitVec 48
  /-- Where a search begins. -/
  entry : ℕ
  /-- Where a search leaves that has an answer. -/
  found : ℕ
  /-- Where a search leaves that has none. -/
  ended : ℕ
  /-- The machine holds a reader that has reached this bound. -/
  stands : Bound K → State → Prop
  /-- The machine hands this key to the code at `found`. -/
  offers : K → State → Prop
  /-- The instructions one search takes. -/
  cost : Bound K → ℕ
  /-- The registers that may change. -/
  registers : Finset Register
  /-- The physical bytes that may change. -/
  bytes : Finset ℕ

namespace SeekCode

variable {K : Type*}

/-- `count` instructions, each fetched from memory and executed, lead from `before` to
`after`, and only the declared registers and bytes differ. -/
def Runs (code : SeekCode K) (count : ℕ) (before after : State) : Prop :=
  letI := code.opcodes
  letI := code.vectors
  (fetches count).run before = .ok () after ∧ Frame code.registers code.bytes before after

theorem Runs.trans {code : SeekCode K} {m n : ℕ} {before middle after : State}
    (first : code.Runs m before middle) (second : code.Runs n middle after) :
    code.Runs (m + n) before after :=
  letI := code.opcodes
  letI := code.vectors
  ⟨X86FuelPrefix.fetches_then m n before middle after first.1 second.1,
    (first.2.trans second.2).mono (by simp) (by simp)⟩

/-- The machine is deterministic. -/
theorem Runs.unique {code : SeekCode K} {n : ℕ} {before left right : State}
    (one : code.Runs n before left) (two : code.Runs n before right) : left = right :=
  letI := code.opcodes
  letI := code.vectors
  X86FuelPrefix.fetches_deterministic n before left right one.1 two.1

/-- The machine is about to fetch the instruction at `offset` of the image, with the
control state that data accesses need. -/
def Arrived (code : SeekCode K) (offset : ℕ) (state : State) : Prop :=
  Nonempty (At code.image state code.base offset) ∧ Nonempty (Controls state)

theorem Arrived.unique {code : SeekCode K} {state : State} {i j : ℕ}
    (first : code.Arrived i state) (second : code.Arrived j state)
    (iInside : i ≤ code.image.size) (jInside : j ≤ code.image.size) : i = j :=
  at_unique first.1 second.1 iInside jInside

/-- What runs between two searches: from `found`, with `k` offered, it comes back to the
entry after `pause k` instructions with the reader where it stood. -/
def Returns (code : SeekCode K) (pause : K → ℕ) : Prop :=
  ∀ k before, code.Arrived code.found before → code.offers k before → code.stands (.gt k) before →
    ∃ after, code.Runs (pause k) before after ∧ code.stands (.gt k) after ∧ code.Arrived code.entry after

/-- **The caller can read the outcome of a search off the machine**: the two exits are
different places of the image, and no state offers two keys. -/
structure Legible (code : SeekCode K) : Prop where
  foundInside : code.found ≤ code.image.size
  endedInside : code.ended ≤ code.image.size
  apart : code.found ≠ code.ended
  single : ∀ state k l, code.offers k state → code.offers l state → k = l

/-- The instructions from the start of a drain to the end of its search number `n`,
counted from 0: the first search is at `b`, each later one at `gt` of a key of `keys`,
and a pause lies between any two. -/
def clock (code : SeekCode K) (pause : K → ℕ) (b : Bound K) (keys : List K) (n : ℕ) : ℕ :=
  (((b :: keys.map .gt).take (n + 1)).map code.cost).sum + ((keys.take n).map pause).sum

@[simp] theorem clock_zero (code : SeekCode K) (pause : K → ℕ) (b : Bound K) (keys : List K) :
    code.clock pause b keys 0 = code.cost b := by
  simp [clock]

theorem clock_succ (code : SeekCode K) (pause : K → ℕ) (b : Bound K) (k : K) (keys : List K) (n : ℕ) :
    code.clock pause b (k :: keys) (n + 1) = code.cost b + pause k + code.clock pause (.gt k) keys n := by
  simp only [clock, List.map_cons, List.take_succ_cons, List.sum_cons]
  omega

variable [LinearOrder K]

/-- What a search of `S` leaves behind, given its answer. A key is offered at `found`, and
the reader has moved just past it. Without a key the machine is at `ended`, and the reader
stands at a bound at which `S` still has none. -/
def Reached (code : SeekCode K) (S : Seeker K) (state : State) : Option K → Prop
  | some k => code.offers k state ∧ code.stands (.gt k) state ∧ code.Arrived code.found state
  | none => (∃ last, S.seek last = none ∧ code.stands last state) ∧ code.Arrived code.ended state

/-- **One run of the code is one search of `S`**, at any bound the reader stands at, in
`cost` instructions. -/
def Searches (code : SeekCode K) (S : Seeker K) : Prop :=
  ∀ b before, code.Arrived code.entry before → code.stands b before →
    ∃ after, code.Runs (code.cost b) before after ∧ code.Reached S after (S.seek b)

/-! ## The loop -/

/-- The first entry of a drain is the answer of the first search. -/
theorem drain_head (S : Seeker K) (b : Bound K) : (S.drain b)[0]? = S.seek b := by
  cases answer : S.seek b with
  | none => rw [S.drain_of_none answer]; rfl
  | some x => rw [S.drain_of_some answer]; rfl

variable {code : SeekCode K} {S : Seeker K} {pause : K → ℕ}

/-- **A loop around one search drains the seeker.** Let the machine enter the code with the
reader at `b`, and let what runs between the searches return. Then search number `n`,
counted from 0, ends after `clock n` instructions with entry `n` of `S.drain b` offered at
`found`; and the search after the last entry ends at `ended`. -/
theorem drains (searches : code.Searches S) (returns : code.Returns pause) {b : Bound K} {before : State}
    (arrived : code.Arrived code.entry before) (stands : code.stands b before)
    {n : ℕ} (within : n ≤ (S.drain b).length) :
    ∃ state, code.Runs (code.clock pause b (S.drain b) n) before state ∧ code.Reached S state (S.drain b)[n]? := by
  induction n generalizing b before with
  | zero =>
    rw [clock_zero, drain_head]
    exact searches b before arrived stands
  | succ n ih =>
    obtain ⟨first, ran, outcome⟩ := searches b before arrived stands
    cases answer : S.seek b with
    | none =>
      rw [S.drain_of_none answer] at within
      exact absurd within (Nat.not_succ_le_zero n)
    | some k =>
      rw [answer] at outcome
      obtain ⟨offered, moved, atFound⟩ := outcome
      obtain ⟨back, paused, standing, atEntry⟩ := returns k first atFound offered moved
      rw [S.drain_of_some answer] at within ⊢
      obtain ⟨state, rest, reached⟩ := ih atEntry standing (Nat.le_of_succ_le_succ within)
      rw [clock_succ, List.getElem?_cons_succ]
      exact ⟨state, (ran.trans paused).trans rest, reached⟩

/-- **The loop resumes from the last key alone.** Suppose the drain from `b` begins with
`pre` and then `x`. From any machine state that enters the code with the reader at `gt x`,
the loop offers exactly the entries after `x`. How `pre` was read, by which machine and
when, plays no part. The seeker must be the same one: a reader of a changed index gets
what the new index holds past `x`. -/
theorem resumes (searches : code.Searches S) (returns : code.Returns pause) {b : Bound K}
    {pre post : List K} {x : K} (split : S.drain b = pre ++ x :: post) {before : State}
    (arrived : code.Arrived code.entry before) (stands : code.stands (.gt x) before)
    {n : ℕ} (within : n ≤ post.length) :
    ∃ state, code.Runs (code.clock pause (.gt x) post n) before state ∧ code.Reached S state post[n]? := by
  have rest := S.drain_resume b pre post x split
  have run := drains (n := n) searches returns arrived stands (rest.symm ▸ within)
  rwa [rest] at run

/-! ## What the caller reads -/

/-- At the end of search number `n` the caller finds the machine at `found` and reads the
key `k` off it. -/
def Reads (code : SeekCode K) (S : Seeker K) (pause : K → ℕ) (b : Bound K) (before : State) (n : ℕ) (k : K) : Prop :=
  ∃ state, code.Runs (code.clock pause b (S.drain b) n) before state ∧
    code.Arrived code.found state ∧ code.offers k state

/-- **What the caller reads is the drain, entry by entry.** For each of the loop's searches,
the key `k` is read at its end exactly when it is the entry of the drain with that
number. After the last entry nothing is read. -/
theorem reads_iff (legible : code.Legible) (searches : code.Searches S) (returns : code.Returns pause)
    {b : Bound K} {before : State} (arrived : code.Arrived code.entry before) (stands : code.stands b before)
    {n : ℕ} (within : n ≤ (S.drain b).length) (k : K) :
    code.Reads S pause b before n k ↔ (S.drain b)[n]? = some k := by
  obtain ⟨state, ran, reached⟩ := drains searches returns arrived stands within
  cases entry : (S.drain b)[n]? with
  | none =>
    rw [entry] at reached
    refine ⟨fun ⟨other, run, atFound, _⟩ => ?_, fun impossible => (by cases impossible)⟩
    obtain rfl := ran.unique run
    exact absurd (atFound.unique reached.2 legible.foundInside legible.endedInside) legible.apart
  | some l =>
    rw [entry] at reached
    constructor
    · rintro ⟨other, run, _, offered⟩
      obtain rfl := ran.unique run
      exact congrArg some (legible.single _ _ _ reached.1 offered)
    · rintro same
      cases same
      exact ⟨state, ran, reached.2.2, reached.1⟩

/-- **The keys that are read are exactly the keys that the seeker holds and the bound
admits.** -/
theorem reads_admitted_iff (legible : code.Legible) (searches : code.Searches S) (returns : code.Returns pause)
    {b : Bound K} {before : State} (arrived : code.Arrived code.entry before) (stands : code.stands b before) (k : K) :
    (∃ n ≤ (S.drain b).length, code.Reads S pause b before n k) ↔ k ∈ S.keys ∧ b.admits k := by
  rw [← S.mem_drain b k, List.mem_iff_getElem?]
  constructor
  · rintro ⟨n, within, read⟩
    exact ⟨n, (reads_iff legible searches returns arrived stands within k).mp read⟩
  · rintro ⟨n, entry⟩
    have within := le_of_lt (List.getElem?_eq_some_iff.mp entry).choose
    exact ⟨n, within, (reads_iff legible searches returns arrived stands within k).mpr entry⟩

/-- A key that is read later is larger, so none is read twice. -/
theorem reads_ascend (legible : code.Legible) (searches : code.Searches S) (returns : code.Returns pause)
    {b : Bound K} {before : State} (arrived : code.Arrived code.entry before) (stands : code.stands b before)
    {m n : ℕ} (earlier : m < n) (within : n ≤ (S.drain b).length) {l k : K}
    (first : code.Reads S pause b before m l) (second : code.Reads S pause b before n k) : l < k := by
  obtain ⟨mInside, rfl⟩ := List.getElem?_eq_some_iff.mp
    ((reads_iff legible searches returns arrived stands (earlier.le.trans within) l).mp first)
  obtain ⟨nInside, rfl⟩ := List.getElem?_eq_some_iff.mp
    ((reads_iff legible searches returns arrived stands within k).mp second)
  exact List.pairwise_iff_getElem.mp (S.drain_pairwise b) m n mInside nInside earlier

/-- The instruction counts of a drain when a search costs `hit` with an answer and `miss`
without one, and every pause costs `gap`. -/
theorem clock_uniform (code : SeekCode K) (S : Seeker K) {hit miss gap : ℕ}
    (costs : ∀ b, code.cost b = if (S.seek b).isSome then hit else miss) (b : Bound K) {n : ℕ}
    (within : n ≤ (S.drain b).length) :
    code.clock (fun _ => gap) b (S.drain b) n =
      (hit + gap) * n + if n < (S.drain b).length then hit else miss := by
  induction n generalizing b with
  | zero =>
    rw [clock_zero, costs, Nat.mul_zero, Nat.zero_add]
    cases answer : S.seek b with
    | none => rw [S.drain_of_none answer]; rfl
    | some k => rw [S.drain_of_some answer]; rfl
  | succ n ih =>
    cases answer : S.seek b with
    | none =>
      rw [S.drain_of_none answer] at within
      exact absurd within (Nat.not_succ_le_zero n)
    | some k =>
      rw [S.drain_of_some answer] at within ⊢
      rw [clock_succ, ih (.gt k) (Nat.le_of_succ_le_succ within), costs, answer]
      simp only [Option.isSome_some, ite_true, List.length_cons, Nat.add_lt_add_iff_right]
      ring

namespace Controls

open X86PlacedScalar (Jump jumpDelta)

/-- Five bytes: a jump to the place behind them. -/
def jumpImage : NativeImage.View :=
  .ofArray ((X86UnconditionalJump.Block.code (jumpDelta 0 5)).map (BitVec.ofNat 8)).toArray

/-- The jump as search code whose two exits are the same place. A key is read as 0. -/
noncomputable def bareJump (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (base : BitVec 48) : SeekCode ℕ where
  opcodes := X86PlacedScalar.handlers other extra
  vectors := vector
  image := jumpImage
  base := base
  entry := 0
  found := 5
  ended := 5
  stands _ _ := True
  offers k _ := k = 0
  cost _ := 1
  registers := {.rip}
  bytes := ∅

theorem jump_placed : Jump jumpImage 0 5 := by decide +kernel

theorem bareJump_searches (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (base : BitVec 48) {S : Seeker ℕ} (only : ∀ k ∈ S.keys, k = 0) : (bareJump other extra vector base).Searches S := by
  rintro b before ⟨⟨point⟩, ⟨controls⟩⟩ -
  obtain ⟨after, ran, frame, there⟩ := X86PlacedScalar.jump other extra vector point jump_placed
  have kept := X86StateFrame.registerOnly frame
  have arrived : (bareJump other extra vector base).Arrived 5 after := ⟨there, ⟨controls.transport kept (by decide)⟩⟩
  refine ⟨after, ⟨ran, kept⟩, ?_⟩
  cases answer : S.seek b with
  | none => exact ⟨⟨b, answer, trivial⟩, arrived⟩
  | some k => exact ⟨only k (S.seek_some b k answer).1, trivial, arrived⟩

/-- Negative: with overlapping exits the same five bytes search the empty index and the
index `{0}`. They are not legible, although no state offers two keys. -/
theorem overlapping_exits (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (base : BitVec 48) :
    (bareJump other extra vector base).Searches (.ofFinset ∅) ∧
      (bareJump other extra vector base).Searches (.ofFinset {0}) ∧ ¬ (bareJump other extra vector base).Legible :=
  ⟨bareJump_searches other extra vector base (by simp), bareJump_searches other extra vector base (by simp),
    fun legible => legible.apart rfl⟩

end Controls

end SeekCode

end Mettapedia.Machines.TIsa.Cursors
