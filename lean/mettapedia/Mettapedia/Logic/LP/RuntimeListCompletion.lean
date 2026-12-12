module

public import Mettapedia.Logic.LP.RuntimeListSpine
public import Mettapedia.Logic.LP.RuntimeRetainedCheckpoint

/-!
# Completing one alternative of a free list tail

The length goal starts each alternative with the same logical checkpoint.
It allocates the requested fresh fields and one proper tail and binds the
original free representative. Existing element roots are not reified or
copied, even if one of them aliases that representative.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeListCompletion

open RuntimeTerm
open RuntimeRetainedCheckpoint (allocation_layout)
open RuntimeQuery (CollectionEncoding allocateAddressList allocateAddressSegment)
open RuntimeListSpine (inspect inspect_iff)

variable {σ : LPSignature}

structure FreeSpine (σ : LPSignature) where
  memory : Memory σ.scoped
  known : List Addr
  tail : Addr
  identity : ScopedVar σ.vars
  free : memory.heap[tail]? = some (.var identity none)

/-- Resume the same free tail in a protected restore. Its known roots,
tail address and variable identity need not be recalculated. -/
def FreeSpine.inRetained {entry : FreeSpine σ} {retained : Memory σ.scoped}
    (cert : RuntimeRetainedCheckpoint.Extends entry.memory retained) : FreeSpine σ :=
  ⟨retained, entry.known, entry.tail, entry.identity,
    (cert.cell entry.tail (Array.getElem?_eq_some_iff.mp entry.free).1).trans entry.free⟩

def FreeSpine.ofInspection [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (memory : Memory σ.scoped) (root : Addr) (known : List Addr)
    (tail : Addr) (identity : ScopedVar σ.vars)
    (found : inspect encoding memory.heap root = .ok ⟨known, .free tail identity⟩) : FreeSpine σ :=
  ⟨memory, known, tail, identity, ((inspect_iff encoding memory.heap _ _).mp found).free_cell rfl⟩

private structure Allocation (before after : Memory σ.scoped) : Prop where
  grows : before.heap.size ≤ after.heap.size
  keeps : ∀ addr, addr < before.heap.size → after.heap[addr]? = before.heap[addr]?
  trail : after.trail = before.trail

private theorem Allocation.refl (memory : Memory σ.scoped) : Allocation memory memory :=
  ⟨Nat.le_refl _, fun _ _ => rfl, rfl⟩

private theorem Allocation.trans {before middle after : Memory σ.scoped}
    (first : Allocation before middle) (second : Allocation middle after) : Allocation before after :=
  ⟨first.grows.trans second.grows, fun addr live =>
    (second.keeps addr (lt_of_lt_of_le live first.grows)).trans (first.keeps addr live),
    second.trail.trans first.trail⟩

private theorem singleAllocation {before after : Memory σ.scoped} {cell : Cell σ.scoped} {addr : Addr}
    (allocated : before.allocate cell = .ok (addr, after)) : Allocation before after := by
  obtain ⟨_, heap, trail⟩ := allocation_layout allocated
  refine ⟨by simp [heap], fun address known => ?_, trail⟩
  rw [heap, Array.getElem?_push]
  simp [known, Nat.ne_of_lt known]

private theorem consAllocation {encoding : CollectionEncoding σ} {before after : Memory σ.scoped}
    {items : List Addr} {root : Addr} (built : allocateAddressList encoding before items = .ok (root, after)) :
    Allocation before after := by
  induction items generalizing before after root with
  | nil => exact singleAllocation built
  | cons head rest ih =>
    rw [allocateAddressList] at built
    cases tailBuilt : allocateAddressList encoding before rest with
    | error reason => rw [tailBuilt] at built; cases built
    | ok pair =>
      obtain ⟨tailRoot, middle⟩ := pair
      rw [tailBuilt] at built
      exact (ih tailBuilt).trans (singleAllocation built)

def allocateFields (memory : Memory σ.scoped) : List (ScopedVar σ.vars) →
    Except MemoryError (List Addr × Memory σ.scoped)
  | [] => .ok ([], memory)
  | slot :: rest =>
    match memory.allocate (.var slot none) with
    | .error reason => .error reason
    | .ok (root, next) =>
      match allocateFields next rest with
      | .error reason => .error reason
      | .ok (later, final) => .ok (root :: later, final)

private theorem fields_spec {before after : Memory σ.scoped} {fields : List (ScopedVar σ.vars)}
    {roots : List Addr} (built : allocateFields before fields = .ok (roots, after)) :
    Allocation before after ∧ roots.length = fields.length ∧ after.heap.size = before.heap.size + fields.length := by
  induction fields generalizing before after roots with
  | nil =>
    cases built
    exact ⟨Allocation.refl _, rfl, (Nat.add_zero _).symm⟩
  | cons slot rest ih =>
    rw [allocateFields] at built
    cases alloc : before.allocate (.var slot none) with
    | error reason => rw [alloc] at built; cases built
    | ok pair =>
      obtain ⟨root, middle⟩ := pair
      simp only [alloc] at built
      cases later : allocateFields middle rest with
      | error reason => rw [later] at built; cases built
      | ok pair =>
        obtain ⟨remaining, final⟩ := pair
        rw [later] at built
        cases built
        obtain ⟨kept, count, size⟩ := ih later
        refine ⟨(singleAllocation alloc).trans kept, by simp [count], ?_⟩
        rw [size, Memory.allocate_heap_size_succ alloc]
        simp
        omega

structure Completion (σ : LPSignature) where
  memory : Memory σ.scoped
  operands : List Addr
  tailValue : Addr

def complete (encoding : CollectionEncoding σ) (entry : FreeSpine σ) (fields : List (ScopedVar σ.vars)) :
    Except MemoryError (Completion σ) :=
  match allocateFields entry.memory fields with
  | .error reason => .error reason
  | .ok (roots, withFields) =>
    match allocateAddressList encoding withFields roots with
    | .error reason => .error reason
    | .ok (list, withList) =>
      match withList.write entry.tail (.var entry.identity (some list)) with
      | .error reason => .error reason
      | .ok memory => .ok ⟨memory, entry.known ++ roots, list⟩

theorem completion_operations {encoding : CollectionEncoding σ} {entry : FreeSpine σ}
    {fields : List (ScopedVar σ.vars)} {result : Completion σ}
    (accepted : complete encoding entry fields = .ok result) :
    ∃ roots withFields withList,
      allocateFields entry.memory fields = .ok (roots, withFields) ∧
      allocateAddressList encoding withFields roots = .ok (result.tailValue, withList) ∧
      withList.write entry.tail (.var entry.identity (some result.tailValue)) = .ok result.memory ∧
      result.operands = entry.known ++ roots := by
  unfold complete at accepted
  cases fieldsResult : allocateFields entry.memory fields with
  | error reason => rw [fieldsResult] at accepted; cases accepted
  | ok pair =>
    obtain ⟨roots, withFields⟩ := pair
    simp only [fieldsResult] at accepted
    cases allocList : allocateAddressList encoding withFields roots with
    | error reason => rw [allocList] at accepted; cases accepted
    | ok pair =>
      obtain ⟨list, withList⟩ := pair
      simp only [allocList] at accepted
      cases assign : withList.write entry.tail (.var entry.identity (some list)) with
      | error reason => rw [assign] at accepted; cases accepted
      | ok memory =>
        simp only [assign, Except.ok.injEq] at accepted
        subst result
        exact ⟨roots, withFields, withList, rfl, allocList, assign, rfl⟩

/-- Exactly the suffix is new; its size does not depend on the amount of
sharing or depth of the existing operands. The original tail is the only
written cell. -/
theorem complete_size {encoding : CollectionEncoding σ} {entry : FreeSpine σ}
    {fields : List (ScopedVar σ.vars)} {result : Completion σ}
    (accepted : complete encoding entry fields = .ok result) :
    result.operands.take entry.known.length = entry.known ∧
    result.operands.length = entry.known.length + fields.length ∧
    result.memory.heap.size = entry.memory.heap.size + (2 * fields.length + 1) ∧
    result.memory.trailMark = entry.memory.trailMark + 1 := by
  obtain ⟨roots, withFields, withList, madeFields, list, write, seen⟩ := completion_operations accepted
  obtain ⟨fresh, length, size⟩ := fields_spec madeFields
  obtain ⟨listSize, listTrail⟩ := RuntimeQuery.allocateAddressList_size_trail _ _ _ _ _ list
  refine ⟨by simp [seen], by simp [seen, length], ?_, ?_⟩
  · rw [Memory.write_heap_size write, listSize, size, length]
    omega
  · rw [Memory.write_trailMark_succ write, listTrail]
    exact congrArg (fun history => history.size + 1) fresh.trail

/-- A stored reference to the original free tail now denotes the very same
allocated suffix as the tail of the application. No new name is substituted
for the representative. -/
theorem complete_binds_the_original_tail {encoding : CollectionEncoding σ} {entry : FreeSpine σ}
    {fields : List (ScopedVar σ.vars)} {result : Completion σ}
    (accepted : complete encoding entry fields = .ok result) :
    result.memory.heap[entry.tail]? = some (.var entry.identity (some result.tailValue)) := by
  obtain ⟨_, _, _, _, _, written, _⟩ := completion_operations accepted
  unfold Memory.write at written
  split at written
  next live =>
    split at written
    · split at written
      · rw [← Except.ok.inj written]
        simp [live]
      · split at written <;> cases written
    · cases written
  · cases written

private theorem allocateFields_exists (memory : Memory σ.scoped) (fields : List (ScopedVar σ.vars)) :
    ∃ roots final, allocateFields memory fields = .ok (roots, final) ∧ ∀ root ∈ roots, root < final.heap.size := by
  induction fields generalizing memory with
  | nil => exact ⟨[], memory, rfl, by simp⟩
  | cons field rest ih =>
    let next : Memory σ.scoped := {memory with heap := memory.heap.push (.var field none)}
    have step : memory.allocate (.var field none) = .ok (memory.heap.size, next) := rfl
    obtain ⟨roots, final, done, live⟩ := ih next
    refine ⟨memory.heap.size :: roots, final, by simp only [allocateFields, step, done], ?_⟩
    intro root seen
    rcases List.mem_cons.mp seen with first | later
    · subst root
      have fresh : memory.heap.size < next.heap.size := by simp [next]
      exact lt_of_lt_of_le fresh (fields_spec done).1.grows
    · exact live root later

private theorem allocateAddressList_exists (encoding : CollectionEncoding σ) (memory : Memory σ.scoped)
    (roots : List Addr) (live : ∀ root ∈ roots, root < memory.heap.size) :
    ∃ root final, allocateAddressList encoding memory roots = .ok (root, final) ∧ root < final.heap.size := by
  induction roots generalizing memory with
  | nil =>
    let final : Memory σ.scoped := {memory with heap := memory.heap.push (.const encoding.nil)}
    exact ⟨memory.heap.size, final, rfl, by simp [final]⟩
  | cons head rest ih =>
    obtain ⟨tail, middle, built, tailLive⟩ := ih memory (fun _ inTail => live _ (List.mem_cons_of_mem _ inTail))
    have headLive := lt_of_lt_of_le (live head List.mem_cons_self) (consAllocation built).grows
    let cell : Cell σ.scoped := .app encoding.cons #[head, tail]
    let final : Memory σ.scoped := {middle with heap := middle.heap.push cell}
    have addCell : middle.allocate cell = .ok (middle.heap.size, final) := by
      simp [Memory.allocate, Cell.checkShape, Cell.references, cell, encoding.cons_arity_two,
        headLive, tailLive, Heap.append, final]
    exact ⟨middle.heap.size, final, by rw [allocateAddressList, built]; exact addCell, by simp [final]⟩

/-- Each finite candidate length is reachable. In particular, a shortage of
lookahead cannot be identified with a failure to complete the logical list. -/
theorem completion_exists (encoding : CollectionEncoding σ) (entry : FreeSpine σ) (fields : List (ScopedVar σ.vars)) :
    ∃ result, complete encoding entry fields = .ok result := by
  obtain ⟨roots, withFields, fresh, live⟩ := allocateFields_exists entry.memory fields
  obtain ⟨root, withList, packed, rootLive⟩ := allocateAddressList_exists encoding withFields roots live
  have grew := ((fields_spec fresh).1.trans (consAllocation packed)).grows
  have tailLive := lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp entry.free).1 grew
  let bound := Cell.var (σ := σ.scoped) entry.identity (some root)
  let final : Memory σ.scoped := ⟨withList.heap.set entry.tail bound tailLive,
    withList.trail.push ⟨entry.tail, withList.heap[entry.tail]'tailLive⟩⟩
  have assign : withList.write entry.tail bound = .ok final := by
    simp [Memory.write, tailLive, Cell.checkShape, Cell.references, bound, rootLive, final]
  exact ⟨⟨final, entry.known ++ roots, root⟩, by simp only [complete, fresh, packed, ← show bound = .var entry.identity (some root) from rfl, assign]⟩

private theorem Allocation.extractBelow {before after : Memory σ.scoped}
    (allocation : Allocation before after) (top : Nat) (bound : top ≤ before.heap.size) :
    after.heap.extract 0 top = before.heap.extract 0 top := by
  apply Array.ext
  · simp [Array.size_extract, Nat.min_eq_left bound, Nat.min_eq_left (bound.trans allocation.grows)]
  · intro addr _ right
    have within : addr < top := by simpa [Array.size_extract, Nat.min_eq_left bound] using right
    have live := within.trans_le bound
    have same := allocation.keeps addr live
    simp only [Array.getElem?_eq_getElem live, Array.getElem?_eq_getElem (live.trans_le allocation.grows),
      Option.some.injEq] at same
    simpa using same

private theorem Allocation.extract {before after : Memory σ.scoped}
    (allocation : Allocation before after) : after.heap.extract 0 before.heap.size = before.heap := by
  simpa using allocation.extractBelow before.heap.size (Nat.le_refl _)

theorem address_list_extends {encoding : CollectionEncoding σ} {before after : Memory σ.scoped}
    {items : List Addr} {root : Addr}
    (built : allocateAddressList encoding before items = .ok (root, after)) :
    RuntimeRetainedCheckpoint.Extends before after :=
  let allocation := consAllocation built
  ⟨allocation.extract, allocation.trail⟩

private theorem Allocation.writeBoth {before after : Memory σ.scoped}
    (allocation : Allocation before after) (address : Addr) (cell : Cell σ.scoped)
    (live : address < before.heap.size) (trail : Array (TrailEntry σ.scoped)) :
    Allocation ⟨before.heap.set address cell live, trail⟩
      ⟨after.heap.set address cell (live.trans_le allocation.grows), trail⟩ := by
  refine ⟨by simpa using allocation.grows, ?_, rfl⟩
  intro atAddress bound
  have old : atAddress < before.heap.size := by simpa using bound
  simp only [Array.getElem?_set live, Array.getElem?_set (live.trans_le allocation.grows), allocation.keeps _ old]

private theorem Allocation.unwindLoop {before after unwound : Memory σ.scoped} {count : Nat}
    (allocation : Allocation before after)
    (accepted : Memory.unwindLoop count before = .ok unwound) :
    ∃ moved, Memory.unwindLoop count after = .ok moved ∧ Allocation unwound moved := by
  induction count generalizing before after unwound with
  | zero =>
      cases accepted
      exact ⟨after, rfl, allocation⟩
  | succ count ih =>
      cases latest : before.trail.back? with
      | none => simp [Memory.unwindLoop, latest] at accepted
      | some entry =>
          by_cases live : entry.address < before.heap.size
          · simp only [Memory.unwindLoop, latest, dite_eq_left live] at accepted
            obtain ⟨moved, undo, preserves⟩ := ih
              (allocation.writeBoth entry.address entry.previous live before.trail.pop) accepted
            have afterLive := live.trans_le allocation.grows
            exact ⟨moved, by
              simp only [Memory.unwindLoop, allocation.trail, latest, dite_eq_left afterLive, undo],
              preserves⟩
          · simp [Memory.unwindLoop, latest, live] at accepted

private theorem Allocation.unwind {before after unwound : Memory σ.scoped} {mark : Nat}
    (allocation : Allocation before after) (accepted : before.unwindTrail mark = .ok unwound) :
    ∃ moved, after.unwindTrail mark = .ok moved ∧ Allocation unwound moved := by
  by_cases valid : mark ≤ before.trail.size
  · simp only [Memory.unwindTrail, dite_eq_left valid] at accepted
    obtain ⟨moved, operations, same⟩ := allocation.unwindLoop accepted
    exact ⟨moved, by simpa [Memory.unwindTrail, allocation.trail, valid] using operations, same⟩
  · simp [Memory.unwindTrail, valid] at accepted

private theorem Allocation.restore {before after restored : Memory σ.scoped} {saved : Memory.Checkpoint}
    (allocation : Allocation before after) (accepted : before.restore saved = .ok restored) :
    after.restore saved = .ok restored := by
  by_cases valid : saved.heapSize ≤ before.heap.size
  · rw [Memory.restore, ite_eq_left valid] at accepted
    cases untrailed : before.unwindTrail saved.trailSize with
    | error _ => simp [untrailed] at accepted
    | ok unwound =>
        simp only [untrailed] at accepted
        obtain ⟨moved, operations, same⟩ := allocation.unwind untrailed
        have fits : saved.heapSize ≤ unwound.heap.size := by
          rwa [Memory.unwindTrail_heap_size untrailed]
        simpa only [Memory.restore, ite_eq_left (valid.trans allocation.grows), operations,
          same.extractBelow _ fits, same.trail] using accepted
  · simp [Memory.restore, valid] at accepted

/-- Undo the tail binding before dropping its newly allocated cells. This
restores the exact entry graph, including any preceding alias links and the
pre-existing history. -/
theorem backtrack_after_completion {encoding : CollectionEncoding σ} {entry : FreeSpine σ}
    {fields : List (ScopedVar σ.vars)} {result : Completion σ}
    (accepted : complete encoding entry fields = .ok result)
    (formed : entry.memory.heap.checkWellFormed = true) (shaped : entry.memory.heap.checkWellShaped = true) :
    result.memory.restore entry.memory.checkpoint = .ok entry.memory := by
  obtain ⟨_, _, withList, slots, list, written, _⟩ := completion_operations accepted
  have allocated := (fields_spec slots).1.trans (consAllocation list)
  have heapLive : entry.memory.heap.size ≤ result.memory.heap.size := by
    rw [Memory.write_heap_size written]
    exact allocated.grows
  have undo : result.memory.unwindTrail entry.memory.trail.size = .ok withList := by
    simpa only [Memory.trailMark, allocated.trail] using Memory.unwindTrail_write written
  simp only [Memory.restore, Memory.checkpoint, heapLive, ite_true, undo, allocated.extract, formed, shaped]
  rw [allocated.trail]

/-- The relational `append` output consists of a cons segment over the
*identical* supplied root. No assumption is made about that root's spine. -/
inductive Segment (encoding : CollectionEncoding σ) (heap : Heap σ.scoped) : List Addr → Addr → Addr → Prop where
  | empty (supplied : Addr) : Segment encoding heap [] supplied supplied
  | cons {head link output supplied : Addr} {rest : List Addr}
      (cell : heap[output]? = some (.app encoding.cons #[head, link]))
      (tail : Segment encoding heap rest link supplied) :
      Segment encoding heap (head :: rest) output supplied

private theorem Segment.transport {encoding : CollectionEncoding σ} {before after : Memory σ.scoped}
    {items : List Addr} {output supplied : Addr} (path : Segment encoding before.heap items output supplied)
    (allocation : Allocation before after) : Segment encoding after.heap items output supplied := by
  induction path with
  | empty right => exact .empty right
  | cons found _ ih =>
    have live := (Array.getElem?_eq_some_iff.mp found).1
    exact .cons ((allocation.keeps _ live).trans found) ih

private theorem segment_allocation {encoding : CollectionEncoding σ} {before after : Memory σ.scoped}
    {items : List Addr} {supplied output : Addr}
    (built : allocateAddressSegment encoding before items supplied = .ok (output, after)) :
    Allocation before after ∧ Segment encoding after.heap items output supplied := by
  induction items generalizing before after output with
  | nil => cases built; exact ⟨Allocation.refl _, .empty _⟩
  | cons head rest ih =>
    rw [allocateAddressSegment] at built
    cases inner : allocateAddressSegment encoding before rest supplied with
    | error reason => rw [inner] at built; cases built
    | ok pair =>
      obtain ⟨link, middle⟩ := pair
      rw [inner] at built
      obtain ⟨earlier, path⟩ := ih inner
      have made := singleAllocation built
      obtain ⟨root, heap, _⟩ := allocation_layout built
      refine ⟨earlier.trans made, .cons ?_ (path.transport made)⟩
      simp [root, heap]

theorem segment_exact {encoding : CollectionEncoding σ} {before after : Memory σ.scoped}
    {items : List Addr} {supplied output : Addr}
    (built : allocateAddressSegment encoding before items supplied = .ok (output, after)) :
    Segment encoding after.heap items output supplied := (segment_allocation built).2

theorem segment_keeps_old_cells {encoding : CollectionEncoding σ} {before after : Memory σ.scoped}
    {items : List Addr} {supplied output : Addr}
    (built : allocateAddressSegment encoding before items supplied = .ok (output, after))
    (address : Addr) (allocated : address < before.heap.size) : after.heap[address]? = before.heap[address]? :=
  (segment_allocation built).1.keeps address allocated

/-- Allocating a cons segment does not change a successful rollback to a
checkpoint of the previous heap. This also preserves the exact trail. -/
theorem segment_preserves_restore {encoding : CollectionEncoding σ} {before after restored : Memory σ.scoped}
    {items : List Addr} {supplied output : Addr} {saved : Memory.Checkpoint}
    (built : allocateAddressSegment encoding before items supplied = .ok (output, after))
    (accepted : before.restore saved = .ok restored) : after.restore saved = .ok restored :=
  (segment_allocation built).1.restore accepted

theorem allocateAddressSegment_exists (encoding : CollectionEncoding σ) (memory : Memory σ.scoped)
    (items : List Addr) (supplied : Addr) (rightLive : supplied < memory.heap.size)
    (leftLive : ∀ root ∈ items, root < memory.heap.size) :
    ∃ output final, allocateAddressSegment encoding memory items supplied = .ok (output, final) ∧ output < final.heap.size := by
  induction items generalizing memory with
  | nil => exact ⟨supplied, memory, rfl, rightLive⟩
  | cons head rest ih =>
    obtain ⟨link, middle, built, linkLive⟩ := ih memory rightLive (fun _ seen => leftLive _ (List.mem_cons_of_mem _ seen))
    have headLive := lt_of_lt_of_le (leftLive head List.mem_cons_self) (segment_allocation built).1.grows
    let cell : Cell σ.scoped := .app encoding.cons #[head, link]
    let final : Memory σ.scoped := {middle with heap := middle.heap.push cell}
    have addCell : middle.allocate cell = .ok (middle.heap.size, final) := by
      simp [Memory.allocate, Cell.checkShape, Cell.references, cell, encoding.cons_arity_two,
        headLive, linkLive, Heap.append, final]
    exact ⟨middle.heap.size, final, by rw [allocateAddressSegment, built]; exact addCell, by simp [final]⟩

theorem complete_operands_live {encoding : CollectionEncoding σ} {entry : FreeSpine σ}
    {fields : List (ScopedVar σ.vars)} {result : Completion σ}
    (accepted : complete encoding entry fields = .ok result)
    (oldLive : ∀ root ∈ entry.known, root < entry.memory.heap.size) :
    ∀ root ∈ result.operands, root < result.memory.heap.size := by
  obtain ⟨roots, middle, packed, slots, list, write, operands⟩ := completion_operations accepted
  obtain ⟨fresh, actual, generated, freshLive⟩ := allocateFields_exists entry.memory fields
  have same := Except.ok.inj (slots.symm.trans generated)
  cases same
  rw [operands, Memory.write_heap_size write]
  have allocated := (fields_spec slots).1.trans (consAllocation list)
  intro root seen
  rcases List.mem_append.mp seen with old | young
  · exact lt_of_lt_of_le (oldLive root old) allocated.grows
  · exact lt_of_lt_of_le (freshLive root young) (consAllocation list).grows

end Mettapedia.Logic.LP.RuntimeListCompletion
