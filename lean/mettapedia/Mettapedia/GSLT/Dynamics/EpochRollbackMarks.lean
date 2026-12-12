module

public import Mettapedia.GSLT.Dynamics.EpochLoanFrames
public import Mettapedia.Machines.RetainedGeneration

/-!
# Generation-checked rollback of loan frames

A mark names a holder, a mark slot, and the incarnation of the slot. The slot stores a depth.
Rollback revokes marks beyond the restored depth; detach revokes every mark for that holder.
Revocation leaves a tombstone, so neither reusing a depth nor re-registering a slot revalidates
an old handle. Marks on the surviving suffix do not add roots or duplicate loan obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.RollbackMarks

open Mettapedia.Machines
open GenerationInvalidation (Cell WellFormed)

variable {Address Owner Slot : Type}

structure Mark (Owner Slot : Type) where
  owner : Owner
  slot : Slot
  stamp : Nat

def Mark.key (handle : Mark Owner Slot) : Owner × Slot := (handle.owner, handle.slot)

abbrev Table (Owner Slot : Type) := GenerationInvalidation.State (Owner × Slot) (Option Nat)

structure Guarded (Address Owner Slot : Type) where
  loans : LoanFrames.State Address Owner
  table : Table Owner Slot

def lookup (table : Table Owner Slot) (handle : Mark Owner Slot) : Option Nat :=
  (table.slots handle.key).bind fun cell =>
    if 0 < handle.stamp ∧ cell.generation = handle.stamp then cell.payload else none

theorem lookup_iff (table : Table Owner Slot) (handle : Mark Owner Slot) (depth : Nat) :
    lookup table handle = some depth ↔ 0 < handle.stamp ∧ table.slots handle.key = some ⟨handle.stamp, some depth⟩ := by
  unfold lookup
  cases present : table.slots handle.key with
  | none => simp
  | some cell =>
    rcases cell with ⟨generation, payload⟩
    simp [and_assoc, GenerationInvalidation.Cell.mk.injEq]

def Dead (table : Table Owner Slot) (handle : Mark Owner Slot) : Prop :=
  ∃ cell, table.slots handle.key = some cell ∧
    (handle.stamp < cell.generation ∨ cell.generation = handle.stamp ∧ cell.payload = none)

theorem dead_refused {table : Table Owner Slot} {handle : Mark Owner Slot}
    (revoked : Dead table handle) : lookup table handle = none := by
  obtain ⟨cell, present, newer | ⟨same, disabled⟩⟩ := revoked
  · have different := (Nat.ne_of_lt newer).symm
    simp [lookup, present, different]
  · simp [lookup, present, disabled]

def prune (table : Table Owner Slot) (keep : (Owner × Slot) → Nat → Bool) : Table Owner Slot :=
  { table with slots := fun key => (table.slots key).map (fun cell => { cell with payload := cell.payload.filter (keep key) }) }

theorem lookup_prune (table : Table Owner Slot) (keep : (Owner × Slot) → Nat → Bool) (handle : Mark Owner Slot) :
    lookup (prune table keep) handle = (lookup table handle).filter (keep handle.key) := by
  cases found : table.slots handle.key with
  | none => simp [lookup, prune, found]
  | some cell => by_cases ok : 0 < handle.stamp ∧ cell.generation = handle.stamp <;> simp [lookup, prune, found, ok]

theorem prune_wellFormed {table : Table Owner Slot} {limit : Nat} (ok : WellFormed limit table)
    (keep : (Owner × Slot) → Nat → Bool) : WellFormed limit (prune table keep) := by
  refine ⟨ok.1, ok.2.1, ?_⟩
  intro key cell found
  obtain ⟨old, stored, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ok.2.2 key old stored

theorem prune_preserves_dead {table : Table Owner Slot} {handle : Mark Owner Slot} (dead : Dead table handle)
    (keep : (Owner × Slot) → Nat → Bool) : Dead (prune table keep) handle := by
  obtain ⟨cell, present, old | ⟨same, gone⟩⟩ := dead
  · exact ⟨⟨cell.generation, cell.payload.filter (keep handle.key)⟩, by simp [prune, present], .inl old⟩
  · exact ⟨⟨cell.generation, cell.payload.filter (keep handle.key)⟩, by simp [prune, present], .inr ⟨same, by simp [gone]⟩⟩

theorem prune_kills {table : Table Owner Slot} {handle : Mark Owner Slot} {depth : Nat}
    (live : lookup table handle = some depth) {keep : (Owner × Slot) → Nat → Bool}
    (discard : keep handle.key depth = false) : Dead (prune table keep) handle := by
  have entry := ((lookup_iff table handle depth).mp live).2
  exact ⟨⟨handle.stamp, none⟩, by simp [prune, entry, discard], .inr ⟨rfl, rfl⟩⟩

variable [DecidableEq Owner] [DecidableEq Slot]

theorem register_other (limit : Nat) (table next : Table Owner Slot) (key other : Owner × Slot)
    (payload : Option Nat) (different : other ≠ key)
    (stored : RetainedGeneration.register limit table key payload = some next) : next.slots other = table.slots other := by
  unfold RetainedGeneration.register at stored
  split at stored
  · obtain rfl := Option.some.inj stored.symm
    exact Function.update_of_ne different _ _
  · unfold RetainedGeneration.replace at stored
    split at stored
    · obtain rfl := Option.some.inj stored.symm
      exact Function.update_of_ne different _ _
    · cases stored

private theorem register_data (limit : Nat) (table next : Table Owner Slot) (key : Owner × Slot)
    (payload : Option Nat) (stored : RetainedGeneration.register limit table key payload = some next) :
    ∃ stamp, next.slots key = some ⟨stamp, payload⟩ ∧ 0 < stamp := by
  unfold RetainedGeneration.register at stored
  split at stored
  · obtain rfl := Option.some.inj stored.symm
    exact ⟨1, by simp, by decide⟩
  · unfold RetainedGeneration.replace at stored
    split at stored
    · obtain rfl := Option.some.inj stored.symm
      exact ⟨table.generation + 1, by simp, Nat.zero_lt_succ _⟩
    · cases stored

theorem register_preserves_dead {table next : Table Owner Slot} {handle : Mark Owner Slot} {limit : Nat}
    (ok : WellFormed limit table) (dead : Dead table handle) {selected : Owner × Slot} {depth : Nat}
    (found : RetainedGeneration.register limit table selected (some depth) = some next) : Dead next handle := by
  by_cases same : handle.key = selected
  · obtain ⟨cell, stored, old | ⟨atStamp, _⟩⟩ := dead
    all_goals
      have bound := ok.2.2 handle.key cell stored
      have atKey : table.slots selected = some cell := same ▸ stored
      have replacement : RetainedGeneration.replace limit table selected (some depth) = some next := by
        simpa only [RetainedGeneration.register, atKey] using found
      unfold RetainedGeneration.replace at replacement
      split at replacement
      · obtain rfl := Option.some.inj replacement.symm
        exact ⟨⟨table.generation + 1, some depth⟩, by simp [same], .inl (by dsimp; omega)⟩
      · cases replacement
  · obtain ⟨old, stored, inactive⟩ := dead
    exact ⟨old, (register_other limit table next selected handle.key _ same found).trans stored, inactive⟩

def survives (guard : Guarded Address Owner Slot) : Prop :=
  ∀ key cell depth, guard.table.slots key = some cell → cell.payload = some depth →
    guard.loans.heap.live key.1 ∧ depth ≤ (guard.loans.frames key.1).length

structure Sound (limit : Nat) (guard : Guarded Address Owner Slot) : Prop where
  loans : guard.loans.Sound
  table : WellFormed limit guard.table
  marks : survives guard

def register (limit : Nat) (guard : Guarded Address Owner Slot) (owner : Owner) (slot : Slot) :
    Option (Mark Owner Slot × Guarded Address Owner Slot) := do
  let key := (owner, slot)
  let table ← RetainedGeneration.register limit guard.table key (some (guard.loans.frames owner).length)
  let cell ← table.slots key
  return (⟨owner, slot, cell.generation⟩, { guard with table := table })

theorem registered_data {guard next : Guarded Address Owner Slot} {handle : Mark Owner Slot} {limit : Nat}
    {owner : Owner} {slot : Slot} (accepted : register limit guard owner slot = some (handle, next)) :
    handle.owner = owner ∧ handle.slot = slot ∧ next.loans = guard.loans ∧
    RetainedGeneration.register limit guard.table (owner, slot) (some (guard.loans.frames owner).length) = some next.table ∧
    lookup next.table handle = some (guard.loans.frames owner).length := by
  unfold register at accepted
  cases found : RetainedGeneration.register limit guard.table (owner, slot) (some (guard.loans.frames owner).length) with
  | none => simp [found] at accepted
  | some table =>
    obtain ⟨stamp, stored, pos⟩ := register_data limit guard.table table (owner, slot) _ found
    have equal : (⟨owner, slot, stamp⟩, { guard with table := table }) = (handle, next) := by
      simpa [found, stored] using accepted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal.symm
    exact ⟨rfl, rfl, rfl, rfl, (lookup_iff _ _ _).mpr ⟨pos, stored⟩⟩

theorem register_sound {guard next : Guarded Address Owner Slot} {handle : Mark Owner Slot} {limit : Nat}
    (ok : Sound limit guard) {owner : Owner} {slot : Slot} (live : guard.loans.heap.live owner)
    (accepted : register limit guard owner slot = some (handle, next)) : Sound limit next := by
  obtain ⟨o, s, heap, stored, read⟩ := registered_data accepted
  refine ⟨heap.symm ▸ ok.loans, RetainedGeneration.register_wellFormed limit guard.table next.table ok.table _ _ stored, ?_⟩
  intro key cell depth atKey payload
  rw [heap]
  by_cases atNew : key = (owner, slot)
  · have same := (lookup_iff _ _ _).mp read
    have keyOf : handle.key = key := by simp [Mark.key, o, s, atNew]
    rw [keyOf, atKey] at same
    have equal := Option.some.inj same.2
    cases equal
    simp only [Option.some.injEq] at payload
    subst depth
    simpa [atNew] using And.intro live (le_refl (guard.loans.frames owner).length)
  · exact ok.marks key cell depth
      ((register_other limit guard.table next.table (owner, slot) key _ atNew stored).symm.trans atKey) payload

def returnKeep (owner : Owner) (depth : Nat) (key : Owner × Slot) (saved : Nat) : Bool :=
  decide (key.1 ≠ owner ∨ saved ≤ depth)

def rollback (guard : Guarded Address Owner Slot) (owner : Owner) (handle : Mark Owner Slot) :
    Option (Guarded Address Owner Slot) :=
  if handle.owner = owner then do
    let depth ← lookup guard.table handle
    if depth ≤ (guard.loans.frames owner).length then
      some ⟨guard.loans.restore owner depth, prune guard.table (returnKeep owner depth)⟩
    else none
  else none

omit [DecidableEq Slot] in
theorem rollback_iff (guard next : Guarded Address Owner Slot) (owner : Owner) (handle : Mark Owner Slot) :
    rollback guard owner handle = some next ↔ ∃ depth, handle.owner = owner ∧ lookup guard.table handle = some depth ∧
      depth ≤ (guard.loans.frames owner).length ∧
      next = ⟨guard.loans.restore owner depth, prune guard.table (returnKeep owner depth)⟩ := by
  unfold rollback
  by_cases owns : handle.owner = owner
  · simp only [owns, if_true, true_and]
    cases found : lookup guard.table handle with
    | none => simp
    | some saved =>
      by_cases allowed : saved ≤ (guard.loans.frames owner).length <;> simp [allowed, eq_comm]
  · simp [owns]

def detach (guard : Guarded Address Owner Slot) (owner : Owner) : Guarded Address Owner Slot :=
  ⟨guard.loans.detach owner, prune guard.table (fun key _ => decide (key.1 ≠ owner))⟩

omit [DecidableEq Slot] in
theorem rollback_more_marks_dead {guard next : Guarded Address Owner Slot} {owner : Owner} {here later : Mark Owner Slot}
    (accepted : rollback guard owner here = some next) {base higher : Nat}
    (markDepth : lookup guard.table here = some base) (higherDepth : lookup guard.table later = some higher)
    (sameOwner : later.owner = owner) (removed : base < higher) : Dead next.table later := by
  obtain ⟨depth, _, found, _, rfl⟩ := (rollback_iff guard next owner here).mp accepted
  obtain rfl := Option.some.inj (found.symm.trans markDepth)
  apply prune_kills higherDepth
  simp [returnKeep, Mark.key, sameOwner, Nat.not_le_of_lt removed]

omit [DecidableEq Slot] in
theorem detach_kills {guard : Guarded Address Owner Slot} {handle : Mark Owner Slot} {depth : Nat}
    (accepted : lookup guard.table handle = some depth) :
    Dead (detach guard handle.owner).table handle := by
  apply prune_kills accepted
  simp [Mark.key]

omit [DecidableEq Owner] [DecidableEq Slot] in
theorem prune_depth {table : Table Owner Slot} {keep : (Owner × Slot) → Nat → Bool}
    {key : Owner × Slot} {cell : Cell (Option Nat)} {depth : Nat}
    (present : (prune table keep).slots key = some cell) (hasDepth : cell.payload = some depth) :
    ∃ original, table.slots key = some original ∧ original.payload = some depth ∧ keep key depth = true := by
  obtain ⟨original, stored, rfl⟩ := Option.map_eq_some_iff.mp present
  refine ⟨original, stored, ?_⟩
  cases payload : original.payload with
  | none => simp [payload] at hasDepth
  | some before =>
    cases h : keep key before <;> simp [Option.filter, payload, h] at hasDepth
    obtain rfl := hasDepth
    exact ⟨rfl, h⟩

omit [DecidableEq Slot] in
theorem restores_length (s : LoanFrames.State Address Owner) (owner : Owner) {depth : Nat}
    (bound : depth ≤ (s.frames owner).length) : ((s.restore owner depth).frames owner).length = depth := by
  simp only [LoanFrames.State.restore, Function.update_self, List.length_drop]
  omega

omit [DecidableEq Slot] in
theorem rollback_sound {guard next : Guarded Address Owner Slot} {limit : Nat} (ok : Sound limit guard)
    {owner : Owner} {handle : Mark Owner Slot} (accepted : rollback guard owner handle = some next) : Sound limit next := by
  obtain ⟨saved, _, _, bound, rfl⟩ := (rollback_iff guard next owner handle).mp accepted
  refine ⟨LoanFrames.State.restore_sound ok.loans _ _, prune_wellFormed ok.table _, ?_⟩
  intro key cell depth stored payload
  obtain ⟨original, before, known, still⟩ := prune_depth stored payload
  obtain ⟨live, fits⟩ := ok.marks key original depth before known
  refine ⟨live, ?_⟩
  by_cases same : key.1 = owner
  · have keeps := of_decide_eq_true still
    simp only [same, ne_self_iff_false, false_or] at keeps
    rw [same, restores_length guard.loans owner bound]
    exact keeps
  · simpa only [LoanFrames.State.restore, Function.update_of_ne same] using fits

omit [DecidableEq Slot] in
theorem detach_sound {guard : Guarded Address Owner Slot} {limit : Nat} (ok : Sound limit guard)
    (owner : Owner) : Sound limit (detach guard owner) := by
  refine ⟨LoanFrames.State.detach_sound ok.loans owner, prune_wellFormed ok.table _, ?_⟩
  intro key cell depth stored payload
  obtain ⟨original, before, known, still⟩ := prune_depth stored payload
  obtain ⟨live, fits⟩ := ok.marks key original depth before known
  have other : key.1 ≠ owner := of_decide_eq_true still
  exact ⟨⟨live, other⟩, by simpa [detach, LoanFrames.State.detach, Function.update_of_ne other] using fits⟩

omit [DecidableEq Slot] in
def borrow (guard : Guarded Address Owner Slot) (owner : Owner) (frame : Frame Address) : Guarded Address Owner Slot :=
  { guard with loans := guard.loans.pushLoan owner frame }

omit [DecidableEq Slot] in
theorem borrow_sound {guard : Guarded Address Owner Slot} {limit : Nat} (ok : Sound limit guard)
    {lender owner : Owner} {frame : Frame Address} (legal : guard.loans.Loan lender owner frame) :
    Sound limit (borrow guard owner frame) := by
  refine ⟨LoanFrames.State.push_sound ok.loans legal, ok.table, ?_⟩
  intro key cell depth found payload
  obtain ⟨live, fits⟩ := ok.marks key cell depth found payload
  refine ⟨live, ?_⟩
  by_cases same : key.1 = owner
  · rw [same] at fits ⊢
    simpa [borrow, LoanFrames.State.pushLoan] using fits.trans (Nat.le_succ _)
  · simpa [borrow, LoanFrames.State.pushLoan, Function.update_of_ne same] using fits

/-! ## Reuse a holder slot, not its dead graph -/

omit [DecidableEq Owner] [DecidableEq Slot] in
def emptyOwner (heap : Heap Address Owner) (owner : Owner) : Heap Address Owner :=
  { heap with
    pointsTo := fun c d => heap.region c ≠ .owned owner ∧ heap.pointsTo c d
    ownerRoot := fun o c => o ≠ owner ∧ heap.ownerRoot o c
    live := fun o => o = owner ∨ heap.live o
    holds := fun o e => o ≠ owner ∧ heap.holds o e }

omit [DecidableEq Owner] [DecidableEq Slot] in
theorem emptyOwner_safe {heap : Heap Address Owner} (old : heap.WellFormed) (owner : Owner) :
    (emptyOwner heap owner).WellFormed := by
  have keepTarget {o c} (other : o ≠ owner) (point : heap.OwnerTarget o c) : (emptyOwner heap owner).OwnerTarget o c := by
    rcases point with static | own | ⟨e, region, held⟩
    · exact .inl static
    · exact .inr (.inl own)
    · exact .inr (.inr ⟨e, region, other, held⟩)
  refine ⟨fun edge static => old.staticClosed edge.2 static,
    fun edge epoch => old.epochClosed edge.2 epoch, old.staticRoots, old.slotsCurrent, ?_, ?_⟩
  · rintro o c (rfl | live) root
    · exact (root.1 rfl).elim
    · exact keepTarget root.1 (old.ownerRoots live root.2)
  · intro o c d edge owned
    have other : o ≠ owner := fun same => edge.1 (owned.trans (congrArg Region.owned same))
    exact keepTarget other (old.ownedBounded edge.2 owned)

omit [DecidableEq Slot] in
def attach (guard : Guarded Address Owner Slot) (owner : Owner) : Guarded Address Owner Slot :=
  ⟨{ heap := emptyOwner guard.loans.heap owner, ready := Function.update guard.loans.ready owner true,
      frames := Function.update guard.loans.frames owner [] },
    prune guard.table (fun key _ => decide (key.1 ≠ owner))⟩

omit [DecidableEq Slot] in
theorem attach_sound {guard : Guarded Address Owner Slot} {limit : Nat} (ok : Sound limit guard)
    (owner : Owner) : Sound limit (attach guard owner) := by
  have survivesFrame (o : Owner) (frame : Frame Address) (present : frame ∈ (attach guard owner).loans.frames o) :
      frame ∈ guard.loans.frames o := by
    by_cases same : o = owner
    · simp [attach, same] at present
    · simpa [attach, Function.update_of_ne same] using present
  refine ⟨⟨emptyOwner_safe ok.loans.base owner,
    fun o f present => .inr (ok.loans.liveFrame o f (survivesFrame o f present)),
    fun o f present => ok.loans.roots o f (survivesFrame o f present),
    fun o f present => ok.loans.references o f (survivesFrame o f present)⟩,
    prune_wellFormed ok.table _, ?_⟩
  intro key cell depth stored payload
  obtain ⟨original, before, known, still⟩ := prune_depth stored payload
  obtain ⟨live, fits⟩ := ok.marks key original depth before known
  have other : key.1 ≠ owner := of_decide_eq_true still
  exact ⟨.inr live, by simpa [attach, Function.update_of_ne other] using fits⟩

omit [DecidableEq Slot] in
theorem fresh_holder_is_empty (guard : Guarded Address Owner Slot) (owner : Owner) :
    (attach guard owner).loans.canRun owner ∧ (attach guard owner).loans.frames owner = [] ∧
      (∀ cell, ¬ (attach guard owner).loans.visible.ownerRoot owner cell) ∧
      (∀ epoch, ¬ (attach guard owner).loans.visible.holds owner epoch) := by
  simp [attach, emptyOwner, LoanFrames.State.canRun, LoanFrames.State.visible,
    LoanFrames.State.scopedRoot, LoanFrames.State.scopedHold]

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.RollbackMarks
