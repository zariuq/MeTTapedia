module

public import Mettapedia.Machines.TIsa.ContextualRowAccess
public import Mettapedia.Machines.TIsa.AddressWindow
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualActivationScopes
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualMatcher

/-!
# Activations in t-ISA frames

A **layout** lists the slots of an activation, each private (`inl`) or captured (`inr`). An
activation of a layout at a scope opens a private slot to the identity `(scope, slot)` and a captured
slot to the captured name (`identityAt`). The activation is a t-ISA frame: the convention's metadata
words, then one word per slot, at the offset of that scope's frame. An opened identity is represented
by the address of its **cell**: the private identity `(scope, slot)` lives in slot `slot` of the
frame of `scope`, and a captured name in its declaration's cell outside every frame. A private slot
therefore holds its own address and a captured slot the address of the captured declaration. An
activation is **resident** when its frame lies in its region and every slot holds the word of its
slot's opened identity (`Resident`).

A compiled contextual row (`ContextualStoredRowCompilation.Code`) is one layout, `code.names`: its
code opens a private slot to `(scope, slot)` and a captured slot to the captured name
(`identityAt_code`).

* **A load reads the opening** (`load_opening`): loading a slot of a resident activation of a compiled
  row gives the word of the slot's opened identity, the only identity in the support of the slot's
  opened image. The opening read this way transports the row's value and its residual equations to
  the row's view and obligations at the scope (`resident_opens`).
* **Two activations** at distinct scopes, of any two layouts, in frames sharing no byte, with every
  captured cell outside both frames (`Apart`):
  - the words of their identities are equal exactly when the identities are (`faithful`), so a
    private slot of one never reads as any slot of the other (`private_separate`);
  - captured slots of one name read the same word in both (`capture_shared`);
  - a store into a slot of one keeps the other resident (`store_keeps_resident`), so a load from the
    other after the store reads what it read before (`other_store_unobserved`).
* **Opening an activation** (`openFrame`) writes the word of each slot's opened identity into its
  cell: the activation is then resident (`openFrame_resident`), and every resident activation whose
  frame shares no byte with the new frame stays resident (`openFrame_keeps`). The compiled firing
  loop performs the opening at each firing's commit (`StoreInstructions.ActivationOpening`), with the
  captured cells placed by the identity-indexed cell table.
* A scope reserved for a new activation differs from every scope of the ledger of live ones
  (`reserved_scope_distinct`), which supplies distinct scopes.

No bound is placed on the number of slots beyond the 32-bit displacement of the last one.

**Match sites.** Solving the opened equations matches patterns at match sites. At a site whose
pattern passes the input check, no answer is no solution (`checked_site_none_iff`). Without the check
it is not: a metavariable applied to a repeated variable has a solving assignment, and the matcher
answers none (`Controls.unchecked_none_is_not_no_answer`).

The controls run two activations sharing a capture: a store into the second's private slot leaves the
first's private slot and both captured reads unchanged, and with the two frames overlapping the same
store is read by the first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.ContextualActivations

open SourceSyntax WordExecution PreparedFrameAccess
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Logic.LP (ScopedVar)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualStoredRowCompilation (Code compile)

/-! ## Layouts and the cells of opened identities -/

/-- The frames of activations: a region, the metadata words before each frame's slots, and the
frame offset of each scope's activation. -/
structure Frames where
  region : Region
  metadata : Nat
  offsets : Nat → Nat

/-- The convention reading the frames through a pointer register. -/
def Frames.convention (frames : Frames) (pointer : Reg) : Convention :=
  ⟨frames.region, pointer, frames.metadata⟩

/-- **A frame layout**: the slots of an activation in order, each private (`inl`) or captured
(`inr`). -/
abbrev Layout (Local Shared : Type) := List (Local ⊕ Shared)

variable {Local Shared : Type}

/-- The identity a slot opens to at a scope: `(scope, slot)` for a private slot, the captured name
for a captured slot. -/
def openedAt (scope slot : Nat) : Local ⊕ Shared → ScopedVar Nat ⊕ Shared
  | .inl _ => .inl (ScopedVar.at scope slot)
  | .inr name => .inr name

/-- The identity a slot of a layout opens to at a scope. -/
def identityAt (layout : Layout Local Shared) (scope : Nat) (slot : Fin layout.length) :
    ScopedVar Nat ⊕ Shared :=
  openedAt scope slot layout[slot]

/-- **The cell of an opened identity**: slot `slot` of the frame of `scope` for the private
identity `(scope, slot)`, and the declaration's cell for a captured name. -/
def cellOf (frames : Frames) (shared : Shared → Nat) (state : State) :
    ScopedVar Nat ⊕ Shared → Nat
  | .inl name => (state.regions frames.region).base.toNat + frames.offsets name.scope +
      PreparedFrames.registerByte frames.metadata 0 name.name
  | .inr name => shared name

/-- The word of an opened identity: the address of its cell. -/
def wordOf (frames : Frames) (shared : Shared → Nat) (state : State)
    (identity : ScopedVar Nat ⊕ Shared) : Word :=
  BitVec.ofNat 64 (cellOf frames shared state identity)

theorem cellOf_private (frames : Frames) (shared : Shared → Nat) (state : State) (pointer : Reg)
    (scope slot : Nat) :
    cellOf frames shared state (.inl (ScopedVar.at scope slot)) =
      frameAddress (frames.convention pointer) state (frames.offsets scope)
        (slotByte (frames.convention pointer) slot) := rfl

/-- The first byte of the frame of a scope. -/
def frameStart (frames : Frames) (state : State) (scope : Nat) : Nat :=
  (state.regions frames.region).base.toNat + frames.offsets scope

/-- The bytes of a layout's frame: its metadata words and one word per slot. -/
def frameBytes (frames : Frames) (layout : Layout Local Shared) : Nat :=
  8 * (frames.metadata + layout.length)

/-- **A resident activation** of a layout at a scope: its frame lies in the region after the
metadata, and every slot holds the word of the slot's opened identity. -/
structure Resident (layout : Layout Local Shared) (frames : Frames) (shared : Shared → Nat)
    (scope : Nat) (state : State) : Prop where
  room : Usable (state.regions frames.region) (frames.offsets scope + frameBytes frames layout)
  aligned : frames.offsets scope % 8 = 0
  short : frameBytes frames layout < 2 ^ 31
  slots : ∀ slot : Fin layout.length,
    state.word (cellOf frames shared state (.inl (ScopedVar.at scope slot))) =
      some (wordOf frames shared state (identityAt layout scope slot))

variable {layout : Layout Local Shared} {frames : Frames} {shared : Shared → Nat}
  {scope : Nat} {state : State}

/-- A resident activation whose frame a register points at is a frame layout. -/
theorem Resident.frameLayout (resident : Resident layout frames shared scope state) (pointer : Reg)
    (points : (state.registers pointer).toNat = frameStart frames state scope) :
    FrameLayout (frames.convention pointer) state (frames.offsets scope) layout.length :=
  ⟨resident.room, points, resident.aligned, resident.short⟩

/-- The private cells of a resident activation are addresses below `2^64` inside its frame. -/
theorem private_cell_bounds (resident : Resident layout frames shared scope state)
    {slot : Nat} (inside : slot < layout.length) :
    frameStart frames state scope ≤ cellOf frames shared state (.inl (ScopedVar.at scope slot)) ∧
      cellOf frames shared state (.inl (ScopedVar.at scope slot)) + 8 ≤
        frameStart frames state scope + frameBytes frames layout ∧
      cellOf frames shared state (.inl (ScopedVar.at scope slot)) < 2 ^ 64 := by
  have enough := resident.room.enough
  have fits := resident.room.fits
  simp only [cellOf, frameStart, frameBytes, ScopedVar.at, PreparedFrames.registerByte] at enough ⊢
  omega

/-- A store at eight bytes outside the frame of a resident activation keeps it resident. -/
theorem Resident.store_outside (resident : Resident layout frames shared scope state) (address : Nat)
    (value : Word) (outside : address + 8 ≤ frameStart frames state scope ∨
      frameStart frames state scope + frameBytes frames layout ≤ address) :
    Resident layout frames shared scope (state.store address value) := by
  refine ⟨resident.room, resident.aligned, resident.short, fun slot => ?_⟩
  obtain ⟨low, high, _⟩ := private_cell_bounds resident slot.isLt
  change (state.store address value).word (cellOf frames shared state (.inl (ScopedVar.at scope slot))) = _
  rw [State.word_store_apart _ _ _ _ (by omega)]
  exact resident.slots slot

/-- Residency reads only the regions and the memory. -/
theorem Resident.congr {other : State} (resident : Resident layout frames shared scope state)
    (regions : other.regions = state.regions) (memory : other.memory = state.memory) :
    Resident layout frames shared scope other := by
  have cells : cellOf frames shared other = cellOf frames shared state := by
    funext identity
    cases identity <;> simp [cellOf, regions]
  have words : wordOf frames shared other = wordOf frames shared state := by
    funext identity
    simp [wordOf, cells]
  refine ⟨regions ▸ resident.room, resident.aligned, resident.short, fun slot => ?_⟩
  rw [cells, words, State.word_of_memory memory]
  exact resident.slots slot

/-- **Residency survives extending the frame region in place**: with the region's base and mode
kept, its length no shorter and still ending below `2^64`, and the words of the activation's slots
kept, the activation stays resident. -/
theorem Resident.extend {other : State} (resident : Resident layout frames shared scope state)
    (base : (other.regions frames.region).base = (state.regions frames.region).base)
    (mode : (other.regions frames.region).mode = (state.regions frames.region).mode)
    (longer : (state.regions frames.region).length.toNat ≤ (other.regions frames.region).length.toNat)
    (fits : (other.regions frames.region).base.toNat + (other.regions frames.region).length.toNat < 2 ^ 64)
    (kept : ∀ slot : Fin layout.length,
      other.word (cellOf frames shared state (.inl (ScopedVar.at scope slot))) =
        state.word (cellOf frames shared state (.inl (ScopedVar.at scope slot)))) :
    Resident layout frames shared scope other := by
  have cells : cellOf frames shared other = cellOf frames shared state := by
    funext identity
    cases identity <;> simp [cellOf, base]
  have words : wordOf frames shared other = wordOf frames shared state := by
    funext identity
    simp [wordOf, cells]
  have room := resident.room
  have enough := room.enough
  refine ⟨⟨by rw [mode]; exact room.writable, by rw [base]; exact room.aligned, by omega, fits⟩,
    resident.aligned, resident.short, fun slot => ?_⟩
  rw [cells, words, kept slot]
  exact resident.slots slot

/-! ## Compiled rows -/

section Rows

variable {S : Signature} {locals : Local → MetaArity S} {captures : Shared → MetaArity S}
  {Γ : Ctx S} {sort : S.Srt}

/-- The identity of a compiled row's slot is the identity its code opens, with the slot as a number. -/
theorem identityAt_code (code : Code locals captures Γ sort) (scope : Nat)
    (slot : Fin code.names.length) :
    identityAt code.names scope slot =
      Sum.map (fun name => ScopedVar.at name.scope name.name.val) id (code.identityAt scope slot) := by
  unfold identityAt Code.identityAt
  cases code.names[slot] <;> rfl

/-- **A load reads the opening.** Loading a slot of a resident activation of a compiled row through a
register pointing at its frame gives the word of the slot's opened identity, the only identity in the
support of the slot's opened image. -/
theorem load_opening {code : Code locals captures Γ sort}
    (resident : Resident code.names frames shared scope state) (pointer : Reg)
    (points : (state.registers pointer).toNat = frameStart frames state scope)
    (slot : Fin code.names.length) (destination : Reg) :
    execute state (ContextualRowAccess.load (frames.convention pointer) code slot destination) =
        .continuing (state.write destination (wordOf frames shared state (identityAt code.names scope slot))) ∧
      support (code.frame scope slot) = [code.identityAt scope slot] :=
  ⟨ContextualRowAccess.load_executes code slot destination (resident.frameLayout pointer points)
      (fun slot => wordOf frames shared state (identityAt code.names scope slot)) (resident.slots slot),
    code.slot_support scope slot⟩

/-- **The opening read from a resident activation transports the row.** Every slot of the
compiled row loads the word of its opened identity, and the opening of those identities sends
the compiled value and the compiled residual equations back to the row's view and obligations
at the scope. -/
theorem resident_opens [DecidableEq Local] [DecidableEq Shared]
    (row : ContextualConditionalRows.Row locals captures Γ sort)
    (resident : Resident (compile locals captures row).names frames shared scope state) (pointer : Reg)
    (points : (state.registers pointer).toNat = frameStart frames state scope) :
    (∀ slot destination,
      execute state (ContextualRowAccess.load (frames.convention pointer) (compile locals captures row)
          slot destination) =
        .continuing (state.write destination
          (wordOf frames shared state (identityAt (compile locals captures row).names scope slot)))) ∧
    instantiate (compile locals captures row).readback
        (instantiate ((compile locals captures row).frame scope) (compile locals captures row).value) =
      row.viewAt locals captures scope ∧
    ContextualResidual.mapProblem (compile locals captures row).readback
        (ContextualResidual.mapProblem ((compile locals captures row).frame scope)
          (compile locals captures row).equations) =
      row.obligationsAt locals captures scope :=
  ⟨fun slot destination => (load_opening resident pointer points slot destination).1,
    ContextualStoredRowCompilation.compile_openAt row scope⟩

end Rows

/-! ## Two activations -/

/-- The identities an activation of a layout at a scope opens. -/
def Opens (layout : Layout Local Shared) (scope : Nat) (identity : ScopedVar Nat ⊕ Shared) : Prop :=
  ∃ slot : Fin layout.length, identityAt layout scope slot = identity

/-- A cell outside the frame of a scope. -/
def Outside (frames : Frames) (state : State) (layout : Layout Local Shared) (scope cell : Nat) : Prop :=
  cell + 8 ≤ frameStart frames state scope ∨ frameStart frames state scope + frameBytes frames layout ≤ cell

/-- **Two activations are apart**: distinct scopes, frames sharing no byte, every captured cell
outside both frames, distinct captured names in distinct cells, and every captured cell an address
below `2^64`. -/
structure Apart (first second : Layout Local Shared) (frames : Frames) (shared : Shared → Nat)
    (firstScope secondScope : Nat) (state : State) : Prop where
  scopes : firstScope ≠ secondScope
  disjoint : frames.offsets firstScope + frameBytes frames first ≤ frames.offsets secondScope ∨
    frames.offsets secondScope + frameBytes frames second ≤ frames.offsets firstScope
  outside : ∀ name, (Sum.inr name ∈ first ∨ Sum.inr name ∈ second) →
    Outside frames state first firstScope (shared name) ∧ Outside frames state second secondScope (shared name)
  distinct : ∀ name name', (Sum.inr name ∈ first ∨ Sum.inr name ∈ second) →
    (Sum.inr name' ∈ first ∨ Sum.inr name' ∈ second) → shared name = shared name' → name = name'
  representable : ∀ name, (Sum.inr name ∈ first ∨ Sum.inr name ∈ second) → shared name < 2 ^ 64

theorem Apart.symm {first second : Layout Local Shared} {firstScope secondScope : Nat}
    (apart : Apart first second frames shared firstScope secondScope state) :
    Apart second first frames shared secondScope firstScope state :=
  ⟨apart.scopes.symm, apart.disjoint.symm,
    fun name captured => (apart.outside name captured.symm).symm,
    fun name name' one two same => apart.distinct name name' one.symm two.symm same,
    fun name captured => apart.representable name captured.symm⟩

/-- Apartness reads only the regions. -/
theorem Apart.congr {first second : Layout Local Shared} {firstScope secondScope : Nat} {other : State}
    (apart : Apart first second frames shared firstScope secondScope state)
    (regions : other.regions = state.regions) :
    Apart first second frames shared firstScope secondScope other := by
  refine ⟨apart.scopes, apart.disjoint, fun name captured => ?_, apart.distinct, apart.representable⟩
  simpa [Outside, frameStart, regions] using apart.outside name captured

/-- Apartness reads only the frame region's base. -/
theorem Apart.of_base {first second : Layout Local Shared} {firstScope secondScope : Nat} {other : State}
    (apart : Apart first second frames shared firstScope secondScope state)
    (base : (other.regions frames.region).base = (state.regions frames.region).base) :
    Apart first second frames shared firstScope secondScope other := by
  refine ⟨apart.scopes, apart.disjoint, fun name captured => ?_, apart.distinct, apart.representable⟩
  simpa [Outside, frameStart, base] using apart.outside name captured

/-- An identity an activation opens is the private identity of one of its private slots or a name
it captures. -/
theorem opens_cases {identity : ScopedVar Nat ⊕ Shared} (opened : Opens layout scope identity) :
    (∃ slot : Fin layout.length, (∃ name, layout[slot] = .inl name) ∧
        identity = .inl (ScopedVar.at scope slot)) ∨
      (∃ name, Sum.inr name ∈ layout ∧ identity = .inr name) := by
  obtain ⟨slot, rfl⟩ := opened
  unfold identityAt
  cases located : layout[slot] with
  | inl name => exact .inl ⟨slot, ⟨name, located⟩, rfl⟩
  | inr name => exact .inr ⟨name, located ▸ List.getElem_mem slot.isLt, rfl⟩

private theorem ofNat_injective {a b : Nat} (small : a < 2 ^ 64) (small' : b < 2 ^ 64)
    (same : (BitVec.ofNat 64 a : Word) = BitVec.ofNat 64 b) : a = b := by
  have values := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at values
  exact values

/-- **The words of two apart activations' identities are faithful**: equal exactly when the
identities are. -/
theorem faithful {first second : Layout Local Shared} {firstScope secondScope : Nat}
    (firstResident : Resident first frames shared firstScope state)
    (secondResident : Resident second frames shared secondScope state)
    (apart : Apart first second frames shared firstScope secondScope state)
    {identity identity' : ScopedVar Nat ⊕ Shared}
    (one : Opens first firstScope identity ∨ Opens second secondScope identity)
    (two : Opens first firstScope identity' ∨ Opens second secondScope identity') :
    wordOf frames shared state identity = wordOf frames shared state identity' ↔ identity = identity' := by
  -- each opened identity is a private cell inside the frame of its scope, or a captured name
  have classify : ∀ {identity : ScopedVar Nat ⊕ Shared},
      (Opens first firstScope identity ∨ Opens second secondScope identity) →
      (∃ (scope slot : Nat), (scope = firstScope ∨ scope = secondScope) ∧
          identity = .inl (ScopedVar.at scope slot) ∧
          frameStart frames state scope ≤ cellOf frames shared state identity ∧
          cellOf frames shared state identity < 2 ^ 64 ∧
          (scope = firstScope → cellOf frames shared state identity + 8 ≤
            frameStart frames state firstScope + frameBytes frames first) ∧
          (scope = secondScope → cellOf frames shared state identity + 8 ≤
            frameStart frames state secondScope + frameBytes frames second)) ∨
        (∃ name, (Sum.inr name ∈ first ∨ Sum.inr name ∈ second) ∧ identity = .inr name) := by
    intro identity opened
    rcases opened with opened | opened
    · rcases opens_cases opened with ⟨slot, _, rfl⟩ | ⟨name, member, rfl⟩
      · obtain ⟨low, high, small⟩ := private_cell_bounds firstResident slot.isLt
        refine .inl ⟨firstScope, slot, .inl rfl, rfl, low, small, fun _ => high, fun same => ?_⟩
        exact absurd same apart.scopes
      · exact .inr ⟨name, .inl member, rfl⟩
    · rcases opens_cases opened with ⟨slot, _, rfl⟩ | ⟨name, member, rfl⟩
      · obtain ⟨low, high, small⟩ := private_cell_bounds secondResident slot.isLt
        refine .inl ⟨secondScope, slot, .inr rfl, rfl, low, small, fun same => ?_, fun _ => high⟩
        exact absurd same.symm apart.scopes
      · exact .inr ⟨name, .inr member, rfl⟩
  have disjoint := apart.disjoint
  simp only [frameBytes] at disjoint
  constructor
  · intro same
    rcases classify one with ⟨scope, slot, which, rfl, low, small, highFirst, highSecond⟩ |
        ⟨name, captured, rfl⟩ <;>
      rcases classify two with ⟨scope', slot', which', rfl, low', small', highFirst', highSecond'⟩ |
        ⟨name', captured', rfl⟩
    · have cells := ofNat_injective small small' same
      by_cases sameScope : scope = scope'
      · subst sameScope
        have slots : slot = slot' := by
          simp only [cellOf, ScopedVar.at, PreparedFrames.registerByte] at cells
          omega
        rw [slots]
      · exfalso
        simp only [frameStart, frameBytes] at low low' highFirst highSecond highFirst' highSecond'
        rcases which with rfl | rfl <;> rcases which' with rfl | rfl
        · exact sameScope rfl
        · have := highFirst rfl; have := highSecond' rfl; omega
        · have := highSecond rfl; have := highFirst' rfl; omega
        · exact sameScope rfl
    · exfalso
      have cells : cellOf frames shared state (.inl (ScopedVar.at scope slot)) = shared name' :=
        ofNat_injective small (apart.representable name' captured') same
      obtain ⟨awayFirst, awaySecond⟩ := apart.outside name' captured'
      simp only [Outside, frameStart, frameBytes] at awayFirst awaySecond low highFirst highSecond
      rcases which with rfl | rfl
      · have := highFirst rfl; omega
      · have := highSecond rfl; omega
    · exfalso
      have cells : shared name = cellOf frames shared state (.inl (ScopedVar.at scope' slot')) :=
        ofNat_injective (apart.representable name captured) small' same
      obtain ⟨awayFirst, awaySecond⟩ := apart.outside name captured
      simp only [Outside, frameStart, frameBytes] at awayFirst awaySecond low' highFirst' highSecond'
      rcases which' with rfl | rfl
      · have := highFirst' rfl; omega
      · have := highSecond' rfl; omega
    · have cells := ofNat_injective (apart.representable name captured)
        (apart.representable name' captured') same
      rw [apart.distinct name name' captured captured' cells]
  · intro same
    rw [same]

/-- **A private slot of one activation never reads as a slot of the other.** -/
theorem private_separate {first second : Layout Local Shared} {firstScope secondScope : Nat}
    (firstResident : Resident first frames shared firstScope state)
    (secondResident : Resident second frames shared secondScope state)
    (apart : Apart first second frames shared firstScope secondScope state)
    (slot : Fin first.length) {name : Local} (located : first[slot] = .inl name)
    (slot' : Fin second.length) :
    wordOf frames shared state (identityAt first firstScope slot) ≠
      wordOf frames shared state (identityAt second secondScope slot') := by
  intro same
  have identities := (faithful firstResident secondResident apart (.inl ⟨slot, rfl⟩)
    (.inr ⟨slot', rfl⟩)).mp same
  unfold identityAt at identities
  rw [located] at identities
  cases located' : second[slot'] with
  | inl name' =>
    rw [located'] at identities
    exact apart.scopes (congrArg ScopedVar.scope (Sum.inl_injective identities))
  | inr name' =>
    rw [located'] at identities
    cases identities

/-- **A captured slot reads the same word in every activation capturing its name.** -/
theorem capture_shared (first second : Layout Local Shared) (firstScope secondScope : Nat)
    (slot : Fin first.length) (slot' : Fin second.length) {name : Shared}
    (located : first[slot] = .inr name) (located' : second[slot'] = .inr name) :
    wordOf frames shared state (identityAt first firstScope slot) =
        wordOf frames shared state (identityAt second secondScope slot') ∧
      wordOf frames shared state (identityAt first firstScope slot) = BitVec.ofNat 64 (shared name) := by
  unfold identityAt
  rw [located, located']
  exact ⟨rfl, rfl⟩

/-- **A store into one activation keeps the other resident.** -/
theorem store_keeps_resident {first second : Layout Local Shared} {firstScope secondScope : Nat}
    (firstResident : Resident first frames shared firstScope state)
    (secondResident : Resident second frames shared secondScope state)
    (apart : Apart first second frames shared firstScope secondScope state)
    (slot : Fin second.length) (value : Word) :
    Resident first frames shared firstScope
      (state.store (cellOf frames shared state (.inl (ScopedVar.at secondScope slot))) value) := by
  apply firstResident.store_outside
  obtain ⟨low, high, _⟩ := private_cell_bounds secondResident slot.isLt
  have disjoint := apart.disjoint
  simp only [frameStart, frameBytes] at low high disjoint ⊢
  omega

/-- Store a register into a slot of the frame a convention points at. -/
def storeSlot (convention : Convention) (layout : Layout Local Shared) (slot : Fin layout.length)
    (value : Reg) : Stmt :=
  .instruction (.store .word64 convention.region convention.pointer
    (.ofNat 32 (slotByte convention slot)) value)

variable {S : Signature} {locals : Local → MetaArity S} {captures : Shared → MetaArity S}
  {Γ : Ctx S} {sort : S.Srt}

/-- **A store by one activation is never read by the other.** Storing a register into a slot of
the second activation and then loading a slot of the first, an activation of a compiled row, reads
the word of the first's opened identity, as before the store. -/
theorem other_store_unobserved {code : Code locals captures Γ sort} {second : Layout Local Shared}
    {firstScope secondScope : Nat}
    (firstResident : Resident code.names frames shared firstScope state)
    (secondResident : Resident second frames shared secondScope state)
    (apart : Apart code.names second frames shared firstScope secondScope state)
    (firstPointer secondPointer : Reg)
    (firstPoints : (state.registers firstPointer).toNat = frameStart frames state firstScope)
    (secondPoints : (state.registers secondPointer).toNat = frameStart frames state secondScope)
    (slot : Fin second.length) (value : Reg) (slot' : Fin code.names.length) (destination : Reg) :
    execute state (.seq (storeSlot (frames.convention secondPointer) second slot value)
        (ContextualRowAccess.load (frames.convention firstPointer) code slot' destination)) =
      .continuing ((state.store (cellOf frames shared state (.inl (ScopedVar.at secondScope slot)))
        (state.registers value)).write destination
          (wordOf frames shared state (identityAt code.names firstScope slot'))) := by
  have layout := secondResident.frameLayout secondPointer secondPoints
  have stored : instruction state (.store .word64 (frames.convention secondPointer).region
      (frames.convention secondPointer).pointer
      (.ofNat 32 (slotByte (frames.convention secondPointer) slot)) value) =
        .ok (state.store (cellOf frames shared state (.inl (ScopedVar.at secondScope slot)))
          (state.registers value)) :=
    store_qword state _ _ value _ _ layout.frames.writable
      (layout.access _ (PreparedFrames.registerByte_inside frames.metadata slot))
  have kept := store_keeps_resident firstResident secondResident apart slot (state.registers value)
  have loaded := (load_opening kept firstPointer firstPoints slot' destination).1
  have first : execute state (storeSlot (frames.convention secondPointer) second slot value) =
      .continuing (state.store (cellOf frames shared state (.inl (ScopedVar.at secondScope slot)))
        (state.registers value)) := by
    simp only [storeSlot, execute_instruction, stored]
  rw [execute_seq, first]
  exact loaded

/-! ## Opening an activation -/

/-- Write the word of each listed slot's opened identity into its cell, in order. -/
def writeSlots (frames : Frames) (shared : Shared → Nat) (layout : Layout Local Shared) (scope : Nat) :
    List (Fin layout.length) → State → State
  | [], state => state
  | slot :: rest, state =>
      writeSlots frames shared layout scope rest
        (state.store (cellOf frames shared state (.inl (ScopedVar.at scope slot)))
          (wordOf frames shared state (identityAt layout scope slot)))

/-- **Open an activation of a layout at a scope**: write the word of every slot's opened identity
into its cell. -/
def openFrame (frames : Frames) (shared : Shared → Nat) (layout : Layout Local Shared) (scope : Nat)
    (state : State) : State :=
  writeSlots frames shared layout scope (List.finRange layout.length) state

theorem writeSlots_regions (slots : List (Fin layout.length)) (state : State) :
    (writeSlots frames shared layout scope slots state).regions = state.regions ∧
      (writeSlots frames shared layout scope slots state).registers = state.registers ∧
      (writeSlots frames shared layout scope slots state).frame = state.frame ∧
      (writeSlots frames shared layout scope slots state).budget = state.budget ∧
      (writeSlots frames shared layout scope slots state).spent = state.spent := by
  induction slots generalizing state with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons slot rest ih => exact ih _

/-- Writing the slots of a frame keeps every eight bytes outside it. -/
theorem writeSlots_outside (slots : List (Fin layout.length)) (state : State) (address : Nat)
    (outside : Outside frames state layout scope address) :
    (writeSlots frames shared layout scope slots state).word address = state.word address := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot rest ih =>
      have regions : (state.store (cellOf frames shared state (.inl (ScopedVar.at scope slot)))
          (wordOf frames shared state (identityAt layout scope slot))).regions = state.regions := rfl
      have outside' : Outside frames (state.store (cellOf frames shared state
          (.inl (ScopedVar.at scope slot))) (wordOf frames shared state (identityAt layout scope slot)))
          layout scope address := by
        unfold Outside frameStart at outside ⊢
        rw [regions]
        exact outside
      rw [writeSlots, ih _ outside']
      apply State.word_store_apart
      have within := slot.isLt
      unfold Outside frameStart frameBytes at outside
      simp only [cellOf, ScopedVar.at, PreparedFrames.registerByte]
      omega

/-- Writing the listed slots, each once, leaves each holding the word of its opened identity. -/
theorem writeSlots_written (fits : (state.regions frames.region).base.toNat + frames.offsets scope +
      frameBytes frames layout < 2 ^ 64) :
    ∀ (slots : List (Fin layout.length)) (state' : State), state'.regions = state.regions → slots.Nodup →
      ∀ slot ∈ slots,
        (writeSlots frames shared layout scope slots state').word
            (cellOf frames shared state (.inl (ScopedVar.at scope slot))) =
          some (wordOf frames shared state (identityAt layout scope slot))
  | [], _, _, _, slot, member => by cases member
  | first :: rest, state', regions, nodup, slot, member => by
      have cells : cellOf frames shared state' = cellOf frames shared state := by
        funext identity
        cases identity <;> simp [cellOf, regions]
      have words : wordOf frames shared state' = wordOf frames shared state := by
        funext identity
        simp [wordOf, cells]
      obtain ⟨notLater, restNodup⟩ := List.nodup_cons.mp nodup
      rw [writeSlots]
      rcases List.mem_cons.mp member with rfl | later
      · -- the slot is written first; the later slots are other cells
        have kept : ∀ (others : List (Fin layout.length)) (state'' : State),
            state''.regions = state.regions → slot ∉ others →
            (writeSlots frames shared layout scope others state'').word
                (cellOf frames shared state (.inl (ScopedVar.at scope slot))) =
              state''.word (cellOf frames shared state (.inl (ScopedVar.at scope slot))) := by
          intro others
          induction others with
          | nil => intro _ _ _; rfl
          | cons other more ih =>
              intro state'' regions'' absent
              obtain ⟨different, absentMore⟩ := not_or.mp fun hit => absent (List.mem_cons.mpr hit)
              rw [writeSlots, ih _ (by rw [← regions'']; rfl) absentMore]
              have cells'' : cellOf frames shared state'' = cellOf frames shared state := by
                funext identity
                cases identity <;> simp [cellOf, regions'']
              rw [cells'']
              apply State.word_store_apart
              have distinct : slot.val ≠ other.val := fun same => different (Fin.ext same)
              have within := slot.isLt
              have within' := other.isLt
              simp only [cellOf, ScopedVar.at, PreparedFrames.registerByte]
              omega
        rw [kept rest _ (by rw [← regions]; rfl) notLater, cells, words]
        exact State.word_store_same _ _ _
      · exact writeSlots_written fits rest _ (by rw [← regions]; rfl) restNodup slot later

/-- **An opened activation is resident**, given room, alignment and a short frame. -/
theorem openFrame_resident
    (room : Usable (state.regions frames.region) (frames.offsets scope + frameBytes frames layout))
    (aligned : frames.offsets scope % 8 = 0) (short : frameBytes frames layout < 2 ^ 31) :
    Resident layout frames shared scope (openFrame frames shared layout scope state) := by
  have regions := (writeSlots_regions (frames := frames) (shared := shared) (layout := layout)
    (scope := scope) (List.finRange layout.length) state).1
  have fits := room.fits
  have enough := room.enough
  refine ⟨regions ▸ room, aligned, short, fun slot => ?_⟩
  have cells : cellOf frames shared (openFrame frames shared layout scope state) =
      cellOf frames shared state := by
    funext identity
    cases identity <;> simp [cellOf, openFrame, regions]
  have words : wordOf frames shared (openFrame frames shared layout scope state) =
      wordOf frames shared state := by
    funext identity
    simp [wordOf, cells]
  rw [cells, words]
  exact writeSlots_written (by omega) _ state rfl (List.nodup_finRange _) slot (List.mem_finRange slot)

/-- **Opening an activation keeps every resident activation whose frame shares no byte with it.** -/
theorem openFrame_keeps {other : Layout Local Shared} {otherScope : Nat}
    (resident : Resident other frames shared otherScope state)
    (disjoint : frames.offsets scope + frameBytes frames layout ≤ frames.offsets otherScope ∨
      frames.offsets otherScope + frameBytes frames other ≤ frames.offsets scope) :
    Resident other frames shared otherScope (openFrame frames shared layout scope state) := by
  have regions := (writeSlots_regions (frames := frames) (shared := shared) (layout := layout)
    (scope := scope) (List.finRange layout.length) state).1
  refine ⟨regions ▸ resident.room, resident.aligned, resident.short, fun slot => ?_⟩
  have cells : cellOf frames shared (openFrame frames shared layout scope state) =
      cellOf frames shared state := by
    funext identity
    cases identity <;> simp [cellOf, openFrame, regions]
  have words : wordOf frames shared (openFrame frames shared layout scope state) =
      wordOf frames shared state := by
    funext identity
    simp [wordOf, cells]
  rw [cells, words]
  obtain ⟨low, high, _⟩ := private_cell_bounds resident slot.isLt
  rw [openFrame, writeSlots_outside _ state _ (by
    unfold Outside
    simp only [frameStart, frameBytes] at low high disjoint ⊢
    omega)]
  exact resident.slots slot

/-! ## The steps of an opening -/

/-- `ADDR` from a pointer into a region, displaced inside it, forms the displaced address. -/
theorem address_displaced (state : State) (region : Region) (destination pointer : Reg) (displacement : Nat)
    (live : (state.regions region).mode ≠ .absent)
    (valid : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (lower : (state.regions region).base.toNat ≤ (state.registers pointer).toNat)
    (upper : (state.registers pointer).toNat + displacement ≤
      (state.regions region).base.toNat + (state.regions region).length.toNat)
    (small : displacement < 2 ^ 31) :
    execute state (.instruction (.address region destination pointer none 0 (.ofNat 32 displacement))) =
      .continuing (state.write destination (.ofNat 64 ((state.registers pointer).toNat + displacement))) := by
  apply AddressWindow.address_step_some live
  rw [displacement_word displacement small]
  have rangeValid : (AddressWindow.granted (state.regions region)).valid64 = true := by
    change decide (_ ∧ _) = true
    exact decide_eq_true ⟨(state.regions region).base.isLt, by
      simp only [AddressWindow.granted, ByteRange.stop]
      omega⟩
  have pointerSmall := (state.registers pointer).isLt
  apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
  refine ⟨(state.registers pointer).toNat, ?_, ?_⟩
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simp only [AddressAdmitted, rangeValid, true_and]
      simp only [AddressWindow.granted, ByteRange.stop, addressTarget, addressSum, Option.map_none,
        Option.getD_none, Fin.val_zero, pow_zero, mul_one]
      omega
    · simp [addressTarget, addressSum]
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simp only [AddressAdmitted, rangeValid, true_and]
      simp only [AddressWindow.granted, ByteRange.stop, addressTarget, addressSum, pow_zero, mul_one]
      omega
    · simp only [addressTarget, addressSum, zero_mul]
      omega

/-- What the slots' writes leave depends only on the memory and the regions written from. -/
theorem writeSlots_congr (slots : List (Fin layout.length)) {left right : State}
    (regions : left.regions = right.regions) (memory : left.memory = right.memory) :
    (writeSlots frames shared layout scope slots left).memory =
      (writeSlots frames shared layout scope slots right).memory := by
  induction slots generalizing left right with
  | nil => exact memory
  | cons slot rest ih =>
      apply ih
      · exact regions
      · have cells : cellOf frames shared left = cellOf frames shared right := by
          funext identity
          cases identity <;> simp [cellOf, regions]
        have words : wordOf frames shared left = wordOf frames shared right := by
          funext identity
          simp [wordOf, cells]
        simp only [State.store, State.storeBytes, cells, words, memory]

/-- A scope reserved for a new activation differs from every scope of the ledger of live ones. -/
theorem reserved_scope_distinct (occupied : Finset Nat) {size : Nat} (port : Fin size) {live : Nat}
    (member : live ∈ occupied) : live ≠ ContextualActivationScopes.scopeAt occupied port :=
  fun same => ContextualActivationScopes.at_fresh occupied port (same ▸ member)

/-! ## Match sites -/

section MatchSites

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {Head V : Type} [DecidableEq Head] [DecidableEq V]

/-- **At a checked match site, no answer is no solution.** -/
theorem checked_site_none_iff {p : Pattern Head V} (checked : p.inputCheck = true) :
    ∀ σ target, match? p σ target = none ↔ ∀ τ, ¬ layer.Step σ p target τ := by
  intro σ target
  constructor
  · intro answered τ step
    rw [(checked_match_exact checked σ τ target).mpr step] at answered
    cases answered
  · intro absent
    cases found : match? p σ target with
    | none => rfl
    | some τ => exact (absent τ (match_sound found)).elim

end MatchSites

namespace Controls

/-- One sort and one constant. -/
def oneSort : Signature where
  Srt := Unit
  Op := fun _ => Unit
  arity := fun _ => []

def unary : Unit → MetaArity oneSort := fun _ => ([], ())

/-- A row frame with a private slot and a captured slot. -/
def twoSlots : Code unary unary ([] : Ctx oneSort) () :=
  ⟨[.inl (), .inr ()], .op (.inl ()) .nil, []⟩

/-- The private slot opens to distinct identities at distinct scopes; the captured slot opens to
the captured name at both. -/
theorem identities_by_scope :
    identityAt twoSlots.names 5 ⟨0, by decide⟩ ≠ identityAt twoSlots.names 6 ⟨0, by decide⟩ ∧
      identityAt twoSlots.names 5 ⟨1, by decide⟩ = identityAt twoSlots.names 6 ⟨1, by decide⟩ := by
  decide

/-- Scope 5's frame at offset 0 and scope 6's at offset 16 of region 0, `[64, 128)`; the captured
declaration's cell at `112`. -/
def twoFrames : Frames := ⟨0, 0, fun scope => if scope = 6 then 16 else 0⟩

def capturedCell : Unit → Nat := fun _ => 112

def regions : Region → Capability := fun _ => ⟨64, 64, .readWrite⟩

/-- Each private slot holds its own address, each captured slot the address `112`, and the
captured cell holds `42`; `v2` points at scope 5's frame and `v3` at scope 6's. -/
def start (secondOffset : Nat) : State where
  registers := fun register =>
    if register = 2 then 64 else if register = 3 then BitVec.ofNat 64 (64 + secondOffset)
    else if register = 4 then 7 else 0
  regions := regions
  frame := fun _ => 0
  memory := alignedWords fun address =>
    if address = 64 then some 64 else if address = 72 then some 112
    else if address = 64 + secondOffset then some (BitVec.ofNat 64 (64 + secondOffset))
    else if address = 72 + secondOffset then some 112
    else if address = 112 then some 42 else none
  budget := 0
  spent := 0

theorem first_resident : Resident twoSlots.names twoFrames capturedCell 5 (start 16) := by
  refine ⟨⟨rfl, by decide, by decide, by decide⟩, by decide, by decide, fun slot => ?_⟩
  fin_cases slot <;> decide +kernel

theorem second_resident : Resident twoSlots.names twoFrames capturedCell 6 (start 16) := by
  refine ⟨⟨rfl, by decide, by decide, by decide⟩, by decide, by decide, fun slot => ?_⟩
  fin_cases slot <;> decide +kernel

theorem apart : Apart twoSlots.names twoSlots.names twoFrames capturedCell 5 6 (start 16) where
  scopes := by decide
  disjoint := by decide
  outside name _ := by
    cases name
    exact ⟨by unfold Outside; decide, by unfold Outside; decide⟩
  distinct name name' _ _ _ := by cases name; cases name'; rfl
  representable name _ := by cases name; decide

/-- Store `v4` into scope 6's private slot, then read scope 5's private slot into `v5`, its
captured slot into `v6`, and scope 6's captured slot into `v7`. -/
def run : Stmt :=
  .seq (storeSlot (twoFrames.convention 3) twoSlots.names ⟨0, by decide⟩ 4)
    (.seq (ContextualRowAccess.load (twoFrames.convention 2) twoSlots ⟨0, by decide⟩ 5)
      (.seq (ContextualRowAccess.load (twoFrames.convention 2) twoSlots ⟨1, by decide⟩ 6)
        (ContextualRowAccess.load (twoFrames.convention 3) twoSlots ⟨1, by decide⟩ 7)))

def reads : Flow → Option (Word × Word × Word)
  | .continuing state => some (state.registers 5, state.registers 6, state.registers 7)
  | .returned .. => none

/-- **Apart frames.** After the second activation stores `7` into its private slot, the first's
private slot still reads its own address `64`, and the captured slot reads `112` from both. -/
theorem separate_frames : reads (execute (start 16) run) = some (64, 112, 112) := by
  decide +kernel

/-- **Overlapping frames.** With scope 6's frame placed over scope 5's, the same store is read by
the first activation: its private slot reads `7`. -/
theorem overlapping_frames_share_a_slot : reads (execute (start 0) run) = some (7, 112, 112) := by
  decide +kernel

/-- **Opening writes a resident frame**: from memory holding only the captured cell, opening the
layout at scope 6 makes it resident, and scope 5's frame, opened after it, sits beside it. -/
theorem opened_frames_resident :
    Resident twoSlots.names twoFrames capturedCell 6
        (openFrame twoFrames capturedCell twoSlots.names 6
          {start 16 with memory := alignedWords fun address => if address = 112 then some 42 else none}) ∧
      reads (execute (openFrame twoFrames capturedCell twoSlots.names 5
        (openFrame twoFrames capturedCell twoSlots.names 6
          {start 16 with memory := alignedWords fun address => if address = 112 then some 42 else none}))
        run) = some (64, 112, 112) :=
  ⟨openFrame_resident ⟨rfl, by decide, by decide, by decide⟩ (by decide) (by decide), by decide +kernel⟩

section Unchecked

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

/-- A metavariable applied to a repeated variable. -/
def repeated : Pattern Nat Nat := ⟨2, .mvar ⟨0, 2, [.idx 0, .idx 0]⟩⟩

/-- **Without the input check, no answer is not no solution.** The repeated-variable pattern fails
the check; an assignment solves it against the variable `0`, yet the matcher answers none. -/
theorem unchecked_none_is_not_no_answer :
    repeated.inputCheck = false ∧
      repeated.inst (fun name => if name = 0 then some (.idx 0) else none) = some (.idx 0) ∧
      match? repeated (fun _ => none) (.idx 0) = none := by
  decide

end Unchecked

end Controls

end Mettapedia.Machines.TIsa.ContextualActivations
