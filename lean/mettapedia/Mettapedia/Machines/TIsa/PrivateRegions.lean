module

public import Mettapedia.Machines.TIsa.WordExecution

/-!
# Private memory of a prepared t-ISA slice

Replacing the bytes outside the mapped capabilities commutes with execution,
including loop turns, early returns and exhausted dispatch fuel. An access of
any width reads or writes only bytes inside its region.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.PrivateRegions

open SourceSyntax WordExecution

def InRegion (regions : Region → Capability) (key : Nat) : Prop :=
  ∃ region : Region, (regions region).mode ≠ .absent ∧
    (regions region).base.toNat ≤ key ∧
    key < (regions region).base.toNat + (regions region).length.toNat

noncomputable def replace (outside : ByteMemory) (state : State) : State := by
  classical
  exact {state with memory := fun key =>
    if (InRegion state.regions key) then state.memory key else outside key}

theorem reads_inside (outside : ByteMemory) (state : State) (key : Nat)
    (inside : InRegion state.regions key) :
    (replace outside state).memory key = state.memory key := by
  classical
  simp [replace, inside]

theorem reads_outside (outside : ByteMemory) (state : State) (key : Nat)
    (elsewhere : ¬InRegion state.regions key) :
    (replace outside state).memory key = outside key := by
  classical
  simp [replace, elsewhere]

private theorem replace_write (outside : ByteMemory) (state : State) (register : Reg) (word : Word) :
    replace outside (state.write register word) = (replace outside state).write register word := rfl

/-- The bytes a write puts in place do not depend on the memory it writes into. -/
private theorem writeBytes_inside (left right : ByteMemory) (address : Nat) (bytes : List (BitVec 8))
    (key : Nat) (inside : address ≤ key ∧ key < address + bytes.length) :
    writeBytes left address bytes key = writeBytes right address bytes key := by
  induction bytes generalizing left right address with
  | nil => simp at inside; omega
  | cons byte later ih =>
    simp only [writeBytes]
    by_cases first : key = address
    · subst first
      rw [writeBytes_outside _ _ later key (Or.inl (by omega)),
        writeBytes_outside _ _ later key (Or.inl (by omega))]
      simp
    · exact ih _ _ (address + 1) ⟨by omega, by simp only [List.length_cons] at inside; omega⟩

private theorem replace_storeBytes (outside : ByteMemory) (state : State) (address : Nat)
    (bytes : List (BitVec 8)) (inside : ∀ index < bytes.length, InRegion state.regions (address + index)) :
    replace outside (state.storeBytes address bytes) = (replace outside state).storeBytes address bytes := by
  classical
  unfold replace State.storeBytes
  congr 1
  funext key
  by_cases written : address ≤ key ∧ key < address + bytes.length
  · have region : InRegion state.regions key := by
      simpa [show address + (key - address) = key by omega] using inside (key - address) (by omega)
    simp only [region, ↓reduceIte]
    exact writeBytes_inside _ _ address bytes key written
  · have away : key < address ∨ address + bytes.length ≤ key := by omega
    simp only [writeBytes_outside _ _ _ _ away]

private theorem address_inside {state : State} {region : Region} {pointer : Word}
    {displacement : BitVec 32} {width key : Nat}
    (usable : (state.regions region).mode ≠ .absent)
    (located : (state.regions region).access? pointer displacement width = some key) (index : Nat)
    (within : index < width) :
    InRegion state.regions (key + index) := by
  have range := Memory.access?_inside (state.regions region).base
    (state.regions region).length pointer displacement.toInt width key index located within
  exact ⟨region, usable, by simpa [ByteRange.Contains, ByteRange.stop] using range⟩

noncomputable def mapResult (outside : ByteMemory) : Except ExitStatus State → Except ExitStatus State
  | .error status => .error status
  | .ok state => .ok (replace outside state)

private theorem instruction_replace (outside : ByteMemory) (state : State) (code : Instr) :
    instruction (replace outside state) code = mapResult outside (instruction state code) := by
  have registers : (replace outside state).registers = state.registers := rfl
  have regions : (replace outside state).regions = state.regions := rfl
  have frame : (replace outside state).frame = state.frame := rfl
  have frameWord : (replace outside state).frameWord = state.frameWord := rfl
  cases code with
  | loadFrame type destination slot =>
    simp only [instruction, frameWord]
    split
    · rw [mapResult, replace_write]
    · rfl
  | address region dst base index scale displacement =>
    simp only [instruction, regions, registers]
    split
    · rfl
    · split
      · rw [mapResult, replace_write]
      · rfl
  | load type width region dst src displacement =>
    simp only [instruction, regions, registers]
    split
    next _ => rfl
    next available =>
      cases located : (state.regions region).access? (state.registers src) displacement width.bytes with
      | none => rfl
      | some key =>
        have same : (replace outside state).read key width.bytes = state.read key width.bytes :=
          State.read_congr key width.bytes fun index within =>
            reads_inside outside state _ (address_inside available located index within)
        simp only [Option.bind_some, same]
        cases state.read key width.bytes with
        | none => rfl
        | some word =>
          dsimp only
          cases MemoryInstructions.checkedWord type word with
          | none => rfl
          | some value =>
            change Except.ok ((replace outside state).write dst value) =
              Except.ok (replace outside (state.write dst value))
            exact congrArg Except.ok (replace_write outside state dst value).symm
  | store width region base displacement source =>
    simp only [instruction, regions, registers]
    split
    next _ => rfl
    next canWrite =>
      cases located : (state.regions region).access? (state.registers base) displacement width.bytes with
      | none => rfl
      | some key =>
        have writable : (state.regions region).mode = .readWrite := not_not.mp canWrite
        have available : (state.regions region).mode ≠ .absent := by rw [writable]; decide
        change Except.ok ((replace outside state).storeBytes key (unpackBytes width.bytes (state.registers source))) =
          Except.ok (replace outside (state.storeBytes key (unpackBytes width.bytes (state.registers source))))
        exact congrArg Except.ok (replace_storeBytes outside state key _ fun index within =>
          address_inside available located index (by rwa [unpackBytes_length] at within)).symm
  | checked operation dst left right =>
    simp only [instruction, registers]
    split
    · rfl
    · rw [mapResult, replace_write]
  | _ =>
    simp only [instruction, scalarInstruction, registers]
    split
    · rfl
    · split
      · rw [mapResult, replace_write]
      · rfl

noncomputable def mapFlow (outside : ByteMemory) : Flow → Flow
  | .continuing state => .continuing (replace outside state)
  | .returned status payload state => .returned status payload (replace outside state)

private theorem guard_replace (outside : ByteMemory) (state : State) (guard : Option Reg) (next : State → Flow)
    (same : ∀ before, next (replace outside before) = mapFlow outside (next before)) :
    continueLoop (replace outside state) guard next = mapFlow outside (continueLoop state guard next) := by
  cases guard with
  | none => exact same state
  | some reg =>
    have reads : (replace outside state).registers reg = state.registers reg := rfl
    simp only [continueLoop, reads, same]
    split
    · rfl
    · split <;> rfl

private theorem loop_replace (outside : ByteMemory) (body : State → Flow) (index : Reg) (guard : Option Reg)
    (same : ∀ state, body (replace outside state) = mapFlow outside (body state))
    (count : Nat) (state : State) :
    loop body index guard count (replace outside state) = mapFlow outside (loop body index guard count state) := by
  induction count generalizing state with
  | zero => rfl
  | succ remaining ih =>
    simp only [loop]
    apply guard_replace
    intro started
    rw [same]
    cases ran : body started with
    | returned => rfl
    | continuing after =>
      simp only [mapFlow, Structured.Flow.thenContinue]
      apply guard_replace
      intro following
      change loop body index guard remaining ((replace outside following).write index
        (following.registers index + 1)) = _
      rw [← replace_write]
      exact ih _

theorem executes_in_regions (outside : ByteMemory) (state : State) (code : Stmt) :
    execute (replace outside state) code = mapFlow outside (execute state code) := by
  induction code generalizing state with
  | skip | ret => rfl
  | instruction code =>
    simp only [execute, instruction_replace]
    cases instruction state code <;> rfl
  | seq first rest ihFirst ihRest =>
    simp only [execute, ihFirst]
    cases execute state first with
    | continuing reached => exact ihRest reached
    | returned => rfl
  | branch condition yes no ihYes ihNo =>
    have flag : (replace outside state).registers condition = state.registers condition := rfl
    simp only [execute, flag]
    split
    · exact ihYes state
    · split
      · exact ihNo state
      · rfl
  | fund units =>
    have budget : (replace outside state).budget = state.budget := rfl
    have spent : (replace outside state).spent = state.spent := rfl
    simp only [execute, fund, budget, spent]
    split <;> rfl
  | counted index bound cap body ih =>
    have actual : (replace outside state).registers bound = state.registers bound := rfl
    simp only [execute, actual]
    split
    · rfl
    · rw [← replace_write]
      exact loop_replace outside (execute · body) index none ih _ _
  | early index bound guard cap body ih =>
    have actual : (replace outside state).registers bound = state.registers bound := rfl
    simp only [execute, actual]
    split
    · rfl
    · rw [← replace_write]
      exact loop_replace outside (execute · body) index (some guard) ih _ _

private theorem replace_self (state : State) : replace state.memory state = state := by
  classical
  cases state
  simp [replace]

theorem outside_is_untouched (state : State) (code : Stmt) (key : Nat)
    (outside : ¬InRegion (execute state code).after.regions key) :
    (execute state code).after.memory key = state.memory key := by
  have ran := executes_in_regions state.memory state code
  rw [replace_self] at ran
  have same (outcome : Flow) : (mapFlow state.memory outcome).after =
      replace state.memory outcome.after := by cases outcome <;> rfl
  have observes := congrArg Structured.Flow.after ran
  rw [same] at observes
  rw [observes, reads_outside _ _ _ outside]

end Mettapedia.Machines.TIsa.PrivateRegions
