module

public import Mettapedia.Machines.TIsa.WordStatementEdges
public import Mettapedia.Machines.TIsa.StatementDeterminism

/-!
# Every chain of firings of a compiled t-ISA statement follows its run

The word machine's instruction edges (`WordStatementEdges.instructionEdges`) are determinate
(`determinate`): each starts at its instruction's point with activation 0, and at every
configuration any two of them that fire finish at one configuration.

* An instruction's success edge and its failure edges test exclusive conditions on the same cells:
  a frame word checked at its type or not; an address formed or not; an access inside its region
  of the right mode or not; a loaded number of its type or not; CHECKED overflowing or not; a scalar
  result or none.
* The success edges of LOAD and STORE, one per address, are exclusive: the access check gives one
  address from the capability and pointer words. So are the value failures of LOAD.
* Every edge's guard determines the words it writes: the loaded value, the stored bytes, the formed
  address, the checked word, the scalar result, or the outcome and payload of a failure.

**The theorem** (`execute_follows_chain`), the converse of `WordStatementEdges.execute_is_chain`: on
the window of a statement's cells, with the entry not a numbered point, its numbers below `2^64`,
and neither the exit nor the halt a point where an edge starts, the run's end is reachable from the
entry, no edge fires there, every chain of firings from the entry continues to it, and a chain from
the entry that can fire no further ends there. Every maximal chain from the entry is the run.

**Controls.** `Controls.summing_follows`: the summing program of `WordStatementEdges.Controls`,
compiled with entry 1, exit 2 and halt 0, its points numbered 3 to 10: every chain of its firings
from the entry continues to the halt with outcome `completed` and payload 7, where no edge fires.
`Controls.unseparated_not_deterministic` (negative): `SKIP; SKIP` compiled from an entry that is also
its first numbered point has two jumps starting at that point, to different points, so its edges are
not deterministic; separation is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.WordStatementEdges

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges

/-! ## Facts of firing edges -/

section Fires

variable {point next : Word} {c after : Location (Slot WordCell) → Word}

/-- The word of a recipe cell in a configuration. -/
abbrev dataWord (c : Location (Slot WordCell) → Word) (key : WordRecipes.Key) : Word :=
  c (.inr (.cell (.data key)))

theorem lift_guard_eq (recipe : Recipe WordRecipes.Key) (f g : Slot WordCell → Word) :
    (lift recipe).guard ((lift recipe).inputs.map f) ((lift recipe).outputs.map g) =
      recipe.guard (recipe.inputs.map fun key => f (.cell (.data key)))
        (recipe.outputs.map fun key => g (.cell (.data key))) := by
  simp only [lift, List.map_map]
  rfl

theorem lift_functional {recipe : Recipe WordRecipes.Key} (functional : Functional recipe) :
    Functional (lift recipe) := by
  intro before after after' one two
  rw [lift_guard_eq] at one two
  have same := functional _ _ _ one two
  simp only [lift, List.map_map]
  exact same

/-- A firing lifted edge: its recipe's guard on the configuration's recipe cells. -/
theorem lifted_fires {recipe : Recipe WordRecipes.Key}
    (fired : (edge point next (lift recipe)).recipe.guard ((edge point next (lift recipe)).recipe.inputs.map c)
      ((edge point next (lift recipe)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧
      recipe.guard (recipe.inputs.map (dataWord c)) (recipe.outputs.map (dataWord after)) = true := by
  obtain ⟨atPoint, guarded⟩ := edge_fires fired
  rw [lift_guard_eq] at guarded
  exact ⟨atPoint, guarded⟩

theorem load_functional (ty : TypeTag) (width : Width) (region : ℕ) (destination pointer : Reg)
    (displacement : ℤ) (address : ℕ) :
    Functional (MemoryInstructions.loadRecipe ty width region destination pointer displacement address) := by
  intro before after after' one two
  rw [MemoryInstructions.load_guard_iff] at one two
  simp only [MemoryInstructions.loadRecipe, List.map_cons, List.map_nil]
  rw [Option.some.inj (one.2.2.symm.trans two.2.2)]

theorem store_functional (width : Width) (region : ℕ) (pointer source : Reg) (displacement : ℤ) (address : ℕ) :
    Functional (MemoryInstructions.storeRecipe width region pointer source displacement address) := by
  intro before after after' one two
  rw [MemoryInstructions.store_guard_iff] at one two
  have outputs : (MemoryInstructions.storeRecipe width region pointer source displacement address).outputs =
      Memory.byteKeys address width.bytes := by
    simp [MemoryInstructions.storeRecipe, MemoryInstructions.storeSpec, Memory.Store.recipe,
      MemoryInstructions.memoryWidth_bytes]
  rw [outputs, one.2.2, two.2.2]

theorem address_functional (region : ℕ) (destination pointer : Reg) (index : Option Reg) (scale : Fin 4)
    (displacement : BitVec 32) :
    Functional (MemoryInstructions.addressRecipe region destination pointer index scale displacement) := by
  intro before after after' one two
  rw [MemoryInstructions.address_guard_iff] at one two
  simp only [MemoryInstructions.addressRecipe, List.map_cons, List.map_nil]
  rw [Option.some.inj (one.2.symm.trans two.2)]

theorem frame_functional (ty : TypeTag) (destination : Reg) (slot : Fin 24) :
    Functional (frameRecipe ty destination slot) := by
  intro before after after' one two
  simp only [frameRecipe, List.map_cons, List.map_nil, beq_iff_eq] at one two ⊢
  rw [Option.some.inj (one.symm.trans two)]

theorem checked_functional (operation : Checked) (destination left right : Reg) :
    Functional (checkedRecipe operation destination left right) := by
  intro before after after' one two
  simp only [checkedRecipe, List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq] at one two ⊢
  rw [one.2, two.2]

theorem scalar_functional (code : Instr) (destination : Reg) : Functional (scalarRecipe code destination) := by
  intro before after after' one two
  simp only [scalarRecipe, ScalarInstructions.recipe, List.map_cons, List.map_nil, beq_iff_eq] at one two ⊢
  rw [Option.some.inj (one.symm.trans two)]

/-- The capability words and the pointer word an access reads. -/
theorem accessReads_words (region : Region) (pointer : Reg) :
    (accessReads region pointer).map (fun key => c (.inr key)) =
      [dataWord c (.capabilityBase region.val), dataWord c (.capabilityLength region.val),
        dataWord c (.capabilityMode region.val), dataWord c (.register pointer)] := by
  simp [accessReads, Memory.capabilityKeys]

/-- The capability words, the pointer word and the bytes a value failure reads. -/
theorem valueReads_words (region : Region) (pointer : Reg) (address width : ℕ) :
    (valueReads region pointer address width).map (fun key => c (.inr key)) =
      dataWord c (.capabilityBase region.val) :: dataWord c (.capabilityLength region.val) ::
        dataWord c (.capabilityMode region.val) :: dataWord c (.register pointer) ::
          (Memory.byteKeys address width).map (dataWord c) := by
  simp [valueReads, Memory.capabilityKeys, Function.comp_def]

/-- The capability words, the pointer word and the index word ADDR reads. -/
theorem addressReads_words (region : Region) (pointer : Reg) (index : Option Reg) :
    (addressReads region pointer index).map (fun key => c (.inr key)) =
      dataWord c (.capabilityBase region.val) :: dataWord c (.capabilityLength region.val) ::
        dataWord c (.capabilityMode region.val) :: dataWord c (.register pointer) ::
          index.toList.map (fun register => dataWord c (.register register)) := by
  cases index <;> simp [addressReads, Memory.capabilityKeys]

end Fires

/-! ## Each instruction's edges are deterministic -/

section Instructions

variable (halt : Word)

/-- The words of a configuration's access check. -/
abbrev accessOf (c : Location (Slot WordCell) → Word) (region : Region) (pointer : Reg)
    (displacement : BitVec 32) (width : Width) : Option ℕ :=
  Memory.access? (dataWord c (.capabilityBase region.val)) (dataWord c (.capabilityLength region.val))
    (dataWord c (.register pointer)) displacement.toInt width.bytes

theorem frame_deterministic (ty : TypeTag) (destination : Reg) (slot : Fin 24) (point next : Word) :
    Deterministic (instructionEdges halt (.loadFrame ty destination slot) point next) := by
  intro c first second one two
  simp only [instructionEdges] at one two
  have exclusive : ∀ {after after'},
      (edge point next (frameRecipe ty destination slot)).recipe.guard
        ((edge point next (frameRecipe ty destination slot)).recipe.inputs.map c)
        ((edge point next (frameRecipe ty destination slot)).recipe.outputs.map after) = true →
      (edge point halt (failing [.cell (frameCell slot)]
        (fun words => words.all fun word => (MemoryInstructions.checkedWord ty word).isNone) .invalidInput)).recipe.guard
        ((edge point halt (failing [.cell (frameCell slot)]
          (fun words => words.all fun word => (MemoryInstructions.checkedWord ty word).isNone) .invalidInput)).recipe.inputs.map c)
        ((edge point halt (failing [.cell (frameCell slot)]
          (fun words => words.all fun word => (MemoryInstructions.checkedWord ty word).isNone) .invalidInput)).recipe.outputs.map
            after') = true → False := by
    intro after after' fire fire'
    have checked := (edge_fires fire).2
    have unchecked := (halting_fires fire').2
    simp only [frameRecipe, List.map_cons, List.map_nil, beq_iff_eq] at checked
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, checked,
      Option.isNone_some, Bool.false_eq_true] at unchecked
  rcases one with rfl | rfl <;> rcases two with rfl | rfl
  · exact agree_self (frame_functional ty destination slot) c
  · exact agree_of_exclusive fun after after' fire fire' => exclusive fire fire'
  · exact agree_of_exclusive fun after after' fire fire' => exclusive fire' fire
  · exact agree_self (halting_functional _ _ _ _) c

theorem checked_deterministic (operation : Checked) (destination left right : Reg) (point next : Word) :
    Deterministic (instructionEdges halt (.checked operation destination left right) point next) := by
  intro c first second one two
  simp only [instructionEdges] at one two
  have exclusive : ∀ {after after'},
      (edge point next (checkedRecipe operation destination left right)).recipe.guard
        ((edge point next (checkedRecipe operation destination left right)).recipe.inputs.map c)
        ((edge point next (checkedRecipe operation destination left right)).recipe.outputs.map after) = true →
      (edge point halt (failing [registerSlot left, registerSlot right] (checkedFails operation) .overflow)).recipe.guard
        ((edge point halt (failing [registerSlot left, registerSlot right] (checkedFails operation)
          .overflow)).recipe.inputs.map c)
        ((edge point halt (failing [registerSlot left, registerSlot right] (checkedFails operation)
          .overflow)).recipe.outputs.map after') = true → False := by
    intro after after' fire fire'
    have fits := (edge_fires fire).2
    have overflows := (halting_fires fire').2
    simp only [checkedRecipe, List.map_cons, List.map_nil, Bool.and_eq_true, Bool.not_eq_true'] at fits
    simp only [List.map_cons, List.map_nil, checkedFails, fits.1, Bool.false_eq_true] at overflows
  rcases one with rfl | rfl <;> rcases two with rfl | rfl
  · exact agree_self (checked_functional operation destination left right) c
  · exact agree_of_exclusive fun after after' fire fire' => exclusive fire fire'
  · exact agree_of_exclusive fun after after' fire fire' => exclusive fire' fire
  · exact agree_self (halting_functional _ _ _ _) c

theorem scalar_deterministic (code : Instr) (point next : Word) :
    Deterministic (scalarEdges halt code point next) := by
  intro c first second one two
  unfold scalarEdges at one two
  split at one
  · rename_i destination found
    rw [found] at two
    have exclusive : ∀ {after after'},
        (edge point next (scalarRecipe code destination)).recipe.guard
          ((edge point next (scalarRecipe code destination)).recipe.inputs.map c)
          ((edge point next (scalarRecipe code destination)).recipe.outputs.map after) = true →
        (edge point halt (failing (code.reads.map registerSlot)
          (fun words => (ScalarInstructions.evaluate code words).isNone) .invalidInput)).recipe.guard
          ((edge point halt (failing (code.reads.map registerSlot)
            (fun words => (ScalarInstructions.evaluate code words).isNone) .invalidInput)).recipe.inputs.map c)
          ((edge point halt (failing (code.reads.map registerSlot)
            (fun words => (ScalarInstructions.evaluate code words).isNone) .invalidInput)).recipe.outputs.map
              after') = true → False := by
      intro after after' fire fire'
      have computed := (edge_fires fire).2
      have none := (halting_fires fire').2
      simp only [scalarRecipe, ScalarInstructions.recipe, List.map_cons, List.map_nil, beq_iff_eq] at computed
      rw [computed] at none
      exact absurd none (by simp)
    rcases one with rfl | rfl <;> rcases two with rfl | rfl
    · exact agree_self (scalar_functional code destination) c
    · exact agree_of_exclusive fun after after' fire fire' => exclusive fire fire'
    · exact agree_of_exclusive fun after after' fire fire' => exclusive fire' fire
    · exact agree_self (halting_functional _ _ _ _) c
  · rename_i found
    rw [found] at two
    rw [one, two]
    exact agree_self (halting_functional _ _ _ _) c

theorem address_deterministic (region : Region) (destination pointer : Reg) (index : Option Reg) (scale : Fin 4)
    (displacement : BitVec 32) (point next : Word) :
    Deterministic (instructionEdges halt (.address region destination pointer index scale displacement) point next) := by
  intro c first second one two
  simp only [instructionEdges] at one two
  have exclusive : ∀ {after after'},
      (edge point next (lift (MemoryInstructions.addressRecipe region.val destination pointer index scale
        displacement))).recipe.guard
        ((edge point next (lift (MemoryInstructions.addressRecipe region.val destination pointer index scale
          displacement))).recipe.inputs.map c)
        ((edge point next (lift (MemoryInstructions.addressRecipe region.val destination pointer index scale
          displacement))).recipe.outputs.map after) = true →
      (edge point halt (failing (addressReads region pointer index) (addressFails index scale displacement)
        .invalidInput)).recipe.guard
        ((edge point halt (failing (addressReads region pointer index) (addressFails index scale displacement)
          .invalidInput)).recipe.inputs.map c)
        ((edge point halt (failing (addressReads region pointer index) (addressFails index scale displacement)
          .invalidInput)).recipe.outputs.map after') = true → False := by
    intro after after' fire fire'
    have formed := (MemoryInstructions.address_guard_iff _ _ _ _ _ _ _ _).mp (lifted_fires fire).2
    have fails := (halting_fires fire').2
    rw [addressReads_words] at fails
    obtain ⟨readable, value⟩ := formed
    cases index <;>
      rcases readable with mode | mode <;>
      simp_all [addressFails, MemoryInstructions.indexValue?]
  rcases one with rfl | rfl <;> rcases two with rfl | rfl
  · exact agree_self (lift_functional (address_functional _ _ _ _ _ _)) c
  · exact agree_of_exclusive fun after after' fire fire' => exclusive fire fire'
  · exact agree_of_exclusive fun after after' fire fire' => exclusive fire' fire
  · exact agree_self (halting_functional _ _ _ _) c

theorem store_deterministic (width : Width) (region : Region) (pointer : Reg) (displacement : BitVec 32) (value : Reg)
    (point next : Word) :
    Deterministic (instructionEdges halt (.store width region pointer displacement value) point next) := by
  intro c first second one two
  simp only [instructionEdges] at one two
  -- a firing STORE edge at an address: the region writable and the access at that address
  have stores : ∀ {address after},
      (edge point next (lift (MemoryInstructions.storeRecipe width region.val pointer value displacement.toInt
        address))).recipe.guard
        ((edge point next (lift (MemoryInstructions.storeRecipe width region.val pointer value displacement.toInt
          address))).recipe.inputs.map c)
        ((edge point next (lift (MemoryInstructions.storeRecipe width region.val pointer value displacement.toInt
          address))).recipe.outputs.map after) = true →
      dataWord c (.capabilityMode region.val) = 2 ∧ accessOf c region pointer displacement width = some address := by
    intro address after fire
    have stored := (MemoryInstructions.store_guard_iff _ _ _ _ _ _ _ _).mp (lifted_fires fire).2
    exact ⟨stored.1, stored.2.1⟩
  have refused : ∀ {after},
      (edge point halt (failing (accessReads region pointer) (boundsFails true width displacement)
        .invalidInput)).recipe.guard
        ((edge point halt (failing (accessReads region pointer) (boundsFails true width displacement)
          .invalidInput)).recipe.inputs.map c)
        ((edge point halt (failing (accessReads region pointer) (boundsFails true width displacement)
          .invalidInput)).recipe.outputs.map after) = true →
      dataWord c (.capabilityMode region.val) ≠ 2 ∨ accessOf c region pointer displacement width = none := by
    intro after fire
    have fails := (halting_fires fire).2
    rw [accessReads_words] at fails
    simp only [boundsFails, ↓reduceIte, Bool.or_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at fails
    exact fails
  rcases one with ⟨a, _, rfl⟩ | rfl <;> rcases two with ⟨b, _, rfl⟩ | rfl
  · by_cases same : a = b
    · subst same
      exact agree_self (lift_functional (store_functional _ _ _ _ _ _)) c
    · refine agree_of_exclusive fun after after' fire fire' => same ?_
      exact Option.some.inj ((stores fire).2.symm.trans (stores fire').2)
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    rcases refused fire' with mode | none
    · exact mode (stores fire).1
    · rw [(stores fire).2] at none
      cases none
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    rcases refused fire with mode | none
    · exact mode (stores fire').1
    · rw [(stores fire').2] at none
      cases none
  · exact agree_self (halting_functional _ _ _ _) c

theorem load_deterministic (ty : TypeTag) (width : Width) (region : Region) (destination pointer : Reg)
    (displacement : BitVec 32) (point next : Word) :
    Deterministic (instructionEdges halt (.load ty width region destination pointer displacement) point next) := by
  intro c first second one two
  simp only [instructionEdges] at one two
  -- a firing LOAD edge at an address: the region readable, the access there, the number loaded
  have loads : ∀ {address after},
      (edge point next (lift (MemoryInstructions.loadRecipe ty width region.val destination pointer
        displacement.toInt address))).recipe.guard
        ((edge point next (lift (MemoryInstructions.loadRecipe ty width region.val destination pointer
          displacement.toInt address))).recipe.inputs.map c)
        ((edge point next (lift (MemoryInstructions.loadRecipe ty width region.val destination pointer
          displacement.toInt address))).recipe.outputs.map after) = true →
      (dataWord c (.capabilityMode region.val) = 1 ∨ dataWord c (.capabilityMode region.val) = 2) ∧
        accessOf c region pointer displacement width = some address ∧
        (MemoryInstructions.loadValue ty ((Memory.byteKeys address width.bytes).map (dataWord c))).isSome := by
    intro address after fire
    have loaded := (MemoryInstructions.load_guard_iff _ _ _ _ _ _ _ _ _).mp (lifted_fires fire).2
    refine ⟨loaded.1, loaded.2.1, ?_⟩
    rw [loaded.2.2]
    rfl
  -- the bounds failure: the region not readable or the access outside it
  have refused : ∀ {after},
      (edge point halt (failing (accessReads region pointer) (boundsFails false width displacement)
        .invalidInput)).recipe.guard
        ((edge point halt (failing (accessReads region pointer) (boundsFails false width displacement)
          .invalidInput)).recipe.inputs.map c)
        ((edge point halt (failing (accessReads region pointer) (boundsFails false width displacement)
          .invalidInput)).recipe.outputs.map after) = true →
      ¬ (dataWord c (.capabilityMode region.val) = 1 ∨ dataWord c (.capabilityMode region.val) = 2) ∨
        accessOf c region pointer displacement width = none := by
    intro after fire
    have fails := (halting_fires fire).2
    rw [accessReads_words] at fails
    simp only [boundsFails, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, Option.isNone_iff_eq_none] at fails
    rcases fails with ⟨one, two⟩ | none
    · exact .inl fun readable => readable.elim one two
    · exact .inr none
  -- a value failure at an address: the region readable, the access there, no number loaded
  have unloaded : ∀ {address after},
      (edge point halt (failing (valueReads region pointer address width.bytes)
        (valueFails ty width displacement address) .invalidInput)).recipe.guard
        ((edge point halt (failing (valueReads region pointer address width.bytes)
          (valueFails ty width displacement address) .invalidInput)).recipe.inputs.map c)
        ((edge point halt (failing (valueReads region pointer address width.bytes)
          (valueFails ty width displacement address) .invalidInput)).recipe.outputs.map after) = true →
      accessOf c region pointer displacement width = some address ∧
        MemoryInstructions.loadValue ty ((Memory.byteKeys address width.bytes).map (dataWord c)) = none := by
    intro address after fire
    have fails := (halting_fires fire).2
    rw [valueReads_words] at fails
    simp only [valueFails, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at fails
    exact ⟨fails.1.2, fails.2⟩
  rcases one with ⟨a, _, rfl⟩ | rfl | ⟨a, _, rfl⟩ <;> rcases two with ⟨b, _, rfl⟩ | rfl | ⟨b, _, rfl⟩
  · by_cases same : a = b
    · subst same
      exact agree_self (lift_functional (load_functional _ _ _ _ _ _ _)) c
    · refine agree_of_exclusive fun after after' fire fire' => same ?_
      exact Option.some.inj ((loads fire).2.1.symm.trans (loads fire').2.1)
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    rcases refused fire' with mode | none
    · exact mode (loads fire).1
    · rw [(loads fire).2.1] at none
      cases none
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    have same := Option.some.inj ((loads fire).2.1.symm.trans (unloaded fire').1)
    subst same
    have some := (loads fire).2.2
    rw [(unloaded fire').2] at some
    cases some
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    rcases refused fire with mode | none
    · exact mode (loads fire').1
    · rw [(loads fire').2.1] at none
      cases none
  · exact agree_self (halting_functional _ _ _ _) c
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    rcases refused fire with mode | none
    · have readable := (halting_fires fire').2
      rw [valueReads_words] at readable
      simp only [valueFails, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at readable
      exact mode readable.1.1
    · rw [(unloaded fire').1] at none
      cases none
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    have same := Option.some.inj ((unloaded fire).1.symm.trans (loads fire').2.1)
    subst same
    have some := (loads fire').2.2
    rw [(unloaded fire).2] at some
    cases some
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    rcases refused fire' with mode | none
    · have readable := (halting_fires fire).2
      rw [valueReads_words] at readable
      simp only [valueFails, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at readable
      exact mode readable.1.1
    · rw [(unloaded fire).1] at none
      cases none
  · by_cases same : a = b
    · subst same
      exact agree_self (halting_functional _ _ _ _) c
    · refine agree_of_exclusive fun after after' fire fire' => same ?_
      exact Option.some.inj ((unloaded fire).1.symm.trans (unloaded fire').1)

/-- **The word machine's instruction edges are determinate.** -/
theorem determinate : Determinate (layout halt) where
  starts code point next e member := by
    change instructionEdges halt code point next e at member
    unfold instructionEdges at member
    split at member
    · rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rcases member with ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · rcases member with ⟨_, _, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
    · rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · unfold scalarEdges at member
      split at member
      · rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · subst member
        exact ⟨rfl, rfl⟩
  deterministic code point next := by
    change Deterministic (instructionEdges halt code point next)
    cases code with
    | loadFrame ty destination slot => exact frame_deterministic halt ty destination slot point next
    | address region destination pointer index scale displacement =>
        exact address_deterministic halt region destination pointer index scale displacement point next
    | load ty width region destination pointer displacement =>
        exact load_deterministic halt ty width region destination pointer displacement point next
    | store width region pointer displacement value =>
        exact store_deterministic halt width region pointer displacement value point next
    | checked operation destination left right =>
        exact checked_deterministic halt operation destination left right point next
    | _ =>
        intro c first second one two
        simp only [instructionEdges] at one two
        exact scalar_deterministic halt _ point next c first second one two

end Instructions

/-! ## Every chain follows the run -/

/-- **Every chain of firings of a compiled t-ISA statement from its entry follows its run**, on the
window of the statement's cells. With the entry not a numbered point, the numbers below `2^64`, and
neither the exit nor the halt a point where an edge starts: the run's end, the exit with the final
state's cells or the halt with the final state's cells, the run's status as outcome and its payload,
is reached from the entry; no edge fires there; every chain of firings from the entry continues to
it; and a chain from the entry that can fire no further ends exactly there. -/
theorem execute_follows_chain (halt : Word) (statement : Stmt) (entry exit : Word) (next : ℕ) (state : State)
    (remaining : ℕ → Word) (outcome payload : Word)
    (separated : Separated entry next (compile (layout halt) statement entry exit next).2)
    (exitFree : ¬ Starts entry next (compile (layout halt) statement entry exit next).2 exit)
    (haltFree : ¬ Starts entry next (compile (layout halt) statement entry exit next).2 halt) :
    ∃ final : Location (Slot WordCell) → Word,
      Chain (compile (layout halt) statement entry exit next).1
        (window (compile (layout halt) statement entry exit next).2)
        (config entry (cells state) remaining outcome payload) final ∧
      (∀ W, ¬ (system (compile (layout halt) statement entry exit next).1).theory.rewrites
        (encode (window (compile (layout halt) statement entry exit next).2) final) W) ∧
      (∀ X, Relation.ReflTransGen (system (compile (layout halt) statement entry exit next).1).theory.rewrites
          (encode (window (compile (layout halt) statement entry exit next).2)
            (config entry (cells state) remaining outcome payload)) X →
        Relation.ReflTransGen (system (compile (layout halt) statement entry exit next).1).theory.rewrites X
          (encode (window (compile (layout halt) statement entry exit next).2) final)) ∧
      (∀ X, Relation.ReflTransGen (system (compile (layout halt) statement entry exit next).1).theory.rewrites
          (encode (window (compile (layout halt) statement entry exit next).2)
            (config entry (cells state) remaining outcome payload)) X →
        (∀ W, ¬ (system (compile (layout halt) statement entry exit next).1).theory.rewrites X W) →
        X = encode (window (compile (layout halt) statement entry exit next).2) final) ∧
      (∀ after, execute state statement = .continuing after →
        ∃ remaining' outcome' payload', final = config exit (cells after) remaining' outcome' payload') ∧
      (∀ status result after, execute state statement = .returned status result after →
        ∃ remaining', final = config halt (cells after) remaining' status.word result) :=
  chain_follows_run instruction (realizes halt _) (determinate halt) statement entry exit next state remaining
    outcome payload (inside_window halt statement entry exit next _ le_rfl) separated exitFree haltFree

namespace Controls

open WordStatementEdges.Controls (start summing summing_returns)

/-- The summing program's points: compiled from entry 1 with exit 2, its points are numbered 3 to 10. -/
theorem summing_points : (compile (layout 0) summing 1 2 3).2 = 11 := rfl

theorem summing_separated : Separated 1 3 (compile (layout 0) summing 1 2 3).2 := by
  rw [summing_points]
  refine ⟨by decide, fun n low high => ?_⟩
  exact pointAt_ne (n := n) (m := 1) (by omega) (by decide) (by omega)

theorem summing_free (point : ℕ) (below : point < 3) (other : point ≠ 1) :
    ¬ Starts 1 3 (compile (layout 0) summing 1 2 3).2 (pointAt point) := by
  rw [summing_points]
  rintro (same | ⟨n, low, high, same⟩)
  · exact pointAt_ne (n := point) (m := 1) (by omega) (by decide) other same
  · exact pointAt_ne (n := point) (m := n) (by omega) (by omega) (by omega) same

/-- **Every chain of the summing program's firings from its entry ends at the run's end.** The
program's edges are deterministic, so every chain of firings from the entry continues to the halt
point 0 with the final cells, outcome `completed` and payload `7`, where no edge fires; a chain from
the entry that can fire no further ends exactly there. -/
theorem summing_follows : ∃ after remaining,
    execute start summing = .returned .completed 7 after ∧
    (∀ W, ¬ (StatementEdges.system (compile (layout 0) summing 1 2 3).1).theory.rewrites
      (encode (window (compile (layout 0) summing 1 2 3).2)
        (config 0 (cells after) remaining ExitStatus.completed.word 7)) W) ∧
    ∀ X, Relation.ReflTransGen (StatementEdges.system (compile (layout 0) summing 1 2 3).1).theory.rewrites
        (encode (window (compile (layout 0) summing 1 2 3).2) (config 1 (cells start) (fun _ => 0) 0 0)) X →
      Relation.ReflTransGen (StatementEdges.system (compile (layout 0) summing 1 2 3).1).theory.rewrites X
        (encode (window (compile (layout 0) summing 1 2 3).2)
          (config 0 (cells after) remaining ExitStatus.completed.word 7)) := by
  obtain ⟨final, _, terminal, prefixes, _, _, returns⟩ := execute_follows_chain 0 summing 1 2 3 start
    (fun _ => 0) 0 0 summing_separated (summing_free 2 (by decide) (by decide))
    (summing_free 0 (by decide) (by decide))
  have returned := summing_returns
  cases ran : execute start summing with
  | continuing after =>
      rw [ran] at returned
      cases returned
  | returned status payload after =>
      rw [ran] at returned
      simp only [Option.some.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, rfl⟩ := returned
      obtain ⟨remaining, rfl⟩ := returns _ _ _ ran
      exact ⟨after, remaining, rfl, terminal, prefixes⟩

/-- `SKIP; SKIP` compiled from the entry 3 with its points numbered from 3: the entry is a numbered
point. -/
def unseparated : Stmt := .seq .skip .skip

/-- **Without separation the compiled edges are not deterministic.** Compiled from the entry 3
with its points numbered from 3, both jumps of `SKIP; SKIP` start at 3, one to 3 and one to the exit
2: from a configuration at 3 they finish at different points. -/
theorem unseparated_not_deterministic :
    ¬ Separated 3 3 (compile (layout 0) unseparated 3 2 3).2 ∧
      ¬ Deterministic (compile (layout 0) unseparated 3 2 3).1 := by
  refine ⟨fun separated => separated.2 3 le_rfl (by decide) rfl, fun deterministic => ?_⟩
  let c : Location (Slot WordCell) → Word := fun _ => 3
  have first : (compile (layout 0) unseparated 3 2 3).1 (edge 3 3 jump) := .inl rfl
  have second : (compile (layout 0) unseparated 3 2 3).1 (edge 3 2 jump) := .inr rfl
  have agree := deterministic c _ _ first second (fun _ => 3) (fun _ => 2) (by decide) (by decide)
  have token := congrFun agree (.inl 0)
  simp [overwrite, Edge.recipe, Recipe.writes, edge] at token

end Controls

end Mettapedia.Machines.TIsa.WordStatementEdges
