module

public import Mettapedia.Machines.CellHeapUndoCompaction
public import Mettapedia.Machines.CellHeapCollectedExecution

/-!
# Report traces through repeated cell-heap collection

This is a realization for finite nested schedules. Ordinary instructions use
the generational write barrier. Checkpoints
rename live addresses in the current environment and in saved choices, but
do not consume a logical report tick. A held packet uses its own address
space, independent of subsequent allocation, rollback, and packing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapScheduledExecution

open OrderedCellHeap CellHeapTrail CellHeapReachability CellHeapCollection CellHeapPacking
open CellHeapEnvironment CellHeapEnvSteps CellHeapControlState CellHeapHeldAnswers
open FiniteBindingEnvironment (EnvironmentMachine FiniteEnv Report)
open CellHeapReportedExecution (Command Trace heapStep mapStep StepRelated)
open CellHeapCollectionSchedule (Limits State Within perform atCheckpoint restoredGeneration)
open CellHeapHeadroom (heldCells)
open CellHeapUndoCompaction (compactUndo compact_undo_preserves_matches)
open Mettapedia.GSLT.Contracts

variable {Label : Type}

/-- A successful edit selects the actual allocation, write, or compression
instruction. In the equal-representative case compression of the free cell
does nothing. Failed preconditions do not issue any instruction. -/
def lowerEdit (machine : Machine (TermNode Label)) : Edit (TermNode Label) → Option (LocalAction (TermNode Label))
  | .allocate => some .allocate
  | .assign slot value => if heapFree machine.heap slot then some (.write slot (.value value)) else none
  | .identify left right =>
    if heapFree machine.heap left && heapFree machine.heap right then
      if left < right then some (.write right (.alias left))
      else if right < left then some (.write left (.alias right))
      else some (.compress left)
    else none
  | .compress slot => some (.compress slot)

theorem lower_edit_exact (machine : Machine (TermNode Label)) (edit : Edit (TermNode Label)) :
    (lowerEdit machine edit).map machine.perform = edit.onHeap machine := by
  cases edit with
  | allocate => rfl
  | assign slot value =>
    by_cases free : heapFree machine.heap slot = true <;>
      simp [lowerEdit, Edit.onHeap, free, Machine.perform]
  | identify left right =>
    by_cases free : (heapFree machine.heap left && heapFree machine.heap right) = true
    · have stored := (heapFree_iff _ _).mp (Bool.and_eq_true_iff.mp free).1
      by_cases smaller : left < right
      · simp [lowerEdit, Edit.onHeap, free, smaller, Machine.perform, linkRepresentatives]
      · by_cases bigger : right < left <;>
          simp [lowerEdit, Edit.onHeap, free, smaller, bigger, Machine.perform, Machine.compress,
            stored, linkRepresentatives]
    · simp [lowerEdit, Edit.onHeap, free]
  | compress slot => rfl

abbrev Packet (Label : Type) := List (Report (TermNode Label))
abbrev Frame (Label : Type) := Option (Packet Label)

def holderRead (holder : Holder Label) : Packet Label :=
  holder.published.map (observe holder.heap)

private theorem deref_of_same_reads {left right : Heap (TermNode Label)}
    (equal : ∀ slot, left.read slot = right.read slot) (fuel slot : Nat) :
    derefFuel left fuel slot = derefFuel right fuel slot := by
  induction fuel generalizing slot with
  | zero => rfl
  | succ fuel ih =>
    simp only [derefFuel, equal]
    cases read : right.read slot with
    | none => rfl
    | some cell => cases cell <;> simp [ih]

private theorem observe_freeze (heap : Heap (TermNode Label)) (slots : List Nat) (slot : Nat) :
    observe (freeze heap slots).heap slot = observe heap slot := by
  have width : (freeze heap slots).heap.top = heap.top := by simp [freeze, Holder.heap]
  unfold observe
  rw [width, deref_of_same_reads (freeze_exact heap slots)]
  congr 1
  funext reached
  simp only [terminal, freeze_exact]

noncomputable def mapPacket (env : FiniteEnv (TermNode Label)) (slots : List Nat) (retained : Finset Nat) : Packet Label :=
  let packed := CellHeapEnvironmentPacking.restrict env retained TermNode.relocate (rank retained)
  slots.map fun slot => packed[rank retained slot]?

/-- Detachment copies the answer's reachable support. The packet readback
does not inspect any other cell in the producing branch. -/
theorem detached_packet_exact {heap : Heap (TermNode Label)} {env : FiniteEnv (TermNode Label)}
    (related : HeapMatches heap env) (slots : List Nat) (live : ReferencesLive heap) :
    holderRead (detach heap slots) = mapPacket env slots (Mode.major.retained (answerSource heap) (answerRoots slots)) := by
  have barrier : (answerSource heap).valid TermNode.children := fun source _ _ old => (Nat.not_lt_zero source old).elim
  have preserved := CellHeapEnvironmentPacking.collection_refines_live_map .major (answerSource heap)
    (answerRoots slots) env related barrier live
  let packed := collect .major (answerSource heap) (answerRoots slots)
  change (slots.map (rank packed.retained)).map (observe (freeze packed.state.machine.heap packed.roots.held).heap) =
    mapPacket env slots packed.retained
  simp only [mapPacket, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro slot _
  rw [observe_freeze]
  exact observe_eq_lookup preserved.1 preserved.2 _

structure Reference (Label : Type) where
  env : EnvironmentMachine (TermNode Label)
  holders : List (Packet Label)

def Agrees (state : State Label) (reference : Reference Label) : Prop :=
  Matches state.generation.machine reference.env ∧ state.holders.map holderRead = reference.holders

inductive Instruction (Label : Type) where
  | ordinary (command : Command (TermNode Label))
  | replaceRoots (roots : Roots)
  | backtrack (depth : Nat) (restoredRoots : Roots)
  | hold (slots : List Nat) (retained : Finset Nat)
  | keepFirstHolders (count : Nat)
  | readHolder (index : Nat)
  | compactHistory
  | checkpoint (mode : Mode) (retained : Finset Nat)

def ordinaryStep (reference : Reference Label) (command : Command (TermNode Label)) :
    Option (Reference Label × Frame Label) :=
  (mapStep reference.env command).map fun next => ({reference with env := next.1}, some next.2)

/-- The finite-map interpreter has no access to a heap or trail. Its
retention sets are supplied with the schedule; it uses them to transport
coordinates, never to discover or decide when collection should run. -/
noncomputable def refStep (reference : Reference Label) : Instruction Label → Option (Reference Label × Frame Label)
  | .ordinary command => ordinaryStep reference command
  | .backtrack depth _ => ordinaryStep reference (.backtrack depth)
  | .replaceRoots _ => some (reference, none)
  | .hold slots retained => some ({reference with holders := mapPacket reference.env.current slots retained :: reference.holders}, none)
  | .keepFirstHolders count => some ({reference with holders := reference.holders.take count}, none)
  | .readHolder index => reference.holders[index]?.map fun packet => (reference, some packet)
  | .compactHistory => some (reference, none)
  | .checkpoint _ retained =>
    some ({reference with env := CellHeapPackedCheckpoints.restrict_machine reference.env retained TermNode.relocate}, none)

inductive Step (limits : Limits) : State Label → Instruction Label → Frame Label → State Label → Prop where
  | edit {state edit operation} : lowerEdit state.generation.machine edit = some operation →
      state.spent + CellHeapHeadroom.allocation operation ≤ limits.allocation →
      Step limits state (.ordinary (.edit edit)) (some [])
        {state with generation := perform state.generation operation, spent := state.spent + CellHeapHeadroom.allocation operation}
  | enter {state} : Step limits state (.ordinary .enter) (some [])
      {state with generation := {state.generation with machine := state.generation.machine.push}}
  | cut {state bypassed} : Step limits state (.ordinary (.cut bypassed)) (some [])
      {state with generation := state.generation.cut bypassed}
  | read {state slots} : Step limits state (.ordinary (.read slots))
      (some (slots.map (observe state.generation.machine.heap))) state
  | backtrack {state depth atSavedChoice restored} : state.generation.machine.backtrackTo depth = some restored →
      Step limits state (.backtrack depth atSavedChoice) (some [])
        {state with generation := restoredGeneration state.generation restored, roots := atSavedChoice}
  | replaceRoots {state roots} : Step limits state (.replaceRoots roots) none {state with roots := roots}
  | hold {state slots} : ReferencesLive state.generation.machine.heap →
      (∀ slot ∈ slots, slot < state.generation.machine.heap.top) →
      heldCells (detach state.generation.machine.heap slots :: state.holders) ≤ limits.detached →
      Step limits state (.hold slots (Mode.major.retained (answerSource state.generation.machine.heap) (answerRoots slots)))
        none {state with holders := detach state.generation.machine.heap slots :: state.holders}
  | keepFirstHolders {state count} : Step limits state (.keepFirstHolders count) none
      {state with holders := state.holders.take count}
  | readHolder {state index holder} : state.holders[index]? = some holder →
      Step limits state (.readHolder index) (some (holderRead holder)) state
  | compactHistory {state} : Step limits state .compactHistory none
      {state with generation := {state.generation with machine := compactUndo state.generation.machine}}
  | checkpoint {state mode} : CellHeapCollectionSchedule.Step limits state (.collect mode) (atCheckpoint mode state) →
      state.generation.valid TermNode.children → ReferencesLive state.generation.machine.heap →
      (∀ slot, state.roots.all TermNode.children state.generation.machine slot → slot < state.generation.machine.heap.top) →
      Step limits state (.checkpoint mode (mode.retained state.generation state.roots)) none (atCheckpoint mode state)

private theorem ordinary_agrees {state next : State Label} {reference : Reference Label}
    {command : Command (TermNode Label)} {reports : Packet Label} (agrees : Agrees state reference)
    (executed : heapStep state.generation.machine command = some (next.generation.machine, reports))
    (holders : next.holders = state.holders) :
    ∃ result, ordinaryStep reference command = some (result, some reports) ∧ Agrees next result := by
  have paired := CellHeapReportedExecution.step_simulates agrees.1 command
  rw [executed] at paired
  cases observed : mapStep reference.env command with
  | none => rw [observed] at paired; cases paired
  | some tick =>
    rw [observed] at paired
    cases paired with
    | some related =>
      obtain ⟨machine, same⟩ := related
      change reports = tick.2 at same
      exact ⟨{reference with env := tick.1}, by simp [ordinaryStep, observed, ← same],
        machine, by simpa only [holders] using agrees.2⟩

theorem step_simulates {limits : Limits} {state next : State Label} {reference : Reference Label}
    {instruction : Instruction Label} {frame : Frame Label} (agrees : Agrees state reference)
    (step : Step limits state instruction frame next) :
    ∃ result, refStep reference instruction = some (result, frame) ∧ Agrees next result := by
  cases step with
  | @edit edit operation lowered _ =>
    let after : State Label :=
      { state with
        generation := perform state.generation operation
        spent := state.spent + CellHeapHeadroom.allocation operation }
    refine ordinary_agrees (next := after) agrees ?_ rfl
    simp only [heapStep, ← lower_edit_exact, lowered, Option.map_some, after,
      CellHeapCollectionSchedule.perform_projection]
  | enter => exact ordinary_agrees agrees rfl rfl
  | cut => exact ordinary_agrees agrees rfl rfl
  | read => exact ordinary_agrees agrees rfl rfl
  | backtrack restored => exact ordinary_agrees agrees (by simp [heapStep, restored, restoredGeneration]) rfl
  | replaceRoots => exact ⟨reference, rfl, agrees⟩
  | hold live _ _ =>
    refine ⟨_, rfl, agrees.1, ?_⟩
    simp only [List.map_cons, detached_packet_exact agrees.1.current _ live, agrees.2]
  | keepFirstHolders =>
    refine ⟨_, rfl, agrees.1, ?_⟩
    rw [List.map_take, agrees.2]
  | readHolder found =>
    refine ⟨reference, ?_, agrees⟩
    simp only [refStep, ← agrees.2, List.getElem?_map, found, Option.map_some]
  | compactHistory => exact ⟨reference, rfl, compact_undo_preserves_matches agrees.1, agrees.2⟩
  | @checkpoint mode _ barrier live rootsLive =>
    have preserved := CellHeapPackedCheckpoints.collection_preserves_matches mode state.generation state.roots
      reference.env agrees.1 barrier live rootsLive
    refine ⟨_, rfl, ?_, ?_⟩
    · cases mode <;> exact preserved
    · cases mode <;> exact agrees.2

def Frame.prepend (frame : Frame Label) (rest : Trace (TermNode Label)) : Trace (TermNode Label) :=
  match frame with
  | none => rest
  | some packet => packet :: rest

noncomputable def refRun (reference : Reference Label) : List (Instruction Label) →
    Option (Reference Label × Trace (TermNode Label))
  | [] => some (reference, [])
  | instruction :: rest => (refStep reference instruction).bind fun tick =>
    (refRun tick.1 rest).map fun tail => (tail.1, tick.2.prepend tail.2)

inductive Run (limits : Limits) : State Label → List (Instruction Label) → Trace (TermNode Label) → State Label → Prop where
  | nil (state : State Label) : Run limits state [] [] state
  | cons {initial middle final instruction rest frame tail} :
      Step limits initial instruction frame middle → Run limits middle rest tail final →
      Run limits initial (instruction :: rest) (frame.prepend tail) final

/-- Any finite sequence of licensed edits, choices, reads, holdings, and
minor or major checkpoints has exactly the reports of the independent
finite-map interpreter. Checkpoints do not add observation ticks. -/
theorem run_simulates {limits : Limits} {initial final : State Label} {reference : Reference Label}
    {instructions : List (Instruction Label)} {trace : Trace (TermNode Label)}
    (agrees : Agrees initial reference) (run : Run limits initial instructions trace final) :
    ∃ result, refRun reference instructions = some (result, trace) ∧ Agrees final result := by
  induction run generalizing reference with
  | nil => exact ⟨reference, rfl, agrees⟩
  | cons first _ ih =>
    obtain ⟨middle, stepped, similar⟩ := step_simulates agrees first
    obtain ⟨result, finished, same⟩ := ih similar
    exact ⟨result, by simp only [refRun, stepped, Option.bind_some, finished, Option.map_some], same⟩

/-- One trace equality serves ordered, bag, count, first, presence, absence
and timed observations; neither answer ordering nor duplicates are lost. -/
theorem at_every_demand {limits : Limits} {initial final : State Label} {reference : Reference Label}
    {instructions : List (Instruction Label)} {trace : Trace (TermNode Label)}
    (agrees : Agrees initial reference) (run : Run limits initial instructions trace final)
    (demand : OccurrenceObservers.Demand) :
    (refRun reference instructions).map (fun result => OccurrenceObservers.observe demand result.2) =
      some (OccurrenceObservers.observe demand trace) := by
  obtain ⟨result, execution, _⟩ := run_simulates agrees run
  rw [execution, Option.map_some]

theorem at_every_logical_budget {limits : Limits} {initial final : State Label} {reference : Reference Label}
    {instructions : List (Instruction Label)} {trace : Trace (TermNode Label)}
    (agrees : Agrees initial reference) (run : Run limits initial instructions trace final) (fuel : Nat) :
    (refRun reference instructions).map (fun result => OccurrenceObservers.atFuel fuel result.2) =
      some (OccurrenceObservers.atFuel fuel trace) := by
  obtain ⟨result, execution, _⟩ := run_simulates agrees run
  rw [execution, Option.map_some]

theorem step_bounded {limits : Limits} {state next : State Label} {instruction : Instruction Label}
    {frame : Frame Label} (valid : Within limits state) (step : Step limits state instruction frame next) : Within limits next := by
  cases step with
  | edit _ budget => exact CellHeapCollectionSchedule.step_bounded valid (.advance budget)
  | enter => exact CellHeapCollectionSchedule.step_bounded valid .enterChoice
  | cut => exact CellHeapCollectionSchedule.step_bounded valid .commitChoices
  | read => exact valid
  | backtrack restored => exact CellHeapCollectionSchedule.step_bounded valid (.backtrack restored)
  | replaceRoots => exact CellHeapCollectionSchedule.step_bounded valid .setRoots
  | hold _ _ budget => exact CellHeapCollectionSchedule.step_bounded valid (.hold budget)
  | keepFirstHolders => exact CellHeapCollectionSchedule.step_bounded valid .keepFirst
  | readHolder _ => exact valid
  | compactHistory => exact valid
  | checkpoint collected _ _ _ => exact CellHeapCollectionSchedule.step_bounded valid collected

theorem run_bounded {limits : Limits} {initial final : State Label} {instructions : List (Instruction Label)}
    {trace : Trace (TermNode Label)} (valid : Within limits initial) (run : Run limits initial instructions trace final) :
    Within limits final := by
  induction run with
  | nil => exact valid
  | cons first _ ih => exact ih (step_bounded valid first)

/-- The remembered-set invariant is carried by the schedule itself. It is
not inferred from the presence of undo records. -/
theorem step_barrier {limits : Limits} {state next : State Label} {instruction : Instruction Label}
    {frame : Frame Label} (before : state.generation.valid TermNode.children)
    (step : Step limits state instruction frame next) : next.generation.valid TermNode.children := by
  cases step with
  | edit _ _ => exact CellHeapCollectionSchedule.perform_preserves_barrier _ _ before
  | enter => exact before
  | cut => exact state.generation.cut_preserves_barrier _ before _
  | read => exact before
  | backtrack _ => exact CellHeapCollectionSchedule.restored_generation_has_barrier _ _
  | replaceRoots => exact before
  | hold _ _ _ => exact before
  | keepFirstHolders => exact before
  | readHolder _ => exact before
  | compactHistory => exact before
  | checkpoint _ _ live _ => exact CellHeapCollectionSchedule.checkpoint_has_barrier _ _ before live

theorem run_barrier {limits : Limits} {initial final : State Label} {instructions : List (Instruction Label)}
    {trace : Trace (TermNode Label)} (before : initial.generation.valid TermNode.children)
    (run : Run limits initial instructions trace final) : final.generation.valid TermNode.children := by
  induction run with
  | nil => exact before
  | cons first _ ih => exact ih (step_barrier before first)

theorem run_prefix {limits : Limits} {initial final : State Label} {instructions : List (Instruction Label)}
    {trace : Trace (TermNode Label)} (run : Run limits initial instructions trace final) (count : Nat) :
    ∃ reached prefixTrace, Run limits initial (instructions.take count) prefixTrace reached := by
  induction run generalizing count with
  | nil => exact ⟨_, [], by simpa only [List.take_nil] using (Run.nil (limits := limits) _)⟩
  | cons first _ ih =>
    cases count with
    | zero => exact ⟨_, [], .nil _⟩
    | succ count =>
      obtain ⟨reached, prefixTrace, prefixRun⟩ := ih count
      exact ⟨reached, _, .cons first prefixRun⟩

/-- The same scheduled prefixes have exact reports and a uniform occupied
cell bound, including the cells in detached answer packets. -/
theorem every_prefix {limits : Limits} {initial final : State Label} {reference : Reference Label}
    {instructions : List (Instruction Label)} {trace : Trace (TermNode Label)}
    (agrees : Agrees initial reference) (valid : Within limits initial)
    (run : Run limits initial instructions trace final) (count : Nat) :
    ∃ reached result prefixTrace, Run limits initial (instructions.take count) prefixTrace reached ∧
      refRun reference (instructions.take count) = some (result, prefixTrace) ∧ Agrees reached result ∧
      reached.occupied ≤ limits.majorLive + limits.allocation + limits.detached := by
  obtain ⟨reached, prefixTrace, prefixRun⟩ := run_prefix run count
  obtain ⟨result, same, related⟩ := run_simulates agrees prefixRun
  obtain ⟨base, spent, detached, active⟩ := run_bounded valid prefixRun
  exact ⟨reached, result, prefixTrace, prefixRun, same, related, by unfold State.occupied; omega⟩

end Mettapedia.Machines.CellHeapScheduledExecution
