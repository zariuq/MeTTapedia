module

public import Mettapedia.Logic.LP.RuntimeUnifierPacking

/-!
# An actual unifier step on a packed source heap

The forwarding map is injective and age-preserving on the live roots.
This keeps both the younger-to-older choice and the ordered visited
pair test. Dereference stops at the same logical root with each heap's
own budget. Compound children may include a rational back edge.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeUnifierPackedStep

open Mettapedia.Machines.CellHeapPacking (rank rank_mono retained_rank_lt_of_lt ranks_injective_on_retained below_mark_iff)
open RuntimeTerm (Cell Memory)
open RuntimeUnification
open RuntimeUnifierPacking
open RuntimePackedDeref (NoVariableCycles TerminalCell VariableEdge packed_deref_roots moveError)
open RuntimeCheckpointPacking (Fits pack_unwind_loop)
open RuntimeMemoryPacking (packMemory packHeap_read)
open RuntimeCellRelocation (relocate)

variable {σ : LPSignature.{0,0,0,0}}

theorem packed_ordered_pair (retained : Finset Nat) {left right : Nat} (keepsRight : right ∈ retained) :
    orderedPair (rank retained left) (rank retained right) =
      movePair (rank retained) (orderedPair left right) := by
  by_cases order : left ≤ right
  · simp [orderedPair,movePair,order,rank_mono retained order]
  · have after := retained_rank_lt_of_lt keepsRight (Nat.lt_of_not_ge order)
    simp [orderedPair,movePair,order,Nat.not_le_of_gt after]

theorem packed_seen {retained : Finset Nat} {visited : List (Nat × Nat)} {left right : Nat}
    (supports : PairSupport retained visited) (keepsLeft : left ∈ retained) (keepsRight : right ∈ retained) :
    seen (packPairs retained visited) (rank retained left) (rank retained right) = seen visited left right := by
  have pairLive : (orderedPair left right).1 ∈ retained ∧ (orderedPair left right).2 ∈ retained := by
    unfold orderedPair
    split
    · exact ⟨keepsLeft,keepsRight⟩
    · exact ⟨keepsRight,keepsLeft⟩
  apply Bool.eq_iff_iff.mpr
  simp only [seen,List.contains_iff_mem,packed_ordered_pair retained keepsRight,packPairs]
  constructor
  · intro contained
    obtain ⟨pair,found,matched⟩ := List.mem_map.mp contained
    obtain ⟨a,b⟩ := supports pair found
    have same : pair = orderedPair left right := Prod.ext
      (ranks_injective_on_retained a pairLive.1 (congrArg Prod.fst matched))
      (ranks_injective_on_retained b pairLive.2 (congrArg Prod.snd matched))
    rwa [← same]
  · intro contained
    exact List.mem_map.mpr ⟨_,contained,rfl⟩

private theorem move_zip (move : Nat → Nat) (left right : List Nat) :
    (left.zip right).map (movePair move) = (left.map move).zip (right.map move) := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons a left _ =>
    cases right with
    | nil => rfl
    | cons b right => simp [List.zip,movePair]

structure Ready (retained : Finset Nat) (active : Configuration σ) : Prop where
  fits : Fits retained active.memory
  allocated : ∀ slot ∈ retained, slot < active.memory.heap.size
  agenda : PairSupport retained active.agenda
  visited : PairSupport retained active.visited
  variablePaths : active.phase = .compare → NoVariableCycles active.memory.heap

private theorem has_live_undo {retained : Finset Nat} {memory : Memory σ}
    (fits : Fits retained memory) (allocated : ∀ slot ∈ retained, slot < memory.heap.size)
    (nonempty : 0 < memory.trail.size) : ∃ after, memory.undoLast = .ok after := by
  have lastIndex : memory.trail.size - 1 < memory.trail.size := by omega
  let saved := memory.trail[memory.trail.size - 1]'lastIndex
  have stored : memory.trail[memory.trail.size - 1]? = some saved := Array.getElem?_eq_getElem lastIndex
  have last : memory.trail.back? = some saved := Array.back?_eq_getElem?.trans stored
  have present := Array.mem_iff_getElem?.mpr ⟨_,stored⟩
  have live := allocated saved.address (fits.prior saved present).1
  exact ⟨⟨memory.heap.set saved.address saved.previous live,memory.trail.pop⟩,
    by simp [Memory.undoLast,last,live]⟩

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

private theorem packed_rollback {retained : Finset Nat} {active : Configuration σ}
    {reason : RollbackReason} (phase : active.phase = .rollback reason) (ready : Ready retained active) :
    step (.running (packConfig retained active)) = (step (.running active)).map (packMachine retained) := by
  have movedPhase : (packConfig retained active).phase = .rollback (moveReason (rank retained) reason) := by
    simp only [packConfig,phase,movePhase]
  have trailSize : (packConfig retained active).memory.trail.size = active.memory.trail.size := by
    simp [packConfig,packMemory]
  have mark : (packConfig retained active).entryMark = active.entryMark := rfl
  simp only [step,movedPhase,phase,trailSize,mark]
  by_cases ends : active.memory.trail.size = active.entryMark
  · simp only [ite_eq_left ends,Option.map_some,pack_rollback_terminal]
    rfl
  · simp only [ite_eq_right ends]
    by_cases more : active.entryMark < active.memory.trail.size
    · simp only [ite_eq_left more]
      obtain ⟨after,undo⟩ := has_live_undo ready.fits ready.allocated (by omega)
      have packedUndo : (packConfig retained active).memory.undoLast = .ok (packMemory retained after) := by
        change (packMemory retained active.memory).undoLast = _
        rw [pack_undo_last retained active.memory ready.fits ready.allocated,undo]
        rfl
      rw [packedUndo,undo]
      rfl
    · simp only [ite_eq_right more]
      rfl

private inductive LeafShape (σ : LPSignature.{0,0,0,0}) : Cell σ → Prop where
  | variable (name : σ.vars) : LeafShape σ (.var name none)
  | constant (symbol : σ.constants) : LeafShape σ (.const symbol)
  | compound (symbol : σ.functionSymbols) (children : Array Nat) : LeafShape σ (.app symbol children)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem terminal_shape (cell : Cell σ) (stops : TerminalCell cell) : LeafShape σ cell := by
  cases cell with
  | const _ => exact .constant _
  | app _ _ => exact .compound _ _
  | var name link =>
    cases link with
    | none => exact .variable _
    | some target => exact (stops name target rfl).elim

private theorem packed_comparison {retained : Finset Nat} {active : Configuration σ}
    (phase : active.phase = .compare) (ready : Ready retained active) :
    step (.running (packConfig retained active)) = (step (.running active)).map (packMachine retained) := by
  have movedPhase : (packConfig retained active).phase = .compare := by simp only [packConfig,phase,movePhase]
  cases agenda : active.agenda with
  | nil =>
    have moved : (packConfig retained active).agenda = [] := by
      simp only [packConfig,agenda,packPairs,List.map_nil]
    simp only [step,phase,movedPhase,agenda,moved,Option.map_some]
    rfl
  | cons pair rest =>
    obtain ⟨left,right⟩ := pair
    have keepsPair := ready.agenda (left,right) (by rw [agenda]; exact List.mem_cons_self)
    have acyclic := ready.variablePaths phase
    obtain ⟨rootL,keepsL,cellL,storedL,leafL,rootReadL,movedReadL⟩ :=
      packed_deref_roots ready.fits.current ready.allocated acyclic keepsPair.1
    obtain ⟨rootR,keepsR,cellR,storedR,leafR,rootReadR,movedReadR⟩ :=
      packed_deref_roots ready.fits.current ready.allocated acyclic keepsPair.2
    have movedAgenda : (packConfig retained active).agenda =
        (rank retained left,rank retained right) :: packPairs retained rest := by
      simp only [packConfig,agenda,packPairs,List.map_cons,movePair]
    have packedReadL : (packConfig retained active).memory.heap.deref (rank retained left) =
      .ok (.root (rank retained rootL)) := movedReadL
    have packedReadR : (packConfig retained active).memory.heap.deref (rank retained right) =
      .ok (.root (rank retained rootR)) := movedReadR
    have packedCellL : (packConfig retained active).memory.heap[rank retained rootL]? =
      some (relocate (rank retained) cellL) := packHeap_read keepsL storedL
    have packedCellR : (packConfig retained active).memory.heap[rank retained rootR]? =
      some (relocate (rank retained) cellR) := packHeap_read keepsR storedR
    simp only [step,movedPhase,phase,agenda,movedAgenda,packedReadL,packedReadR,rootReadL,rootReadR]
    by_cases same : rootL = rootR
    · simp only [same,ite_true,Option.map_some]
      rfl
    · have separate : rank retained rootL ≠ rank retained rootR :=
        fun eq => same (ranks_injective_on_retained keepsL keepsR eq)
      rw [ite_eq_right separate,ite_eq_right same,packedCellL,packedCellR,storedL,storedR]
      have earlier (name : σ.vars) := congrArg some
        (pack_after_binding retained active rest rootL name rootR
          keepsL keepsR (ready.allocated _ keepsL) (ready.allocated _ keepsR))
      have later (name : σ.vars) := congrArg some
        (pack_after_binding retained active rest rootR name rootL
          keepsR keepsL (ready.allocated _ keepsR) (ready.allocated _ keepsL))
      have fails : some (beginRollback (packConfig retained active) .unificationFailure) =
        (some (beginRollback active .unificationFailure)).map (packMachine retained) :=
        congrArg some (pack_begin_rollback retained active .unificationFailure).symm
      have visited : seen (packConfig retained active).visited (rank retained rootL) (rank retained rootR) =
        seen active.visited rootL rootR := packed_seen ready.visited keepsL keepsR
      cases terminal_shape cellL leafL <;> cases terminal_shape cellR leafR
      · rename_i nameL nameR
        by_cases older : rootL < rootR
        · have movedOlder := (below_mark_iff (boundary := rootR) keepsL).mpr older
          simpa only [relocate,Option.map_none,ite_eq_left older,ite_eq_left movedOlder,Option.map_some] using later nameR
        · have notOlder := fun test => older ((below_mark_iff (boundary := rootR) keepsL).mp test)
          simpa only [relocate,Option.map_none,ite_eq_right older,ite_eq_right notOlder,Option.map_some] using earlier nameL
      · exact earlier _
      · exact earlier _
      · exact later _
      · rename_i symbolL symbolR
        by_cases equal : symbolL = symbolR
        · simp only [relocate,ite_eq_left equal,Option.map_some]
          rfl
        · simpa only [relocate,ite_eq_right equal] using fails
      · exact fails
      · exact later _
      · exact fails
      · rename_i symbolL argumentsL symbolR argumentsR
        by_cases matching : symbolL = symbolR ∧ argumentsL.size = argumentsR.size
        · simp only [relocate,Array.size_map,ite_eq_left matching,visited]
          cases seen active.visited rootL rootR
          · simp only [Bool.false_eq_true,ite_false,Array.toList_map,Option.map_some,packMachine,packConfig]
            have zipped := move_zip (rank retained) argumentsL.toList argumentsR.toList
            simp only [packPairs,List.map_append,List.map_cons,zipped,packed_ordered_pair retained keepsR]
            rfl
          · simp only [ite_true,Option.map_some]
            rfl
        · simpa only [relocate,Array.size_map,ite_eq_right matching] using fails

/-- The actual source machine takes the same next step on the packed
heap. A variable-only cycle is outside the compare invariant; the
compound graph need not be acyclic. -/
theorem packed_step {retained : Finset Nat} {active : Configuration σ} (ready : Ready retained active) :
    step (packMachine retained (.running active)) = (step (.running active)).map (packMachine retained) := by
  cases phase : active.phase with
  | compare => exact packed_comparison phase ready
  | rollback _ => exact packed_rollback phase ready

theorem packed_step_if_ready {retained : Finset Nat} {source : Machine σ}
    (ready : ∀ active, source = .running active → Ready retained active) :
    step (packMachine retained source) = (step source).map (packMachine retained) := by
  cases source with
  | running active => exact packed_step (ready active rfl)
  | terminal result => cases result <;> rfl

/-- Iterate the exact microstep law at each reached supported
configuration. Packing costs no unifier step; an exhausted budget
returns the corresponding pending machine. -/
theorem packed_run_steps (retained : Finset Nat) (fuel : Nat) (source : Machine σ)
    (ready : ∀ tick < fuel, ∀ active, runSteps tick source = .running active → Ready retained active) :
    runSteps fuel (packMachine retained source) = packMachine retained (runSteps fuel source) := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    have first := packed_step_if_ready (retained := retained) (source := source)
      (fun active initial => ready 0 (Nat.zero_lt_succ _) active initial)
    cases sourceStep : step source with
    | none => simp only [runSteps,first,sourceStep,Option.map_none]
    | some reached =>
      simp only [runSteps,first,sourceStep,Option.map_some]
      apply ih
      intro tick elapsed active atTick
      exact ready (tick + 1) (Nat.succ_lt_succ elapsed) active (by simpa only [runSteps,sourceStep] using atTick)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem source_link_keeps_acyclic {heap : RuntimeTerm.Heap σ} {slot target : Nat} {name : σ.vars}
    {root : Cell σ} (live : slot < heap.size) (outside : slot ≠ target)
    (atRoot : heap[target]? = some root) (terminal : TerminalCell root) (before : NoVariableCycles heap) :
    NoVariableCycles (heap.set slot (.var name (some target)) live) := by
  let written := heap.set slot (.var name (some target)) live
  have ends (next : Nat) : ¬VariableEdge written target next := by
    rintro ⟨identity,read⟩
    change (heap.set slot (.var name (some target)) live)[target]? = _ at read
    rw [Array.getElem?_set_ne live outside,atRoot] at read
    exact terminal identity next (Option.some.inj read)
  have unchanged {source destination : Nat} (edge : VariableEdge written source destination)
      (notTarget : destination ≠ target) : VariableEdge heap source destination := by
    obtain ⟨identity,read⟩ := edge
    change (heap.set slot (.var name (some target)) live)[source]? = _ at read
    by_cases same : source = slot
    · subst source
      rw [Array.getElem?_set_self live] at read
      exact (notTarget (Option.some.inj (Cell.var.inj (Option.some.inj read)).2).symm).elim
    · exact ⟨identity,(Array.getElem?_set_ne live (Ne.symm same)).symm.trans read⟩
  have oldPath {source destination : Nat} (trace : Relation.TransGen (VariableEdge written) source destination) :
      destination ≠ target → Relation.TransGen (VariableEdge heap) source destination := by
    induction trace with
    | single edge => intro different; exact .single (unchanged edge different)
    | @tail middle finish _ edge ih =>
      intro different
      have leaves : middle ≠ target := fun equal => ends finish (equal ▸ edge)
      exact (ih leaves).tail (unchanged edge different)
  intro source cycle
  have different : source ≠ target := by
    intro equal
    subst source
    obtain ⟨next,edge,_⟩ := Relation.TransGen.head'_iff.mp cycle
    exact ends next edge
  exact before source (oldPath cycle different)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem ready_after_binding {retained : Finset Nat} {active next : Configuration σ}
    (ready : Ready retained active) (phase : active.phase = .compare) {rest : List (Nat × Nat)}
    (support : PairSupport retained rest) {slot target : Nat} {name : σ.vars} {root : Cell σ}
    (keepsSlot : slot ∈ retained) (keepsTarget : target ∈ retained) (distinct : slot ≠ target)
    (stored : active.memory.heap[target]? = some root) (terminal : TerminalCell root)
    (bound : afterBinding active rest slot name target = .running next) :
    Ready retained next := by
  let memory := active.memory
  have live := ready.allocated slot keepsSlot
  have targetLive := ready.allocated target keepsTarget
  have layout := write_live_link_layout memory slot name target live targetLive
  let newHeap := memory.heap.set slot (.var name (some target)) live
  let previous : RuntimeTerm.TrailEntry σ := ⟨slot,memory.heap[slot]⟩
  let reached : Memory σ := ⟨newHeap,memory.trail.push previous⟩
  change memory.write slot (.var name (some target)) = .ok reached at layout
  change (match memory.write slot (.var name (some target)) with
    | .ok memory => Machine.running {active with memory,agenda := rest}
    | .error error => beginRollback active (.runtimeError error)) = .running next at bound
  rw [layout] at bound
  have nextIs : {active with memory := reached,agenda := rest} = next := Machine.running.inj bound
  subst next
  refine ⟨⟨?_,?_⟩,?_,support,ready.visited,?_⟩
  · intro address kept value read destination references
    change newHeap[address]? = some value at read
    dsimp only [newHeap] at read
    by_cases replaced : address = slot
    · subst address
      rw [Array.getElem?_set_self live] at read
      cases read
      have same : destination = target := by simpa [RuntimeTerm.Cell.references] using references
      exact same.symm ▸ keepsTarget
    · rw [Array.getElem?_set_ne live (Ne.symm replaced)] at read
      exact ready.fits.current address kept value read destination references
  · intro entry logged
    change entry ∈ memory.trail.push previous at logged
    rcases Array.mem_push.mp logged with was | just
    · exact ready.fits.prior entry was
    · subst entry
      exact ⟨keepsSlot,ready.fits.current slot keepsSlot _ (Array.getElem?_eq_getElem live)⟩
  · intro address kept
    change address < newHeap.size
    dsimp only [newHeap]
    rw [Array.size_set]
    exact ready.allocated address kept
  · intro _
    exact source_link_keeps_acyclic live distinct stored terminal (ready.variablePaths phase)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem zip_addresses {left right : List Nat} {pair : Nat × Nat} (inZip : pair ∈ left.zip right) :
    pair.1 ∈ left ∧ pair.2 ∈ right := by
  induction left generalizing right with
  | nil => cases inZip
  | cons a left ih =>
    cases right with
    | nil => cases inZip
    | cons b right =>
      rcases List.mem_cons.mp inZip with rfl | later
      · exact ⟨List.mem_cons_self,List.mem_cons_self⟩
      · obtain ⟨x,y⟩ := ih later
        exact ⟨List.mem_cons_of_mem _ x,List.mem_cons_of_mem _ y⟩

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem ready_after_beginRollback {retained : Finset Nat} {active next : Configuration σ}
    (ready : Ready retained active) {reason : RollbackReason}
    (begins : beginRollback active reason = .running next) : Ready retained next := by
  have equal : {active with agenda := [],phase := .rollback reason} = next := Machine.running.inj begins
  subst next
  refine ⟨ready.fits,ready.allocated,?_,ready.visited,?_⟩
  · intro _ empty
    cases empty
  · intro impossible
    cases impossible

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem undo_size {memory after : Memory σ} (ran : memory.undoLast = .ok after) :
    after.heap.size = memory.heap.size := by
  unfold Memory.undoLast at ran
  split at ran
  · contradiction
  · split at ran
    · rename_i live
      cases ran
      exact Array.size_set live
    · contradiction

theorem running_successor_ready {retained : Finset Nat} {active next : Configuration σ}
    (ready : Ready retained active) (takes : step (.running active) = some (.running next)) :
    Ready retained next := by
  cases phase : active.phase with
  | rollback reason =>
    simp only [step,phase] at takes
    by_cases ends : active.memory.trail.size = active.entryMark
    · cases reason <;> simp [ends,rollbackTerminal] at takes
    · by_cases more : active.entryMark < active.memory.trail.size
      · obtain ⟨after,undone⟩ := has_live_undo ready.fits ready.allocated (by omega)
        simp only [ite_eq_right ends,ite_eq_left more,undone,Option.some.injEq,Machine.running.injEq] at takes
        subst next
        have afterFits := (pack_unwind_loop ready.fits ((unwind_once active.memory).trans undone)).2
        exact ⟨afterFits,fun slot kept => (undo_size undone).symm ▸ ready.allocated slot kept,
          ready.agenda,ready.visited,(by intro impossible; cases impossible)⟩
      · simp [ends,more] at takes
  | compare =>
    cases agenda : active.agenda with
    | nil => simp [step,phase,agenda] at takes
    | cons pair rest =>
      obtain ⟨left,right⟩ := pair
      have keepsPair := ready.agenda (left,right) (by rw [agenda]; exact List.mem_cons_self)
      have later : PairSupport retained rest := by
        intro pair contained
        exact ready.agenda pair (by rw [agenda]; exact List.mem_cons_of_mem _ contained)
      obtain ⟨rootL,keepsL,cellL,storedL,leafL,readL,_⟩ :=
        packed_deref_roots ready.fits.current ready.allocated (ready.variablePaths phase) keepsPair.1
      obtain ⟨rootR,keepsR,cellR,storedR,leafR,readR,_⟩ :=
        packed_deref_roots ready.fits.current ready.allocated (ready.variablePaths phase) keepsPair.2
      have proceed (seen : some (Machine.running {active with agenda := rest, phase := .compare}) = some (.running next)) :
          Ready retained next := by
        have same := Machine.running.inj (Option.some.inj seen)
        subst next
        exact ⟨ready.fits,ready.allocated,later,ready.visited,fun _ => ready.variablePaths phase⟩
      simp only [step,phase,agenda,readL,readR] at takes
      by_cases equal : rootL = rootR
      · exact proceed (by simpa only [ite_eq_left equal] using takes)
      · simp only [ite_eq_right equal,storedL,storedR] at takes
        have linkLeft (name : σ.vars) (bound : some (afterBinding active rest rootL name rootR) = some (.running next)) :=
          ready_after_binding ready phase later keepsL keepsR equal storedR leafR (Option.some.inj bound)
        have linkRight (name : σ.vars) (bound : some (afterBinding active rest rootR name rootL) = some (.running next)) :=
          ready_after_binding ready phase later keepsR keepsL (Ne.symm equal) storedL leafL (Option.some.inj bound)
        have failReady (bound : some (beginRollback active .unificationFailure) = some (.running next)) :=
          ready_after_beginRollback ready (Option.some.inj bound)
        cases terminal_shape cellL leafL <;> cases terminal_shape cellR leafR
        · rename_i nameL nameR
          by_cases older : rootL < rootR
          · exact linkRight nameR (by simpa only [ite_eq_left older] using takes)
          · exact linkLeft nameL (by simpa only [ite_eq_right older] using takes)
        · exact linkLeft _ takes
        · exact linkLeft _ takes
        · exact linkRight _ takes
        · rename_i symbolL symbolR
          by_cases same : symbolL = symbolR
          · exact proceed (by simpa only [ite_eq_left same] using takes)
          · exact failReady (by simpa only [ite_eq_right same] using takes)
        · exact failReady takes
        · exact linkRight _ takes
        · exact failReady takes
        · rename_i symbolL argsL symbolR argsR
          by_cases shape : symbolL = symbolR ∧ argsL.size = argsR.size
          · simp only [ite_eq_left shape] at takes
            by_cases previous : seen active.visited rootL rootR = true
            · exact proceed (by simpa only [ite_eq_left previous] using takes)
            · simp only [ite_eq_right previous,Option.some.injEq,Machine.running.injEq] at takes
              subst next
              refine ⟨ready.fits,ready.allocated,?_,?_,fun _ => ready.variablePaths phase⟩
              · intro pair contained
                rcases List.mem_append.mp contained with zipped | remainder
                · obtain ⟨leftRef,rightRef⟩ := zip_addresses zipped
                  exact ⟨ready.fits.current rootL keepsL _ storedL _ leftRef,
                    ready.fits.current rootR keepsR _ storedR _ rightRef⟩
                · exact later pair remainder
              · intro pair contained
                rcases List.mem_cons.mp contained with rfl | old
                · unfold orderedPair
                  split <;> constructor <;> assumption
                · exact ready.visited pair old
          · exact failReady (by simpa only [ite_eq_right shape] using takes)

theorem run_steps_preserve_ready (retained : Finset Nat) (fuel : Nat) (source : Machine σ)
    (initial : ∀ active, source = .running active → Ready retained active) :
    ∀ active, runSteps fuel source = .running active → Ready retained active := by
  induction fuel generalizing source with
  | zero => exact initial
  | succ fuel ih =>
    cases progressed : step source with
    | none => simpa only [runSteps,progressed] using initial
    | some reached =>
      have legal : ∀ c, reached = .running c → Ready retained c := by
        intro c equal
        subst reached
        cases source with
        | terminal _ => cases progressed
        | running first => exact running_successor_ready (initial first rfl) progressed
      simpa only [runSteps,progressed] using ih reached legal

/-- A supported initial state suffices for a complete unifier run at
every budget. The retained graph invariant is proved, not assumed
again at each tick. -/
theorem packed_run_from_ready (retained : Finset Nat) (fuel : Nat) (source : Machine σ)
    (initial : ∀ active, source = .running active → Ready retained active) :
    runSteps fuel (packMachine retained source) = packMachine retained (runSteps fuel source) :=
  packed_run_steps retained fuel source (fun tick _ => run_steps_preserve_ready retained tick source initial)

#print axioms packed_ordered_pair
#print axioms packed_seen
#print axioms packed_step
#print axioms packed_step_if_ready
#print axioms packed_run_steps
#print axioms running_successor_ready
#print axioms run_steps_preserve_ready
#print axioms packed_run_from_ready

end Mettapedia.Logic.LP.RuntimeUnifierPackedStep
