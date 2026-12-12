module

public import Mettapedia.Logic.LP.RuntimeUnificationSoundness

/-!
# Exact structured-branch restoration on the shared query runtime

`RuntimeQuery.branchStep` and `backtrackStep` are the one engine's concrete
choice-point operations.  The pure fixed-program least-model invariant in
`RuntimeUnificationSoundness` deliberately contains only clause cursors: it
cannot be used to dismiss a live Prolog branch as impossible.  This module
instead gives the actual `.branch` alternative its local executable
certificate.

The certificate is intentionally narrow.  It covers ordinary backtrackable
heap histories at persistent heap floor zero.  Persistent services,
collections, transactions, and the semantic interpretation of control each
need their own extensions; none are smuggled into this lemma.
-/


@[expose] public section

namespace Mettapedia.Logic.LP
namespace RuntimeBranchInvariant

open RuntimeTerm RuntimeQuery
open RuntimeUnificationSoundness
open Mettapedia.Machines

variable {σ : LPSignature}
variable {Instruction SourceClause : Type*}

/-- A saved structured alternative owns a checkpoint of `anchor`.  The live
memory may have advanced from that anchor only through the executable
write/allocation history that `Extends` records. -/
structure BranchCheckpoint
    (anchor : Memory σ.scoped)
    (state : StateCore σ Instruction SourceClause)
    (alternative : BranchChoiceCore σ Instruction) : Prop where
  checkpoint : alternative.checkpoint = anchor.checkpoint
  history : Extends anchor state.memory
  wellFormed : anchor.heap.WellFormed
  wellShaped : anchor.heap.WellShaped
  floorZero : state.persistentHeapFloor = 0

/-- A branch checkpoint together with its exact occurrence in the live shared
choice stack.  The positional decomposition prevents a saved alternative from
being reused as detached evidence after it has been pruned or popped. -/
structure LiveBranchCheckpoint
    (anchor : Memory σ.scoped)
    (state : StateCore σ Instruction SourceClause)
    (alternative : BranchChoiceCore σ Instruction)
    (newer older : List (ChoicePointCore σ Instruction SourceClause)) : Prop where
  saved : BranchCheckpoint anchor state alternative
  occurrence : state.choices = newer ++ .branch alternative :: older

/-- Two nested ordinary branches with the heap history at their nesting
boundary retained explicitly.  The `ancestry` field is load-bearing: once the
inner branch performs writes, the later heap alone cannot reconstruct the
parent's original prefix.  Keeping it here lets the actual inner backtrack
restore a live outer branch without inventing a history. -/
structure NestedLiveBranchCheckpoint
    (outerAnchor parentMemory : Memory σ.scoped)
    (state : StateCore σ Instruction SourceClause)
    (outer inner : BranchChoiceCore σ Instruction)
    (newer older : List (ChoicePointCore σ Instruction SourceClause)) : Prop where
  outerLive : LiveBranchCheckpoint outerAnchor state outer
    (.branch inner :: newer) older
  innerLive : LiveBranchCheckpoint parentMemory state inner []
    (newer ++ .branch outer :: older)
  ancestry : Extends outerAnchor parentMemory

/-- A live soft-conditional else delimiter.  It shares the same heap
checkpoint discipline as a branch but has a distinct stack constructor and
therefore a distinct success rule: soft success disables else while
retaining condition alternatives. -/
structure SoftElseCheckpoint
    (anchor : Memory σ.scoped)
    (state : StateCore σ Instruction SourceClause)
    (alternative : BranchChoiceCore σ Instruction)
    (newer older : List (ChoicePointCore σ Instruction SourceClause)) : Prop where
  saved : BranchCheckpoint anchor state alternative
  occurrence : state.choices = newer ++ .softElse (some alternative) :: older

/-- A checkpoint certificate follows any further certified heap evolution.
This is the only way the local branch fact is carried between entry and
backtracking; no second transition system is introduced. -/
theorem BranchCheckpoint.advance
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    (certificate : BranchCheckpoint anchor state alternative)
    {memory : Memory σ.scoped}
    (history : Extends state.memory memory) :
    BranchCheckpoint anchor { state with memory } alternative := by
  refine ⟨certificate.checkpoint, certificate.history.trans history,
    certificate.wellFormed, certificate.wellShaped, certificate.floorZero⟩

/-- Heap evolution preserves the positional ownership of a live branch: only
the memory field changes, so the same occurrence remains in the same stack. -/
theorem LiveBranchCheckpoint.advance
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : LiveBranchCheckpoint anchor state alternative newer older)
    {memory : Memory σ.scoped}
    (history : Extends state.memory memory) :
    LiveBranchCheckpoint anchor { state with memory } alternative newer older := by
  exact ⟨certificate.saved.advance history, certificate.occurrence⟩

/-- Heap evolution leaves a soft-else delimiter at its exact live stack
position, changing only its carried checkpoint history. -/
theorem SoftElseCheckpoint.advance
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : SoftElseCheckpoint anchor state alternative newer older)
    {memory : Memory σ.scoped}
    (history : Extends state.memory memory) :
    SoftElseCheckpoint anchor { state with memory } alternative newer older := by
  exact ⟨certificate.saved.advance history, certificate.occurrence⟩

/-- Exact restoration for a certified branch alternative.  At the pure
runtime's zero persistent floor, protected restoration is ordinary checkpoint
restoration, and the existing `Extends.restore_exact` theorem identifies the
result with the saved anchor verbatim. -/
theorem BranchCheckpoint.restore_exact
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    (certificate : BranchCheckpoint anchor state alternative) :
    state.memory.restorePreserving state.persistentHeapFloor
        alternative.checkpoint = .ok anchor := by
  rw [certificate.floorZero, Memory.restorePreserving_zero,
    certificate.checkpoint]
  exact certificate.history.restore_exact
    (Heap.check_of_wellFormed certificate.wellFormed)
    (Heap.check_of_wellShaped certificate.wellShaped)

/-- A successful canonical graph-unifier run advances, but cannot invalidate,
a live branch checkpoint.  This is the first nontrivial child computation a
structured branch can perform: the exact `Extends` history comes from the
unifier's real run induction, not an assumed monotonicity property. -/
theorem BranchCheckpoint.advance_unifier_success
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    (certificate : BranchCheckpoint anchor state alternative)
    (fuel : Nat) (agenda : List (Addr × Addr)) (memory : Memory σ.scoped)
    (run : RuntimeUnification.runSteps fuel
      (RuntimeUnification.startMany state.memory agenda) =
        .terminal (.success memory)) :
    BranchCheckpoint anchor { state with memory } alternative := by
  obtain ⟨_, history, _⟩ :=
    RuntimeUnificationSoundness.startMany_success_extension fuel
      state.memory agenda memory run
  exact certificate.advance history

/-- Entering a branch on the shared engine creates a real newest choice point
whose saved continuation is the right branch followed by the caller tail,
and whose checkpoint certificate is immediately inhabited. -/
theorem branchStep_creates_checkpoint
    (state : StateCore σ Instruction SourceClause)
    (left right rest : List Instruction)
    (wellFormed : state.memory.heap.WellFormed)
    (wellShaped : state.memory.heap.WellShaped)
    (floorZero : state.persistentHeapFloor = 0) :
    ∃ alternative after,
      branchStep state left right rest = .next after none ∧
      after = {
        state with
        control := {
          current := left ++ rest
          cutDepth := state.control.cutDepth
          frames := state.control.frames
        }
        choices := .branch alternative :: state.choices
      } ∧
      after.choices = .branch alternative :: state.choices ∧
      after.memory = state.memory ∧
      after.control.current = left ++ rest ∧
      alternative.control.current = right ++ rest ∧
      BranchCheckpoint state.memory after alternative := by
  let alternative : BranchChoiceCore σ Instruction := {
    checkpoint := state.memory.checkpoint
    control := {
      current := right ++ rest
      cutDepth := state.control.cutDepth
      frames := state.control.frames
    }
  }
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := {
      current := left ++ rest
      cutDepth := state.control.cutDepth
      frames := state.control.frames
    }
    choices := .branch alternative :: state.choices
  }
  refine ⟨alternative, after, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, .refl state.memory, wellFormed, wellShaped,
    floorZero⟩

/-- Pushing an inner structured branch preserves an outer branch's live stack
occurrence and creates a newly live top occurrence.  This is the non-vacuous
nested-choice law: an outer checkpoint remains owned while its child is
explored, rather than being reintroduced only when the child fails. -/
theorem LiveBranchCheckpoint.branchStep
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : LiveBranchCheckpoint anchor state alternative newer older)
    (left right rest : List Instruction)
    (wellFormed : state.memory.heap.WellFormed)
    (wellShaped : state.memory.heap.WellShaped)
    (floorZero : state.persistentHeapFloor = 0) :
    ∃ inner after,
      branchStep state left right rest = .next after none ∧
      LiveBranchCheckpoint anchor after alternative (.branch inner :: newer) older ∧
      LiveBranchCheckpoint state.memory after inner [] state.choices := by
  obtain ⟨inner, after, stepped, afterExact, choices, memory, _, _, innerSaved⟩ :=
    branchStep_creates_checkpoint state left right rest wellFormed wellShaped
      floorZero
  refine ⟨inner, after, stepped, ?_, ?_⟩
  · rcases certificate with ⟨saved, occurrence⟩
    have savedAfter : BranchCheckpoint anchor after alternative := by
      refine ⟨saved.checkpoint, ?_, saved.wellFormed, saved.wellShaped, ?_⟩
      · rw [memory]
        exact saved.history
      · rw [afterExact]
        exact saved.floorZero
    refine ⟨savedAfter, ?_⟩
    rw [afterExact, occurrence]
    rfl
  · exact ⟨innerSaved, by simp [choices]⟩

/-- Entering an inner branch records the exact parent heap as the child's
checkpoint anchor and retains the outer-to-parent history.  This is the
certificate needed to prove nested backtracking without treating a later heap
as though it could reveal a discarded historical prefix. -/
theorem NestedLiveBranchCheckpoint.branchStep
    {outerAnchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {outer : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : LiveBranchCheckpoint outerAnchor state outer newer older)
    (left right rest : List Instruction)
    (wellFormed : state.memory.heap.WellFormed)
    (wellShaped : state.memory.heap.WellShaped)
    (floorZero : state.persistentHeapFloor = 0) :
    ∃ inner after,
      branchStep state left right rest = .next after none ∧
      NestedLiveBranchCheckpoint outerAnchor state.memory after outer inner
        newer older := by
  obtain ⟨inner, after, stepped, outerLive, innerLive⟩ :=
    certificate.branchStep left right rest wellFormed wellShaped floorZero
  rcases innerLive with ⟨innerSaved, innerOccurrence⟩
  refine ⟨inner, after, stepped, outerLive, ?_, certificate.saved.history⟩
  refine ⟨innerSaved, ?_⟩
  simpa [certificate.occurrence] using innerOccurrence

/-- Certified child heap evolution preserves the remembered nesting boundary:
both live occurrences advance to the new heap, while the parent-to-child
prefix remains the same historical fact. -/
theorem NestedLiveBranchCheckpoint.advance
    {outerAnchor parentMemory : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {outer inner : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : NestedLiveBranchCheckpoint outerAnchor parentMemory state
      outer inner newer older)
    {memory : Memory σ.scoped}
    (history : Extends state.memory memory) :
    NestedLiveBranchCheckpoint outerAnchor parentMemory { state with memory }
      outer inner newer older := by
  exact ⟨certificate.outerLive.advance history,
    certificate.innerLive.advance history, certificate.ancestry⟩

/-- Popping the top inner branch restores its saved parent heap and leaves the
outer branch live at its original stack occurrence.  This is the nested
backtracking half of the choice-resource law: inner ownership is consumed
once, while the caller's retained branch remains usable. -/
theorem NestedLiveBranchCheckpoint.backtrackStep
    [DecidableEq σ.scoped.vars]
    {outerAnchor parentMemory : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {outer inner : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : NestedLiveBranchCheckpoint outerAnchor parentMemory state
      outer inner newer older) :
    ∃ after,
      backtrackStep state = .next after none ∧
      LiveBranchCheckpoint outerAnchor after outer newer older := by
  let after : StateCore σ Instruction SourceClause := {
    state with
    memory := parentMemory
    control := inner.control
    choices := newer ++ .branch outer :: older
    phase := .dispatch
  }
  refine ⟨after, ?_, ?_⟩
  · simpa [after] using RuntimeQuery.backtrackStep_branch_of_restore state inner
      (newer ++ .branch outer :: older) parentMemory
      (by simpa using certificate.innerLive.occurrence)
      certificate.innerLive.saved.restore_exact
  · refine ⟨?_, rfl⟩
    exact ⟨certificate.outerLive.saved.checkpoint, certificate.ancestry,
      certificate.outerLive.saved.wellFormed,
      certificate.outerLive.saved.wellShaped, by
        simp [after, certificate.outerLive.saved.floorZero]⟩

/-- The one-extra-element form used when a cut consumes the branch at its
boundary. -/
private theorem retainBottom_after_branch
    (newer older : List α) (branch : α) :
    retainBottom older.length (newer ++ branch :: older) = older := by
  simpa using ScopedCommit.retainBottom_append (newer ++ [branch]) older

/-- A cut at the boundary immediately below a live branch discards every
newer choice but retains that branch and its older caller suffix.  The exact
stack equation makes caller survival an ownership fact, rather than a count
claim. -/
theorem LiveBranchCheckpoint.cutStep_preserves
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : LiveBranchCheckpoint anchor state alternative newer older)
    (rest : List Instruction)
    (cutDepth : state.control.cutDepth = (.branch alternative :: older).length) :
    ∃ after,
      cutStep state rest = .next after none ∧
      after.choices = .branch alternative :: older ∧
      LiveBranchCheckpoint anchor after alternative [] older := by
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := { state.control with current := rest }
    choices := .branch alternative :: older
  }
  refine ⟨after, cutStep_retains_suffix state newer (.branch alternative :: older)
    rest certificate.occurrence cutDepth, rfl, ?_⟩
  rcases certificate with ⟨saved, _⟩
  refine ⟨?_, rfl⟩
  exact ⟨saved.checkpoint, saved.history, saved.wellFormed,
    saved.wellShaped, by simp [after, saved.floorZero]⟩

/-- At the boundary below a live branch, cut consumes that branch and every
newer choice while retaining exactly the older caller suffix.  This is the
intentional counterpart to `cutStep_preserves`: a discarded occurrence is
removed by the shared engine rather than being left as reusable evidence. -/
theorem LiveBranchCheckpoint.cutStep_prunes
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : LiveBranchCheckpoint anchor state alternative newer older)
    (rest : List Instruction)
    (cutDepth : state.control.cutDepth = older.length) :
    ∃ after,
      cutStep state rest = .next after none ∧
      after.choices = older := by
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := { state.control with current := rest }
    choices := older
  }
  refine ⟨after, cutStep_retains_suffix state (newer ++ [.branch alternative])
    older rest ?_ cutDepth, rfl⟩
  simpa using certificate.occurrence

/-- Entering a hard conditional is ordinary branch ownership on the shared
stack: its else continuation is a live branch, while the sole extra frame
carries the pre-conditional commit boundary.  No conditional-specific choice
store is introduced. -/
theorem ifThenElseStep_creates_live_branch
    (state : StateCore σ Instruction SourceClause)
    (condition thenBranch elseBranch rest : List Instruction)
    (wellFormed : state.memory.heap.WellFormed)
    (wellShaped : state.memory.heap.WellShaped)
    (floorZero : state.persistentHeapFloor = 0) :
    ∃ alternative after,
      ifThenElseStep state condition thenBranch elseBranch rest = .next after none ∧
      after.control.current = condition ∧
      after.control.cutDepth = state.choices.length + 1 ∧
      after.control.frames = {
        continuation := thenBranch ++ rest
        callerCutDepth := state.control.cutDepth
        commit := .hard state.choices.length
      } :: state.control.frames ∧
      alternative.control.current = elseBranch ++ rest ∧
      LiveBranchCheckpoint state.memory after alternative [] state.choices := by
  let alternative : BranchChoiceCore σ Instruction := {
    checkpoint := state.memory.checkpoint
    control := {
      current := elseBranch ++ rest
      cutDepth := state.control.cutDepth
      frames := state.control.frames
    }
  }
  let frame : ReturnFrameCore σ Instruction := {
    continuation := thenBranch ++ rest
    callerCutDepth := state.control.cutDepth
    commit := .hard state.choices.length
  }
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := {
      current := condition
      cutDepth := state.choices.length + 1
      frames := frame :: state.control.frames
    }
    choices := .branch alternative :: state.choices
  }
  refine ⟨alternative, after, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨⟨rfl, .refl state.memory, wellFormed, wellShaped, floorZero⟩, rfl⟩

/-- Completing a hard conditional consumes its live else branch and every
condition-local choice while retaining exactly the older caller suffix.  This
uses the shared frame commit transition, not a conditional-private pruning
operation. -/
theorem LiveBranchCheckpoint.emptyCurrentStep_hardCommit
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : LiveBranchCheckpoint anchor state alternative newer older)
    (frame : ReturnFrameCore σ Instruction)
    (frames : List (ReturnFrameCore σ Instruction))
    (frameStack : state.control.frames = frame :: frames)
    (noCollection : frame.collection = none)
    (noTransaction : frame.transaction = none)
    (hardCommit : frame.commit = .hard older.length) :
    ∃ after,
      emptyCurrentStep state = .next after none ∧
      after.choices = older := by
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := {
      current := frame.continuation
      cutDepth := frame.callerCutDepth
      frames
    }
    choices := older
  }
  refine ⟨after, ?_, rfl⟩
  have valid : older.length ≤ state.choices.length := by
    rw [certificate.occurrence]
    simp [List.length_append]
    omega
  have committed := emptyCurrentStep_commit_of_depth state frame frames
    older.length frameStack noCollection noTransaction hardCommit valid
  have retained : retainBottom older.length state.choices = older := by
    rw [certificate.occurrence]
    exact retainBottom_after_branch newer older (.branch alternative)
  rw [retained] at committed
  simpa [after] using committed

/-- A hard return-frame commit retains an arbitrary older choice suffix.  This
is the shared frame law used by `once/1` as well as hard conditionals; it does
not know or care which instruction placed the frame on the stack. -/
theorem emptyCurrentStep_hardCommit_retains_suffix
    (state : StateCore σ Instruction SourceClause)
    (frame : ReturnFrameCore σ Instruction)
    (frames : List (ReturnFrameCore σ Instruction))
    (newer older : List (ChoicePointCore σ Instruction SourceClause))
    (frameStack : state.control.frames = frame :: frames)
    (noCollection : frame.collection = none)
    (noTransaction : frame.transaction = none)
    (hardCommit : frame.commit = .hard older.length)
    (choices : state.choices = newer ++ older) :
    emptyCurrentStep state =
      .next {
        state with
        control := {
          current := frame.continuation
          cutDepth := frame.callerCutDepth
          frames
        }
        choices := older
      } none := by
  have valid : older.length ≤ state.choices.length := by
    rw [choices]
    simp [List.length_append]
  have committed := emptyCurrentStep_commit_of_depth state frame frames
    older.length frameStack noCollection noTransaction hardCommit valid
  have retained : retainBottom older.length state.choices = older := by
    rw [choices]
    exact ScopedCommit.retainBottom_append newer older
  rw [retained] at committed
  exact committed

/-- Entering a soft conditional creates a distinct live `.softElse`
delimiter.  It shares the canonical heap and choice stack with ordinary
branches, but its return frame records a soft rather than hard commitment. -/
theorem softIfThenElseStep_creates_checkpoint
    (state : StateCore σ Instruction SourceClause)
    (condition thenBranch elseBranch rest : List Instruction)
    (wellFormed : state.memory.heap.WellFormed)
    (wellShaped : state.memory.heap.WellShaped)
    (floorZero : state.persistentHeapFloor = 0) :
    ∃ alternative after,
      softIfThenElseStep state condition thenBranch elseBranch rest =
        .next after none ∧
      after.control.current = condition ∧
      after.control.cutDepth = state.choices.length + 1 ∧
      after.control.frames = {
        continuation := thenBranch ++ rest
        callerCutDepth := state.control.cutDepth
        commit := .soft state.choices.length
      } :: state.control.frames ∧
      alternative.control.current = elseBranch ++ rest ∧
      SoftElseCheckpoint state.memory after alternative [] state.choices := by
  let alternative : BranchChoiceCore σ Instruction := {
    checkpoint := state.memory.checkpoint
    control := {
      current := elseBranch ++ rest
      cutDepth := state.control.cutDepth
      frames := state.control.frames
    }
  }
  let frame : ReturnFrameCore σ Instruction := {
    continuation := thenBranch ++ rest
    callerCutDepth := state.control.cutDepth
    commit := .soft state.choices.length
  }
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := {
      current := condition
      cutDepth := state.choices.length + 1
      frames := frame :: state.control.frames
    }
    choices := .softElse (some alternative) :: state.choices
  }
  refine ⟨alternative, after, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨⟨rfl, .refl state.memory, wellFormed, wellShaped, floorZero⟩, rfl⟩

/-- A successful soft conditional disables else while retaining the marker
at its original depth. All newer condition and older caller alternatives
remain available. -/
theorem SoftElseCheckpoint.emptyCurrentStep_softCommit
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {newer older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : SoftElseCheckpoint anchor state alternative newer older)
    (frame : ReturnFrameCore σ Instruction)
    (frames : List (ReturnFrameCore σ Instruction))
    (frameStack : state.control.frames = frame :: frames)
    (noCollection : frame.collection = none)
    (noTransaction : frame.transaction = none)
    (softCommit : frame.commit = .soft older.length) :
    ∃ after,
      emptyCurrentStep state = .next after none ∧
      after.choices = newer ++ .softElse none :: older := by
  let after : StateCore σ Instruction SourceClause := {
    state with
    control := {
      current := frame.continuation
      cutDepth := frame.callerCutDepth
      frames
    }
    choices := newer ++ .softElse none :: older
  }
  refine ⟨after, ?_, rfl⟩
  simpa [after] using emptyCurrentStep_soft_of_marker state frame frames newer
    older (some alternative) frameStack noCollection noTransaction softCommit
    certificate.occurrence

/-- If a soft condition has no answer, popping its newest delimiter restores
the exact entry heap and resumes the stored else continuation. -/
theorem SoftElseCheckpoint.backtrackStep
    [DecidableEq σ.scoped.vars]
    {anchor : Memory σ.scoped}
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : SoftElseCheckpoint anchor state alternative [] older) :
    backtrackStep state =
      .next {
        state with
        memory := anchor
        control := alternative.control
        choices := older
        phase := .dispatch
      } none :=
  RuntimeQuery.backtrackStep_softElse_of_restore state alternative older anchor
    (by simpa using certificate.occurrence) certificate.saved.restore_exact

/-- Backtracking through a certified newest branch restores its exact saved
memory and installs its saved right continuation.  Thus branch restoration is
not merely an operational test: it is tied to the same heap-history theorem
used for ordinary clause retries. -/
theorem backtrackStep_branch_of_checkpoint
    [DecidableEq σ.scoped.vars]
    {state : StateCore σ Instruction SourceClause}
    {alternative : BranchChoiceCore σ Instruction}
    {older : List (ChoicePointCore σ Instruction SourceClause)}
    (certificate : BranchCheckpoint anchor state alternative)
    (choices : state.choices = .branch alternative :: older) :
    backtrackStep state =
      .next {
        state with
        memory := anchor
        control := alternative.control
        choices := older
        phase := .dispatch
      } none :=
  RuntimeQuery.backtrackStep_branch_of_restore state alternative older
    anchor choices certificate.restore_exact

end RuntimeBranchInvariant
end Mettapedia.Logic.LP
