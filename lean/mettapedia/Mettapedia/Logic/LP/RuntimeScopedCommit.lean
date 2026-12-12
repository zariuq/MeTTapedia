module

public import Mettapedia.Logic.LP.RuntimeQuery

/-!
# Scoped commitment on the LP choice stack

The LP runtime stores a scope as the depth of its caller's alternatives.
The interpretation of that suffix is the saved failure continuation of
`ScopedCommit.eval`. The proofs use the runtime's actual transitions for
cut, disjunction, meta-call, return and checkpoint restoration.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeScopedCommit

open Mettapedia.Machines
open RuntimeQuery RuntimeTerm

universe w r

variable {σ : LPSignature} {Instruction SourceClause : Type*}

/-- The runtime cut realizes delimited commitment for every continuation and
every interpretation of real choice entries. The live heap and its trail
become the continuation's local state. The world is threaded through unchanged
across the cut itself. -/
theorem cutStep_realizes_commit {World : Type w} {Result : Type r}
    (state : StateCore σ Instruction SourceClause)
    (newer caller : List (ChoicePointCore σ Instruction SourceClause))
    (rest : List Instruction)
    (stack : state.choices = newer ++ caller)
    (depth : state.control.cutDepth = caller.length)
    (body : ScopedCommit.Body (Memory σ.scoped) World)
    (success : ScopedCommit.Success (Memory σ.scoped) World Result)
    (resume : List (ChoicePointCore σ Instruction SourceClause) →
      ScopedCommit.Failure World Result) :
    ∃ after, cutStep state rest = .next after none ∧
      after.control.current = rest ∧ after.choices = caller ∧
      after.memory = state.memory ∧ after.nextScope = state.nextScope ∧
      ∀ world,
        ScopedCommit.eval (.commit body) state.memory success
            (resume state.choices) (resume caller) world =
          ScopedCommit.eval body after.memory success
            (resume after.choices) (resume caller) world := by
  let after : StateCore σ Instruction SourceClause :=
    { state with control := { state.control with current := rest }, choices := caller }
  refine ⟨after, cutStep_retains_suffix state newer caller rest stack depth,
    rfl, rfl, rfl, rfl, ?_⟩
  intro world
  rw [stack]
  simpa only [after, ScopedCommit.retainBottom_append] using
    ScopedCommit.eval_commit_stack body state.memory success resume newer caller world

/-- Adding a disjunct leaves the enclosing delimiter in force. A cut at the
start of the left arm removes the right arm and all the other choices since
that delimiter, preserving the left arm's continuation. -/
theorem branch_cut {state : StateCore σ Instruction SourceClause}
    (cut : Instruction) (left right rest : List Instruction)
    (newer caller : List (ChoicePointCore σ Instruction SourceClause))
    (stack : state.choices = newer ++ caller)
    (depth : state.control.cutDepth = caller.length) :
    ∃ chosen, branchStep state (cut :: left) right rest = .next chosen none ∧
      chosen.control.current = cut :: (left ++ rest) ∧
      cutStep chosen (left ++ rest) =
        .next { state with
          control := { state.control with current := left ++ rest }
          choices := caller } none := by
  let alternative : BranchChoiceCore σ Instruction :=
    ⟨state.memory.checkpoint, { state.control with current := right ++ rest }⟩
  let chosen : StateCore σ Instruction SourceClause :=
    { state with
      control := { state.control with current := cut :: (left ++ rest) }
      choices := .branch alternative :: state.choices }
  refine ⟨chosen, rfl, rfl, ?_⟩
  exact cutStep_retains_suffix chosen (.branch alternative :: newer) caller
    (left ++ rest) (by simp only [chosen, stack, List.cons_append]) depth

/-- Successful meta-call decoding installs a delimiter before the operand
starts. If the operand reaches a cut, followed by a return, the caller
retains its exact alternatives and recovers its own cut depth. The heap and
fresh-scope supply reached inside the call are carried back. -/
theorem metaCall_cut_return
    (state : StateCore σ Instruction SourceClause)
    (decoder : MetaCallDecoder σ Instruction) (request : MetaCallRequest)
    (goals rest : List Instruction)
    (decoded : decoder.decode state.memory.heap request = .ok (.goals goals))
    (newer : List (ChoicePointCore σ Instruction SourceClause))
    (memory : Memory σ.scoped) (nextScope : Nat) :
    ∃ entered, metaCallStep decoder state request rest = .next entered none ∧
      let reached := {
        entered with
        memory
        nextScope
        choices := newer ++ entered.choices
        phase := .dispatch
      }
      ∃ committed, cutStep reached [] = .next committed none ∧
        emptyCurrentStep committed =
          .next {
            state with
            memory
            nextScope
            phase := .dispatch
            control := { state.control with current := rest }
          } none := by
  let frame : ReturnFrameCore σ Instruction :=
    { continuation := rest, callerCutDepth := state.control.cutDepth }
  let entered : StateCore σ Instruction SourceClause :=
    { state with control := ⟨goals, state.choices.length, frame :: state.control.frames⟩ }
  let reached : StateCore σ Instruction SourceClause := {
    entered with
    memory
    nextScope
    choices := newer ++ entered.choices
    phase := .dispatch
  }
  let committed := { reached with
    control := { reached.control with current := [] }, choices := state.choices }
  refine ⟨entered, metaCallStep_exact decoder state request rest goals decoded,
    committed, cutStep_retains_suffix reached newer state.choices [] rfl rfl, ?_⟩
  simp [committed, reached, entered, frame, emptyCurrentStep]

/-- The first named clause runs under the depth captured by predicate
entry. After successful head unification, a leading cut removes the
remaining clause cursor and keeps the caller's actual alternatives. -/
theorem predicate_cut [DecidableEq σ.relationSymbols] [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols]
    (caller : StateCore σ Instruction SourceClause)
    (materializer : ClauseMaterializer σ Instruction SourceClause)
    (goal : RuntimeMaterialize.RuntimeAtom σ.scoped)
    (clause : SourceClause) (later : List SourceClause)
    (cut : Instruction) (body rest : List Instruction)
    (copied : MaterializedBody σ Instruction)
    (selected : RuntimeClauseEntry.Entered σ.scoped (List Instruction))
    (materialized : materializer.materialize caller.memory caller.nextScope clause = .ok copied)
    (matched : RuntimeClauseEntry.enter goal copied.head copied.memory copied.body = .ok selected)
    (ordinary : copied.headMatch = .unify)
    (startsWithCut : selected.body = cut :: body)
    (bindings : Memory σ.scoped) :
    ∃ entered cursor trying attempt running,
      callStep caller goal (clause :: later) rest = .next entered none ∧
      entered.phase = .select cursor ∧
      selectStep materializer entered cursor = .next trying none ∧
      trying.phase = .unifying attempt selected.unifier ∧
      unifyingStep trying attempt (.terminal (.success bindings)) = .next running none ∧
      running.control.current = cut :: body ∧
      ∃ after, cutStep running body = .next after none ∧
        after.control.current = body ∧ after.choices = caller.choices ∧
        after.memory = bindings ∧ after.nextScope = caller.nextScope + 1 := by
  let frame : ReturnFrameCore σ Instruction :=
    { continuation := rest, callerCutDepth := caller.control.cutDepth }
  let cursor : ClauseCursorCore σ Instruction SourceClause :=
    ⟨caller.memory.checkpoint, goal, clause :: later, caller.choices.length,
      frame :: caller.control.frames⟩
  let entered : StateCore σ Instruction SourceClause := { caller with phase := .select cursor }
  let attempt : AttemptCore σ Instruction :=
    { body := selected.body, cutDepth := cursor.cutDepth, frames := cursor.frames }
  let trying : StateCore σ Instruction SourceClause := {
    entered with
    memory := selected.memory
    choices := replacementChoices cursor later entered.choices
    nextScope := entered.nextScope + 1
    phase := .unifying attempt selected.unifier
  }
  let running : StateCore σ Instruction SourceClause := {
    trying with
    memory := bindings
    control := ⟨attempt.body, attempt.cutDepth, attempt.frames⟩
    phase := .dispatch
  }
  refine ⟨entered, cursor, trying, attempt, running, rfl, rfl, ?_, rfl, ?_,
    startsWithCut, ?_⟩
  · simp [trying, entered, cursor, attempt, selectStep, materialized, matched, ordinary]
  · exact unifyingStep_ordinary_success trying attempt bindings
  · let after : StateCore σ Instruction SourceClause :=
      { running with control := { running.control with current := body }, choices := caller.choices }
    obtain ⟨newer, stack⟩ : ∃ newer, running.choices = newer ++ caller.choices := by
      cases later with
      | nil => exact ⟨[], rfl⟩
      | cons clause later => exact ⟨[.clause { cursor with clauses := clause :: later }], rfl⟩
    exact ⟨after, cutStep_retains_suffix running newer caller.choices body stack rfl,
      rfl, rfl, rfl, rfl⟩

/-- If the remainder of the committed branch fails, resumption of the first
caller branch uses the checkpoint originally saved by that branch. Cutting
itself kept the live heap, whereas retry restores the checkpoint. -/
theorem cut_then_backtrack [DecidableEq σ.scoped.vars]
    (state : StateCore σ Instruction SourceClause)
    (newer older : List (ChoicePointCore σ Instruction SourceClause))
    (alternative : BranchChoiceCore σ Instruction) (rest : List Instruction)
    (stack : state.choices = newer ++ .branch alternative :: older)
    (depth : state.control.cutDepth = (.branch alternative :: older).length)
    (memory : Memory σ.scoped)
    (restored : state.memory.restorePreserving state.persistentHeapFloor
      alternative.checkpoint = .ok memory) :
    ∃ committed, cutStep state rest = .next committed none ∧
      backtrackStep { committed with phase := .backtrack } =
        .next { state with
          memory, control := alternative.control, choices := older, phase := .dispatch } none := by
  let committed : StateCore σ Instruction SourceClause :=
    { state with
      control := { state.control with current := rest }
      choices := .branch alternative :: older }
  refine ⟨committed, cutStep_retains_suffix state newer (.branch alternative :: older)
    rest stack depth, ?_⟩
  simp only [committed, backtrackStep, resumeBranchStep, restored]

end Mettapedia.Logic.LP.RuntimeScopedCommit
