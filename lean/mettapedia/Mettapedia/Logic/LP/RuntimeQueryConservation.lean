module

public import Mettapedia.Logic.LP.RuntimeQuery

/-!
# Conservation across `RuntimeQuery.stepCore` realizations

`RuntimeQuery.stepCore` is the one search engine shared by the LP and typed
Prolog frontiers.  This file proves that changing only the instruction and
source-clause representations cannot change execution when classification and
materialization commute with those representation maps.

The theorem is deliberately about the executable `stepCore` itself.  It does
not introduce a second transition relation or restate resolution semantics.
-/


@[expose] public section

namespace Mettapedia.Logic.LP.RuntimeQuery

open RuntimeTerm RuntimeMaterialize

namespace Conservation

open Mettapedia.Machines

variable {sigma : LPSignature}
variable {Instruction₁ Instruction₂ SourceClause₁ SourceClause₂ : Type*}

/-- Map the recovery payload of one catch delimiter. -/
def mapCatchHandler (instruction : Instruction₁ → Instruction₂)
    (handler : CatchHandlerCore sigma Instruction₁) :
    CatchHandlerCore sigma Instruction₂ where
  checkpoint := handler.checkpoint
  choiceDepth := handler.choiceDepth
  catcher := handler.catcher
  recovery := handler.recovery.map instruction

/-- Map a saved continuation without changing its cut depth. -/
def mapReturnFrame (instruction : Instruction₁ → Instruction₂)
    (frame : ReturnFrameCore sigma Instruction₁) :
    ReturnFrameCore sigma Instruction₂ where
  continuation := frame.continuation.map instruction
  callerCutDepth := frame.callerCutDepth
  commit := frame.commit
  handler := frame.handler.map (mapCatchHandler instruction)
  collection := frame.collection
  transaction := frame.transaction

/-- Map the instruction payloads retained by catcher selection. -/
def mapCatchTarget (instruction : Instruction₁ → Instruction₂)
    (target : CatchTargetCore sigma Instruction₁) :
    CatchTargetCore sigma Instruction₂ where
  frame := mapReturnFrame instruction target.frame
  handler := mapCatchHandler instruction target.handler
  outerFrames := target.outerFrames.map (mapReturnFrame instruction)

def mapCatchSelection (instruction : Instruction₁ → Instruction₂)
    (selection : CatchSelectionCore sigma Instruction₁) :
    CatchSelectionCore sigma Instruction₂ where
  packet := selection.packet
  target := mapCatchTarget instruction selection.target
  throwMemory := selection.throwMemory
  packetRoot := selection.packetRoot

def mapTransactionTarget (instruction : Instruction₁ → Instruction₂)
    (target : TransactionTargetCore sigma Instruction₁) :
    TransactionTargetCore sigma Instruction₂ where
  frame := mapReturnFrame instruction target.frame
  handler := target.handler
  outerFrames := target.outerFrames.map (mapReturnFrame instruction)

def mapExceptionBoundary (instruction : Instruction₁ → Instruction₂) :
    ExceptionBoundaryCore sigma Instruction₁ →
      ExceptionBoundaryCore sigma Instruction₂
  | .catcher target => .catcher (mapCatchTarget instruction target)
  | .transaction target =>
      .transaction (mapTransactionTarget instruction target)

/-- Catcher search depends only on frame position and therefore commutes with
instruction representation changes. -/
@[simp]
theorem findCatchTarget_map (instruction : Instruction₁ → Instruction₂)
    (frames : List (ReturnFrameCore sigma Instruction₁)) :
    findCatchTarget (frames.map (mapReturnFrame instruction)) =
      (findCatchTarget frames).map (mapCatchTarget instruction) := by
  induction frames with
  | nil => rfl
  | cons frame outer inductionHypothesis =>
      cases hHandler : frame.handler with
      | none =>
          simp [findCatchTarget, mapReturnFrame, hHandler,
            inductionHypothesis]
      | some handler =>
          simp [findCatchTarget, mapReturnFrame, mapCatchTarget,
            mapCatchHandler, hHandler]

@[simp]
theorem findExceptionBoundary_map
    (instruction : Instruction₁ → Instruction₂)
    (frames : List (ReturnFrameCore sigma Instruction₁)) :
    findExceptionBoundary (frames.map (mapReturnFrame instruction)) =
      (findExceptionBoundary frames).map (mapExceptionBoundary instruction) := by
  induction frames with
  | nil => rfl
  | cons frame outer inductionHypothesis =>
      cases hHandler : frame.handler with
      | some handler =>
          simp [findExceptionBoundary, mapReturnFrame, mapExceptionBoundary,
            mapCatchTarget, mapCatchHandler, hHandler]
      | none =>
          cases hTransaction : frame.transaction with
          | some handler =>
              simp [findExceptionBoundary, mapReturnFrame,
                mapExceptionBoundary, mapTransactionTarget, hHandler,
                hTransaction]
          | none =>
              simp [findExceptionBoundary, mapReturnFrame, hHandler,
                hTransaction, inductionHypothesis]

/-- Map only the instruction payload of backtrackable control. -/
def mapControl (instruction : Instruction₁ → Instruction₂)
    (control : ControlCore sigma Instruction₁) :
    ControlCore sigma Instruction₂ where
  current := control.current.map instruction
  cutDepth := control.cutDepth
  frames := control.frames.map (mapReturnFrame instruction)

/-- Map the two language-owned payloads of a frozen clause cursor. -/
def mapCursor (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (cursor : ClauseCursorCore sigma Instruction₁ SourceClause₁) :
    ClauseCursorCore sigma Instruction₂ SourceClause₂ where
  checkpoint := cursor.checkpoint
  goal := cursor.goal
  clauses := cursor.clauses.map sourceClause
  cutDepth := cursor.cutDepth
  frames := cursor.frames.map (mapReturnFrame instruction)

/-- Map a saved structured-control alternative without changing its owned
checkpoint. -/
def mapBranchChoice (instruction : Instruction₁ → Instruction₂)
    (alternative : BranchChoiceCore sigma Instruction₁) :
    BranchChoiceCore sigma Instruction₂ where
  checkpoint := alternative.checkpoint
  control := mapControl instruction alternative.control

def mapTransactionChoice (instruction : Instruction₁ → Instruction₂)
    (boundary : TransactionChoiceCore sigma Instruction₁) :
    TransactionChoiceCore sigma Instruction₂ where
  checkpoint := boundary.checkpoint
  control := mapControl instruction boundary.control

/-- Map the transferred outer continuation of a collection sentinel while
leaving its detached answers and list encoding unchanged. -/
def mapCollectionChoice (instruction : Instruction₁ → Instruction₂)
    (boundary : CollectionChoiceCore sigma Instruction₁) :
    CollectionChoiceCore sigma Instruction₂ where
  checkpoint := boundary.checkpoint
  template := boundary.template
  bag := boundary.bag
  encoding := boundary.encoding
  continuation := boundary.continuation.map instruction
  callerCutDepth := boundary.callerCutDepth
  outerFrames := boundary.outerFrames.map (mapReturnFrame instruction)
  reversed := boundary.reversed

/-- Map the saved continuation of a database-clause cursor while leaving its
stable references, canonical clause terms, and success action unchanged. -/
def mapDatabaseClauseCursor (instruction : Instruction₁ → Instruction₂)
    (cursor : DatabaseClauseCursorCore sigma Instruction₁) :
    DatabaseClauseCursorCore sigma Instruction₂ where
  checkpoint := cursor.checkpoint
  pattern := cursor.pattern
  candidates := cursor.candidates
  control := mapControl instruction cursor.control
  action := cursor.action

/-- Map either resource kind in the one canonical choice stack. -/
def mapChoicePoint (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂) :
    ChoicePointCore sigma Instruction₁ SourceClause₁ →
      ChoicePointCore sigma Instruction₂ SourceClause₂
  | .clause cursor => .clause (mapCursor instruction sourceClause cursor)
  | .branch alternative => .branch (mapBranchChoice instruction alternative)
  | .softElse alternative =>
      .softElse (alternative.map (mapBranchChoice instruction))
  | .collection boundary =>
      .collection (mapCollectionChoice instruction boundary)
  | .transaction boundary =>
      .transaction (mapTransactionChoice instruction boundary)
  | .databaseClause cursor =>
      .databaseClause (mapDatabaseClauseCursor instruction cursor)

/-- Recording a private collection answer changes only the sentinel's detached
answer list and therefore commutes with instruction and clause representation
changes. -/
@[simp]
theorem recordCollectionChoice_map
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (mark : Nat) (answer : Term sigma.scoped)
    (choices : List (ChoicePointCore sigma Instruction₁ SourceClause₁)) :
    recordCollectionChoice mark answer
        (choices.map (mapChoicePoint instruction sourceClause)) =
      (recordCollectionChoice mark answer choices).map
        (List.map (mapChoicePoint instruction sourceClause)) := by
  induction choices with
  | nil => rfl
  | cons choice older ih =>
      simp only [List.map_cons, recordCollectionChoice, List.length_map]
      by_cases h : older.length = mark
      · simp [h]
        cases choice <;> rfl
      · simp only [h, ite_false]
        rw [ih]
        cases recordCollectionChoice mark answer older <;> rfl

@[simp]
theorem closeTransactionChoice_map
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (mark : Nat)
    (choices : List (ChoicePointCore sigma Instruction₁ SourceClause₁)) :
    closeTransactionChoice mark
        (choices.map (mapChoicePoint instruction sourceClause)) =
      (closeTransactionChoice mark choices).map
        (List.map (mapChoicePoint instruction sourceClause)) := by
  induction choices with
  | nil => rfl
  | cons choice older ih =>
      simp only [List.map_cons, closeTransactionChoice, List.length_map]
      by_cases h : older.length = mark
      · simp [h]
        cases choice <;> rfl
      · simp [h, ih]

/-- Committing a soft-conditional delimiter is independent of the instruction
and source-clause representation. -/
@[simp]
theorem commitSoftElse_map
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (mark : Nat)
    (choices : List (ChoicePointCore sigma Instruction₁ SourceClause₁)) :
    commitSoftElse mark
        (choices.map (mapChoicePoint instruction sourceClause)) =
      (commitSoftElse mark choices).map
        (mapChoicePoint instruction sourceClause) := by
  induction choices with
  | nil => rfl
  | cons choice older ih =>
      simp only [List.map_cons, commitSoftElse, List.length_map]
      by_cases h : older.length = mark
      · simp [h]
        cases choice <;> rfl
      · simp [h, ih]

/-- Map a selected clause body while retaining the canonical unifier state. -/
def mapAttempt (instruction : Instruction₁ → Instruction₂)
    (attempt : AttemptCore sigma Instruction₁) :
    AttemptCore sigma Instruction₂ where
  body := attempt.body.map instruction
  cutDepth := attempt.cutDepth
  frames := attempt.frames.map (mapReturnFrame instruction)
  singleSided := attempt.singleSided
  onSuccess := attempt.onSuccess

/-- Map one phase of the shared machine. -/
def mapPhase (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂) :
    PhaseCore sigma Instruction₁ SourceClause₁ →
      PhaseCore sigma Instruction₂ SourceClause₂
  | .dispatch => .dispatch
  | .select cursor => .select (mapCursor instruction sourceClause cursor)
  | .unifying attempt machine => .unifying (mapAttempt instruction attempt) machine
  | .raising packet => .raising packet
  | .catchSelecting selection machine =>
      .catchSelecting (mapCatchSelection instruction selection) machine
  | .catchRecovering selection machine =>
      .catchRecovering (mapCatchSelection instruction selection) machine
  | .databaseClauseSelect cursor =>
      .databaseClauseSelect (mapDatabaseClauseCursor instruction cursor)
  | .backtrack => .backtrack
  | .afterAnswer => .afterAnswer

/-- Representation change on a live state.  Memory, observations, checkpoints,
query roots, and the persistent scope supply are definitionally unchanged. -/
def mapState (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁) :
    StateCore sigma Instruction₂ SourceClause₂ where
  memory := state.memory
  control := mapControl instruction state.control
  choices := state.choices.map (mapChoicePoint instruction sourceClause)
  queryCheckpoint := state.queryCheckpoint
  queryVarMap := state.queryVarMap
  nextScope := state.nextScope
  persistentHeapFloor := state.persistentHeapFloor
  phase := mapPhase instruction sourceClause state.phase

/-- Representation change on the narrow output of clause materialization. -/
def mapMaterializedBody (instruction : Instruction₁ → Instruction₂)
    (body : MaterializedBody sigma Instruction₁) :
    MaterializedBody sigma Instruction₂ where
  memory := body.memory
  head := body.head
  body := body.body.map instruction
  headMatch := body.headMatch

/-- Representation change on the narrow output of query materialization. -/
def mapMaterializedQuery (instruction : Instruction₁ → Instruction₂)
    (query : MaterializedQuery sigma Instruction₁) :
    MaterializedQuery sigma Instruction₂ where
  memory := query.memory
  current := query.current.map instruction
  varMap := query.varMap

/-- Representation change on a classifier result.  Branch payloads are mapped,
while choice creation, ordering, checkpointing, and resumption remain owned by
the shared engine. -/
def mapDispatchAction (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂) :
    DispatchAction sigma Instruction₁ SourceClause₁ →
      DispatchAction sigma Instruction₂ SourceClause₂
  | .call goal clauses => .call goal (clauses.map sourceClause)
  | .fail => .fail
  | .cut => .cut
  | .branch left right =>
      .branch (left.map instruction) (right.map instruction)
  | .ifThenElse condition thenBranch elseBranch =>
      .ifThenElse (condition.map instruction) (thenBranch.map instruction)
        (elseBranch.map instruction)
  | .softIfThenElse condition thenBranch elseBranch =>
      .softIfThenElse (condition.map instruction) (thenBranch.map instruction)
        (elseBranch.map instruction)
  | .once goals => .once (goals.map instruction)
  | .transaction goals => .transaction (goals.map instruction)
  | .findall template generator bag encoding =>
      .findall template (generator.map instruction) bag encoding
  | .metaCall request => .metaCall request
  | .dcgCall body input rest => .dcgCall body input rest
  | .format request decoder => .format request decoder
  | .textConversion text codes decoder =>
      .textConversion text codes decoder
  | .binaryTest left right decoder =>
      .binaryTest left right decoder
  | .termCompare result left right decoder encoding =>
      .termCompare result left right decoder encoding
  | .sort decoder => .sort decoder
  | .listLength listRoot lengthRoot encoding =>
      .listLength listRoot lengthRoot encoding
  | .predicateDefined indicatorRoot candidates encoding =>
      .predicateDefined indicatorRoot candidates encoding
  | .catch guarded catcher recovery =>
      .catch (guarded.map instruction) catcher (recovery.map instruction)
  | .throw ball unboundError => .throw ball unboundError
  | .unify left right => .unify left right
  | .termTest address test => .termTest address test
  | .termRelation left right relation expected =>
      .termRelation left right relation expected
  | .univ termRoot listRoot encoding =>
      .univ termRoot listRoot encoding
  | .copyTerm sourceRoot targetRoot =>
      .copyTerm sourceRoot targetRoot
  | .termVariables termRoot variablesRoot encoding =>
      .termVariables termRoot variablesRoot encoding
  | .numberVariables termRoot startRoot endRoot optionsRoot decoder =>
      .numberVariables termRoot startRoot endRoot optionsRoot decoder
  | .termHash termRoot hashRoot encoding =>
      .termHash termRoot hashRoot encoding
  | .functor termRoot nameRoot arityRoot encoding =>
      .functor termRoot nameRoot arityRoot encoding
  | .integerIs resultRoot expressionRoot encoding =>
      .integerIs resultRoot expressionRoot encoding
  | .integerCompare leftRoot rightRoot comparison encoding =>
      .integerCompare leftRoot rightRoot comparison encoding
  | .database request => .database request
  | .error reason => .error reason

/-- Representation change on one shared-machine result. -/
def mapStepResult (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂) :
    StepResultCore sigma Instruction₁ SourceClause₁ →
      StepResultCore sigma Instruction₂ SourceClause₂
  | .next state observation =>
      .next (mapState instruction sourceClause state) observation
  | .databaseRequest request state =>
      .databaseRequest request (mapState instruction sourceClause state)
  | .terminal result => .terminal result

/-- Privately capturing one generator answer is representation-independent:
the shared engine reads the same heap, advances the same persistent scope, and
updates the same positional collection sentinel. -/
theorem collectAnswerStep_conserves
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (handler : CollectionHandlerCore sigma) :
    collectAnswerStep (mapState instruction sourceClause state) handler =
      mapStepResult instruction sourceClause
        (collectAnswerStep state handler) := by
  rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  cases hCapture : RuntimeException.capture memory.heap handler.template with
  | error error =>
      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
        simp [collectAnswerStep, mapState, mapControl, mapPhase,
          mapStepResult, failWith, closeMemory, hCapture, hCleanup]
  | ok packet =>
      cases hRecord : recordCollectionChoice handler.choiceDepth
          (packet.freshTerm nextScope) choices with
      | none =>
          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
            simp [collectAnswerStep, mapState, mapControl, mapPhase,
              mapStepResult, failWith, closeMemory,
              hCapture, hRecord, hCleanup]
      | some updated =>
          simp [collectAnswerStep, mapState, mapControl, mapPhase,
            mapStepResult, hCapture, hRecord]

/-- Exhausting a collection restores and materializes the same finite answer
list on either representation; only the saved instruction continuation is
mapped. -/
theorem finalizeCollectionStep_conserves [DecidableEq sigma.scoped.vars]
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (boundary : CollectionChoiceCore sigma Instruction₁)
    (older : List (ChoicePointCore sigma Instruction₁ SourceClause₁)) :
    finalizeCollectionStep (mapState instruction sourceClause state)
        (mapCollectionChoice instruction boundary)
        (older.map (mapChoicePoint instruction sourceClause)) =
      mapStepResult instruction sourceClause
        (finalizeCollectionStep state boundary older) := by
  rcases state with ⟨stateMemory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  cases hRestore : stateMemory.restorePreserving heapFloor boundary.checkpoint with
  | error error =>
      cases hCleanup : stateMemory.restorePreserving heapFloor checkpoint <;>
        simp [finalizeCollectionStep, mapState, mapControl, mapPhase,
          mapCollectionChoice, mapStepResult, failWith,
          closeMemory, hRestore, hCleanup]
  | ok restored =>
      cases hMaterialize : RuntimeMaterialize.materializeTerm restored
          (boundary.encoding.listTerm boundary.reversed.reverse) with
      | error error =>
          cases hCleanup : restored.restorePreserving heapFloor checkpoint <;>
            simp [finalizeCollectionStep, mapState, mapControl, mapPhase,
              mapCollectionChoice, mapStepResult, failWith,
              closeMemory, hRestore, hMaterialize, hCleanup]
      | ok result =>
          simp [finalizeCollectionStep, mapState, mapControl, mapPhase,
            mapCollectionChoice, mapAttempt,
            mapStepResult, hRestore, hMaterialize]

/-- Ordinary finite packet capture is independent of instruction and clause
representations. -/
theorem captureThrowStep_conserves
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (ball : Addr) :
    captureThrowStep (mapState instruction sourceClause state) ball =
      mapStepResult instruction sourceClause (captureThrowStep state ball) := by
  rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  cases hCapture : RuntimeException.capture memory.heap ball with
  | error error =>
      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
        simp [captureThrowStep, mapState, mapControl, mapPhase,
          mapStepResult, failWith, closeMemory, hCapture, hCleanup]
  | ok packet =>
      simp [captureThrowStep, mapState, mapControl, mapPhase,
        mapStepResult, hCapture]

/-- The engine-owned unbound-root check and its language-supplied packet also
commute with instruction and clause representation changes. -/
theorem throwStep_conserves
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (ball : Addr) (unboundError : Option (RuntimeException.Packet sigma)) :
    throwStep (mapState instruction sourceClause state) ball unboundError =
      mapStepResult instruction sourceClause
        (throwStep state ball unboundError) := by
  cases unboundError with
  | none =>
      simpa [throwStep] using
        captureThrowStep_conserves instruction sourceClause state ball
  | some errorPacket =>
      cases hDeref : state.memory.heap.deref ball with
      | error error =>
          simpa [throwStep, mapState, hDeref] using
            captureThrowStep_conserves instruction sourceClause state ball
      | ok result =>
          cases result with
          | variableCycle cycle =>
              simpa [throwStep, mapState, hDeref] using
                captureThrowStep_conserves instruction sourceClause state ball
          | root root =>
              cases hCell : state.memory.heap[root]? with
              | none =>
                  simpa [throwStep, mapState, hDeref, hCell] using
                    captureThrowStep_conserves instruction sourceClause state ball
              | some cell =>
                  cases cell with
                  | var identity link =>
                      cases link with
                      | none =>
                          simp [throwStep, mapState, mapControl, mapPhase,
                            mapStepResult, hDeref, hCell]
                      | some target =>
                          simpa [throwStep, mapState, hDeref, hCell] using
                            captureThrowStep_conserves instruction sourceClause
                              state ball
                  | const symbol =>
                      simpa [throwStep, mapState, hDeref, hCell] using
                        captureThrowStep_conserves instruction sourceClause
                          state ball
                  | app symbol arguments =>
                      simpa [throwStep, mapState, hDeref, hCell] using
                        captureThrowStep_conserves instruction sourceClause
                          state ball

/-- Exception unwind across a database transaction is representation-blind:
the checkpoint and persistent rollback request are engine-owned, while every
saved instruction payload is mapped structurally. -/
theorem rollbackTransactionException_conserves
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (packet : RuntimeException.Packet sigma)
    (target : TransactionTargetCore sigma Instruction₁) :
    rollbackTransactionException (mapState instruction sourceClause state)
        packet (mapTransactionTarget instruction target) =
      mapStepResult instruction sourceClause
        (rollbackTransactionException state packet target) := by
  rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  rcases target with ⟨frame, handler, outerFrames⟩
  cases hRestore : memory.restorePreserving heapFloor handler.checkpoint with
  | error error =>
      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
        simp [rollbackTransactionException, mapState, mapPhase, mapControl,
          mapTransactionTarget, mapReturnFrame, mapStepResult,
          failWith, closeMemory, hRestore, hCleanup]
  | ok restored =>
      cases hClose : closeTransactionChoice handler.choiceDepth choices with
      | none =>
          cases hCleanup : restored.restorePreserving heapFloor checkpoint <;>
            simp [rollbackTransactionException, mapState, mapPhase, mapControl,
              mapTransactionTarget, mapReturnFrame,
              mapStepResult, failWith, closeMemory, hRestore, hClose, hCleanup]
      | some remaining =>
          simp [rollbackTransactionException, mapState, mapPhase, mapControl,
            mapTransactionTarget, mapReturnFrame,
            mapStepResult, hRestore, hClose]

/-- Successful transaction close is likewise independent of language payloads:
the exact sentinel is consumed by position and the session receives the same
commit request on both representations. -/
theorem commitTransactionStep_conserves
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (frame : ReturnFrameCore sigma Instruction₁)
    (handler : TransactionHandlerCore)
    (frames : List (ReturnFrameCore sigma Instruction₁)) :
    commitTransactionStep (mapState instruction sourceClause state)
        (mapReturnFrame instruction frame) handler
        (frames.map (mapReturnFrame instruction)) =
      mapStepResult instruction sourceClause
        (commitTransactionStep state frame handler frames) := by
  rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  cases hClose : closeTransactionChoice handler.choiceDepth choices with
  | none =>
      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
        simp [commitTransactionStep, mapState, mapPhase, mapControl,
          mapStepResult, failWith, closeMemory,
          hClose, hCleanup]
  | some remaining =>
      simp [commitTransactionStep, mapState, mapPhase, mapControl,
        mapReturnFrame, mapStepResult, hClose]

set_option linter.unusedSimpArgs false in
theorem passException_conserves
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (selection : CatchSelectionCore sigma Instruction₁) :
    passException (mapState instruction sourceClause state)
        (mapCatchSelection instruction selection) =
      mapStepResult instruction sourceClause
        (passException state selection) := by
  rcases state with ⟨stateMemory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  rcases selection with ⟨packet, target, throwMemory, packetRoot⟩
  rcases target with ⟨frame, handler, outerFrames⟩
  cases hOuter : findExceptionBoundary outerFrames with
  | none =>
      cases hCleanup : throwMemory.restorePreserving heapFloor checkpoint <;>
        simp [passException, raiseUnhandled, mapState, mapPhase, mapControl,
          mapCatchSelection, mapCatchTarget, mapCatchHandler, mapReturnFrame,
          mapChoicePoint, mapStepResult, findExceptionBoundary_map, closeMemory,
          hOuter, hCleanup]
  | some boundary =>
      cases boundary with
      | catcher nextTarget =>
          simp [passException, mapState, mapPhase, mapControl,
            mapCatchSelection, mapCatchTarget, mapCatchHandler, mapReturnFrame,
            mapChoicePoint, mapStepResult, findExceptionBoundary_map,
            mapExceptionBoundary, hOuter]
      | transaction nextTarget =>
          simpa [passException, mapState, mapCatchSelection, mapCatchTarget,
            mapExceptionBoundary, findExceptionBoundary_map, hOuter] using
            rollbackTransactionException_conserves instruction sourceClause
              (StateCore.mk throwMemory control choices checkpoint queryVarMap
                nextScope heapFloor phase)
              packet nextTarget

set_option linter.unusedSimpArgs false in
theorem beginCatchRecovery_conserves [DecidableEq sigma.scoped.vars]
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (selection : CatchSelectionCore sigma Instruction₁)
    (memory : Memory sigma.scoped) :
    beginCatchRecovery (mapState instruction sourceClause state)
        (mapCatchSelection instruction selection) memory =
      mapStepResult instruction sourceClause
        (beginCatchRecovery state selection memory) := by
  rcases state with ⟨stateMemory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  rcases selection with ⟨packet, target, throwMemory, packetRoot⟩
  rcases target with ⟨frame, handler, outerFrames⟩
  by_cases hDepth : handler.choiceDepth ≤ choices.length
  · cases hRestore : memory.restorePreserving heapFloor handler.checkpoint with
    | error error =>
        cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
          simp [beginCatchRecovery, mapState, mapPhase, mapControl,
            mapCatchSelection, mapCatchTarget, mapCatchHandler,
            mapReturnFrame, mapChoicePoint, mapStepResult, failWith,
            closeMemory, hDepth, hRestore, hCleanup]
    | ok restored =>
        cases hInstall : packet.install restored nextScope with
        | error error =>
            cases hCleanup : restored.restorePreserving heapFloor checkpoint <;>
              simp [beginCatchRecovery, mapState, mapPhase, mapControl,
                mapCatchSelection, mapCatchTarget, mapCatchHandler,
                mapReturnFrame, mapChoicePoint, mapStepResult, failWith,
                closeMemory, hDepth, hRestore, hInstall, hCleanup]
        | ok installed =>
            simp [beginCatchRecovery, mapState, mapPhase, mapControl,
              mapCatchSelection, mapCatchTarget, mapCatchHandler,
              mapReturnFrame, mapChoicePoint, mapStepResult, retainBottom, ScopedCommit.retainBottom,
              hDepth, hRestore, hInstall]
  · cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
      simp [beginCatchRecovery, mapState, mapPhase, mapControl,
        mapCatchSelection, mapCatchTarget, mapCatchHandler, mapReturnFrame,
        mapChoicePoint, mapStepResult, failWith, closeMemory, hDepth, hCleanup]

set_option linter.unusedSimpArgs false in
theorem raisingStep_conserves [DecidableEq sigma.scoped.vars]
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (packet : RuntimeException.Packet sigma) :
    raisingStep (mapState instruction sourceClause state) packet =
      mapStepResult instruction sourceClause (raisingStep state packet) := by
  rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  cases hTarget : findExceptionBoundary control.frames with
  | none =>
      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
        simp [raisingStep, raiseUnhandled, mapState, mapPhase, mapControl,
          mapStepResult, findExceptionBoundary_map, hTarget, closeMemory,
          hCleanup]
  | some boundary =>
      cases boundary with
      | transaction target =>
          simpa [raisingStep, mapState, mapControl, mapExceptionBoundary,
            findExceptionBoundary_map, hTarget] using
            rollbackTransactionException_conserves instruction sourceClause
              (StateCore.mk memory control choices checkpoint queryVarMap
                nextScope heapFloor phase)
              packet target
      | catcher target =>
          cases hInstall : packet.install memory nextScope with
          | error error =>
              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [raisingStep, mapState, mapPhase, mapControl, mapStepResult,
                  mapExceptionBoundary, findExceptionBoundary_map, hTarget,
                  failWith, closeMemory, hInstall, hCleanup]
          | ok installed =>
              simp [raisingStep, mapState, mapPhase, mapControl, mapStepResult,
                mapCatchSelection, mapCatchTarget, mapCatchHandler,
                mapExceptionBoundary, findExceptionBoundary_map, hTarget,
                hInstall]

set_option linter.unusedSimpArgs false in
theorem catchSelectingStep_conserves [DecidableEq sigma.scoped.vars]
    [DecidableEq sigma.constants] [DecidableEq sigma.functionSymbols]
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (selection : CatchSelectionCore sigma Instruction₁)
    (machine : RuntimeUnification.Machine sigma.scoped) :
    catchSelectingStep (mapState instruction sourceClause state)
        (mapCatchSelection instruction selection) machine =
      mapStepResult instruction sourceClause
        (catchSelectingStep state selection machine) := by
  cases machine with
  | running running =>
      cases hStep : RuntimeUnification.step (.running running) with
      | none =>
          rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
            nextScope, heapFloor, phase⟩
          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
            simp [catchSelectingStep, mapState, mapPhase, mapControl,
              mapStepResult, failWith, closeMemory, hStep, hCleanup]
      | some next =>
          simp [catchSelectingStep, mapState, mapPhase, mapControl,
            mapStepResult, hStep]
  | terminal result =>
      cases result with
      | success memory =>
          exact beginCatchRecovery_conserves instruction sourceClause state
            selection memory
      | failure memory =>
          exact passException_conserves instruction sourceClause state
            selection
      | runtimeError error memory =>
          rcases state with ⟨stateMemory, control, choices, checkpoint,
            queryVarMap, nextScope, heapFloor, phase⟩
          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
            simp [catchSelectingStep, mapState, mapPhase, mapControl,
              mapStepResult, failWith, closeMemory, hCleanup]

set_option linter.unusedSimpArgs false in
theorem catchRecoveringStep_conserves [DecidableEq sigma.constants]
    [DecidableEq sigma.functionSymbols]
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂)
    (state : StateCore sigma Instruction₁ SourceClause₁)
    (selection : CatchSelectionCore sigma Instruction₁)
    (machine : RuntimeUnification.Machine sigma.scoped) :
    catchRecoveringStep (mapState instruction sourceClause state)
        (mapCatchSelection instruction selection) machine =
      mapStepResult instruction sourceClause
        (catchRecoveringStep state selection machine) := by
  cases machine with
  | running running =>
      cases hStep : RuntimeUnification.step (.running running) with
      | none =>
          rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
            nextScope, heapFloor, phase⟩
          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
            simp [catchRecoveringStep, mapState, mapPhase, mapControl,
              mapStepResult, failWith, closeMemory, hStep, hCleanup]
      | some next =>
          simp [catchRecoveringStep, mapState, mapPhase, mapControl,
            mapStepResult, hStep]
  | terminal result =>
      cases result with
      | success memory =>
          rcases selection with ⟨packet, target, throwMemory, packetRoot⟩
          rcases target with ⟨frame, handler, outerFrames⟩
          simp [catchRecoveringStep, mapState, mapPhase, mapControl,
            mapCatchSelection, mapCatchTarget, mapCatchHandler,
            mapReturnFrame, mapStepResult]
      | failure memory =>
          exact passException_conserves instruction sourceClause state
            selection
      | runtimeError error memory =>
          rcases state with ⟨stateMemory, control, choices, checkpoint,
            queryVarMap, nextScope, heapFloor, phase⟩
          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
            simp [catchRecoveringStep, mapState, mapPhase, mapControl,
              mapStepResult, failWith, closeMemory, hCleanup]

/-- Representation change on a demand-driven pull result. -/
def mapPullResult (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂) :
    PullResultCore sigma Instruction₁ SourceClause₁ →
      PullResultCore sigma Instruction₂ SourceClause₂
  | .open state => .open (mapState instruction sourceClause state)
  | .answer answer state =>
      .answer answer (mapState instruction sourceClause state)
  | .terminal result => .terminal result

/-- The exact obligations for one representation to realize another through
the unchanged shared machine.  Both equations concern the only two pieces of
authority supplied to `stepCore`. -/
structure Realization
    (sourceMaterializer : ClauseMaterializer sigma Instruction₁ SourceClause₁)
    (targetMaterializer : ClauseMaterializer sigma Instruction₂ SourceClause₂)
    (sourceClassify : Instruction₁ →
      DispatchAction sigma Instruction₁ SourceClause₁)
    (targetClassify : Instruction₂ →
      DispatchAction sigma Instruction₂ SourceClause₂)
    (instruction : Instruction₁ → Instruction₂)
    (sourceClause : SourceClause₁ → SourceClause₂) : Prop where
  materialize : ∀ memory scope clause,
    targetMaterializer.materialize memory scope (sourceClause clause) =
      (sourceMaterializer.materialize memory scope clause).map
        (mapMaterializedBody instruction)
  classify : ∀ next,
    targetClassify (instruction next) =
      mapDispatchAction instruction sourceClause (sourceClassify next)

/-- The corresponding boundary equation for query opening. -/
structure QueryRealization {SourceQuery₁ SourceQuery₂ : Type*}
    (sourceMaterializer : QueryMaterializer sigma Instruction₁ SourceQuery₁)
    (targetMaterializer : QueryMaterializer sigma Instruction₂ SourceQuery₂)
    (instruction : Instruction₁ → Instruction₂)
    (sourceQuery : SourceQuery₁ → SourceQuery₂) : Prop where
  materialize : ∀ memory scope query,
    targetMaterializer.materialize memory scope (sourceQuery query) =
      (sourceMaterializer.materialize memory scope query).map
        (mapMaterializedQuery instruction)

/-- Shared query opening conserves any query representation satisfying its
single materialization equation. -/
theorem openQueryCore_conserves {SourceQuery₁ SourceQuery₂ : Type*}
    {sourceMaterializer : QueryMaterializer sigma Instruction₁ SourceQuery₁}
    {targetMaterializer : QueryMaterializer sigma Instruction₂ SourceQuery₂}
    {instruction : Instruction₁ → Instruction₂}
    {sourceClause : SourceClause₁ → SourceClause₂}
    {sourceQuery : SourceQuery₁ → SourceQuery₂}
    (realizes : QueryRealization sourceMaterializer targetMaterializer
      instruction sourceQuery)
    (memory : Memory sigma.scoped) (queryScope nextScope : Nat)
    (query : SourceQuery₁) :
    openQueryCore (SourceClause := SourceClause₂) targetMaterializer memory
        queryScope nextScope (sourceQuery query) =
      (openQueryCore (SourceClause := SourceClause₁) sourceMaterializer memory
        queryScope nextScope query).map (mapState instruction sourceClause) := by
  unfold openQueryCore
  rw [realizes.materialize memory queryScope query]
  by_cases hScope : queryScope < nextScope
  · simp only [hScope, ite_true]
    by_cases hFresh : heapScopesBelow memory.heap nextScope
    · simp only [hFresh, ite_true]
      cases sourceMaterializer.materialize memory queryScope query <;> rfl
    · simp [Except.map, hFresh]
  · simp [Except.map, hScope]

set_option linter.unusedSimpArgs false in
/-- The shared executable step conserves every realization satisfying the two
boundary equations.  This is the central anti-duplication theorem: languages
do not receive a separate transition system whose agreement must be trusted. -/
theorem stepCore_conserves [DecidableEq sigma.scoped.vars]
    [DecidableEq sigma.constants]
    [DecidableEq sigma.functionSymbols] [DecidableEq sigma.relationSymbols]
    {sourceMaterializer : ClauseMaterializer sigma Instruction₁ SourceClause₁}
    {targetMaterializer : ClauseMaterializer sigma Instruction₂ SourceClause₂}
    {sourceClassify : Instruction₁ →
      DispatchAction sigma Instruction₁ SourceClause₁}
    {targetClassify : Instruction₂ →
      DispatchAction sigma Instruction₂ SourceClause₂}
    {instruction : Instruction₁ → Instruction₂}
    {sourceClause : SourceClause₁ → SourceClause₂}
    (realizes : Realization sourceMaterializer targetMaterializer
      sourceClassify targetClassify instruction sourceClause)
    (state : StateCore sigma Instruction₁ SourceClause₁) :
    stepCore targetMaterializer targetClassify
        (mapState instruction sourceClause state) =
      mapStepResult instruction sourceClause
        (stepCore sourceMaterializer sourceClassify state) := by
  rcases state with ⟨memory, control, choices, checkpoint, queryVarMap,
    nextScope, heapFloor, phase⟩
  cases phase with
  | raising packet =>
      simpa [stepCore, stepCoreWithMeta, mapState, mapPhase] using
        raisingStep_conserves instruction sourceClause
          (StateCore.mk memory control choices checkpoint queryVarMap nextScope
            heapFloor (.raising packet)) packet
  | catchSelecting selection machine =>
      simpa [stepCore, stepCoreWithMeta, mapState, mapPhase] using
        catchSelectingStep_conserves instruction sourceClause
          (StateCore.mk memory control choices checkpoint queryVarMap nextScope
            heapFloor (.catchSelecting selection machine)) selection machine
  | catchRecovering selection machine =>
      simpa [stepCore, stepCoreWithMeta, mapState, mapPhase] using
        catchRecoveringStep_conserves instruction sourceClause
          (StateCore.mk memory control choices checkpoint queryVarMap nextScope
            heapFloor (.catchRecovering selection machine)) selection machine
  | afterAnswer =>
      simp [stepCore, mapState, mapPhase, mapControl, mapStepResult,
        afterAnswerStep]
  | backtrack =>
      cases choices with
      | nil =>
          cases hRestore : memory.restorePreserving heapFloor checkpoint <;>
            simp [stepCore, mapState, mapPhase, mapControl, mapStepResult,
              backtrackStep, complete, closeMemory, hRestore]
      | cons cursor older =>
          cases cursor with
          | clause cursor =>
              cases hRestore : memory.restorePreserving heapFloor cursor.checkpoint <;>
                cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [stepCore, mapState, mapPhase, mapControl, mapCursor,
                  mapChoicePoint, mapStepResult, backtrackStep, failWith,
                  closeMemory, hRestore, hCleanup]
          | branch alternative =>
              cases hRestore : memory.restorePreserving heapFloor alternative.checkpoint <;>
                cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [stepCore, mapState, mapPhase, mapControl,
                  mapBranchChoice, mapChoicePoint, mapStepResult,
                  backtrackStep, resumeBranchStep, failWith, closeMemory,
                  hRestore, hCleanup]
          | softElse alternative =>
              cases alternative with
              | none =>
                  simp [stepCore, mapState, mapPhase, mapControl, mapChoicePoint,
                    mapStepResult, backtrackStep]
              | some alternative =>
                  cases hRestore : memory.restorePreserving heapFloor alternative.checkpoint <;>
                    cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [stepCore, mapState, mapPhase, mapControl,
                      mapBranchChoice, mapChoicePoint, mapStepResult,
                      backtrackStep, resumeBranchStep, failWith, closeMemory,
                      hRestore, hCleanup]
          | collection boundary =>
              simpa [stepCore, mapState, mapPhase, mapControl,
                mapChoicePoint, backtrackStep] using
                finalizeCollectionStep_conserves instruction sourceClause
                  (StateCore.mk memory control
                    (.collection boundary :: older) checkpoint queryVarMap
                    nextScope heapFloor .backtrack) boundary older
          | transaction boundary =>
              cases hRestore : memory.restorePreserving heapFloor boundary.checkpoint <;>
                cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [stepCore, mapState, mapPhase, mapControl,
                  mapTransactionChoice, mapChoicePoint, mapStepResult,
                  backtrackStep, failWith, closeMemory, hRestore, hCleanup]
          | databaseClause cursor =>
              cases hRestore : memory.restorePreserving heapFloor cursor.checkpoint <;>
                cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [stepCore, mapState, mapPhase, mapControl,
                  mapDatabaseClauseCursor, mapChoicePoint, mapStepResult,
                  backtrackStep, failWith, closeMemory, hRestore, hCleanup]
  | dispatch =>
      rcases control with ⟨current, cutDepth, frames⟩
      cases current with
      | nil =>
          cases frames with
          | nil =>
              simp [stepCore, mapState, mapPhase, mapControl,
                mapStepResult, emptyCurrentStep]
          | cons frame frames =>
              rcases frame with
                ⟨continuation, callerCutDepth, commit, handlerOption,
                  collectionOption, transactionOption⟩
              cases collectionOption with
              | some handler =>
                  simpa [stepCore, mapState, mapPhase, mapControl,
                    mapReturnFrame, emptyCurrentStep] using
                    collectAnswerStep_conserves instruction sourceClause
                      (StateCore.mk memory
                        ⟨[], cutDepth,
                          ⟨continuation, callerCutDepth, commit, handlerOption,
                            some handler, transactionOption⟩ :: frames⟩
                        choices checkpoint queryVarMap nextScope heapFloor
                        .dispatch)
                      handler
              | none =>
                  cases transactionOption with
                  | some transactionHandler =>
                      simpa [stepCore, mapState, mapPhase, mapControl,
                        mapReturnFrame, emptyCurrentStep] using
                        commitTransactionStep_conserves instruction sourceClause
                          (StateCore.mk memory
                            ⟨[], cutDepth,
                              ⟨continuation, callerCutDepth, commit,
                                handlerOption, none,
                                some transactionHandler⟩ :: frames⟩
                            choices checkpoint queryVarMap nextScope heapFloor
                            .dispatch)
                          ⟨continuation, callerCutDepth, commit, handlerOption,
                            none, some transactionHandler⟩
                          transactionHandler frames
                  | none =>
                      cases commit with
                      | ordinary =>
                          simp [stepCore, mapState, mapPhase, mapControl,
                            mapReturnFrame, mapStepResult, emptyCurrentStep]
                      | hard mark =>
                          by_cases hDepth : mark ≤ choices.length
                          · simp [stepCore, mapState, mapPhase, mapControl,
                              mapReturnFrame, mapChoicePoint, mapStepResult,
                              emptyCurrentStep, retainBottom, ScopedCommit.retainBottom, hDepth]
                          · cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                              simp [stepCore, mapState, mapPhase, mapControl,
                                mapReturnFrame, mapChoicePoint, mapStepResult,
                                emptyCurrentStep, failWith, closeMemory, hDepth,
                                hCleanup]
                      | soft mark =>
                          by_cases hDepth : mark ≤ choices.length
                          · simp [stepCore, mapState, mapPhase, mapControl,
                              mapReturnFrame, mapChoicePoint, mapStepResult,
                              emptyCurrentStep, hDepth]
                          · cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                              simp [stepCore, mapState, mapPhase, mapControl,
                                mapReturnFrame, mapChoicePoint, mapStepResult,
                                emptyCurrentStep, failWith, closeMemory, hDepth,
                                hCleanup]
      | cons next rest =>
          simp only [stepCore, stepCoreWithMeta, mapState, mapPhase, mapControl,
            List.map_cons]
          rw [realizes.classify next]
          cases hAction : sourceClassify next with
          | call goal clauses =>
              simp [mapDispatchAction, dispatchActionStep, callStep,
                mapState, mapControl, mapCursor, mapPhase, mapReturnFrame,
                mapStepResult]
          | fail =>
              simp [mapDispatchAction, dispatchActionStep, mapState,
                mapControl, mapPhase, mapStepResult]
          | cut =>
              by_cases hDepth : cutDepth ≤ choices.length
              · simp [mapDispatchAction, dispatchActionStep, cutStep,
                  mapState, mapControl, mapCursor, mapPhase, mapReturnFrame,
                  mapStepResult, retainBottom, ScopedCommit.retainBottom, hDepth]
              · cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                  simp [mapDispatchAction, dispatchActionStep, cutStep,
                    mapState, mapControl, mapCursor, mapPhase, mapReturnFrame,
                    mapStepResult, failWith, closeMemory, retainBottom, ScopedCommit.retainBottom,
                    hDepth, hCleanup]
          | branch left right =>
              simp [mapDispatchAction, dispatchActionStep, branchStep,
                mapState, mapControl, mapBranchChoice, mapChoicePoint,
                mapPhase, mapReturnFrame, mapStepResult, List.map_append]
          | ifThenElse condition thenBranch elseBranch =>
              simp [mapDispatchAction, dispatchActionStep, ifThenElseStep,
                mapState, mapControl, mapBranchChoice, mapChoicePoint,
                mapPhase, mapReturnFrame, mapStepResult, List.map_append]
          | softIfThenElse condition thenBranch elseBranch =>
              simp [mapDispatchAction, dispatchActionStep, softIfThenElseStep,
                mapState, mapControl, mapBranchChoice, mapChoicePoint,
                mapPhase, mapReturnFrame, mapStepResult, List.map_append]
          | once goals =>
              simp [mapDispatchAction, dispatchActionStep, onceStep,
                mapState, mapControl, mapPhase, mapReturnFrame, mapStepResult]
          | transaction goals =>
              simp [mapDispatchAction, dispatchActionStep, transactionStep,
                mapState, mapControl, mapPhase, mapReturnFrame,
                mapTransactionChoice, mapChoicePoint, mapStepResult,
                List.map_append]
          | findall template generator bag encoding =>
              simp [mapDispatchAction, dispatchActionStep, findallStep,
                mapState, mapControl, mapPhase, mapReturnFrame,
                mapCollectionChoice, mapChoicePoint, mapStepResult,
                List.map_append]
          | metaCall request =>
              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [mapDispatchAction, dispatchActionStep, metaCallStep,
                  rejectingMetaCallDecoder, mapState, mapControl, mapPhase,
                  mapReturnFrame, mapStepResult, failWith, closeMemory,
                  hCleanup]
          | dcgCall body input restRoot =>
              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [mapDispatchAction, dispatchActionStep, dcgCallStep,
                  rejectingMetaCallDecoder, mapState, mapControl, mapPhase,
                  mapReturnFrame, mapStepResult, failWith, closeMemory,
                  hCleanup]
          | format request decoder =>
              cases hDecode : decoder.decode memory.heap request with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep, formatStep,
                      mapState, mapControl, mapPhase, mapReturnFrame,
                      mapStepResult, failWith, closeMemory, hDecode, hCleanup]
              | ok plan =>
                  cases plan with
                  | codes encoding head tail values =>
                      cases hAllocate : allocateConstants memory values with
                      | error error =>
                          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                            simp [mapDispatchAction, dispatchActionStep,
                              formatStep, dcgConstantTerminalsStep,
                              mapState, mapControl, mapPhase, mapReturnFrame,
                              mapStepResult, failWith, closeMemory, hDecode,
                              hAllocate, hCleanup]
                      | ok allocated =>
                          rcases allocated with ⟨roots, middle⟩
                          cases hSegment : allocateAddressSegment encoding
                              middle roots tail with
                          | error error =>
                              cases hCleanup : middle.restorePreserving heapFloor checkpoint <;>
                                simp [mapDispatchAction, dispatchActionStep,
                                  formatStep, dcgConstantTerminalsStep,
                                  dcgAddressTerminalsStep, mapState,
                                  mapControl, mapAttempt, mapPhase,
                                  mapReturnFrame, mapStepResult, failWith,
                                  closeMemory, hDecode, hAllocate, hSegment,
                                  hCleanup]
                          | ok segment =>
                              rcases segment with ⟨listRoot, final⟩
                              simp [mapDispatchAction, dispatchActionStep,
                                formatStep, dcgConstantTerminalsStep,
                                dcgAddressTerminalsStep, mapState, mapControl,
                                mapAttempt, mapPhase, mapReturnFrame,
                                mapStepResult, hDecode, hAllocate, hSegment]
                  | output text =>
                      simp [mapDispatchAction, dispatchActionStep, formatStep,
                        mapState, mapControl, mapPhase, mapReturnFrame,
                        mapStepResult, hDecode]
          | textConversion text codes decoder =>
              cases hDecode : decoder.decode memory.heap text codes with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      textConversionStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hDecode, hCleanup]
              | ok plan =>
                  cases plan with
                  | codes encoding output values =>
                      cases hValues : allocateConstants memory values with
                      | error error =>
                          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                            simp [mapDispatchAction, dispatchActionStep,
                              textConversionStep, mapState, mapControl,
                              mapPhase, mapReturnFrame, mapStepResult,
                              failWith, closeMemory, hDecode, hValues,
                              hCleanup]
                      | ok allocated =>
                          rcases allocated with ⟨roots, middle⟩
                          cases hList : allocateAddressList encoding middle
                              roots with
                          | error error =>
                              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                                simp [mapDispatchAction, dispatchActionStep,
                                  textConversionStep, mapState, mapControl,
                                  mapPhase, mapReturnFrame, mapStepResult,
                                  failWith, closeMemory, hDecode, hValues,
                                  hList, hCleanup]
                          | ok allocatedList =>
                              rcases allocatedList with ⟨listRoot, final⟩
                              simp [mapDispatchAction, dispatchActionStep,
                                textConversionStep, beginUnifyStep, mapState,
                                mapControl, mapAttempt, mapPhase,
                                mapReturnFrame, mapStepResult, hDecode,
                                hValues, hList]
                  | text output value =>
                      cases hValue : memory.allocate (.const value) with
                      | error error =>
                          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                            simp [mapDispatchAction, dispatchActionStep,
                              textConversionStep, mapState, mapControl,
                              mapPhase, mapReturnFrame, mapStepResult,
                              failWith, closeMemory, hDecode, hValue,
                              hCleanup]
                      | ok allocated =>
                          rcases allocated with ⟨valueRoot, final⟩
                          simp [mapDispatchAction, dispatchActionStep,
                            textConversionStep, beginUnifyStep, mapState,
                            mapControl, mapAttempt, mapPhase, mapReturnFrame,
                            mapStepResult, hDecode, hValue]
          | binaryTest left right decoder =>
              cases hDecode : decoder.decode memory.heap left right with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      binaryTestStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hDecode, hCleanup]
              | ok accepted =>
                  cases accepted <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      binaryTestStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, hDecode]
          | termCompare result left right decoder encoding =>
              cases hDecode : decoder.decode memory.heap result left right with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      termCompareStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hDecode, hCleanup]
              | ok order =>
                  cases hValue : memory.allocate
                      (.const (encoding.constant order)) with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termCompareStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, failWith, closeMemory,
                          hDecode, hValue, hCleanup]
                  | ok allocated =>
                      rcases allocated with ⟨valueRoot, final⟩
                      simp [mapDispatchAction, dispatchActionStep,
                        termCompareStep, beginUnifyStep, mapState, mapControl,
                        mapAttempt, mapPhase, mapReturnFrame, mapStepResult,
                        hDecode, hValue]
          | sort decoder =>
              cases hDecode : decoder.decode memory.heap with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep, sortStep,
                      mapState, mapControl, mapPhase, mapReturnFrame,
                      mapStepResult, failWith, closeMemory, hDecode, hCleanup]
              | ok plan =>
                  rcases plan with ⟨encoding, output, elements⟩
                  cases hList : allocateAddressList encoding memory elements with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep, sortStep,
                          mapState, mapControl, mapPhase, mapReturnFrame,
                          mapStepResult, failWith, closeMemory, hDecode, hList,
                          hCleanup]
                  | ok allocated =>
                      rcases allocated with ⟨listRoot, final⟩
                      simp [mapDispatchAction, dispatchActionStep, sortStep,
                        beginUnifyStep, mapState, mapControl, mapAttempt,
                        mapPhase, mapReturnFrame, mapStepResult, hDecode,
                        hList]
          | listLength listRoot lengthRoot encoding =>
              cases hPrepare : prepareListLength encoding memory listRoot
                  lengthRoot with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      listLengthStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hPrepare, hCleanup]
              | ok prepared =>
                  rcases prepared with ⟨final, preparedLength, valueRoot⟩
                  simp [mapDispatchAction, dispatchActionStep,
                    listLengthStep, beginUnifyStep, mapState, mapControl,
                    mapAttempt, mapPhase, mapReturnFrame, mapStepResult,
                    hPrepare]
          | predicateDefined indicatorRoot candidates encoding =>
              cases hDecode : decodePredicateIndicator encoding memory.heap
                  indicatorRoot with
              | error reason =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      predicateDefinedStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hDecode, hCleanup]
              | ok relation =>
                  by_cases hMember : relation ∈ candidates <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      predicateDefinedStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, hDecode, hMember]
          | «catch» guarded catcher recovery =>
              simp [mapDispatchAction, dispatchActionStep, catchStep,
                mapState, mapControl, mapPhase, mapReturnFrame,
                mapCatchHandler, mapStepResult]
          | throw ball unboundError =>
              simpa [mapDispatchAction, dispatchActionStep, mapState,
                mapControl, mapPhase, mapReturnFrame, mapChoicePoint] using
                throwStep_conserves instruction sourceClause
                  { memory := memory
                    control := {
                      current := next :: rest
                      cutDepth
                      frames
                    }
                    choices
                    queryCheckpoint := checkpoint
                    queryVarMap
                    nextScope
                    persistentHeapFloor := heapFloor
                    phase := .dispatch }
                  ball unboundError
          | unify left right =>
              simp [mapDispatchAction, dispatchActionStep, beginUnifyStep,
                mapState, mapControl, mapAttempt, mapPhase, mapReturnFrame,
                mapStepResult]
          | termTest address test =>
              cases hMode : test.mode with
              | acyclic expected =>
                  cases hCycle : termAcyclic memory.heap address with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, failWith, closeMemory,
                          hMode, hCycle, hCleanup]
                  | ok actual =>
                      cases actual <;> cases expected <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, hMode, hCycle]
              | properList encoding =>
                  cases hList : termProperList encoding memory.heap address with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, failWith, closeMemory,
                          hMode, hList, hCleanup]
                  | ok accepted =>
                      cases accepted <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, hMode, hList]
              | ground =>
                  cases hGround : termGround memory.heap address with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, failWith, closeMemory,
                          hMode, hGround, hCleanup]
                  | ok accepted =>
                      cases accepted <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, hMode, hGround]
              | shallow =>
                  cases hDeref : memory.heap.deref address with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termTestStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, failWith, closeMemory,
                          hMode, hDeref, hCleanup]
                  | ok result =>
                      cases result with
                      | variableCycle cycle =>
                          cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                            simp [mapDispatchAction, dispatchActionStep,
                              termTestStep, mapState, mapControl, mapPhase,
                              mapReturnFrame, mapStepResult, failWith,
                              closeMemory, hMode, hDeref, hCleanup]
                      | root root =>
                          cases hCell : memory.heap[root]? with
                          | none =>
                              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                                simp [mapDispatchAction, dispatchActionStep,
                                  termTestStep, mapState, mapControl, mapPhase,
                                  mapReturnFrame, mapStepResult, failWith,
                                  closeMemory, hMode, hDeref, hCell, hCleanup]
                          | some cell =>
                              cases cell with
                              | var identity link =>
                                  cases link with
                                  | none =>
                                      cases hAccept : test.acceptsVariable <;>
                                        simp [mapDispatchAction,
                                          dispatchActionStep, termTestStep,
                                          TermTest.accepts, mapState,
                                          mapControl, mapPhase, mapReturnFrame,
                                          mapStepResult, hMode, hDeref, hCell,
                                          hAccept]
                                  | some value =>
                                      simp [mapDispatchAction,
                                        dispatchActionStep, termTestStep,
                                        TermTest.accepts, mapState, mapControl,
                                        mapPhase, mapReturnFrame, mapStepResult,
                                        hMode, hDeref, hCell]
                              | const symbol =>
                                  cases hAccept : test.acceptsConstant symbol <;>
                                    simp [mapDispatchAction,
                                      dispatchActionStep, termTestStep,
                                      TermTest.accepts, mapState, mapControl,
                                      mapPhase, mapReturnFrame, mapStepResult,
                                      hMode, hDeref, hCell, hAccept]
                              | app symbol args =>
                                  cases hAccept : test.acceptsApplication <;>
                                    simp [mapDispatchAction,
                                      dispatchActionStep, termTestStep,
                                      TermTest.accepts, mapState, mapControl,
                                      mapPhase, mapReturnFrame, mapStepResult,
                                      hMode, hDeref, hCell, hAccept]
          | termRelation left right relation expected =>
              cases relation with
              | identity =>
                  cases hResult : termIdentical memory.heap left right with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termRelationStep, TermRelation.evaluate, mapState,
                          mapControl, mapPhase, mapReturnFrame, mapStepResult,
                          failWith, closeMemory, hResult, hCleanup]
                  | ok actual =>
                      cases actual <;> cases expected <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termRelationStep, TermRelation.evaluate, mapState,
                          mapControl, mapPhase, mapReturnFrame, mapStepResult,
                          hResult]
              | variant =>
                  cases hResult : termVariant memory.heap left right with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termRelationStep, TermRelation.evaluate, mapState,
                          mapControl, mapPhase, mapReturnFrame, mapStepResult,
                          failWith, closeMemory, hResult, hCleanup]
                  | ok actual =>
                      cases actual <;> cases expected <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termRelationStep, TermRelation.evaluate, mapState,
                          mapControl, mapPhase, mapReturnFrame, mapStepResult,
                          hResult]
          | univ termRoot listRoot encoding =>
              cases hPrepare : prepareUniv encoding memory termRoot listRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep, univStep,
                      mapState, mapControl, mapAttempt, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hPrepare, hCleanup]
              | ok prepared =>
                  simp [mapDispatchAction, dispatchActionStep, univStep,
                    mapState, mapControl, mapAttempt, mapPhase,
                    mapReturnFrame, mapStepResult, hPrepare]
          | copyTerm sourceRoot targetRoot =>
              cases hCapture : RuntimeException.capture memory.heap sourceRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep, copyTermStep,
                      mapState, mapControl, mapAttempt, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hCapture, hCleanup]
              | ok packet =>
                  cases hInstall : packet.install memory nextScope with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          copyTermStep, mapState, mapControl, mapAttempt,
                          mapPhase, mapReturnFrame, mapStepResult, failWith,
                          closeMemory, hCapture, hInstall, hCleanup]
                  | ok installed =>
                      simp [mapDispatchAction, dispatchActionStep,
                        copyTermStep, beginUnifyStep, mapState, mapControl,
                        mapAttempt, mapPhase, mapReturnFrame, mapStepResult,
                        hCapture, hInstall]
          | termVariables termRoot variablesRoot encoding =>
              cases hRoots : termVariableRoots memory.heap termRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      termVariablesStep, mapState, mapControl, mapAttempt,
                      mapPhase, mapReturnFrame, mapStepResult, failWith,
                      closeMemory, hRoots, hCleanup]
              | ok roots =>
                  cases hAllocate : allocateAddressList encoding memory roots with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          termVariablesStep, mapState, mapControl, mapAttempt,
                          mapPhase, mapReturnFrame, mapStepResult, failWith,
                          closeMemory, hRoots, hAllocate, hCleanup]
                  | ok allocated =>
                      rcases allocated with ⟨listRoot, nextMemory⟩
                      simp [mapDispatchAction, dispatchActionStep,
                        termVariablesStep, beginUnifyStep, mapState, mapControl,
                        mapAttempt, mapPhase, mapReturnFrame, mapStepResult,
                        hRoots, hAllocate]
          | numberVariables termRoot startRoot endRoot optionsRoot decoder =>
              cases hDecode : decoder.decode memory.heap startRoot optionsRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      numberVariablesStep, mapState, mapControl, mapAttempt,
                      mapPhase, mapReturnFrame, mapStepResult, failWith,
                      closeMemory, hDecode, hCleanup]
              | ok plan =>
                  cases hPrepare : prepareNumberVariables plan memory termRoot
                      endRoot with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          numberVariablesStep, mapState, mapControl, mapAttempt,
                          mapPhase, mapReturnFrame, mapStepResult, failWith,
                          closeMemory, hDecode, hPrepare, hCleanup]
                  | ok prepared =>
                      simp [mapDispatchAction, dispatchActionStep,
                        numberVariablesStep, mapState, mapControl, mapAttempt,
                        mapPhase, mapReturnFrame, mapStepResult, hDecode,
                        hPrepare]
          | termHash termRoot hashRoot encoding =>
              cases hHash : RuntimeTermHash.hash? encoding memory.heap
                  termRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    cases error <;>
                    simp [mapDispatchAction, dispatchActionStep, termHashStep,
                      termHashError, mapState, mapControl, mapAttempt, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hHash, hCleanup]
              | ok hash =>
                  cases hash with
                  | none =>
                      simp [mapDispatchAction, dispatchActionStep, termHashStep,
                        mapState, mapControl, mapAttempt, mapPhase,
                        mapReturnFrame, mapStepResult, hHash]
                  | some hash =>
                      cases hAllocate : memory.allocate
                          (.const (encoding.resultConstant hash)) with
                      | error error =>
                          cases hCleanup : memory.restorePreserving heapFloor
                              checkpoint <;>
                            simp [mapDispatchAction, dispatchActionStep,
                              termHashStep, mapState, mapControl, mapAttempt,
                              mapPhase, mapReturnFrame, mapStepResult, failWith,
                              closeMemory, hHash, hAllocate, hCleanup]
                      | ok allocated =>
                          rcases allocated with ⟨valueRoot, memory'⟩
                          simp [mapDispatchAction, dispatchActionStep,
                            termHashStep, beginUnifyStep, mapState, mapControl,
                            mapAttempt, mapPhase, mapReturnFrame,
                            mapStepResult, hHash, hAllocate]
          | functor termRoot nameRoot arityRoot encoding =>
              cases hPrepare : prepareFunctor encoding memory nextScope termRoot
                  nameRoot arityRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep, functorStep,
                      mapState, mapControl, mapAttempt, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hPrepare, hCleanup]
              | ok prepared =>
                  simp [mapDispatchAction, dispatchActionStep, functorStep,
                    mapState, mapControl, mapAttempt, mapPhase,
                    mapReturnFrame, mapStepResult, hPrepare]
          | integerIs resultRoot expressionRoot encoding =>
              cases hEval : evalInteger encoding memory.heap expressionRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep, integerIsStep,
                      mapState, mapControl, mapAttempt, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hEval, hCleanup]
              | ok value =>
                  cases hAllocate : memory.allocate
                      (.const (encoding.encodeInteger value)) with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          integerIsStep, mapState, mapControl, mapAttempt,
                          mapPhase, mapReturnFrame, mapStepResult, failWith,
                          closeMemory, hEval, hAllocate, hCleanup]
                  | ok allocated =>
                      rcases allocated with ⟨valueRoot, nextMemory⟩
                      simp [mapDispatchAction, dispatchActionStep,
                        integerIsStep, mapState, mapControl, mapAttempt,
                        mapPhase, mapReturnFrame, mapStepResult, hEval,
                        hAllocate]
          | integerCompare leftRoot rightRoot comparison encoding =>
              cases hLeft : evalInteger encoding memory.heap leftRoot with
              | error error =>
                  cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [mapDispatchAction, dispatchActionStep,
                      integerCompareStep, mapState, mapControl, mapPhase,
                      mapReturnFrame, mapStepResult, failWith, closeMemory,
                      hLeft, hCleanup]
              | ok left =>
                  cases hRight : evalInteger encoding memory.heap rightRoot with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          integerCompareStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, failWith, closeMemory,
                          hLeft, hRight, hCleanup]
                  | ok right =>
                      cases hHolds : comparison.holds left right <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          integerCompareStep, mapState, mapControl, mapPhase,
                          mapReturnFrame, mapStepResult, hLeft, hRight, hHolds]
          | database request =>
              cases request with
              | asserta clauseRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | assertz clauseRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | retract patternRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | clause headRoot bodyRoot referenceRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | eraseRef reference =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | assertaWithReference clauseRoot referenceRoot =>
                  cases hCheck : checkDatabaseReferenceOutput memory
                      referenceRoot with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          checkedDatabaseRequestStep, databaseRequestStep,
                          mapState, mapControl, mapPhase, mapReturnFrame,
                          mapStepResult, hCheck, failWith, closeMemory,
                          hCleanup]
                  | ok _ =>
                      simp [mapDispatchAction, dispatchActionStep,
                        checkedDatabaseRequestStep, databaseRequestStep,
                        mapState, mapControl, mapPhase, mapReturnFrame,
                        mapStepResult, hCheck]
              | assertzWithReference clauseRoot referenceRoot =>
                  cases hCheck : checkDatabaseReferenceOutput memory
                      referenceRoot with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [mapDispatchAction, dispatchActionStep,
                          checkedDatabaseRequestStep, databaseRequestStep,
                          mapState, mapControl, mapPhase, mapReturnFrame,
                          mapStepResult, hCheck, failWith, closeMemory,
                          hCleanup]
                  | ok _ =>
                      simp [mapDispatchAction, dispatchActionStep,
                        checkedDatabaseRequestStep, databaseRequestStep,
                        mapState, mapControl, mapPhase, mapReturnFrame,
                        mapStepResult, hCheck]
              | transactionBegin =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | transactionCommit =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | transactionRollback =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | globalSet nameRoot valueRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | globalGet nameRoot valueRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | globalDelete nameRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
              | readTextFile pathRoot textRoot optionsRoot =>
                  simp [mapDispatchAction, dispatchActionStep,
                    checkedDatabaseRequestStep, databaseRequestStep,
                    mapState, mapControl, mapPhase, mapReturnFrame,
                    mapStepResult]
          | error reason =>
              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [mapDispatchAction, dispatchActionStep, mapState,
                  mapControl, mapPhase, mapStepResult, failWith, closeMemory,
                  hCleanup]
  | select cursor =>
      rcases cursor with ⟨cursorCheckpoint, goal, clauses, cutDepth, frames⟩
      cases clauses with
      | nil =>
          simp [stepCore, mapState, mapPhase, mapControl, mapCursor,
            mapStepResult, selectStep]
      | cons clause remaining =>
          simp only [stepCore, stepCoreWithMeta, mapState, mapPhase, mapCursor,
            selectStep,
            List.map_cons]
          rw [realizes.materialize memory nextScope clause]
          cases hMaterialize :
              sourceMaterializer.materialize memory nextScope clause with
          | error error =>
              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [Except.map, mapStepResult, mapState, mapControl,
                  mapCursor, mapPhase, failWith, closeMemory, hMaterialize,
                  hCleanup]
          | ok copied =>
              by_cases hPredicate : goal.symbol = copied.head.symbol
              · by_cases hArity : goal.args.size = copied.head.args.size
                · cases remaining <;>
                    simp [Except.map, mapMaterializedBody, mapStepResult,
                      mapState, mapControl, mapCursor, mapChoicePoint,
                      mapAttempt, mapPhase,
                      mapReturnFrame, replacementChoices, hMaterialize,
                      RuntimeClauseEntry.enter, hPredicate, hArity]
                · cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                    simp [Except.map, mapMaterializedBody, mapStepResult,
                      mapState, mapControl, mapCursor, mapAttempt, mapPhase,
                      mapReturnFrame, replacementChoices, failWith,
                      closeMemory, hMaterialize, RuntimeClauseEntry.enter,
                      hPredicate, hArity, hCleanup]
              · cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                  simp [Except.map, mapMaterializedBody, mapStepResult,
                    mapState, mapControl, mapCursor, mapAttempt, mapPhase,
                    mapReturnFrame, replacementChoices, failWith,
                    closeMemory, hMaterialize, RuntimeClauseEntry.enter,
                    hPredicate, hCleanup]
  | unifying attempt machine =>
      cases machine with
      | running running =>
          cases hStep : RuntimeUnification.step (.running running) <;>
            cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
            simp [stepCore, mapState, mapPhase, mapControl, mapAttempt,
              mapCursor, mapStepResult, unifyingStep, failWith, closeMemory,
              hStep, hCleanup]
      | terminal result =>
          cases result with
          | success successMemory =>
              cases hSingle : attempt.singleSided with
              | none =>
                  cases hSuccess : attempt.onSuccess <;>
                    simp [stepCore, mapState, mapPhase, mapControl, mapAttempt,
                      mapCursor, mapStepResult, unifyingStep, hSuccess, hSingle]
              | some check =>
                  cases hProtected : successMemory.protectsHeapPrefixSince
                      check.trailMark check.protectedHeapSize <;>
                    cases hSuccess : attempt.onSuccess <;>
                    simp [stepCore, mapState, mapPhase, mapControl, mapAttempt,
                      mapCursor, mapStepResult, unifyingStep, hSuccess, hSingle,
                      hProtected]
          | failure failureMemory =>
              simp [stepCore, mapState, mapPhase, mapControl, mapAttempt,
                mapCursor, mapStepResult, unifyingStep]
          | runtimeError error errorMemory =>
              cases hCleanup : errorMemory.restorePreserving heapFloor checkpoint <;>
                simp [stepCore, mapState, mapPhase, mapControl, mapAttempt,
                  mapCursor, mapStepResult, unifyingStep, failWith,
                  closeMemory, hCleanup]
  | databaseClauseSelect cursor =>
      cases hCandidates : cursor.candidates with
      | nil =>
          simp [stepCore, stepCoreWithMeta, mapState, mapPhase, mapControl,
            mapDatabaseClauseCursor, databaseClauseSelectStep, hCandidates, mapStepResult]
      | cons candidate remaining =>
          cases hMaterialize : RuntimeMaterialize.materializeTerm memory
              (candidate.clause.atScope nextScope) with
          | error error =>
              cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                simp [stepCore, stepCoreWithMeta, mapState, mapPhase,
                  mapControl, mapDatabaseClauseCursor, mapChoicePoint, mapAttempt,
                  mapStepResult, databaseClauseSelectStep, hCandidates,
                  hMaterialize, failWith, closeMemory, hCleanup]
          | ok copied =>
              cases hAction : cursor.action with
              | retract =>
                  cases remaining <;>
                    simp [stepCore, stepCoreWithMeta, mapState, mapPhase,
                      mapControl, mapDatabaseClauseCursor, mapChoicePoint,
                      mapAttempt, mapReturnFrame, mapStepResult,
                      databaseClauseSelectStep,
                      replacementDatabaseClauseChoices, hCandidates,
                      hMaterialize, hAction]
              | inspect referenceRoot referenceConstant =>
                  cases hAllocate : copied.memory.allocate
                      (.const (referenceConstant candidate.reference)) with
                  | error error =>
                      cases hCleanup : memory.restorePreserving heapFloor checkpoint <;>
                        simp [stepCore, stepCoreWithMeta, mapState, mapPhase,
                          mapControl, mapDatabaseClauseCursor, mapChoicePoint,
                          mapAttempt, mapReturnFrame, mapStepResult,
                          databaseClauseSelectStep, hCandidates, hMaterialize,
                          hAction, hAllocate, failWith, closeMemory, hCleanup]
                  | ok allocated =>
                      rcases allocated with ⟨copiedReference, allocatedMemory⟩
                      cases remaining <;>
                        simp [stepCore, stepCoreWithMeta, mapState, mapPhase,
                          mapControl, mapDatabaseClauseCursor, mapChoicePoint,
                          mapAttempt, mapReturnFrame, mapStepResult,
                          databaseClauseSelectStep,
                          replacementDatabaseClauseChoices, hCandidates,
                          hMaterialize, hAction, hAllocate]

/-- Demand-driven execution conserves the realization for every exact fuel
prefix.  In particular, open prefixes remain open and answers keep the same
memory and query-variable roots. -/
theorem pullCore_conserves [DecidableEq sigma.scoped.vars]
    [DecidableEq sigma.constants]
    [DecidableEq sigma.functionSymbols] [DecidableEq sigma.relationSymbols]
    {sourceMaterializer : ClauseMaterializer sigma Instruction₁ SourceClause₁}
    {targetMaterializer : ClauseMaterializer sigma Instruction₂ SourceClause₂}
    {sourceClassify : Instruction₁ →
      DispatchAction sigma Instruction₁ SourceClause₁}
    {targetClassify : Instruction₂ →
      DispatchAction sigma Instruction₂ SourceClause₂}
    {instruction : Instruction₁ → Instruction₂}
    {sourceClause : SourceClause₁ → SourceClause₂}
    (realizes : Realization sourceMaterializer targetMaterializer
      sourceClassify targetClassify instruction sourceClause) :
    ∀ fuel (state : StateCore sigma Instruction₁ SourceClause₁),
      pullCore targetMaterializer targetClassify fuel
          (mapState instruction sourceClause state) =
        mapPullResult instruction sourceClause
          (pullCore sourceMaterializer sourceClassify fuel state) := by
  intro fuel
  induction fuel with
  | zero => intro state; rfl
  | succ fuel inductionHypothesis =>
      intro state
      rw [pullCore_succ, pullCore_succ]
      rw [stepCore_conserves realizes state]
      cases hStep : stepCore sourceMaterializer sourceClassify state with
      | terminal result => rfl
      | databaseRequest request next =>
          cases hRestore : next.memory.restorePreserving next.persistentHeapFloor next.queryCheckpoint <;>
            simp [mapStepResult, mapPullResult, mapState, failPullWith,
              closeMemory, hRestore]
      | next next observation =>
          cases observation with
          | none => exact inductionHypothesis next
          | some observation =>
              cases observation with
              | answer _ => rfl
              | output _ => exact inductionHypothesis next

end Conservation
end Mettapedia.Logic.LP.RuntimeQuery
