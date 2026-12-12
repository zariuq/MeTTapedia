module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSource
public import Mettapedia.Logic.LP.RuntimeListCompletion

@[expose] public section

/-!
# Goal selection in a reached PeTTa invocation

The memo hook gets the reached list and output. Its first success selects
the goal irrevocably. Only completed hook failure takes the ordinary
`=..` branch. The subsequent `call/1` is inside the source catcher;
selection and construction are outside it. The ordinary fallback builds
its list from the original operand and destination roots.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolution

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory MemoryError)
open Mettapedia.Logic.LP.RuntimeMaterialize (RuntimeAtom)
open Mettapedia.Logic.LP.RuntimeRetainedCheckpoint (Extends allocation_extends)
open Mettapedia.Logic.LP.RuntimeListCompletion (address_list_extends)
open Mettapedia.Logic.LP.RuntimeQuery (QueryError QueryMaterializer allocateAddressList decodeAddressList)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.RuntimeControl (RuntimeGoal Session World)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma collectionEncoding)
open MainlineGraphReduce (Invocation)

structure Roots where
  name : Addr
  goal : Addr
  catcher : Addr
  fallback : Addr

def prepare (memory : Memory Sigma.scoped) (scope : Nat) (entered : Invocation Sigma) :
    Except MemoryError (Roots × Memory Sigma.scoped) := do
  let (name, memory) ← memory.allocate (.const (.atom entered.head))
  let (goal, memory) ← memory.allocate (.var (.at scope ⟨"Goal", 0⟩) none)
  let (catcher, memory) ← memory.allocate (.var (.at scope ⟨"Exception", 1⟩) none)
  let (fallback, memory) ← allocateAddressList collectionEncoding memory (name :: (entered.actuals ++ [entered.destination]))
  pure (⟨name, goal, catcher, fallback⟩, memory)

/-- Preparation allocates only the new control cells. Every old cell and
the entire trail remain available with their original identity. -/
theorem prepare_only_allocates (memory : Memory Sigma.scoped) (scope : Nat) (entered : Invocation Sigma)
    {roots : Roots} {after : Memory Sigma.scoped}
    (built : prepare memory scope entered = .ok (roots, after)) : Extends memory after := by
  unfold prepare at built
  cases hName : memory.allocate (.const (.atom entered.head)) with
  | error _ => simp [hName, bind, Except.bind] at built
  | ok nameMade =>
    obtain ⟨name, named⟩ := nameMade
    simp only [hName, bind, Except.bind] at built
    cases hGoal : named.allocate (.var (.at scope ⟨"Goal", 0⟩) none) with
    | error _ => simp [hGoal] at built
    | ok goalMade =>
      obtain ⟨goal, withGoal⟩ := goalMade
      simp only [hGoal] at built
      cases hCatcher : withGoal.allocate (.var (.at scope ⟨"Exception", 1⟩) none) with
      | error _ => simp [hCatcher] at built
      | ok catching =>
        obtain ⟨catcher, withCatcher⟩ := catching
        simp only [hCatcher] at built
        cases hList : allocateAddressList collectionEncoding withCatcher
          (name :: (entered.actuals ++ [entered.destination])) with
        | error _ => simp [hList] at built
        | ok fallbackMade =>
          obtain ⟨fallback, ready⟩ := fallbackMade
          simp only [hList] at built
          cases built
          exact ((allocation_extends hName).trans (allocation_extends hGoal)).trans
            ((allocation_extends hCatcher).trans (address_list_extends hList))

def call (name : String) (arguments : List Addr) : RuntimeGoal Sigma.scoped :=
  .call ⟨⟨name, arguments.length⟩, arguments.toArray⟩

def selection (entered : Invocation Sigma) (roots : Roots) : RuntimeGoal Sigma.scoped :=
  .ifThenElse [call "metta_memoized_dispatch_call" [roots.name, entered.spine, entered.destination, roots.goal]]
    [] [call "=.." [roots.goal, roots.fallback]]

def invocation (roots : Roots) : RuntimeGoal Sigma.scoped :=
  .catch [call "call" [roots.goal]] roots.catcher [.fail]

def materializer :
    QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma) where
  materialize memory scope entered := do
    let (roots, memory) ← prepare memory scope entered
    pure ⟨memory, [selection entered roots, invocation roots], []⟩

/-- This test is only a consistency check of an already authorized arity,
not a new registration read. In particular the hook cannot see a new,
unshared argument list reconstructed from the arity vector. -/
def openOnSpine (build : QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma))
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (_owns : world.memory = entered.memory) : Except QueryError (Session Sigma) := do
  if (MainlineGraphSource.directCall entered).checkWellFormed world.memory.heap then
    let actuals ← decodeAddressList collectionEncoding world.memory.heap entered.spine
    if actuals = entered.actuals then
      ReachedQuery.startPreparingAt SourceRuntime.services world retainedTop build entered
    else .error .predicateMismatch
  else .error (.memory .illFormedHeap)

theorem opening_checks_roots_before_allocation
    (build : QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma))
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) {session : Session Sigma}
    (opened : openOnSpine build world retainedTop entered owns = .ok session) :
    (MainlineGraphSource.directCall entered).checkWellFormed world.memory.heap = true := by
  cases live : (MainlineGraphSource.directCall entered).checkWellFormed world.memory.heap with
  | true => rfl
  | false => simp [openOnSpine, live] at opened

theorem successful_opening_has_an_original_output_cell
    (build : QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma))
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) {session : Session Sigma}
    (opened : openOnSpine build world retainedTop entered owns = .ok session) :
    entered.destination < entered.memory.heap.size := by
  have live := (RuntimeAtom.wellFormed_of_check
    (opening_checks_roots_before_allocation build world retainedTop entered owns opened)).2
  rw [MainlineGraphSource.directCall_roots] at live
  simpa only [owns] using live entered.destination (List.mem_append_right _ (List.mem_singleton_self _))

theorem opening_prepares_on_the_original_spine
    (build : QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma))
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) {session : Session Sigma}
    (opened : openOnSpine build world retainedTop entered owns = .ok session) :
    decodeAddressList collectionEncoding entered.memory.heap entered.spine = .ok entered.actuals ∧
    ReachedQuery.startPreparingAt SourceRuntime.services world retainedTop build entered = .ok session := by
  have live := opening_checks_roots_before_allocation build world retainedTop entered owns opened
  simp only [openOnSpine, live, ite_true] at opened
  cases decoded : decodeAddressList collectionEncoding world.memory.heap entered.spine with
  | error _ => simp [decoded, bind, Except.bind] at opened
  | ok actuals =>
      simp only [decoded, bind, Except.bind] at opened
      by_cases agreed : actuals = entered.actuals
      · rw [ite_eq_left agreed] at opened
        exact ⟨by rw [← owns, decoded, agreed], opened⟩
      · simp [agreed] at opened

theorem opening_consults_the_original_spine
    (build : QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma))
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) {session : Session Sigma}
    (opened : openOnSpine build world retainedTop entered owns = .ok session) :
    decodeAddressList collectionEncoding entered.memory.heap entered.spine = .ok entered.actuals ∧
    session.state.queryCheckpoint = entered.memory.checkpoint ∧
    session.state.persistentHeapFloor = retainedTop ∧
    session.database = world.database ∧ session.globals = world.globals := by
  obtain ⟨spine, built⟩ := opening_prepares_on_the_original_spine build world retainedTop entered owns opened
  obtain ⟨checkpoint, floor, _, database, globals⟩ := ReachedQuery.prepared_checkpoint_and_floor_are_distinct
    SourceRuntime.services world retainedTop build entered built
  exact ⟨spine, checkpoint.trans (congrArg (·.checkpoint) owns), floor, database, globals⟩

def openResolved (world : World Sigma) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) : Except QueryError (Session Sigma) :=
  openOnSpine materializer world world.memory.heap.size entered owns

theorem openResolved_consults_the_original_spine (world : World Sigma) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) {session : Session Sigma}
    (opened : openResolved world entered owns = .ok session) :
    decodeAddressList collectionEncoding entered.memory.heap entered.spine = .ok entered.actuals ∧
    session.state.queryCheckpoint = entered.memory.checkpoint ∧
    session.state.persistentHeapFloor = entered.memory.heap.size ∧
    session.database = world.database ∧ session.globals = world.globals := by
  obtain ⟨spine, checkpoint, floor, database, globals⟩ :=
    opening_consults_the_original_spine materializer world world.memory.heap.size entered owns opened
  exact ⟨spine, checkpoint, floor.trans (congrArg (·.heap.size) owns), database, globals⟩

theorem hook_roots_come_from_the_invocation (entered : Invocation Sigma) (roots : Roots) :
    selection entered roots = .ifThenElse
      [.call ⟨⟨"metta_memoized_dispatch_call", 4⟩, #[roots.name, entered.spine, entered.destination, roots.goal]⟩]
      [] [.call ⟨⟨"=..", 2⟩, #[roots.goal, roots.fallback]⟩] := rfl

theorem invocation_uses_the_goal_selected_by_the_hook_or_fallback (roots : Roots) :
    invocation roots = .catch [.call ⟨⟨"call", 1⟩, #[roots.goal]⟩] roots.catcher [.fail] := rfl

abbrev State := RuntimeControl.State Sigma
abbrev Choice := RuntimeQuery.ChoicePointCore Sigma (RuntimeGoal Sigma.scoped) SourceSignature.Clause

def selectedReturn (entry : State) (roots : Roots) (rest : List (RuntimeGoal Sigma.scoped)) :
    RuntimeQuery.ReturnFrameCore Sigma (RuntimeGoal Sigma.scoped) :=
  { continuation := invocation roots :: rest, callerCutDepth := entry.control.cutDepth,
    commit := .hard entry.choices.length }

def savedFallback (entry : State) (roots : Roots) (rest : List (RuntimeGoal Sigma.scoped)) :
    RuntimeQuery.BranchChoiceCore Sigma (RuntimeGoal Sigma.scoped) :=
  ⟨entry.memory.checkpoint,
    ⟨call "=.." [roots.goal, roots.fallback] :: invocation roots :: rest,
      entry.control.cutDepth, entry.control.frames⟩⟩

theorem selector_installs_the_original_fallback_and_caller_depth
    (entry : State) (entered : Invocation Sigma) (roots : Roots) (rest : List (RuntimeGoal Sigma.scoped)) :
    RuntimeQuery.ifThenElseStep entry
      [call "metta_memoized_dispatch_call" [roots.name, entered.spine, entered.destination, roots.goal]]
      [] [call "=.." [roots.goal, roots.fallback]] (invocation roots :: rest) =
      .next { entry with
        control := ⟨[call "metta_memoized_dispatch_call" [roots.name, entered.spine, entered.destination, roots.goal]],
          entry.choices.length + 1, selectedReturn entry roots rest :: entry.control.frames⟩
        choices := .branch (savedFallback entry roots rest) :: entry.choices } none := rfl

/-- Success keeps the binding of the selected goal, removes the fallback
and all hook-local alternatives, and keeps every older caller choice. -/
theorem selected_goal_commits_before_invocation
    (entry reached : State) (roots : Roots) (rest : List (RuntimeGoal Sigma.scoped)) (newer : List Choice)
    (returned : reached.control.frames = selectedReturn entry roots rest :: entry.control.frames)
    (owned : reached.choices = newer ++ .branch (savedFallback entry roots rest) :: entry.choices) :
    RuntimeQuery.emptyCurrentStep reached =
      .next { reached with
        control := ⟨invocation roots :: rest, entry.control.cutDepth, entry.control.frames⟩
        choices := entry.choices } none := by
  have depth : entry.choices.length ≤ reached.choices.length := by
    simp only [owned, List.length_append, List.length_cons]
    omega
  have keep : RuntimeQuery.retainBottom entry.choices.length reached.choices = entry.choices := by
    have grouped : newer ++ .branch (savedFallback entry roots rest) :: entry.choices =
        (newer ++ [.branch (savedFallback entry roots rest)]) ++ entry.choices :=
      (List.append_assoc newer [.branch (savedFallback entry roots rest)] entry.choices).symm
    rw [owned, grouped]
    exact Mettapedia.Machines.ScopedCommit.retainBottom_append
      (newer ++ [.branch (savedFallback entry roots rest)]) entry.choices
  simpa only [selectedReturn, keep] using
    RuntimeQuery.emptyCurrentStep_commit_of_depth reached (selectedReturn entry roots rest) entry.control.frames
      entry.choices.length returned rfl rfl rfl depth

/-- Exhausting the hook restores its saved logical bindings and enters
construction before installing the exception handler for the call. -/
theorem exhausted_hook_restores_then_constructs
    (entry reached : State) (roots : Roots) (rest : List (RuntimeGoal Sigma.scoped))
    (memory : Memory Sigma.scoped)
    (top : reached.choices = .branch (savedFallback entry roots rest) :: entry.choices)
    (restored : reached.memory.restorePreserving reached.persistentHeapFloor entry.memory.checkpoint = .ok memory) :
    RuntimeQuery.backtrackStep reached =
      .next { reached with
        memory := memory
        control := ⟨call "=.." [roots.goal, roots.fallback] :: invocation roots :: rest,
          entry.control.cutDepth, entry.control.frames⟩
        choices := entry.choices
        phase := .dispatch } none :=
  RuntimeQuery.backtrackStep_branch_of_restore reached (savedFallback entry roots rest) entry.choices memory top restored

/-- Once the protected goal is pending, source dispatch actually invokes
the standard meta-call decoder on its reached root. -/
theorem protected_goal_uses_the_canonical_decoder (state : State) (roots : Roots)
    (program : SourceSignature.Program) (rest : List (RuntimeGoal Sigma.scoped))
    (phase : state.phase = .dispatch)
    (current : state.control.current = call "call" [roots.goal] :: rest) :
    RuntimeControl.stepWith SourceRuntime.services program state =
      RuntimeQuery.metaCallStep SourceRuntime.services.decoder state (.call roots.goal []) rest :=
  RuntimeQuery.stepCoreWithMeta_metaCall_of_dispatch _ _ _ _ _ _ _ phase current rfl

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolution

end
