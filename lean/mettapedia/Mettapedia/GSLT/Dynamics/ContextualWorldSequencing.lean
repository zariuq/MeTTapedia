module

public import Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

/-!
# Sequencing in isolated contextual worlds

Each selected world passes its state and history to the continuation. The
results retain the authored order, and earlier deferred intents precede later
ones. Mapping changes only the answer carried by each world.
-/

@[expose] public section

namespace Mettapedia.GSLT.Dynamics.ContextualWorldSequencing

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

set_option autoImplicit false

universe uState uAnswer uOther uIntent

namespace WorldResult

/-- Retain a world's history, state and intents while mapping its answer. -/
def mapAnswer {State : Type uState} {Answer : Type uAnswer}
    {Other : Type uOther} {Intent : Type uIntent}
    (function : Answer → Other) (world : WorldResult State Answer Intent) :
    WorldResult State Other Intent :=
  { branch := world.branch, answer := function world.answer,
    state := world.state, intents := world.intents }

/-- A continuation's deferred requests follow the selected prefix's requests. -/
def prependIntents {State : Type uState} {Answer : Type uAnswer}
    {Intent : Type uIntent} (earlier : List Intent)
    (world : WorldResult State Answer Intent) : WorldResult State Answer Intent :=
  { world with intents := earlier ++ world.intents }

end WorldResult

section Handler

variable {State : Type uState} {Answer : Type uAnswer}
  {Other : Type uOther} {Intent : Type uIntent}

/-- Exact sequencing semantics: each selected answer passes its own state and
branch history to the continuation, while its intents precede later intents. -/
theorem runWorldsAt_bind (program : Program State Answer Intent)
    (next : Answer → Program State Other Intent) (state : State) (branch : BranchTrace) :
    runWorldsAt (program.bind next) state branch =
      (runWorldsAt program state branch).flatMap fun prior =>
        (runWorldsAt (next prior.answer) prior.state prior.branch).map
          (WorldResult.prependIntents prior.intents) := by
  induction program generalizing state branch with
  | pure answer =>
      simp only [Program.bind, runWorldsAt, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact (List.map_id _).symm
  | choose left right leftIH rightIH =>
      simp only [Program.bind, runWorldsAt, leftIH, rightIH, List.flatMap_append]
  | read continuation continuationIH =>
      exact continuationIH state state branch
  | write newState continuation continuationIH =>
      exact continuationIH newState branch
  | intent request continuation continuationIH =>
      simp only [Program.bind, runWorldsAt, continuationIH, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def, WorldResult.prependIntents]
      rfl

/-- Mapping answers does not reset the selected state, erase branch identity,
or alter deferred intents. -/
theorem runWorldsAt_map (function : Answer → Other)
    (program : Program State Answer Intent) (state : State) (branch : BranchTrace) :
    runWorldsAt (Program.map function program) state branch =
      (runWorldsAt program state branch).map (WorldResult.mapAnswer function) := by
  rw [Program.map, runWorldsAt_bind]
  simp only [runWorldsAt, List.map_cons, List.map_nil,
    WorldResult.prependIntents, List.append_nil]
  exact List.map_eq_flatMap.symm

theorem runWorlds_bind (program : Program State Answer Intent)
    (next : Answer → Program State Other Intent) (state : State) :
    runWorlds (program.bind next) state =
      (runWorlds program state).flatMap fun prior =>
        (runWorldsAt (next prior.answer) prior.state prior.branch).map
          (WorldResult.prependIntents prior.intents) :=
  runWorldsAt_bind program next state []

end Handler

end Mettapedia.GSLT.Dynamics.ContextualWorldSequencing
