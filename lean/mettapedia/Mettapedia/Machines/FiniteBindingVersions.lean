module

public import Mettapedia.Machines.FiniteBindingEnvironment
public import Mettapedia.GSLT.Core.BindingStoreCapabilityAlgebra

/-!
# Independently resumable finite binding environments

Finite update paths are one realization of the same class substitutions.
Two paths may retain a common ancestor and extend it independently. Reading
a particular path applies that path's updates only. A refused update is
distinct from a successful read of an unassigned or missing name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FiniteBindingVersions

open FiniteBindingEnvironment
open Mettapedia.GSLT.Core.BindingStoreCapabilityAlgebra

universe u
variable {Term : Type u}

abbrev Path (Term : Type u) := History (Update Term)

def advance (env : Option (FiniteEnv Term)) (update : Update Term) : Option (FiniteEnv Term) :=
  env.bind update.apply

def denote (initial : FiniteEnv Term) (path : Path Term) : Option (FiniteEnv Term) :=
  path.updates.foldl advance (some initial)

/-- Path values can coexist. This statement does not specify their sharing
or the cost of replaying them. -/
def pathStore (initial : FiniteEnv Term) : ForkableStore (Option (FiniteEnv Term)) (Path Term) Unit (Update Term) where
  denote := denote initial
  logicalWrite := advance
  write := History.store.write
  write_exact := by
    intro path update
    simp [denote, History.store, List.foldl_append]
  fork path _ := (path, path)
  fork_left_exact _ _ := rfl
  fork_right_exact _ _ := rfl

abbrev ReadWord (Term : Type u) := Option (List (Report Term))

def readPath (initial : FiniteEnv Term) (path : Path Term) (names : List Nat) : ReadWord Term :=
  (denote initial path).map fun env => env.read names

def pathObservation (initial : FiniteEnv Term) :
    BindingObservation (pathStore initial).toBindingStore (List Nat) (ReadWord Term) where
  observeLogical env names := env.map fun bindings => bindings.read names
  observe path names := (readPath initial path names, path)
  result_exact _ _ := rfl
  state_preserved _ _ := rfl

/-- A word of reads at the end of one update path depends on that path's
logical updates, including whether any of them refused. -/
theorem read_after_updates (initial : FiniteEnv Term) (path : Path Term)
    (updates : List (Update Term)) (names : List Nat) :
    readPath initial ((pathStore initial).toBindingStore.writeMany path updates) names =
      (updates.foldl advance (denote initial path)).map (fun env => env.read names) := by
  have fold : ∀ (start : Option (FiniteEnv Term)) (events : List (Update Term)),
      (pathStore initial).toBindingStore.logicalWriteMany start events = events.foldl advance start := by
    intro start events
    induction events generalizing start with
    | nil => rfl
    | cons update events ih => exact ih (advance start update)
  have exactRead := (pathObservation initial).observe_writeMany_result_exact path updates names
  rw [fold] at exactRead
  exact exactRead

namespace Examples

def base : Path Nat := ⟨[.fresh]⟩
def forked : Path Nat × Path Nat := (pathStore []).fork base ()
def left : Path Nat := (pathStore []).write forked.1 (.assign 0 7)
def right : Path Nat := (pathStore []).write forked.2 (.assign 0 9)
def leftExtended : Path Nat := (pathStore []).write left .fresh

/-- Resuming the left, right, and left again uses the separate meanings,
and the extra fresh name on the left never appears in the right branch. -/
theorem revisit_distinct_branches :
    [readPath [] left [0, 0, 1], readPath [] right [0, 1], readPath [] leftExtended [0, 1],
      readPath [] right [0, 1], readPath [] left [0, 0, 1]] =
    [some [some (.bound 7), some (.bound 7), none], some [some (.bound 9), none],
      some [some (.bound 7), some (.openClass 1)], some [some (.bound 9), none],
      some [some (.bound 7), some (.bound 7), none]] := by
  rfl

theorem no_observation_from_the_other_branch :
    readPath [] left [0] ≠ readPath [] right [0] := by decide

theorem refusal_is_not_a_missing_name :
    readPath [] ((pathStore []).write left (.assign 0 20)) [1] = none ∧
      readPath [] left [1] = some [none] := ⟨rfl, rfl⟩

end Examples

#print axioms pathStore
#print axioms read_after_updates
#print axioms Examples.revisit_distinct_branches
#print axioms Examples.no_observation_from_the_other_branch
#print axioms Examples.refusal_is_not_a_missing_name

end Mettapedia.Machines.FiniteBindingVersions
