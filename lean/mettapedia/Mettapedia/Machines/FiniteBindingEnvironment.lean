module

public import Mathlib.Data.List.Basic

/-!
# Finite binding environments and saved alternatives

A name denotes either an open class or a bound value. The natural numbers
name variables, not locations. In this finite model new names are successive
ordinals and the least name represents an open class. Assigning a value or
identifying two classes updates the denotation of every member of that class.

A saved alternative keeps its own environment. The nested control below
discards alternatives on retry or prune; that is a choice discipline, not a
restriction on how many independent environments may exist. Values are opaque
here: this is class substitution, not recursive term unification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FiniteBindingEnvironment

universe u
variable {Term : Type u}

inductive Reading (Term : Type u) where
  | openClass (representative : Nat)
  | bound (value : Term)
  deriving DecidableEq, Repr

abbrev FiniteEnv (Term : Type u) := List (Reading Term)

def Reading.replace (source : Nat) (replacement : Reading Term) : Reading Term → Reading Term
  | .openClass representative => if representative = source then replacement else .openClass representative
  | .bound value => .bound value

def FiniteEnv.replace (env : FiniteEnv Term) (source : Nat) (replacement : Reading Term) : FiniteEnv Term :=
  env.map (Reading.replace source replacement)

def FiniteEnv.union (env : FiniteEnv Term) (left right : Nat) : FiniteEnv Term :=
  if left < right then env.replace right (.openClass left)
  else if right < left then env.replace left (.openClass right)
  else env

def FiniteEnv.extend (env : FiniteEnv Term) : FiniteEnv Term := env ++ [.openClass env.length]

def envFree (env : FiniteEnv Term) (name : Nat) : Bool :=
  match env[name]? with
  | some (.openClass root) => root == name
  | _ => false

theorem envFree_iff (env : FiniteEnv Term) (name : Nat) :
    envFree env name = true ↔ env[name]? = some (.openClass name) := by
  cases found : env[name]? with
  | none => simp [envFree, found]
  | some value => cases value <;> simp [envFree, found]

inductive Update (Term : Type u) where
  | fresh
  | assign (representative : Nat) (value : Term)
  | identify (left right : Nat)

def Update.apply (env : FiniteEnv Term) : Update Term → Option (FiniteEnv Term)
  | .fresh => some env.extend
  | .assign representative value =>
    if envFree env representative then some (env.replace representative (.bound value)) else none
  | .identify left right =>
    if envFree env left && envFree env right then some (env.union left right) else none

/-- Observe a word of names, including repetitions and missing names. -/
def FiniteEnv.read (env : FiniteEnv Term) (names : List Nat) : List (Option (Reading Term)) :=
  names.map fun name => env[name]?

/-- An ordered read needs exactly the pointwise observations at the names
requested. No agreement on unrequested bindings is required. -/
theorem read_eq_iff (first second : FiniteEnv Term) (names : List Nat) :
    first.read names = second.read names ↔ ∀ name ∈ names, first[name]? = second[name]? := by
  induction names with
  | nil => simp [FiniteEnv.read]
  | cons name names ih =>
    simp only [FiniteEnv.read, List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp] at ih ⊢
    exact and_congr_right (fun _ => ih)

/-- A current environment and the saved values of nested alternatives. -/
structure EnvironmentMachine (Term : Type u) where
  current : FiniteEnv Term
  choices : List (FiniteEnv Term)

def EnvironmentMachine.push (state : EnvironmentMachine Term) : EnvironmentMachine Term :=
  ⟨state.current, state.current :: state.choices⟩

def EnvironmentMachine.cut (state : EnvironmentMachine Term) (bypass : Nat) : EnvironmentMachine Term :=
  ⟨state.current, state.choices.drop bypass⟩

def EnvironmentMachine.backtrack (state : EnvironmentMachine Term) (depth : Nat) : Option (EnvironmentMachine Term) :=
  state.choices[depth]?.map fun remembered => ⟨remembered, state.choices.drop (depth + 1)⟩

def EnvironmentMachine.applyUpdate (state : EnvironmentMachine Term) (update : Update Term) :
    Option (EnvironmentMachine Term) :=
  (update.apply state.current).map fun next => ⟨next, state.choices⟩

/-- `none` on the outside means no such alternative. Missing names in a
present alternative are entries of its observation word. -/
def EnvironmentMachine.savedRead (state : EnvironmentMachine Term) (depth : Nat) (names : List Nat) :
    Option (List (Option (Reading Term))) :=
  state.choices[depth]?.map fun alternative => alternative.read names

theorem saved_read_after_update {before after : EnvironmentMachine Term} {update : Update Term}
    (step : before.applyUpdate update = some after) (depth : Nat) (names : List Nat) :
    after.savedRead depth names = before.savedRead depth names := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp step
  rfl

theorem backtrack_reads_saved (state : EnvironmentMachine Term) (depth : Nat) (names : List Nat) :
    (state.backtrack depth).map (fun after => after.current.read names) = state.savedRead depth names := by
  simp [EnvironmentMachine.backtrack, EnvironmentMachine.savedRead, Option.map_map, Function.comp_def]

abbrev Report (Term : Type u) := Option (Reading Term)

inductive Command (Term : Type u) where
  | update (update : Update Term)
  | enter
  | backtrack (depth : Nat)
  | cut (bypass : Nat)
  | read (names : List Nat)
  | silent

/-- The `silent` event leaves state and reports unchanged. Whether a schedule
counts such an event is a separate choice of observation clock. -/
def step (state : EnvironmentMachine Term) : Command Term → Option (EnvironmentMachine Term × List (Report Term))
  | .update update => (state.applyUpdate update).map fun next => (next, [])
  | .enter => some (state.push, [])
  | .backtrack depth => (state.backtrack depth).map fun next => (next, [])
  | .cut bypass => some (state.cut bypass, [])
  | .read names => some (state, state.current.read names)
  | .silent => some (state, [])

namespace Examples

def caller : EnvironmentMachine Nat := (⟨[.openClass 0], []⟩ : EnvironmentMachine Nat).push

theorem edited_current_keeps_saved_observations :
    caller.applyUpdate (.assign 0 11) = some ⟨[.bound 11], [[.openClass 0]]⟩ ∧
    (⟨[.bound 11], [[.openClass 0]]⟩ : EnvironmentMachine Nat).savedRead 0 [0, 0, 1] =
      some [some (.openClass 0), some (.openClass 0), none] := ⟨rfl, rfl⟩

theorem current_projection_loses_saved_observations :
    let before : EnvironmentMachine Nat := ⟨[.bound 7], [[.openClass 0]]⟩
    let after : EnvironmentMachine Nat := (⟨[.bound 7], []⟩ : EnvironmentMachine Nat).push
    caller.applyUpdate (.assign 0 7) = some before ∧
    before.current = after.current ∧ before.savedRead 0 [0] ≠ after.savedRead 0 [0] :=
  ⟨rfl, rfl, by decide⟩

end Examples

#print axioms read_eq_iff
#print axioms saved_read_after_update
#print axioms backtrack_reads_saved
#print axioms Examples.edited_current_keeps_saved_observations
#print axioms Examples.current_projection_loses_saved_observations

end Mettapedia.Machines.FiniteBindingEnvironment
