module

public import Mettapedia.GSLT.Dynamics.RuleChange.Bags

/-!
# Example: a loop of six rules, and changes of it

A loop talks to a language model on behalf of a user. Its state is a bag of facts: messages that wait, the history, the
number of the next question, and who has the word. Six rules move it on (`core`):

| rule | takes | makes |
|---|---|---|
| `hear` | a message, the turn, the history | the history with the message, the turn to think |
| `ask` | the turn to think, the number, the history | a question to the model, the next number, the history |
| `act` | an answer that wants a tool | a call of the tool |
| `note` | the result of the tool, the history | the history with the result, the turn to think |
| `nag` | an answer that only says something, the history | the history with a reminder, the turn to think |
| `pause` | an answer that wants to rest, the history | the history with "rested", the turn to rest |

Two more belong to the world: the model `answers`, and the tool `returns`.

The theories that come up:

* `lazy` gets a rule `doze`: the turn to think becomes the turn to rest.
* `shared` loses the rule `nag`.
* `calm` has the rule `hush` in the place of `nag`: when the model only says something, the loop writes "rested" and
  rests.
* `toolless` has no tools. `act` and `note` are gone, and `refuse` tells the model so when it wants one (`HandOver`).

## Which changes are maps

The state is left alone. Then there is a map from `core` to `lazy`, from `shared` to `core` and from `shared` to `calm`.
There is none from `core` to `calm`, since nothing in `calm` does what `nag` did, not even a run; and none from `lazy` to
`core`. So the change of `core` into `calm` is not a map, but it is a pair of maps out of `shared`.

`Behaviour` says what has to be asked again after each change, `HandOver` what becomes of a tool that runs when the change
comes, and `Log` what becomes of the loop's log. `Authored` writes the rules as a language.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop

open Mettapedia.GSLT.IndexedOperational

/-! ## The loop -/

/-- An entry of the history. -/
inductive Entry
  /-- The user said this. -/
  | user (text : String)
  /-- This tool was called, and this came out. -/
  | did (call out : String)
  /-- The model only said something and was reminded to go on. -/
  | nagged (text : String)
  /-- The loop went to rest. -/
  | rested
  /-- The model wanted a tool and was told that there is none. -/
  | refused (call : String)
  deriving DecidableEq

/-- What the model can answer. -/
inductive Reply
  | wants (call : String)
  | tells (text : String)
  | rests
  deriving DecidableEq

/-- What the loop does with its turn. -/
inductive Mode
  | think
  | rest
  deriving DecidableEq

/-- The facts of a state. -/
inductive Fact
  /-- A message that waits. -/
  | event (text : String)
  /-- The loop has the word. -/
  | turn (mode : Mode)
  /-- The number of the next question. -/
  | number (n : ℕ)
  /-- The history, latest entry first. -/
  | past (history : List Entry)
  /-- The model has the word. -/
  | askModel (n : ℕ) (history : List Entry)
  /-- The model has answered. -/
  | answer (n : ℕ) (reply : Reply)
  /-- A tool has the word. -/
  | runTool (n : ℕ) (call : String)
  /-- The tool has returned. -/
  | result (n : ℕ) (call out : String)
  deriving DecidableEq

/-- The names of all rules that come up. -/
inductive Name
  | hear | ask | act | note | nag | pause
  | doze | hush | record | merge | forget | refuse
  | answers | returns
  deriving DecidableEq

open SixRuleLoop.Fact

/-- What each rule takes and makes. -/
inductive Row : Name → Multiset Fact → Multiset Fact → Prop
  | hear (e m h) : Row .hear {event e, turn m, past h} {past (.user e :: h), turn .think}
  | ask (n h) : Row .ask {turn .think, number n, past h} {askModel n h, number (n + 1), past h}
  | act (n c) : Row .act {answer n (.wants c)} {runTool n c}
  | note (n c o h) : Row .note {result n c o, past h} {past (.did c o :: h), turn .think}
  | nag (n t h) : Row .nag {answer n (.tells t), past h} {past (.nagged t :: h), turn .think}
  | pause (n h) : Row .pause {answer n .rests, past h} {past (.rested :: h), turn .rest}
  | doze : Row .doze {turn .think} {turn .rest}
  | hush (n t h) : Row .hush {answer n (.tells t), past h} {past (.rested :: h), turn .rest}
  | record (n h) : Row .record {answer n .rests, past h} {past (.rested :: h), turn .think}
  | merge (m m') : Row .merge {turn m, turn m'} {turn .think}
  | forget (e h) : Row .forget {past (e :: h)} {past h}
  | refuse (n c h) : Row .refuse {answer n (.wants c), past h} {past (.refused c :: h), turn .think}
  | answers (n h r) : Row .answers {askModel n h} {answer n r}
  | returns (n c o) : Row .returns {runTool n c} {result n c o}

/-- The rules on whole states. -/
abbrev loop : Book Name (Multiset Fact) := Table.book Row

/-- The six rules. -/
def core : Set Name := {.hear, .ask, .act, .note, .nag, .pause}
/-- With a rule that dozes off. -/
def lazy : Set Name := insert .doze core
/-- Without the reminder. -/
def shared : Set Name := core \ {.nag}
/-- With rest in the place of the reminder. -/
def calm : Set Name := insert .hush shared
/-- The model answers, the tool returns. -/
def world : Set Name := {.answers, .returns}

/-! ## Which changes are maps -/

/-- A map of theories that leaves the state alone. -/
def IsMap (A B : Set Name) : Prop := ∃ f : loop.theory A ⟶ loop.theory B, f.mapTerm = id

/-- The same for maps that may take a step to a run. -/
def IsRunMap (A B : Set Name) : Prop :=
  ∃ f : (⟨(loop.theory A).theory⟩ : PathTheory) ⟶ ⟨(loop.theory B).theory⟩, f.mapTerm = id

theorem isRunMap_of_isMap {A B : Set Name} (map : IsMap A B) : IsRunMap A B :=
  Book.exists_runMap_iff.mpr fun s t step => .single (Book.exists_stepMap_iff.mp map s t step)

theorem core_to_lazy : IsMap core lazy := ⟨loop.incl (Set.subset_insert _ _), rfl⟩

theorem shared_to_core : IsMap shared core := ⟨loop.incl Set.sdiff_subset, rfl⟩

theorem shared_to_calm : IsMap shared calm := ⟨loop.incl (Set.subset_insert _ _), rfl⟩

/-- How many reminders the histories in the state hold. -/
def reminders : Fact → ℕ
  | past h => h.countP fun | .nagged _ => true | _ => false
  | _ => 0

/-- Without `nag` the state gets no reminder. -/
theorem calm_no_reminder : loop.Keeps calm fun s => total reminders s = 0 := by
  refine Table.keeps_iff.mpr fun r inCalm takes makes row rest => ?_
  cases row <;> simp [calm, shared, core, reminders] at inCalm ⊢

/-- **No map from `core` to `calm`.** What `nag` does no run of `calm` does. -/
theorem not_core_to_calm : ¬ IsRunMap core calm := by
  intro map
  have run := Book.exists_runMap_iff.mp map ({answer 0 (.tells ""), past []} + 0) ({past [.nagged ""], turn .think} + 0)
    ⟨.nag, by simp [core], _, _, _, .nag 0 "" [], rfl, rfl⟩
  have := calm_no_reminder.reach run (by simp [reminders])
  simp [reminders] at this

/-- **No map from `lazy` to `core`.** What `doze` does no run of `core` does: alone with the turn to think, no rule of
`core` can fire. -/
theorem not_lazy_to_core : ¬ IsRunMap lazy core := by
  intro map
  have run := Book.exists_runMap_iff.mp map ({turn .think} + 0) ({turn .rest} + 0)
    ⟨.doze, by simp [lazy], _, _, _, .doze, rfl, rfl⟩
  have stays : loop.Keeps core fun s => s = {turn .think} := by
    refine Table.keeps_iff.mpr fun r inCore takes makes row rest same => ?_
    have size := congrArg Multiset.card same
    cases row <;> simp [core] at inCore size
    case act n c => exact absurd (congrArg (answer n (.wants c) ∈ ·) same) (by simp)
  simpa using stays.reach run (by simp)

#print axioms not_core_to_calm
#print axioms not_lazy_to_core

end Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop
