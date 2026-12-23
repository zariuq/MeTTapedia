module

public import Mettapedia.Languages.MeTTa.SpaceKindGSLT
public import Mettapedia.Languages.MeTTa.ChoicePointReclamation
public import Mettapedia.Machines.GracePeriodPins
public import Mettapedia.Machines.ProgramVisibility
public import Mettapedia.Machines.RemoveAtomUnifies

/-!
# Prolog's dynamic database as a kind of space

Prolog's dynamic database keeps the clauses of each predicate in order: `assertz/1` appends a
clause, `asserta/1` prepends one, and the first solution of ISO `retract/1` removes the first
clause that unifies with its argument. PeTTa's `remove-atom` removes every atom that unifies with
its pattern (`RemoveAtomUnifies`). The two removals differ, so they are two kinds of the one
signature of `SpaceKinds`, each with its laws in the sense of `SpaceKindTheories`.

* **The kinds.** `retractKind` and `removeAllKind` append on `add`; their removals are the laws
  `retractsFirst` and `removesUnifiers`. Each theory, `retractTheory` and `removeAllTheory`, has
  its kind as its one model (`retractMachine_models`, `retract_determines`,
  `removeAllMachine_models`, `removeAll_determines`), and each kind is definable over every
  ordered engine (`retract_instance`, `removeAll_instance`). With syntactic equality for
  unification, MeTTa's log models the ISO theory (`logMachine_models_retract`), so the ISO kind
  is then a bag (`retract_ground_bag`). Controls: the kinds differ on two copies of a clause
  (`kinds_differ`); under unification the ISO kind is not a bag (`retract_not_bag`), and PeTTa's
  is not a bag even for ground atoms (`removeAll_not_bag`).
* **The database** is the ISO kind with `asserta`, which puts a clause first
  (`databaseMachine`, `database_commands`, `database_asserta`). Like a queue's front or a
  stack's top (`SpaceKindContracts`), `asserta` belongs to the kind's own interface, not to the
  common one: through the space view it is `add-atom` (`asserta_view`), and only the clause
  order, which the kind's own interface reads, tells them apart (`asserta_example`). A
  predicate's clauses depend only on its own updates when a pattern unifies only with clauses
  of its own predicate (`clausesOf_behaviour`); without that they need not (`respects_needed`).
* **Reads at earlier generations.** The read at generation `g` of a history is its read after
  its first `g` updates (`SpaceKindTheories.readAt`).
  Persistence is stated for machines over any commands, so the persistent version of the
  database, `asserta` included, keeps the read at every earlier generation (`versions_readAt`).
  On the space interface these reads are the configurations that the kind's GSLT reaches
  (`SpaceKindGSLT.multiStep_empty_iff`, `multiStep_iff_readAt`). When every pattern unifies only
  with clauses of its own predicate, a predicate's clauses at generation `g` are the read of its
  own updates at their number among the first `g` (`clausesOf_readAt`): counting only its own
  updates renumbers the generations at which its clauses are read.
* **One store serves every generation.** The database instantiates the store of
  `GracePeriodPins` with clauses: `assertz/1` and `asserta/1` insert at either end, and a
  retraction erases its clause by identity (`update`); a retraction without a solution changes
  nothing and makes no generation, as in SWI-Prolog (`update_unsolved`). Every update is an
  edit of the store (`update_edits`), which keeps the reads at the generations reached so far
  (`Store.entries_edits`). From the empty store, the read at the generation reached after the
  first `g` updates of a history is the history's read at `g` (`run_serves`).
* **`retract/1` is nondeterministic** (ISO 8.9.3). Called at generation `g`, its solutions are
  the clauses visible at `g` that its pattern unifies with, in order (`solutions`,
  `solutions_read`). While its reader keeps `g` pinned, every state the store moves to has the
  same solutions (`solutions_moves`), and taking a solution erases its clause by identity
  (`Store.erase`), which changes nothing once the clause is no longer alive. Controls: removing
  a later solution by its pattern instead removes another clause (`retry_by_identity`), and a
  solution succeeds although its clause was retracted after the call (`burse_example`).
* **The two update views differ.** `enumerate` runs a call that backtracks through its
  predicate's clauses in the store, reading them at its entry generation (the logical update
  view, grain `.call` of `ProgramVisibility`) or re-reading the current generation at the next
  position (grain `.read`). Under the logical view a call enumerates the clause list it entered
  with (`enumerate_call`). Controls: the classic `p :- assertz(p), fail.`
  (`assert_during_call`), a clause asserting a copy of itself (`self_assert`), and a clause
  retracted during the call (`retract_during_call`). Grain `.read` re-reads by position, which
  is not an immediate update view: a clause that retracts itself makes the call skip the next
  clause (`self_retract_skips`), and a clause that runs `asserta` is tried again at every
  backtrack (`asserta_retries_same`).
* **Reclaiming clauses.** A reader pins the entry generations of its running calls and of its
  live alternatives, each `Alternative` a choice point of `ChoicePointReclamation` with its
  call's generation (`pinned`). Entering a call is a `pin` step (`enter`). A call's exit and an
  exhausted alternative are `repin` steps when everything the reader holds stays visible at a
  remaining pin (`drop`), and so is a cut, which also keeps the bindings retained (`cut`). In a
  reachable store, a collector run that has scanned every reader keeps the read at every such
  generation (`reads_kept`). A cut lets a reclamation proceed: after it, scanning the reader
  adds only the generations it keeps to the run's marks, and a run that then finishes frees an
  erased clause visible at none of the marks, so the read changes wherever the clause was
  visible, such as at a cut alternative's generation (`cut_frees`). Control:
  reclaiming a clause that a live alternative pins changes its retry; after the cut, the same
  run keeps the running call's read (`reclaim_pinned_control`).
* **Backtracking does not undo the database.** The bindings carry the undo log and the database
  lies outside it (`Config`). Retrying an alternative rolls the bindings back to its mark and
  leaves the database (`Config.retry_database`). After any nested history of the bindings, and
  any moves of the store while a reader keeps the alternative's generation pinned (updates and
  solutions of `retract/1` among them, `update_moves`), the retry has the bindings the
  alternative saved and the same read at the alternative's generation (`retry_sees_entry`).
  Control: the same history kept as one more logged key loses an assertion on backtracking
  (`backtracking_keeps_assert`).

The laws are parametric in the implementation: in the unification relation, in which readers
hold pins (a thread holding the pins of all its frames, or each frame and choice point on its
own), and in the engine under the kind.

## References

* ISO/IEC 13211-1:1995, *Information technology — Programming languages — Prolog — Part 1:
  General core*, 7.5.4 "A logical database update" and 8.9.3 "retract/1".
* T. G. Lindholm and R. A. O'Keefe, *Efficient implementation of a defensible semantics for
  dynamic Prolog code*, Logic Programming: Proceedings of the Fourth International Conference
  (ICLP 1987), MIT Press, 21–39.
* SWI-Prolog Reference Manual, section 4.14.1, `retract/1`, with an example by Jan Burse, and
  section 4.14.1.1 "Update view": goals are tagged with the generation in which they started,
  and clauses with the generations in which they were created and erased.
* P. E. McKenney and J. D. Slingwine, *Read-copy update: using execution history to solve
  concurrency problems*, Parallel and Distributed Computing and Systems (PDCS 1998), 509–518.
* K. Fraser, *Practical lock-freedom*, Technical Report UCAM-CL-TR-579, University of Cambridge
  Computer Laboratory, 2004.
* T. E. Hart, P. E. McKenney, A. Demke Brown and J. Walpole, *Performance of memory reclamation
  for lockless synchronization*, Journal of Parallel and Distributed Computing 67(12),
  1270–1285, 2007.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrologDatabaseKind

open Mettapedia.Languages.MeTTa.SpaceKinds
open Mettapedia.Languages.MeTTa.SpaceKindRefinement
open Mettapedia.Languages.MeTTa.SpaceKindTheories
open Mettapedia.Languages.MeTTa.SpaceKindEngine
open Mettapedia.Languages.MeTTa.SpaceKindGSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var)
open Mettapedia.Languages.MeTTa.ChoicePointReclamation (Bindings ChoicePoint Retains)
open Mettapedia.Machines
open Mettapedia.Machines.RemoveAtomUnifies (removeFirst scan scan_left unifies)
open Mettapedia.Machines.GracePeriodPins (St Garbage Inv Step Reach Store)
open Mettapedia.Machines.GracePeriodPins.Store (Edit entries_edits entries_insert entries_erase
  entries_finish entries_moves inv_reach read_reclaim_ne Moves)
open Mettapedia.Machines.ProgramVisibility (Grain)
open Mettapedia.Machines.MarkedUndoLog hiding restore rollback
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe v

variable {α : Type}

/-! ## The two kinds -/

section Kinds

/-- **The ISO database as a kind**: clauses in the order they were asserted; `add` appends
(`assertz/1`), and `remove` takes the first clause the pattern unifies with (the first solution
of `retract/1`). -/
def retractKind (u : α → α → Bool) : Kind.{0, 0} α where
  State := List α
  empty := []
  contents stored := stored
  add stored clause := stored ++ [clause]
  remove stored pattern := removeFirst u pattern stored

/-- **PeTTa's space as a kind**: `add-atom` appends, and `remove-atom` takes every atom the
pattern unifies with (`RemoveAtomUnifies.scan`). -/
def removeAllKind (u : α → α → Bool) : Kind.{0, 0} α where
  State := List α
  empty := []
  contents stored := stored
  add stored atom := stored ++ [atom]
  remove stored pattern := (scan u pattern stored).1

/-- The ISO kind, read in order. -/
abbrev retractMachine (u : α → α → Bool) : Machine.{0, 0, 0} (Command α) (List α) :=
  readMachine (retractKind u) id

/-- PeTTa's kind, read in order. -/
abbrev removeAllMachine (u : α → α → Bool) : Machine.{0, 0, 0} (Command α) (List α) :=
  readMachine (removeAllKind u) id

/-- The ISO kind's update, as a step on clause lists. -/
def retractStep (u : α → α → Bool) : List α → Command α → List α := (retractMachine u).step

/-- PeTTa's kind's update, as a step on atom lists. -/
def removeAllStep (u : α → α → Bool) : List α → Command α → List α := (removeAllMachine u).step

/-- **The first solution of `retract/1`**: a removal takes the first clause the pattern unifies
with and keeps the order of the rest. -/
def retractsFirst (u : α → α → Bool) : Law α := fun B => ∀ history x,
  B (history ++ [.remove x]) = removeFirst u x (B history)

/-- **`remove-atom`**: a removal takes every atom the pattern unifies with and keeps the order
of the rest. -/
def removesUnifiers (u : α → α → Bool) : Law α := fun B => ∀ history x,
  B (history ++ [.remove x]) = (B history).filter fun r => !u x r

theorem retractMachine_add (u : α → α → Bool) (history : List (Command α)) (x : α) :
    (retractMachine u).behaviour (history ++ [.add x]) =
      (retractMachine u).behaviour history ++ [x] := by
  rw [behaviour_eq_observe_run, run_append_singleton]
  rfl

theorem retractMachine_remove (u : α → α → Bool) : retractsFirst u (retractMachine u).behaviour := by
  intro history x
  rw [behaviour_eq_observe_run, run_append_singleton]
  rfl

theorem removeAllMachine_add (u : α → α → Bool) (history : List (Command α)) (x : α) :
    (removeAllMachine u).behaviour (history ++ [.add x]) =
      (removeAllMachine u).behaviour history ++ [x] := by
  rw [behaviour_eq_observe_run, run_append_singleton]
  rfl

theorem removeAllMachine_remove (u : α → α → Bool) :
    removesUnifiers u (removeAllMachine u).behaviour := by
  intro history x
  rw [behaviour_eq_observe_run, run_append_singleton]
  exact scan_left u x ((removeAllMachine u).run history)

/-- **The two kinds differ** on two copies of a clause: the first solution of `retract/1` takes
one, `remove-atom` both. -/
theorem kinds_differ (u : α → α → Bool) (x : α) (self : u x x = true) :
    (retractMachine u).behaviour [.add x, .add x, .remove x] = [x] ∧
      (removeAllMachine u).behaviour [.add x, .add x, .remove x] = [] := by
  constructor
  · show removeFirst u x [x, x] = [x]
    simp [removeFirst, self]
  · show (scan u x [x, x]).1 = []
    simp [scan_left, self]

/-- Behaviours that start empty, append on `add` and remove by the same operation on lists are
equal. -/
theorem eq_of_removal {B₁ B₂ : Behaviour α} (removal : α → List α → List α)
    (empty₁ : startsEmpty B₁) (empty₂ : startsEmpty B₂)
    (add₁ : ∀ history x, B₁ (history ++ [.add x]) = B₁ history ++ [x])
    (add₂ : ∀ history x, B₂ (history ++ [.add x]) = B₂ history ++ [x])
    (remove₁ : ∀ history x, B₁ (history ++ [.remove x]) = removal x (B₁ history))
    (remove₂ : ∀ history x, B₂ (history ++ [.remove x]) = removal x (B₂ history)) :
    B₁ = B₂ := by
  refine eq_of_step (empty₁.trans empty₂.symm) fun history command same => ?_
  cases command with
  | add x => rw [add₁, add₂, same]
  | remove x => rw [remove₁, remove₂, same]

end Kinds

section Theories

/-- **The ISO database's theory.** -/
def retractTheory (u : α → α → Bool) : Theory α :=
  {startsEmpty, cumulative, appendsLast, retractsFirst u}

/-- **PeTTa's theory.** -/
def removeAllTheory (u : α → α → Bool) : Theory α :=
  {startsEmpty, cumulative, appendsLast, removesUnifiers u}

theorem retractTheory_holds {u : α → α → Bool} {B : Behaviour α} :
    (retractTheory u).Holds B ↔
      startsEmpty B ∧ cumulative B ∧ appendsLast B ∧ retractsFirst u B := by
  simp only [retractTheory, Theory.holds_insert, Theory.holds_singleton]

theorem removeAllTheory_holds {u : α → α → Bool} {B : Behaviour α} :
    (removeAllTheory u).Holds B ↔
      startsEmpty B ∧ cumulative B ∧ appendsLast B ∧ removesUnifiers u B := by
  simp only [removeAllTheory, Theory.holds_insert, Theory.holds_singleton]

/-- **The ISO kind models its theory.** -/
theorem retractMachine_models (u : α → α → Bool) : Models (retractMachine u) (retractTheory u) :=
  retractTheory_holds.mpr ⟨rfl,
    fun history x => by simp only [view, retractMachine_add, coe_append_singleton],
    fun history x _ => retractMachine_add u history x, retractMachine_remove u⟩

/-- **PeTTa's kind models its theory.** -/
theorem removeAllMachine_models (u : α → α → Bool) :
    Models (removeAllMachine u) (removeAllTheory u) :=
  removeAllTheory_holds.mpr ⟨rfl,
    fun history x => by simp only [view, removeAllMachine_add, coe_append_singleton],
    fun history x _ => removeAllMachine_add u history x, removeAllMachine_remove u⟩

/-- **The ISO theory determines the reads**: its one model is the ISO kind. -/
theorem retract_determines {u : α → α → Bool} {B₁ B₂ : Behaviour α}
    (first : (retractTheory u).Holds B₁) (second : (retractTheory u).Holds B₂) : B₁ = B₂ := by
  obtain ⟨empty₁, bag₁, last₁, remove₁⟩ := retractTheory_holds.mp first
  obtain ⟨empty₂, bag₂, last₂, remove₂⟩ := retractTheory_holds.mp second
  exact eq_of_removal (removeFirst u) empty₁ empty₂ (fun h x => last₁ h x (bag₁ h x))
    (fun h x => last₂ h x (bag₂ h x)) remove₁ remove₂

/-- **PeTTa's theory determines the reads.** -/
theorem removeAll_determines {u : α → α → Bool} {B₁ B₂ : Behaviour α}
    (first : (removeAllTheory u).Holds B₁) (second : (removeAllTheory u).Holds B₂) : B₁ = B₂ := by
  obtain ⟨empty₁, bag₁, last₁, remove₁⟩ := removeAllTheory_holds.mp first
  obtain ⟨empty₂, bag₂, last₂, remove₂⟩ := removeAllTheory_holds.mp second
  exact eq_of_removal (fun x rows => rows.filter fun r => !u x r) empty₁ empty₂
    (fun h x => last₁ h x (bag₁ h x)) (fun h x => last₂ h x (bag₂ h x)) remove₁ remove₂

variable [DecidableEq α]

/-- Unification of ground clauses: syntactic equality. -/
def groundUnifies (p r : α) : Bool := decide (p = r)

theorem removeFirst_groundUnifies (x : α) (rows : List α) :
    removeFirst groundUnifies x rows = rows.erase x := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      by_cases same : x = r
      · subst same
        simp [removeFirst, groundUnifies]
      · simp [removeFirst, groundUnifies, same, ih, Ne.symm same]

/-- **MeTTa's log is the ISO kind of ground clauses**: with syntactic equality for unification,
the log that removes the oldest occurrence models the ISO theory. -/
theorem logMachine_models_retract :
    Models (logMachine (α := α) .front) (retractTheory groundUnifies) := by
  obtain ⟨⟨append, -, remove⟩, bag⟩ :=
    (logTheory_holds .front).mp (logMachine_models (α := α) .front)
  obtain ⟨empty, -, cumul⟩ := bagTheory_holds.mp bag
  refine retractTheory_holds.mpr ⟨empty, cumul, append, fun history x => ?_⟩
  rw [remove history x, removeFirst_groundUnifies]
  rfl

/-- **With syntactic equality the ISO kind is a bag**, since it is then MeTTa's log. -/
theorem retract_ground_bag : Models (retractMachine (groundUnifies (α := α))) bagTheory := by
  have same : (retractMachine (groundUnifies (α := α))).behaviour =
      (logMachine (α := α) .front).behaviour :=
    retract_determines (retractMachine_models groundUnifies) logMachine_models_retract
  unfold Models
  rw [same]
  exact logMachine_models_bag .front

/-- Equality is necessary as well as sufficient. A single stored occurrence
distinguishes every false positive and every false negative. -/
theorem retract_bag_iff (u : α → α → Bool) :
    Models (retractMachine u) bagTheory ↔ ∀ x y, u x y = decide (x = y) := by
  constructor
  · intro models x y
    obtain ⟨empty, remove, -⟩ := bagTheory_holds.mp models
    have single : (retractMachine u).behaviour [.add y] = [y] := by
      have h := retractMachine_add u [] y
      rw [show (retractMachine u).behaviour [] = [] from empty] at h
      exact h
    have h := remove [.add y] x
    unfold view at h
    rw [retractMachine_remove u [.add y] x, single] at h
    by_cases eq : x = y
    · subst y
      cases hu : u x x <;> simp [hu, removeFirst] at h ⊢
    · cases hu : u x y <;> simp [hu, removeFirst, eq] at h ⊢
  · intro eq
    have same : u = groundUnifies := funext fun x => funext (eq x)
    rw [same]
    exact retract_ground_bag

/-- **Under unification the ISO kind is not a bag**: removing `(p 0 1)` takes the older
`(p 0 $x)`, which it unifies with, where a bag takes `(p 0 1)` itself. -/
theorem retract_not_bag : ¬ Models (retractMachine unifies) bagTheory := by
  intro models
  have remove := (bagTheory_holds.mp models).2.1
    [.add [.const 0, .var], .add [.const 0, .const 1]] [.const 0, .const 1]
  revert remove
  decide

/-- **PeTTa's kind is not a bag even for ground atoms**: `remove-atom` takes both copies of an
atom stored twice, where a bag takes one. -/
theorem removeAll_not_bag : ¬ Models (removeAllMachine (groundUnifies (α := ℕ))) bagTheory := by
  intro models
  have remove := (bagTheory_holds.mp models).2.1 [.add 1, .add 1] 1
  revert remove
  decide

variable {E : Engine.{0, v} α}

/-- **The ISO kind is definable over every ordered engine** (`SpaceKindEngine.ofStep_behaviour`). -/
theorem retract_instance (laws : E.LogLaws) (u : α → α → Bool) :
    Models ((Plan.ofStep (retractStep u) id fun _ => rfl).over E) (retractTheory u) := by
  unfold Models
  rw [ofStep_behaviour laws]
  exact retractMachine_models u

/-- **PeTTa's kind is definable over every ordered engine.** -/
theorem removeAll_instance (laws : E.LogLaws) (u : α → α → Bool) :
    Models ((Plan.ofStep (removeAllStep u) id fun _ => rfl).over E) (removeAllTheory u) := by
  unfold Models
  rw [ofStep_behaviour laws]
  exact removeAllMachine_models u

end Theories

/-! ## The database: the ISO kind with `asserta` -/

section Database

/-- **The database's updates**: the common interface's, `assertz/1` as `add-atom` and the first
solution of `retract/1` as `remove-atom`, and `asserta/1` from the kind's own interface. -/
inductive Update (α : Type) where
  | command (command : Command α)
  | asserta (clause : α)

/-- The clause an update asserts, or the pattern it retracts. -/
def Update.clause : Update α → α
  | .command (.add x) => x
  | .command (.remove x) => x
  | .asserta x => x

/-- One update of a clause list: an update of the ISO kind, or `asserta`, which puts its clause
first. -/
def updateClauses (u : α → α → Bool) (rows : List α) : Update α → List α
  | .command command => (retractMachine u).step rows command
  | .asserta x => x :: rows

theorem updateClauses_add (u : α → α → Bool) (rows : List α) (x : α) :
    updateClauses u rows (.command (.add x)) = rows ++ [x] := rfl

theorem updateClauses_remove (u : α → α → Bool) (rows : List α) (x : α) :
    updateClauses u rows (.command (.remove x)) = removeFirst u x rows := rfl

/-- **The database**, read in order. -/
abbrev databaseMachine (u : α → α → Bool) : Machine.{0, 0, 0} (Update α) (List α) :=
  ⟨List α, [], updateClauses u, id⟩

theorem database_snoc (u : α → α → Bool) (history : List (Update α)) (update : Update α) :
    (databaseMachine u).behaviour (history ++ [update]) =
      updateClauses u ((databaseMachine u).behaviour history) update :=
  run_append_singleton (databaseMachine u) history update

/-- **The database's space interface is the ISO kind.** -/
theorem database_commands (u : α → α → Bool) (history : List (Command α)) :
    (databaseMachine u).behaviour (history.map .command) = (retractMachine u).behaviour history := by
  induction history using List.reverseRecOn with
  | nil => rfl
  | append_singleton history command ih =>
      rw [List.map_append, List.map_singleton, database_snoc, ih,
        behaviour_eq_observe_run (retractMachine u) (history ++ [command]), run_append_singleton]
      rfl

/-- **`asserta` puts its clause first.** -/
theorem database_asserta (u : α → α → Bool) (history : List (Update α)) (x : α) :
    (databaseMachine u).behaviour (history ++ [.asserta x]) =
      x :: (databaseMachine u).behaviour history :=
  database_snoc u history (.asserta x)

/-- **Through the space view `asserta` is `add-atom`**: both add one occurrence of the clause. -/
theorem asserta_view (u : α → α → Bool) (history : List (Update α)) (x : α) :
    ((databaseMachine u).behaviour (history ++ [.asserta x]) : Multiset α) =
      ((databaseMachine u).behaviour (history ++ [.command (.add x)]) : Multiset α) := by
  rw [database_asserta, database_snoc, updateClauses_add, ← Multiset.cons_coe,
    coe_append_singleton]

/-- `asserta` and `assertz` differ in the clause order: one puts the clause first, the other
last. -/
theorem asserta_example :
    (databaseMachine (groundUnifies (α := ℕ))).behaviour [.command (.add 1), .asserta 2] = [2, 1] ∧
      (databaseMachine (groundUnifies (α := ℕ))).behaviour [.command (.add 1), .command (.add 2)] =
        [1, 2] := by
  decide

/-- **Reads at earlier generations are configurations of the kind's GSLT**: the configurations
that a program of the space interface reaches from the empty database are its reads at its
generations, each with the rest of the program. -/
theorem multiStep_iff_readAt (u : α → α → Bool) (program : List (Command α))
    (target : (retractKind u).State × List (Command α)) :
    (kindGSLT (retractKind u)).MultiStep ((retractKind u).empty, program) target ↔
      ∃ g ≤ program.length, target = (readAt (retractMachine u) program g, program.drop g) := by
  rw [multiStep_empty_iff]
  exact exists_congr fun g => and_congr_right fun _ => Iff.of_eq (congrArg
    (fun state => target = (state, program.drop g))
    (run_readMachine (retractKind u) id (program.take g)).symm)

/-- **The persistent version of the database keeps the read at every earlier generation**,
newest first, for histories with `asserta` too. -/
theorem versions_readAt (u : α → α → Bool) (history : List (Update α)) :
    versions (databaseMachine u) ((persistent (databaseMachine u)).run history) =
      ((List.range history.length).map fun g => readAt (databaseMachine u) history g).reverse :=
  versions_run (databaseMachine u) history

end Database

/-! ## Predicates -/

section Predicates

variable {K : Type} [DecidableEq K] (key : α → K)

/-- The clauses of predicate `k`, in order. -/
def clausesOf (k : K) (rows : List α) : List α := rows.filter fun x => key x = k

/-- A pattern unifies only with clauses of its own predicate. -/
def Respects (u : α → α → Bool) : Prop := ∀ x y, u x y = true → key x = key y

theorem clausesOf_update {u : α → α → Bool} (respects : Respects key u) (k : K)
    (rows : List α) (update : Update α) :
    clausesOf key k (updateClauses u rows update) =
      if key update.clause = k then updateClauses u (clausesOf key k rows) update
      else clausesOf key k rows := by
  rcases update with (x | x) | x
  · by_cases same : key x = k <;>
      simp [clausesOf, updateClauses_add, Update.clause, same, List.filter_append]
  · split
    · next same =>
      have same : key x = k := same
      exact RemoveAtomUnifies.removeFirst_filter_of_holds u x (fun y => decide (key y = k))
        (fun r hit => by simp [← respects x r hit, same]) rows
    · next same =>
      have same : key x ≠ k := same
      exact RemoveAtomUnifies.removeFirst_filter_of_fails u x (fun y => decide (key y = k))
        (fun r hit => by simp [← respects x r hit, same]) rows
  · by_cases same : key x = k <;>
      simp [clausesOf, updateClauses, Update.clause, same]

/-- **A predicate's clauses are its own history's** when every pattern unifies only with
clauses of its own predicate. -/
theorem clausesOf_behaviour {u : α → α → Bool} (respects : Respects key u) (k : K)
    (history : List (Update α)) :
    clausesOf key k ((databaseMachine u).behaviour history) =
      (databaseMachine u).behaviour (history.filter fun update => key update.clause = k) := by
  induction history using List.reverseRecOn with
  | nil => rfl
  | append_singleton history update ih =>
      rw [database_snoc, clausesOf_update key respects, ih, List.filter_append]
      by_cases same : key update.clause = k
      · simp [same, database_snoc]
      · simp [same]

/-- **A predicate's clauses at generation `g` are the read of its own updates** at their number
among the first `g`, when every pattern unifies only with clauses of its own predicate. -/
theorem clausesOf_readAt {u : α → α → Bool} (respects : Respects key u) (k : K)
    (history : List (Update α)) (g : ℕ) :
    clausesOf key k (readAt (databaseMachine u) history g) =
      readAt (databaseMachine u) (history.filter fun update => key update.clause = k)
        ((history.take g).filter fun update => key update.clause = k).length := by
  rw [readAt, readAt, clausesOf_behaviour key respects,
    ← List.prefix_iff_eq_take.mp ((List.take_prefix g history).filter
      fun update => decide (key update.clause = k))]

/-- **Without `Respects`, a predicate's clauses need not be its own history's**: a pattern of
predicate `0` that unifies with everything retracts a clause of predicate `1`. -/
theorem respects_needed :
    clausesOf Prod.fst 1 ((databaseMachine fun (_ _ : ℕ × ℕ) => true).behaviour
        [.command (.add (1, 0)), .command (.remove (0, 0))]) = [] ∧
      (databaseMachine fun (_ _ : ℕ × ℕ) => true).behaviour
        ([.command (.add (1, 0)), .command (.remove (0, 0))].filter
          fun update : Update (ℕ × ℕ) => update.clause.1 = 1) = [(1, 0)] := by
  decide

end Predicates

/-! ## One store for every generation -/

section Stores

variable {R : Type}

/-- **`retract/1`'s solutions** for pattern `x` called at generation `g`: the clauses visible at
`g` that `x` unifies with, in order, each with its identity. -/
def solutions (u : α → α → Bool) (s : Store R α) (g : ℕ) (x : α) : List (ℕ × α) :=
  (s.entries g).filter fun c => u x c.2

/-- **One update of the store**: `assertz/1` inserts its clause last and `asserta/1` first, and a
retraction takes the first solution of `retract/1` called at the current generation, if any,
erasing its clause by identity. -/
def update (u : α → α → Bool) (s : Store R α) : Update α → Store R α
  | .command (.add x) => s.insert false x
  | .asserta x => s.insert true x
  | .command (.remove x) => ((solutions u s s.grace.gen x).head?.map fun c => s.erase c.1).getD s

/-- The store after a history, from the empty store. -/
def run (u : α → α → Bool) (history : List (Update α)) : Store R α :=
  history.foldl (update u) GracePeriodPins.Store.empty

variable {u : α → α → Bool} {s : Store R α}

theorem solution_alive (wf : s.WF) {x : α} {c : ℕ × α} (mem : c ∈ solutions u s s.grace.gen x) :
    (s.grace.life c.1).died = none := by
  obtain ⟨inObjects, seen⟩ := List.mem_filter.mp (List.mem_filter.mp mem).1
  exact (wf.settled c inObjects _ le_rfl).mp (of_decide_eq_true seen)

/-- **Every update is an edit of the store**: an insertion, an erasure, or nothing; so it keeps
the clauses visible at every generation reached so far (`Store.entries_edits`). -/
theorem update_edits (s : Store R α) (upd : Update α) :
    Relation.ReflTransGen Edit s (update u s upd) := by
  rcases upd with (x | x) | x
  · exact .single (.insert s false x)
  · simp only [update]
    cases (solutions u s s.grace.gen x).head? with
    | none => exact .refl
    | some c => exact .single (.erase s c.1)
  · exact .single (.insert s true x)

theorem updates_edits (s : Store R α) (later : List (Update α)) :
    Relation.ReflTransGen Edit s (later.foldl (update u) s) := by
  induction later generalizing s with
  | nil => exact .refl
  | cons upd later ih => exact (update_edits s upd).trans (ih _)

/-- **At its generation the store reads the update of the read before.** -/
theorem update_new (wf : s.WF) (upd : Update α) :
    (update u s upd).read (update u s upd).grace.gen = updateClauses u (s.read s.grace.gen) upd := by
  rcases upd with (x | x) | x
  · show ((s.insert false x).entries (s.grace.gen + 1)).map Prod.snd =
      (s.entries s.grace.gen).map Prod.snd ++ [x]
    rw [entries_insert wf false x]
    simp
  · show _ = removeFirst u x ((s.entries s.grace.gen).map Prod.snd)
    simp only [update]
    cases first : (solutions u s s.grace.gen x).head? with
    | none =>
        refine (RemoveAtomUnifies.removeFirst_of_forall_false u x
          (rows := (s.entries s.grace.gen).map Prod.snd) fun r mem => ?_).symm
        obtain ⟨c, inside, rfl⟩ := List.mem_map.mp mem
        simpa using List.filter_eq_nil_iff.mp (List.head?_eq_none_iff.mp first) c inside
    | some c =>
        have found : (s.entries s.grace.gen).find? (fun c => u x c.2) = some c := by
          rw [← List.head?_filter]
          exact first
        obtain ⟨hit, before, after, parts, skipped⟩ := List.find?_eq_some_iff_append.mp found
        have alive := solution_alive wf (List.mem_of_mem_head? first)
        have nodup : ((before ++ c :: after).map Prod.fst).Nodup := by
          rw [← parts]
          exact wf.nodup.sublist (List.filter_sublist.map Prod.fst)
        rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
          ← List.map_append] at nodup
        have others : ∀ d ∈ before ++ after, decide (d.1 ≠ c.1) = true := fun d inside =>
          decide_eq_true fun same => nodup.1 (List.mem_map.mpr ⟨d, inside, same⟩)
        have skips : ∀ r ∈ before.map Prod.snd, u x r = false := fun r inside => by
          obtain ⟨d, member, rfl⟩ := List.mem_map.mp inside
          simpa using skipped d member
        have next : (s.erase c.1).grace.gen = s.grace.gen + 1 := by
          rw [GracePeriodPins.Store.erase, ite_eq_left alive]
        simp only [Option.map_some, Option.getD_some]
        rw [GracePeriodPins.Store.read, next, entries_erase wf alive, parts, List.filter_append,
          List.filter_cons_of_neg (p := fun d => decide (d.1 ≠ c.1)) (a := c) (l := after)
            (by simp),
          List.filter_eq_self.mpr fun d inside => others d (List.mem_append_left after inside),
          List.filter_eq_self.mpr fun d inside => others d (List.mem_append_right before inside),
          List.map_append, List.map_append, List.map_cons,
          RemoveAtomUnifies.removeFirst_middle u x (after.map Prod.snd) skips hit]
  · show ((s.insert true x).entries (s.grace.gen + 1)).map Prod.snd =
      x :: (s.entries s.grace.gen).map Prod.snd
    rw [entries_insert wf true x]
    simp

/-- After a history the store is well formed and reads the history's current clauses. -/
theorem run_current (u : α → α → Bool) (history : List (Update α)) :
    (run u history : Store R α).WF ∧
      (run u history : Store R α).read (run u history : Store R α).grace.gen =
        (databaseMachine u).behaviour history := by
  induction history using List.reverseRecOn with
  | nil => exact ⟨GracePeriodPins.Store.WF.empty, rfl⟩
  | append_singleton history upd ih =>
      have snoc : (run u (history ++ [upd]) : Store R α) = update u (run u history) upd := by
        simp [run, List.foldl_append]
      rw [snoc, database_snoc, ← ih.2]
      exact ⟨(entries_edits ih.1 (update_edits _ upd)).1, update_new ih.1 upd⟩

/-- **One store serves every generation**: after a history, from the empty store, the read at
the generation reached after its first `g` updates is the history's read at `g`. -/
theorem run_serves (u : α → α → Bool) (history : List (Update α)) (g : ℕ) :
    (run u history : Store R α).read (run u (history.take g) : Store R α).grace.gen =
      readAt (databaseMachine u) history g := by
  have split : (run u history : Store R α) =
      (history.drop g).foldl (update u) (run u (history.take g)) := by
    simp only [run, ← List.foldl_append, List.take_append_drop]
  obtain ⟨wf, current⟩ := run_current (R := R) u (history.take g)
  rw [split, GracePeriodPins.Store.read,
    (entries_edits wf (updates_edits (u := u) _ (history.drop g))).2.2 _ le_rfl]
  exact current

/-- **A retraction without a solution changes nothing**: no clause, and no generation, as in
SWI-Prolog. -/
theorem update_unsolved {x : α} (unsolved : solutions u s s.grace.gen x = []) :
    update u s (.command (.remove x)) = s := by
  simp [update, unsolved]

/-- **The solutions are the clauses of the read that the pattern unifies with**, in order. -/
theorem solutions_read (s : Store R α) (g : ℕ) (x : α) :
    (solutions u s g x).map Prod.snd = (s.read g).filter (u x) :=
  (List.filter_map (f := Prod.snd) (p := u x) (l := s.entries g)).symm

/-- **While its reader keeps `g` pinned, a call at `g` keeps its solutions**: every move of the
store leaves them as they were. -/
theorem solutions_moves [DecidableEq R] {r : R} {g : ℕ} {t : Store R α} (inv : Inv s.grace)
    (wf : s.WF) (pin : g ∈ s.grace.pins r) (moves : Relation.ReflTransGen (Moves r g) s t)
    (x : α) : solutions u t g x = solutions u s g x :=
  congrArg (List.filter fun c : ℕ × α => u x c.2) (entries_moves inv wf pin moves).2.2.2

/-- **Every update is a move of the store**, as an edit. -/
theorem update_moves [DecidableEq R] (r : R) (g : ℕ) (s : Store R α) (upd : Update α) :
    Relation.ReflTransGen (Moves r g) s (update u s upd) :=
  have lift : ∀ a b : Store R α, Edit a b → Moves r g a b := fun _ _ => .edit
  Relation.ReflTransGen.mono lift _ _ (update_edits s upd)

/-- `f(1)` and `f(2)` stored, as flat rows of `RemoveAtomUnifies` with `f` as constant `0`. -/
def twoFacts : Store Unit (List RemoveAtomUnifies.Field) :=
  run unifies [.command (.add [.const 0, .const 1]), .command (.add [.const 0, .const 2])]

/-- **A later solution is removed by identity**: `retract(f(_))` called on `twoFacts` at
generation `2`; its first solution erases `f(1)`, and its caller runs `asserta(f(_))`. On
backtracking the call's second solution is `f(2)`, and taking it leaves `f(_)`. Removing it by
its pattern instead, as `retract(f(2))` would, takes the newer `f(_)`, which `f(2)` unifies
with, and leaves `f(2)`. -/
theorem retry_by_identity :
    let t := update unifies (twoFacts.erase 0) (.asserta [.const 0, .var])
    solutions unifies t 2 [.const 0, .var] =
        [(0, [.const 0, .const 1]), (1, [.const 0, .const 2])] ∧
      (t.erase 1).read 5 = [[.const 0, .var]] ∧
      (update unifies t (.command (.remove [.const 0, .const 2]))).read 5 = [[.const 0, .const 2]] := by
  decide

/-- **Burse's example** (SWI-Prolog manual, `retract/1`): with `insect(ant)` and `insect(bee)`
stored, here `f(1)` and `f(2)` of `twoFacts`, `retract(insect(I)), writeln(I),
retract(insect(bee)), fail` prints `ant` and then `bee`. The outer call's first solution erases
`ant` and the inner call erases `bee`; on backtracking the outer call's second solution is still
`bee`, although its clause is gone, and taking it changes nothing. -/
theorem burse_example :
    let t := update unifies (twoFacts.erase 0) (.command (.remove [.const 0, .const 2]))
    (solutions unifies t 2 [.const 0, .var]).map Prod.snd =
        [[.const 0, .const 1], [.const 0, .const 2]] ∧
      t.read t.grace.gen = [] ∧ (t.grace.life 1).died = some 4 ∧
      (t.erase 1).grace.gen = t.grace.gen := by
  decide

end Stores

/-! ## The two update views -/

section UpdateViews

variable {R K : Type} [DecidableEq K] (u : α → α → Bool) (key : α → K)
  (body : α → List (Update α))

/-- **A call that backtracks through its predicate's clauses.** A call to predicate `k` entered
at generation `entered` reads position `i` of its clauses in the store, at the generation its
grain samples: `.call` the entry generation (the logical update view), `.read` the current one.
It runs the clause's updates `body`, then backtracks into position `i + 1`. It lists the clauses
it tries, at most `fuel` of them. -/
def enumerate (grain : Grain) (k : K) (entered : ℕ) : ℕ → Store R α → ℕ → List α
  | 0, _, _ => []
  | fuel + 1, s, i =>
      match (clausesOf key k (s.read (grain.sample ⟨entered, entered, entered, s.grace.gen⟩)))[i]?
        with
      | none => []
      | some c => c :: enumerate grain k entered fuel ((body c).foldl (update u) s) (i + 1)

/-- **Under the logical update view a call enumerates the clause list it entered with**,
whatever its clauses assert or retract. -/
theorem enumerate_call (k : K) (entered fuel : ℕ) (s : Store R α) (i : ℕ) (wf : s.WF)
    (le : entered ≤ s.grace.gen) :
    enumerate u key body .call k entered fuel s i =
      ((clausesOf key k (s.read entered)).drop i).take fuel := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
      simp only [enumerate, ProgramVisibility.Grain.sample]
      split
      · next lookup =>
          rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp lookup)]
          rfl
      · next c lookup =>
          obtain ⟨lt, hc⟩ := List.getElem?_eq_some_iff.mp lookup
          obtain ⟨wf', le', same⟩ := entries_edits wf (updates_edits (u := u) s (body c))
          have reads : ((body c).foldl (update u) s).read entered = s.read entered :=
            congrArg (List.map Prod.snd) (same entered le)
          rw [ih _ (i + 1) wf' (le.trans le'), reads, List.drop_eq_getElem_cons lt, hc]
          rfl

end UpdateViews

section Controls

/-- The store, with one reader, after a history of clauses `(predicate, argument)`. -/
abbrev stored (history : List (Update (ℕ × ℕ))) : Store Unit (ℕ × ℕ) := run groundUnifies history

/-- `p :- assertz(p), fail.`: clause `(0, 0)` is the rule, whose body asserts the fact `p`,
clause `(0, 1)`. -/
def assertsFact (c : ℕ × ℕ) : List (Update (ℕ × ℕ)) :=
  if c = (0, 0) then [.command (.add (0, 1))] else []

/-- **`p :- assertz(p), fail.`**: a call to `p` entered when only the rule was stored tries the
rule alone under the logical update view, and also the asserted fact when it re-reads the
current generation. -/
theorem assert_during_call :
    enumerate groundUnifies Prod.fst assertsFact .call 0 1 4 (stored [.command (.add (0, 0))]) 0 =
        [(0, 0)] ∧
      enumerate groundUnifies Prod.fst assertsFact .read 0 1 4 (stored [.command (.add (0, 0))]) 0 =
        [(0, 0), (0, 1)] := by
  decide

theorem behaviour_replicate (u : α → α → Bool) (x : α) (n : ℕ) :
    (databaseMachine u).behaviour (List.replicate n (.command (.add x))) = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ', database_snoc, ih, List.replicate_succ']
      rfl

theorem self_assert_read (fuel m : ℕ) :
    enumerate groundUnifies Prod.fst (fun _ => [.command (.add ((0 : ℕ), (0 : ℕ)))]) .read 0 1
        fuel (stored (List.replicate (m + 1) (.command (.add (0, 0))))) m =
      List.replicate fuel (0, 0) := by
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
      have reads : clausesOf Prod.fst 0
          ((stored (List.replicate (m + 1) (.command (.add ((0 : ℕ), (0 : ℕ)))))).read
            (stored (List.replicate (m + 1) (.command (.add ((0 : ℕ), (0 : ℕ)))))).grace.gen) =
          List.replicate (m + 1) (0, 0) := by
        rw [(run_current groundUnifies _).2, behaviour_replicate]
        simp [clausesOf]
      have next : [Update.command (.add ((0 : ℕ), (0 : ℕ)))].foldl (update groundUnifies)
          (stored (List.replicate (m + 1) (.command (.add (0, 0))))) =
          stored (List.replicate (m + 1 + 1) (.command (.add (0, 0)))) := by
        rw [List.replicate_succ' (n := m + 1)]
        simp [stored, run, List.foldl_append]
      simp only [enumerate, ProgramVisibility.Grain.sample, reads,
        List.getElem?_replicate_of_lt (Nat.lt_succ_self m), next]
      rw [ih (m + 1)]
      rfl

/-- **A clause asserting a copy of itself**: under the logical update view a call tries it once,
however long it runs; re-reading the current generation, it tries a new copy at every
backtrack. -/
theorem self_assert (fuel : ℕ) :
    enumerate groundUnifies Prod.fst (fun _ => [.command (.add ((0 : ℕ), (0 : ℕ)))]) .call 0 1
        (fuel + 1) (stored [.command (.add (0, 0))]) 0 = [(0, 0)] ∧
      enumerate groundUnifies Prod.fst (fun _ => [.command (.add ((0 : ℕ), (0 : ℕ)))]) .read 0 1
        fuel (stored [.command (.add (0, 0))]) 0 = List.replicate fuel (0, 0) := by
  refine ⟨?_, self_assert_read fuel 0⟩
  have entry : clausesOf Prod.fst 0
      ((stored [.command (.add ((0 : ℕ), (0 : ℕ)))]).read 1) = [(0, 0)] := by
    decide
  rw [enumerate_call _ _ _ (0 : ℕ) 1 (fuel + 1) (stored [.command (.add ((0 : ℕ), (0 : ℕ)))]) 0
    (run_current groundUnifies _).1 (by decide), entry]
  simp

/-- Clause `(0, 0)` retracts clause `(0, 1)`. -/
def retractsSecond (c : ℕ × ℕ) : List (Update (ℕ × ℕ)) :=
  if c = (0, 0) then [.command (.remove (0, 1))] else []

/-- **A clause retracted during the call**: a call entered with clauses `(0, 0)`, `(0, 1)` and
`(0, 2)`, whose first clause retracts the second, still tries the retracted clause under the
logical update view; re-reading the current generation, it does not. -/
theorem retract_during_call :
    enumerate groundUnifies Prod.fst retractsSecond .call 0 3 5
        (stored [.command (.add (0, 0)), .command (.add (0, 1)), .command (.add (0, 2))]) 0 =
        [(0, 0), (0, 1), (0, 2)] ∧
      enumerate groundUnifies Prod.fst retractsSecond .read 0 3 5
        (stored [.command (.add (0, 0)), .command (.add (0, 1)), .command (.add (0, 2))]) 0 =
        [(0, 0), (0, 2)] := by
  decide

/-- Clause `(0, 0)` retracts itself. -/
def retractsSelf (c : ℕ × ℕ) : List (Update (ℕ × ℕ)) :=
  if c = (0, 0) then [.command (.remove (0, 0))] else []

/-- Clause `(0, 0)` runs `asserta((0, 5))`. -/
def prependsFact (c : ℕ × ℕ) : List (Update (ℕ × ℕ)) :=
  if c = (0, 0) then [.asserta (0, 5)] else []

/-- **Re-reading by position is not an immediate update view in general**: a clause that
retracts itself makes the call skip the next clause, which nothing retracted. -/
theorem self_retract_skips :
    enumerate groundUnifies Prod.fst retractsSelf .read 0 3 5
        (stored [.command (.add (0, 0)), .command (.add (0, 1)), .command (.add (0, 2))]) 0 =
      [(0, 0), (0, 2)] := by
  decide

/-- **A clause that runs `asserta` is tried again at every backtrack** when the call re-reads
by position: the call never reaches its second clause. -/
theorem asserta_retries_same :
    enumerate groundUnifies Prod.fst prependsFact .read 0 2 4
        (stored [.command (.add (0, 0)), .command (.add (0, 1))]) 0 =
      [(0, 0), (0, 0), (0, 0), (0, 0)] := by
  decide

end Controls

/-! ## Pins and reclamation -/

/-- **A live alternative**: a choice point of `ChoicePointReclamation`, with the generation at
which its call entered, which its retry reads. -/
structure Alternative extends ChoicePoint where
  generation : ℕ

/-- **A reader's pins**: the entry generations of its running calls and of its live
alternatives. -/
def pinned (calls : List ℕ) (alternatives : List Alternative) : List ℕ :=
  calls ++ alternatives.map Alternative.generation

section Pins

variable {R : Type} [DecidableEq R] {grace : St R ℕ} {r : R} {calls : List ℕ}
  {alternatives : List Alternative}

/-- **Entering a call is a `pin` step**: the reader pins the current generation, its new call's
entry generation, besides its earlier calls' and its live alternatives'. -/
theorem enter (pins : pinned calls alternatives ⊆ grace.pins r) :
    Step grace { grace with pins := Function.update grace.pins r (grace.pins r ++ [grace.gen]) } ∧
      pinned (grace.gen :: calls) alternatives ⊆
        Function.update grace.pins r (grace.pins r ++ [grace.gen]) r := by
  refine ⟨.pin grace r, fun p mem => ?_⟩
  rw [Function.update_self]
  rcases List.mem_cons.mp mem with rfl | mem
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_left _ (pins mem)

/-- **Exits and exhausted alternatives are `repin` steps**: once a reader's calls and live
alternatives shrink, it keeps only their pins, when everything it holds stays visible at a
remaining pin. -/
theorem drop {calls' : List ℕ} {alternatives' : List Alternative}
    (pins : pinned calls alternatives ⊆ grace.pins r) (exits : calls' ⊆ calls)
    (exhausted : alternatives' ⊆ alternatives)
    (covered : ∀ o ∈ grace.held r, ∃ p ∈ pinned calls' alternatives', (grace.life o).Visible p) :
    Step grace { grace with pins := Function.update grace.pins r (pinned calls' alternatives') } :=
  .repin grace r _ (fun _ mem => pins ((List.mem_append.mp mem).elim
    (fun call => List.mem_append_left _ (exits call))
    (fun alternative => List.mem_append_right _ (List.map_subset _ exhausted alternative))))
    covered

/-- **A cut** keeps some of a reader's live alternatives: it is a `repin` step to the pins of its
calls and kept alternatives, when everything the reader holds stays visible at one of them, and
the bindings stay retained (`ChoicePointReclamation.Retains.cut`). -/
theorem cut {kept : List Alternative} (pins : pinned calls alternatives ⊆ grace.pins r)
    (sub : kept ⊆ alternatives)
    (covered : ∀ o ∈ grace.held r, ∃ p ∈ pinned calls kept, (grace.life o).Visible p)
    {L : Bindings} {ρ : Atom} {Rv : Var → Prop}
    (hold : Retains L ρ (alternatives.map Alternative.toChoicePoint) Rv) :
    Step grace { grace with pins := Function.update grace.pins r (pinned calls kept) } ∧
      Retains L ρ (kept.map Alternative.toChoicePoint) Rv :=
  ⟨drop pins (List.Subset.refl _) sub covered,
    hold.cut fun _ mem => List.map_subset _ sub mem⟩

/-- **A cut lets a reclamation proceed.** After a cut the reader pins at most its calls' and kept
alternatives' generations, so scanning it adds at most these to a run's marks. When it is the last
reader to scan, the run finishes and frees every clause erased by the run's start and visible at
none of the marks, and the read changes at every generation where such a clause was visible,
such as a cut alternative's. -/
theorem cut_frees {s : Store R α} {S g : ℕ} {M : Set ℕ} {Sc : Set R} {kept : List Alternative}
    {c : ℕ × α} (after : s.grace.pins r ⊆ pinned calls kept)
    (running : s.grace.phase = .running S M Sc) (last : ∀ r', r' ∈ insert r Sc)
    (mem : c ∈ s.objects) (erased : ∃ d, (s.grace.life c.1).died = some d ∧ d ≤ S)
    (unmarked : ∀ m ∈ M, ¬ (s.grace.life c.1).Visible m)
    (released : ∀ p ∈ pinned calls kept, ¬ (s.grace.life c.1).Visible p)
    (seen : (s.grace.life c.1).Visible g) :
    Step s.grace { s.grace with phase := .running S (M ∪ {p | p ∈ s.grace.pins r}) (insert r Sc) } ∧
      Step { s.grace with phase := .running S (M ∪ {p | p ∈ s.grace.pins r}) (insert r Sc) }
        (s.reclaim S (M ∪ {p | p ∈ s.grace.pins r})).grace ∧
      (s.reclaim S (M ∪ {p | p ∈ s.grace.pins r})).read g ≠ s.read g := by
  refine ⟨.scan s.grace r S M Sc running,
    GracePeriodPins.Store.reclaim_step (s := { s with grace := { s.grace with
      phase := .running S (M ∪ {p | p ∈ s.grace.pins r}) (insert r Sc) } }) rfl last,
    read_reclaim_ne mem seen ⟨erased, fun m marked => ?_⟩⟩
  rcases (Set.mem_union m M _).mp marked with marked | pinnedHere
  · exact unmarked m marked
  · exact released m (after (show m ∈ s.grace.pins r from pinnedHere))

/-- **Reclaiming keeps every running call's reads and every retry's reads**: in a reachable
store, a run that has scanned every reader keeps the read at every generation a reader pins for
its calls and live alternatives. -/
theorem reads_kept {s : Store R α}
    (reach : Reach (GracePeriodPins.Store.empty : Store R α).grace s.grace) {start : ℕ}
    {marks : Set ℕ} {scanned : Set R} (running : s.grace.phase = .running start marks scanned)
    (all : ∀ r, r ∈ scanned) (pins : pinned calls alternatives ⊆ s.grace.pins r) :
    ∀ g ∈ pinned calls alternatives, (s.reclaim start marks).read g = s.read g :=
  fun _ mem =>
    congrArg (List.map Prod.snd) (entries_finish (inv_reach reach) running all r (pins mem))

/-- The store after `assertz(10)`, `assertz(20)` and `retract(20)`, at generation `3`. Its reader
runs a call entered at `3` and keeps an alternative whose call entered at `2`. -/
def controlStore : Store Unit ℕ :=
  let s : Store Unit ℕ :=
    run groundUnifies [.command (.add 10), .command (.add 20), .command (.remove 20)]
  { s with grace := { s.grace with pins := fun _ => pinned [3] [⟨⟨0, .symbol "p"⟩, 2⟩] } }

/-- **Reclaiming a clause that a live alternative pins changes its retry**: the alternative's
call read `[10, 20]` at generation `2`. A run that marks the alternative's pin keeps that read;
a run that marks only the running call's generation `3`, as one that ignores alternatives would,
frees clause `20` and changes the read at `2`. Once the alternative is cut, the reader pins only
`3`, and that run keeps the running call's read. -/
theorem reclaim_pinned_control :
    controlStore.read 2 = [10, 20] ∧ (controlStore.reclaim 3 {3, 2}).read 2 = [10, 20] ∧
      (controlStore.reclaim 3 {3}).read 2 ≠ [10, 20] ∧
      Step controlStore.grace
        { controlStore.grace with
          pins := Function.update controlStore.grace.pins () (pinned [3] []) } ∧
      (controlStore.reclaim 3 {3}).read 3 = controlStore.read 3 := by
  have entry : controlStore.read 2 = [10, 20] := by decide
  have kept : (controlStore.reclaim 3 {3, 2}).read 2 = controlStore.read 2 :=
    congrArg (List.map Prod.snd) (controlStore.entries_reclaim (.inl (by simp)))
  have garbage : Garbage controlStore.grace 3 {3} (1, 20).1 :=
    ⟨⟨3, by decide, le_rfl⟩, fun m mem => by rw [Set.mem_singleton_iff.mp mem]; decide⟩
  have freed : (controlStore.reclaim 3 {3}).read 2 ≠ controlStore.read 2 :=
    read_reclaim_ne (c := (1, 20)) (by decide) (by decide) garbage
  have held : controlStore.grace.held () = [] := by decide
  exact ⟨entry, kept.trans entry, fun same => freed (same.trans entry.symm),
    drop (calls := [3]) (alternatives := [⟨⟨0, .symbol "p"⟩, 2⟩]) (calls' := [3])
      (alternatives' := []) (fun _ mem => mem) (List.Subset.refl _) (List.nil_subset _)
      (fun _ mem => by rw [held] at mem; cases mem),
    congrArg (List.map Prod.snd) (controlStore.entries_reclaim (.inr le_rfl))⟩

end Pins

/-! ## Backtracking and the database -/

/-- **A computation's state**: the bindings with their undo log, the database, and the live
alternatives. -/
structure Config (R α : Type) where
  bindings : Bindings
  database : Store R α
  alternatives : List Alternative

/-- **Retrying an alternative** rolls the bindings back to its mark. -/
def Config.retry {R : Type} (c : Config R α) (a : Alternative) : Config R α :=
  { c with bindings := c.bindings.rollback restore a.mark }

/-- **Backtracking leaves the database**: the undo log acts on the bindings only. -/
theorem Config.retry_database {R : Type} (c : Config R α) (a : Alternative) :
    (c.retry a).database = c.database := rfl

/-- **Backtracking does not undo the database.** Let an alternative be saved when the bindings
were `c₀`'s, at the end of their log, by a call that entered at a generation that a reader pins
in `c₀`'s reachable store. After any nested history of the bindings since then
(`MarkedUndoLog.Logged.NestedStep`), and any moves of the store while the reader keeps that
generation pinned, the retry has `c₀`'s bindings again and reads the clause list that the call
read at entry. -/
theorem retry_sees_entry {R : Type} [DecidableEq R] {c₀ c : Config R α} {r : R}
    {a : Alternative} (atMark : a.mark = c₀.bindings.log.length)
    (bindings : Relation.ReflTransGen
      (Logged.NestedStep Sigma.fst restore c₀.bindings.log.length) c₀.bindings c.bindings)
    (reach : Reach (GracePeriodPins.Store.empty : Store R α).grace c₀.database.grace)
    (wf : c₀.database.WF) (pin : a.generation ∈ c₀.database.grace.pins r)
    (database : Relation.ReflTransGen (Moves r a.generation) c₀.database c.database) :
    (c.retry a).bindings = c₀.bindings ∧
      (c.retry a).database.read a.generation = c₀.database.read a.generation := by
  refine ⟨?_, congrArg (List.map Prod.snd)
    (entries_moves (inv_reach reach) wf pin database).2.2.2⟩
  show c.bindings.rollback restore a.mark = c₀.bindings
  rw [atMark]
  exact Logged.NestedStep.rollback_restores Logged.restore_keyed.toLocalUndo
    Function.injective_id bindings

/-- **A database kept in the logged store would be undone by backtracking**:
`assertz(q), fail ; q`, with `q` as clause `1`. Written as one more logged key, the history is
rolled back with the bindings, and the second branch finds no `q`. Kept outside the log, the
retry leaves it, and the second branch's call at the current generation reads it. -/
theorem backtracking_keeps_assert (L : Bindings) (a : Alternative) :
    let history : List (Update ℕ) := [.command (.add 1)]
    ((history.foldl (fun logged update =>
          Logged.write logged () (updateClauses groundUnifies (logged.store ()) update))
        (⟨fun _ => [], []⟩ : Logged.Keyed fun _ : Unit => List ℕ)).rollback restore 0).store () =
        [] ∧
      ((⟨L, run groundUnifies history, [a]⟩ : Config Unit ℕ).retry a).database.read 1 = [1] :=
  ⟨rfl, rfl⟩

#print axioms retractMachine_models
#print axioms removeAllMachine_models
#print axioms retract_determines
#print axioms removeAll_determines
#print axioms logMachine_models_retract
#print axioms retract_ground_bag
#print axioms retract_instance
#print axioms removeAll_instance
#print axioms kinds_differ
#print axioms retract_bag_iff
#print axioms retract_not_bag
#print axioms removeAll_not_bag
#print axioms database_commands
#print axioms database_asserta
#print axioms asserta_view
#print axioms asserta_example
#print axioms multiStep_iff_readAt
#print axioms versions_readAt
#print axioms clausesOf_behaviour
#print axioms clausesOf_readAt
#print axioms respects_needed
#print axioms update_edits
#print axioms update_new
#print axioms run_serves
#print axioms update_unsolved
#print axioms solutions_read
#print axioms solutions_moves
#print axioms update_moves
#print axioms retry_by_identity
#print axioms burse_example
#print axioms enumerate_call
#print axioms assert_during_call
#print axioms self_assert
#print axioms retract_during_call
#print axioms self_retract_skips
#print axioms asserta_retries_same
#print axioms enter
#print axioms drop
#print axioms cut
#print axioms cut_frees
#print axioms reads_kept
#print axioms reclaim_pinned_control
#print axioms Config.retry_database
#print axioms retry_sees_entry
#print axioms backtracking_keeps_assert

end Mettapedia.Languages.MeTTa.PrologDatabaseKind
