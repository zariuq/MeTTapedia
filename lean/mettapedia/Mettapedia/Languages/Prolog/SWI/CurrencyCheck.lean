module

public import Mettapedia.Machines.ProgramVisibilityFreshness

/-!
# An observation fresher than a call's entry needs a currency check

SWI-Prolog's database passes through generations: each assert and retract
makes a new one. A call reads the clauses of its predicate in the generation
current at its entry and keeps that list while it backtracks (the logical
update view). Code that is already running does not change. On a build with
`db_snapshot_scope/2`, running code can also hold a handle on a generation
and read it later.

Abstractly, every database access of a computation reads one key in one
generation (`ProgramVisibilityFreshness.atPoints`). Consider an occurrence
reached in generation `reached`, inside a call entered in an earlier
generation. A read in a generation after the entry is a *currency check* made
by running code: a new call or lookup, or a snapshot opened after the entry.
Reads in the entry generation, and reads through handles on earlier
generations, are not.

* `check_needed`: a computation that reports an observation of a key as it
  stands at `reached`, for every database history, reads that key in
  generation `reached` itself, on every history, including one in which nothing
  is edited. It is an instance of `ProgramVisibilityFreshness.reads_sensitive`.
* `callability_needs_check`: the same for the one bit dispatch observes,
  whether a predicate has clauses.
* `stale_without_check`: so a computation that makes no currency check on a
  single run reports nothing fresher than the entry. Retained snapshots read
  earlier generations, so they never make an observation fresher.

One read in `reached` attains it (`ProgramVisibilityFreshness.run_sampled`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Prolog.SWI.CurrencyCheck

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ProgramVisibilityFreshness (atPoints reads_sensitive)

universe u v w x

variable {Generation : Type u} {Key : Type v} {Value : Type w} {Obs : Type x}

/-- Any computation reporting an observation of `key` as of `reached` reads
`key` in generation `reached` on every history. Only the reported observation
has to vary: callability is one bit of a clause list. -/
theorem check_needed (report : Value → Obs)
    (varies : ∀ value, ∃ other, report other ≠ report value) (reached : Generation) (key : Key)
    (query : Program (Generation × Key) Value Obs)
    (correct : ∀ database, (run (atPoints database) query).answer = report (database reached key))
    (database : Generation → Key → Value) :
    (reached, key) ∈ (run (atPoints database) query).reads.map Prod.fst := by
  classical
  apply reads_sensitive query (fun database => report (database reached key)) correct database
  obtain ⟨other, differs⟩ := varies (database reached key)
  refine ⟨fun generation name =>
    if (generation, name) = (reached, key) then other else database generation name, ?_, ?_⟩
  · intro generation name away
    simp [away]
  · simpa using differs

/-- A single run whose reads never pass the call's entry refutes every claim
that the computation reports the observation at a later generation. -/
theorem stale_without_check [Preorder Generation] (report : Value → Obs)
    (varies : ∀ value, ∃ other, report other ≠ report value)
    {entered reached : Generation} (later : entered < reached) (key : Key)
    (query : Program (Generation × Key) Value Obs) (database : Generation → Key → Value)
    (unchecked : ∀ read ∈ (run (atPoints database) query).reads, read.1.1 ≤ entered) :
    ¬ ∀ database, (run (atPoints database) query).answer = report (database reached key) := by
  intro correct
  obtain ⟨read, member, point⟩ :=
    List.mem_map.mp (check_needed report varies reached key query correct database)
  have atReach : read.1.1 = reached := congrArg Prod.fst point
  exact lt_irrefl entered (lt_of_lt_of_le later (atReach ▸ unchecked read member))

/-- Callability, one bit of a clause list, varies. -/
theorem callability_varies {α : Type w} [Inhabited α] (clauses : List α) :
    ∃ other : List α, other.isEmpty ≠ clauses.isEmpty := by
  cases clauses
  · exact ⟨[default], by simp⟩
  · exact ⟨[], by simp⟩

/-- Dispatch: whether a predicate has clauses at the reach needs a read of
its clauses there. Argument modes and clause lists are the cases
`report := id`, with `exists_ne` for `varies`. -/
theorem callability_needs_check {α : Type w} [Inhabited α] (reached : Generation) (key : Key)
    (query : Program (Generation × Key) (List α) Bool)
    (correct : ∀ database, (run (atPoints database) query).answer = (database reached key).isEmpty)
    (database : Generation → Key → List α) :
    (reached, key) ∈ (run (atPoints database) query).reads.map Prod.fst :=
  check_needed List.isEmpty callability_varies reached key query correct database

namespace Controls

/-- Reading the entry generation is wrong after an edit between entry and reach. -/
theorem entry_read_misses_edit :
    let database : Nat → Unit → List Unit := fun generation _ => if generation = 0 then [] else [()]
    (run (atPoints database) (.read ((0 : Nat), ()) fun value => .pure value.isEmpty)).answer ≠
      (database 1 ()).isEmpty := by
  decide

/-- Reading the reached generation is right. -/
theorem reached_read_sees_edit :
    let database : Nat → Unit → List Unit := fun generation _ => if generation = 0 then [] else [()]
    (run (atPoints database) (.read ((1 : Nat), ()) fun value => .pure value.isEmpty)).answer =
      (database 1 ()).isEmpty := by
  decide

end Controls

#print axioms check_needed
#print axioms stale_without_check
#print axioms callability_varies
#print axioms callability_needs_check
#print axioms Controls.entry_read_misses_edit
#print axioms Controls.reached_read_sees_edit

end Mettapedia.Languages.Prolog.SWI.CurrencyCheck
