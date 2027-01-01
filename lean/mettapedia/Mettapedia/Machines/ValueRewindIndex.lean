module

public import Mettapedia.Machines.ValueRewindCells

/-!
# Restoring a probing index across a private computation

In a table grown only by installing new entries in empty slots, a
list of those slots suffices to restore the *whole* original table.
There is no need to rehash the surviving keys. Overwriting or moving
a live entry needs a different undo action, even when that entry's
numeric address stays below the saved mark.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ValueRewind.Probing

variable {Slot Key K : Type} [DecidableEq Slot]

abbrev Table (Slot Key K : Type) := Slot → Option (Key × K)

/-- Each successful insertion contributes its position, most recent
first. Probes that find an existing key do not write a slot. -/
inductive Adds (start : Table Slot Key K) : List Slot → Table Slot Key K → Prop
  | startHere : Adds start [] start
  | insert {log table i kv} (earlier : Adds start log table) (free : table i = none) :
      Adds start (i :: log) (Function.update table i (some kv))

def erase (table : Table Slot Key K) : List Slot → Table Slot Key K
  | [] => table
  | i :: rest => erase (Function.update table i none) rest

variable {old new : Table Slot Key K} {log : List Slot}

theorem restore (growth : Adds old log new) : erase new log = old := by
  induction growth with
  | startHere => rfl
  | @insert log table i kv _ empty ih =>
    rw [erase, Function.update_idem, ← empty, Function.update_eq_self, ih]

theorem present (growth : Adds old log new) :
    ∀ i ∈ log, (new i).isSome := by
  induction growth with
  | startHere => simp
  | @insert log table j kv _ _ ih =>
    intro i mem
    by_cases h : i = j
    · simp [h]
    · rw [Function.update_of_ne h]
      exact ih i ((List.mem_cons.mp mem).resolve_left h)

theorem fresh (growth : Adds old log new) :
    ∀ i ∈ log, old i = none := by
  induction growth with
  | startHere => simp
  | @insert log table j kv earlier empty ih =>
    have notYet : j ∉ log := by
      intro earlierUse
      have := present earlier j earlierUse
      simp [empty] at this
    intro i mem
    rcases List.mem_cons.mp mem with rfl | prior
    · rw [← restore earlier]
      have away : ∀ (t : Table Slot Key K) (is : List Slot),
          i ∉ is → erase t is i = t i := by
        intro t slots
        induction slots generalizing t with
        | nil => exact fun _ => rfl
        | cons slot slots rest =>
          intro no
          rw [List.mem_cons, not_or] at no
          obtain ⟨diff, tail⟩ := no
          rw [erase, rest _ tail, Function.update_of_ne diff]
      exact (away _ _ notYet).trans empty
    · exact ih _ prior

theorem once (growth : Adds old log new) : log.Nodup := by
  induction growth with
  | startHere => exact .nil
  | insert earlier empty ih =>
    refine List.nodup_cons.mpr ⟨fun again => ?_, ih⟩
    have := present earlier _ again
    simp [empty] at this

/-- Each address in the journal needs a write even for an arbitrary
restoring algorithm. At other slots the table never changed. -/
theorem least (growth : Adds old log new) (written : List Slot)
    (untouched : ∀ i ∉ written, new i = old i) : log.length ≤ written.length := by
  apply (once growth).length_le_of_subset
  intro i touched
  by_contra unlisted
  have filled := present growth i touched
  simp [untouched _ unlisted, fresh growth _ touched] at filled

/-- Stop at the first unoccupied slot, as in ordinary linear probing. -/
def lookup [DecidableEq Key] (table : Table Slot Key K) (key : Key) :
    List Slot → Option K
  | [] => none
  | i :: next =>
    match table i with
    | none => none
    | some (k, addr) => if k = key then some addr else lookup table key next

theorem restored_lookup [DecidableEq Key] (growth : Adds old log new)
    (key : Key) (order : List Slot) :
    lookup (erase new log) key order = lookup old key order := by
  rw [restore growth]

/-- A resize may reconstruct slots in an order unrelated to allocation.
The old key is still in the table after clear, but no longer reachable. -/
def moved : Table Bool Nat Nat
  | false => some (11, 3)
  | true => some (19, 1)

theorem after_resize :
    lookup moved 19 [false,true] = some 1 ∧
    erase moved [false] true = some (19,1) ∧
    lookup (erase moved [false]) 19 [false,true] = none := by decide

end Mettapedia.Machines.ValueRewind.Probing
