module

public import Mettapedia.GSLT.Memo.IndexedOccurrenceReuse

/-!
# Interleaved edit, load and query schedules

The reference always scans. The other reader can install an index a few slots
at a time, choose a chain or a bitmap, and retain or bypass completed answers.
Its table stays local to this history. A partial index falls back to a scan;
it never publishes its partial answer. Equality is of ordered answer lists at
every external call, not of internal steps.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Memo.IndexedQuerySchedules
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex
open Mettapedia.Machines.Cursor.OccurrenceQueryRevisions
open IndexedOccurrenceReuse
variable {K : Type} [DecidableEq K]

abbrev Bank (K : Type) := Request K → Option (Receipt K)

def Good (s : State K) (bank : Bank K) : Prop :=
  ∀ q r, bank q = some r → r.request = q ∧ r.revision ≤ s.revision q ∧
    (r.revision = s.revision q → r.values = observe s.store q)

theorem good_write (s : State K) (b : Bank K) (good : Good s b) (h : Past s.store)
    (e : Edit K) : Good (advance s e) b := by
  intro q r found
  obtain ⟨eq,le,old⟩ := good q r found
  obtain ⟨mono,same⟩ := validate s q [e] h
  refine ⟨eq, le.trans mono, fun stamp => ?_⟩
  have oldStamp := le_antisymm le (mono.trans stamp.ge)
  exact (old oldStamp).trans (same (oldStamp.symm.trans stamp)).symm

inductive Event (K : Type) where
  | edit (e : Edit K)
  | loadSlots (amount : Nat)
  | ask (q : Request K) (indexed bits memo : Bool)

def reference (s : State K) : List (Event K) → List (Answers K)
  | [] => []
  | .edit e :: es => reference (advance s e) es
  | .loadSlots _ :: es => reference s es
  | .ask q _ _ _ :: es => observe s.store q :: reference s es

def execute (s : State K) (index : Index K) (bank : Bank K) : List (Event K) → List (Answers K)
  | [] => []
  | .edit e :: es => execute (advance s e) index bank es
  | .loadSlots n :: es => execute s (load s.store n index) bank es
  | .ask q indexed bits memo :: es =>
    let cold := if indexed then indexedOrScan s index bits q else observe s.store q
    let hit := if memo then (bank q).bind (probe s q) else none
    let rows := hit.getD cold
    let next := if memo then Function.update bank q (some ⟨q,s.revision q,rows⟩) else bank
    rows :: execute s index next es

theorem schedule_exact (s : State K) (index : Index K) (bank : Bank K) (es : List (Event K))
    (h : Past s.store) (valid : Valid s.store index) (good : Good s bank) :
    execute s index bank es = reference s es := by
  induction es generalizing s index bank with
  | nil => rfl
  | cons ev es ih =>
    cases ev with
    | edit e =>
      apply ih _ _ _ (past_write _ _ h) _ (good_write _ _ good h _)
      cases e with
      | put v => exact valid_under_add _ _ valid _
      | erase i => exact valid_under_remove _ _ valid _
    | loadSlots n => exact ih _ _ _ h (valid_load _ _ _ valid) good
    | ask q indexed bits memo =>
      have cold : (if indexed then indexedOrScan s index bits q else observe s.store q) =
          observe s.store q := by cases indexed <;> simp [indexedOrScan_exact _ _ valid]
      have hit : ((bank q).bind (probe s q)).getD (observe s.store q) = observe s.store q := by
        cases got : bank q with
        | none => rfl
        | some r =>
          obtain ⟨name, _, result⟩ := good q r got
          by_cases eq : r.revision = s.revision q <;> simp [probe, name, eq, result]
      have keep : Good s (Function.update bank q (some ⟨q,s.revision q,observe s.store q⟩)) := by
        intro k r hr
        by_cases eq : k = q
        · subst k
          simp at hr
          subst r
          exact ⟨rfl,le_rfl,fun _ => rfl⟩
        · exact good k r (by simpa [Function.update_of_ne eq] using hr)
      cases memo <;> simp [execute, reference, cold, hit, ih _ _ _ h valid good, ih _ _ _ h valid keep]

theorem from_empty (es : List (Event K)) :
    execute initial Mettapedia.Machines.Cursor.StampedSnapshotsIndex.empty (fun _ => none) es =
      reference initial es :=
  schedule_exact _ _ _ _ past_empty (valid_empty _) (by intro _ _ hr; cases hr)

#print axioms from_empty
end Mettapedia.GSLT.Memo.IndexedQuerySchedules
