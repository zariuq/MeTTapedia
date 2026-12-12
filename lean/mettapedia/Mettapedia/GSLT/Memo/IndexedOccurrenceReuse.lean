module

public import Mettapedia.GSLT.Memo.ReadFootprints
public import Mettapedia.Machines.Cursor.OccurrenceQueryRevisions

/-!
# Retaining ordered observations of a changing space

Indexes select candidate slots; receipts validate a completed observation of
a predicate, not a list of visited slots. Revisions are scoped to a single
store history. A partial index cannot issue a receipt. A reader already
entered on that history continues at its entry cut.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Memo.IndexedOccurrenceReuse
open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex
open Mettapedia.Machines.Cursor.OccurrenceQueryRevisions

variable {K : Type} [DecidableEq K]

structure Receipt (K : Type) where
  request : Request K
  revision : Nat
  values : Answers K

def issue (s : State K) (q : Request K) : Query K → Option (Receipt K)
  | .pending => none
  | .complete rows => some ⟨q, s.revision q, rows⟩

def probe (s : State K) (q : Request K) (r : Receipt K) : Option (Answers K) :=
  if r.request = q ∧ r.revision = s.revision q then some r.values else none

/-- Serving a real completed index result after any sequence of edits
agrees with opening a fresh scan. No hypothesis equates the results. -/
theorem indexed_receipt (s : State K) (h : Past s.store) (es : List (Edit K))
    (idx : Index K) (valid : Valid s.store idx) (bits : Bool) (asked now : Request K)
    {r : Receipt K} {rows : Answers K}
    (got : issue s asked (query bits s.store idx (start s.store) asked.1 asked.2) = some r)
    (hit : probe (run s es) now r = some rows) : rows = observe (run s es).store now := by
  by_cases covers : (start s.store).ceiling ≤ idx.coverage
  · rw [query_complete_correct bits _ _ valid _ covers] at got
    simp only [issue, Option.some.injEq] at got
    subst r
    unfold probe at hit
    split at hit
    · rename_i checks
      obtain ⟨rfl,version⟩ := checks
      cases hit
      exact ((validate s _ es h).2 version).symm
    · contradiction
  · rw [query_uncovered_pending _ _ _ _ (by omega)] at got
    contradiction

def indexedOrScan (s : State K) (idx : Index K) (bits : Bool) (q : Request K) : Answers K :=
  match query bits s.store idx (start s.store) q.1 q.2 with
  | .pending => observe s.store q
  | .complete rows => rows

theorem indexedOrScan_exact (s : State K) (idx : Index K) (valid : Valid s.store idx)
    (bits : Bool) (q : Request K) : indexedOrScan s idx bits q = observe s.store q := by
  unfold indexedOrScan
  by_cases covers : (start s.store).ceiling ≤ idx.coverage
  · rw [query_complete_correct _ _ _ valid _ covers]; rfl
  · rw [query_uncovered_pending _ _ _ _ (by omega)]

/-- One executable choice of answer, including a refused/absent receipt
and an incomplete index at either cut. -/
def answer (s : State K) (idx : Index K) (bits : Bool) (q : Request K) (r : Option (Receipt K)) :=
  (r.bind (probe s q)).getD (indexedOrScan s idx bits q)

theorem three_routes (s : State K) (h : Past s.store) (es : List (Edit K))
    (old new : Index K) (v₀ : Valid s.store old) (v₁ : Valid (run s es).store new)
    (b₀ b₁ : Bool) (asked now : Request K) :
    answer (run s es) new b₁ now
      (issue s asked (query b₀ s.store old (start s.store) asked.1 asked.2)) =
      observe (run s es).store now := by
  generalize eq : issue s asked (query b₀ s.store old (start s.store) asked.1 asked.2) = saved
  cases saved with
  | none => exact indexedOrScan_exact _ _ v₁ _ _
  | some r =>
    cases hit : probe (run s es) now r with
    | none => simpa [answer, hit] using indexedOrScan_exact _ _ v₁ b₁ now
    | some rows =>
      simpa [answer, hit] using indexed_receipt s h es old v₀ b₀ asked now eq hit

/-- An arbitrary snapshot index can be caught up by loading its rows; valid
indexes are not an existence assumption. -/
theorem loaded_issues (s : State K) (q : Request K) (bits : Bool) :
    issue s q (query bits s.store (load s.store s.store.next Mettapedia.Machines.Cursor.StampedSnapshotsIndex.empty)
      (start s.store) q.1 q.2) = some ⟨q,s.revision q,observe s.store q⟩ := by
  rw [query_complete_correct _ _ _ (valid_load _ _ _ (valid_empty _)) _
    (by simp [start, load_all_covered])]
  rfl

/-- Nested calls may select their next predicate from answers. Revalidate
only the concrete requests in the old transitive receipt, including misses. -/
theorem nested_at_revisions {C A B : Type} (outer : Calls C A B)
    (inner : C → Calls (Request K) (Answers K) A) (s : State K) (h : Past s.store)
    (es : List (Edit K))
    (same : ∀ q ∈ ReadFootprints.nestedReads outer inner (observe s.store),
      s.revision q = (run s es).revision q) :
    outer.run (fun k => (inner k).run (observe (run s es).store)) =
      outer.run (fun k => (inner k).run (observe s.store)) ∧
      ReadFootprints.nestedReads outer inner (observe (run s es).store) =
        ReadFootprints.nestedReads outer inner (observe s.store) :=
  ReadFootprints.nested_agrees _ _ _ _ fun q mem => (validate s q es h).2 (same q mem)

def graph : State Nat := run initial [.put [0,1], .put [0,1]]
def q₀ : Request Nat := (0,0)
def q₁ : Request Nat := (0,1)

theorem duplicate_and_negative_controls :
    observe graph.store q₀ = [(0,[0,1]),(1,[0,1])] ∧
    observe graph.store q₁ = [] ∧
    (advance graph (.put [1,9])).revision q₀ = graph.revision q₀ ∧
    observe (advance graph (.put [1,9])).store q₁ = [(2,[1,9])] ∧
    observe (advance graph (.erase 0)).store q₀ = [(1,[0,1])] ∧
    (sourceQuery (advance graph (.erase 1)).store (start graph.store) 0 0).drop 1 =
      [(1,[0,1])] := by decide

/-- Erasing a returned occurrence and inserting an equal payload restores
the list of values, but not the occurrence observation. -/
theorem payloads_are_not_occurrences :
    let updated := run graph [.erase 0,.put [0,1]]
    (observe graph.store q₀).map Prod.snd = (observe updated.store q₀).map Prod.snd ∧
      observe graph.store q₀ ≠ observe updated.store q₀ := by decide

/-- Every previously returned slot still has the same payload. This does
not validate the previous (empty) result against a newly matching insert. -/
theorem visited_slots_insufficient :
    let updated := advance graph (.put [1,9])
    (∀ row ∈ observe graph.store q₁, live graph.store row.1 = live updated.store row.1) ∧
      observe graph.store q₁ ≠ observe updated.store q₁ := by
  constructor
  · intro row member
    change row ∈ ([] : Answers Nat) at member
    cases member
  · decide

/-- One receipt may conservatively expire even when the complete answer is
restored. Equal counters on *different* histories cannot validate each other. -/
theorem stamp_limits :
    let restored := run graph [.put [1,9], .erase 2]
    let left := advance graph (.put [1,6])
    let right := advance graph (.put [1,7])
    (restored.revision q₁ ≠ graph.revision q₁ ∧ observe restored.store q₁ = observe graph.store q₁) ∧
      (left.revision q₁ = right.revision q₁ ∧ observe left.store q₁ ≠ observe right.store q₁) := by decide

#print axioms three_routes
#print axioms nested_at_revisions
end Mettapedia.GSLT.Memo.IndexedOccurrenceReuse
