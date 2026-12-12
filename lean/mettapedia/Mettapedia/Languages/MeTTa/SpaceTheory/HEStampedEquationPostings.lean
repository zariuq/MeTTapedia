module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedEmissionVisit
public import Mettapedia.Machines.Cursor.ProjectedStampedIndex

/-!
# Equation postings over stable occurrence slots

Keep posting membership at the birth slot and apply visibility at the
reader's entry time. Removing an earlier atom can change every later
visible rank without changing the slots in any posting. This instance
uses the existing stamped index; only the projected keys are new.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostings

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Space Bindings)
open Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier (asEquation)
open Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier (Shape posting queryKey)
open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex
open Mettapedia.Machines.Cursor
open ProjectedStampedIndex (chain slot_order)
open Mettapedia.Util.StableCandidatePostings (keep merge_filters)
open HEStampedEquationOrigins (Entries entries)
variable {n : Nat}

abbrev Bucket (n : Nat) := Option (Fin n)

/-- Column zero has the rigid or wildcard bucket. Column one is the
unpruned equation chain, needed for an unkeyed or low-depth probe. -/
def keys (hash : Shape → Fin n) (a : Atom) : Tuple (Bucket n) :=
  if (asEquation a).isSome then [posting hash (a,0),none] else []

abbrev encode (hash : Shape → Fin n) := ProjectedStampedIndex.encode (keys hash)

abbrev prepare (hash : Shape → Fin n) := ProjectedStampedIndex.prepare (keys hash)

theorem prepare_valid (hash : Shape → Fin n) (s : Store Atom) :
    Valid (encode hash s) (prepare hash s) :=
  ProjectedStampedIndex.prepare_valid (keys hash) s

theorem prepare_covered (hash : Shape → Fin n) (s : Store Atom) :
    (prepare hash s).coverage = s.next :=
  ProjectedStampedIndex.prepare_covered (keys hash) s

theorem retire_valid (hash : Shape → Fin n) (s : Store Atom) (idx : Index (Bucket n))
    (ok : Valid (encode hash s) idx) (id : Nat) :
    Valid (encode hash (remove s id)) idx :=
  ProjectedStampedIndex.retire_valid (keys hash) s idx ok id

abbrev afterBirth (hash : Shape → Fin n) := ProjectedStampedIndex.afterBirth (keys hash)

theorem birth_valid (hash : Shape → Fin n) (s : Store Atom) (idx : Index (Bucket n))
    (ok : Valid (encode hash s) idx) (covered : idx.coverage = s.next) (a : Atom) :
    Valid (encode hash (add s a)) (afterBirth hash idx a) ∧
      (afterBirth hash idx a).coverage = (add s a).next :=
  ProjectedStampedIndex.birth_valid (keys hash) s idx ok covered a

abbrev maintain (hash : Shape → Fin n) := ProjectedStampedIndex.maintain (keys hash)

theorem maintain_run (hash : Shape → Fin n) (m : Machine Atom) (idx : Index (Bucket n))
    (ok : Valid (encode hash m.store) idx) (covered : idx.coverage = m.store.next) (events : List (Event Atom)) :
    let s := (run m events).1.store
    let later := events.foldl (maintain hash) idx
    Valid (encode hash s) later ∧ later.coverage = s.next :=
  ProjectedStampedIndex.maintain_run (keys hash) m idx ok covered events

private abbrev readsKey (hash : Shape → Fin n) := ProjectedStampedIndex.readsKey (keys hash)

def wanted (hash : Shape → Fin n) (q : Option (Fin n)) (a : Atom) : Bool :=
  (asEquation a).isSome && keep (posting hash (a,0)) q

def probe (s : Store Atom) (idx : Index (Bucket n)) (r : Reader) : Option (Fin n) → Entries
  | none => chain s idx r 1 none
  | some k => (chain s idx r 0 none).merge (chain s idx r 0 (some k))
      (fun a b => a.1 ≤ b.1)

theorem probe_exact (hash : Shape → Fin n) (s : Store Atom) (idx : Index (Bucket n))
    (ok : Valid (encode hash s) idx) (r : Reader) (covered : r.ceiling ≤ idx.coverage) (q : Option (Fin n)) :
    probe s idx r q = (entries s r).filter (fun e => wanted hash q e.2) := by
  have direct := ProjectedStampedIndex.chain_exact (keys hash) s idx ok r covered
  cases q with
  | none =>
    rw [probe,direct]
    apply List.filter_congr
    intro e _
    cases h : asEquation e.2 <;> simp [ProjectedStampedIndex.readsKey,keyMatch,keys,wanted,h,keep]
  | some k =>
    rw [probe,direct,direct]
    let left (e : Nat × Atom) := readsKey hash 0 none e.2
    let right (e : Nat × Atom) := readsKey hash 0 (some k) e.2
    have exclusive (e : Nat × Atom) (isLeft : left e = true) : right e = false := by
      cases h : asEquation e.2 <;> cases b : posting hash (e.2,0) <;>
        simp_all [left,right,ProjectedStampedIndex.readsKey,keyMatch,keys]
    rw [merge_filters Prod.fst left right exclusive _ (slot_order s r)]
    apply List.filter_congr
    intro e _
    cases h : asEquation e.2 <;> cases b : posting hash (e.2,0) <;>
      simp [left,right,ProjectedStampedIndex.readsKey,keyMatch,keys,wanted,h,b,keep]; exact (Lean.Grind.beq_eq_decide_eq _ _).symm

/-- Unlike a negative answer, an uncovered reader asks the caller to
catch up or use an independent scan. -/
def query (s : Store Atom) (idx : Index (Bucket n)) (r : Reader) (q : Option (Fin n)) : Option Entries :=
  if r.ceiling ≤ idx.coverage then some (probe s idx r q) else none

theorem query_exact (hash : Shape → Fin n) (s : Store Atom) (idx : Index (Bucket n))
    (ok : Valid (encode hash s) idx) (r : Reader) (q : Option (Fin n)) :
    query s idx r q = if r.ceiling ≤ idx.coverage then some ((entries s r).filter (wanted hash q ·.2)) else none := by
  unfold query
  split
  · rw [probe_exact hash s idx ok r ‹_›]
  · rfl

/-- Use the same updated index for an older entry and a new one.
This theorem is about the older entry word, not whether a paused
native handle is still owned or where its cursor has reached. -/
theorem historical_query (hash : Shape → Fin n) (m : Machine Atom) (idx : Index (Bucket n))
    (ok : Valid (encode hash m.store) idx) (covered : idx.coverage = m.store.next)
    (events : List (Event Atom)) (r : Reader) (entry : Admissible m.store r) (q : Option (Fin n)) :
    query (run m events).1.store (events.foldl (maintain hash) idx) r q = query m.store idx r q := by
  obtain ⟨valid,complete⟩ := maintain_run hash m idx ok covered events
  obtain ⟨oldEntry,same⟩ := HEStampedEquationOrigins.historical m events entry
  have nowCovered : r.ceiling ≤ (events.foldl (maintain hash) idx).coverage := by
    rw [complete]
    exact oldEntry.2
  have thenCovered : r.ceiling ≤ idx.coverage := by rw [covered]; exact entry.2
  rw [query_exact hash _ _ valid,query_exact hash _ _ ok,same,
    ite_eq_left nowCovered,ite_eq_left thenCovered]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostings
