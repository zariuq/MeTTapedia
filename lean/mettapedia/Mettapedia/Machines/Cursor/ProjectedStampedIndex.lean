module

public import Mettapedia.Machines.Cursor.StampedSnapshotsIndex

/-!
# Key projections of a stamped store

A key index stores classifications of issued slots, not a second store
of payloads. Its readers ask the source store for payloads visible at
their entry time. One appended payload extends the index; retiring a
slot cannot invalidate an earlier entry. A stable slot and its dense
rank in one visible entry remain different coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ProjectedStampedIndex

open StampedSnapshots StampedSnapshotsIndex
variable {V K : Type}

abbrev Entries (V : Type) := List (Nat × V)
def entries (s : StampedSnapshots.Store V) (r : StampedSnapshots.Reader) : Entries V := (StampedSnapshots.snapshot s r).filterMap id

private theorem time_id (s : StampedSnapshots.Store V) {t i k v} (read : StampedSnapshots.atTime s t i = some (k,v)) : i=k := by
  unfold StampedSnapshots.atTime at read
  cases h : s.row i with
  | none => simp [h] at read
  | some row => by_cases live : StampedSnapshots.visible t row <;> simp [h,live] at read
                exact read.1

theorem mem_entries (s : StampedSnapshots.Store V) (r : StampedSnapshots.Reader) (k : Nat) (v : V) :
    (k,v) ∈ entries s r ↔ k < r.ceiling ∧ StampedSnapshots.atTime s r.time k = some (k,v) := by
  simp only [entries,StampedSnapshots.snapshot,List.filterMap_map,Function.id_comp,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨i,hi,read⟩; obtain rfl := time_id s read; exact ⟨hi,read⟩
  · rintro ⟨hi,read⟩; exact ⟨k,hi,read⟩

private theorem slot_ids (s : StampedSnapshots.Store V) (t : Nat) (ids : List Nat) :
    ((ids.filterMap (StampedSnapshots.atTime s t)).map Prod.fst).Sublist ids := by
  induction ids with
  | nil => exact .slnil
  | cons i ids ih =>
    cases h : StampedSnapshots.atTime s t i with
    | none => simpa [h] using ih.cons i
    | some a =>
      obtain ⟨k,v⟩ := a
      obtain rfl := time_id s h
      simpa [h] using ih.cons_cons i

theorem distinct_slots (s : StampedSnapshots.Store V) (r : StampedSnapshots.Reader) : ((entries s r).map Prod.fst).Nodup := by
  unfold entries StampedSnapshots.snapshot
  simpa [List.filterMap_map,Function.comp_def] using (slot_ids s r.time (List.range r.ceiling)).nodup List.nodup_range

/-- This storage law only uses the retained coordinates. It does not grant
a right to dereference a native handle after its owner's pin is released. -/
private theorem one_event (m : StampedSnapshots.Machine V) (e : StampedSnapshots.Event V) {r : StampedSnapshots.Reader} (valid : StampedSnapshots.Admissible m.store r) :
    StampedSnapshots.Admissible (StampedSnapshots.apply m e).1.store r ∧ entries (StampedSnapshots.apply m e).1.store r = entries m.store r := by
  cases e with
  | add v => exact ⟨StampedSnapshots.admissible_add _ _ _ valid,congrArg (List.filterMap id) (StampedSnapshots.snapshot_add _ _ _ valid)⟩
  | remove i => exact ⟨StampedSnapshots.admissible_remove _ _ _ valid,congrArg (List.filterMap id) (StampedSnapshots.snapshot_remove _ _ _ valid)⟩
  | openReader | close | clone => exact ⟨valid,rfl⟩
  | read i => cases h : m.readers i <;> simpa [StampedSnapshots.apply,h,StampedSnapshots.setReader] using And.intro valid (rfl : entries m.store r = _)

theorem historical (m : StampedSnapshots.Machine V) (events : List (StampedSnapshots.Event V)) {r : StampedSnapshots.Reader} (valid : StampedSnapshots.Admissible m.store r) :
    StampedSnapshots.Admissible (StampedSnapshots.run m events).1.store r ∧ entries (StampedSnapshots.run m events).1.store r = entries m.store r := by
  induction events generalizing m with
  | nil => exact ⟨valid,rfl⟩
  | cons e events ih =>
    obtain ⟨v,h⟩ := one_event m e valid
    obtain ⟨v',eq⟩ := ih (StampedSnapshots.apply m e).1 v
    exact ⟨v',eq.trans h⟩

/-- Reference form of a view-local rank map. The query kernel does not
require this representation, and repeated scans with it are not free. -/
def ordinal (es : Entries V) (slot : Nat) : Nat := (es.map Prod.fst).idxOf slot

theorem ordinal_resolves (es : Entries V) (unique : (es.map Prod.fst).Nodup) {e : Nat × V}
    (mem : e ∈ es) : es[ordinal es e.1]? = some e := by
  obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
  have mapped : (es.map Prod.fst)[i]? = some e.1 := by rw [List.getElem?_map,at_]; rfl
  have member : e.1 ∈ es.map Prod.fst := List.mem_map_of_mem mem
  have first : (es.map Prod.fst)[ordinal es e.1]? = some e.1 := List.getElem?_idxOf member
  have lt := (List.getElem?_eq_some_iff.mp mapped).1
  have same := unique.eq_of_getElem?_eq lt (mapped.trans first.symm)
  rw [← same]
  exact at_

theorem ordinal_at (es : Entries V) (unique : (es.map Prod.fst).Nodup)
    {i : Nat} {e : Nat × V} (found : es[i]? = some e) : ordinal es e.1 = i := by
  have mapped : (es.map Prod.fst)[i]? = some e.1 := by rw [List.getElem?_map,found]; rfl
  have first : (es.map Prod.fst)[ordinal es e.1]? = some e.1 :=
    List.getElem?_idxOf (List.mem_map_of_mem (List.mem_of_getElem? found))
  exact (unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp mapped).1 (mapped.trans first.symm)).symm

def encodeRow (keys : V → Tuple K) (r : Row V) : Row (Tuple K) :=
  ⟨keys r.value,r.born,r.death⟩

def encode (keys : V → Tuple K) (s : Store V) : Store (Tuple K) :=
  ⟨s.clock,s.next,fun i => (s.row i).map (encodeRow keys)⟩

theorem encode_add (keys : V → Tuple K) (s : Store V) (a : V) :
    encode keys (add s a) = add (encode keys s) (keys a) := by
  unfold encode add
  congr 1
  funext i
  by_cases same : i = s.next <;> simp [encodeRow,same]

theorem encode_remove (keys : V → Tuple K) (s : Store V) (retired : Nat) :
    encode keys (remove s retired) = remove (encode keys s) retired := by
  have raw : (encode keys s).row retired = (s.row retired).map (encodeRow keys) := rfl
  unfold remove
  rw [raw]
  cases found : s.row retired with
  | none => rfl
  | some row =>
    cases dead : row.death with
    | some _ => simp [encodeRow,dead]
    | none =>
      simp only [Option.map_some,encodeRow,dead]
      unfold encode
      congr 1
      funext i
      by_cases same : i = retired <;> simp [encodeRow,same]

variable [DecidableEq K]

/-- Building from scratch and continuing from a covered birth index are
separate. Retirement needs neither operation. -/
def prepare (keys : V → Tuple K) (s : Store V) : Index K :=
  load (encode keys s) s.next empty

theorem prepare_valid (keys : V → Tuple K) (s : Store V) :
    Valid (encode keys s) (prepare keys s) :=
  valid_load _ _ _ (valid_empty _)

theorem prepare_covered (keys : V → Tuple K) (s : Store V) :
    (prepare keys s).coverage = s.next :=
  load_all_covered (encode keys s)

theorem retire_valid (keys : V → Tuple K) (s : Store V) (idx : Index K)
    (ok : Valid (encode keys s) idx) (id : Nat) :
    Valid (encode keys (remove s id)) idx := by
  rw [encode_remove]
  exact valid_under_remove _ _ ok id

theorem inherit_birth (keys : V → Tuple K) (s : Store V) (idx : Index K)
    (ok : Valid (encode keys s) idx) (a : V) :
    Valid (encode keys (add s a)) idx := by
  rw [encode_add]
  exact valid_under_add _ _ ok _

/-- Only the added atom is classified; a fully covered predecessor
issues one append to the existing index builder. -/
def afterBirth (keys : V → Tuple K) (idx : Index K) (a : V) : Index K :=
  append idx (some (keys a))

theorem birth_valid (keys : V → Tuple K) (s : Store V) (idx : Index K)
    (ok : Valid (encode keys s) idx) (covered : idx.coverage = s.next) (a : V) :
    Valid (encode keys (add s a)) (afterBirth keys idx a) ∧
      (afterBirth keys idx a).coverage = (add s a).next := by
  have can : idx.coverage < (encode keys (add s a)).next := by
    rw [covered]; exact Nat.lt_succ_self _
  have atNew : payload (encode keys (add s a)) idx.coverage = some (keys a) := by
    rw [covered,encode_add]
    simp [payload,add,encode]
  refine ⟨?_,congrArg (· + 1) covered⟩
  have grown := valid_extend (encode keys (add s a)) idx (inherit_birth keys s idx ok a) can
  rwa [extend,atNew] at grown

def maintain (keys : V → Tuple K) (idx : Index K) : Event V → Index K
  | .add a => afterBirth keys idx a
  | _ => idx

private theorem maintain_exact (keys : V → Tuple K) (m : Machine V) (idx : Index K)
    (ok : Valid (encode keys m.store) idx) (covered : idx.coverage = m.store.next) (e : Event V) :
    let s := (apply m e).1.store
    Valid (encode keys s) (maintain keys idx e) ∧ (maintain keys idx e).coverage = s.next := by
  cases e with
  | add a => exact birth_valid keys m.store idx ok covered a
  | remove i => exact ⟨retire_valid keys m.store idx ok i,covered.trans (remove_next _ _).symm⟩
  | openReader | clone | close => exact ⟨ok,covered⟩
  | read i =>
    cases h : m.readers i <;> simpa [apply,h,setReader,maintain] using And.intro ok covered

theorem maintain_run (keys : V → Tuple K) (m : Machine V) (idx : Index K)
    (ok : Valid (encode keys m.store) idx) (covered : idx.coverage = m.store.next) (events : List (Event V)) :
    let s := (run m events).1.store
    let later := events.foldl (maintain keys) idx
    Valid (encode keys s) later ∧ later.coverage = s.next := by
  induction events generalizing m idx with
  | nil => exact ⟨ok,covered⟩
  | cons e events ih =>
    obtain ⟨valid,complete⟩ := maintain_exact keys m idx ok covered e
    exact ih (apply m e).1 (maintain keys idx e) valid complete

def readsKey (keys : V → Tuple K) (col : Nat) (key : K) (a : V) : Bool :=
  keyMatch (some (keys a)) col key

private theorem cutoff_exact (ceiling : Nat) (slots : List Nat) (order : slots.Pairwise (· < ·)) :
    slots.takeWhile (fun i => decide (i < ceiling)) = slots.filter (fun i => decide (i < ceiling)) := by
  induction slots with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨afterI,ordered⟩ := List.pairwise_cons.mp order
    by_cases inside : i < ceiling
    · simp [inside,ih ordered]
    · have off : tail.filter (fun j => decide (j < ceiling)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j mem h
        exact inside ((afterI j mem).trans (of_decide_eq_true h))
      simp [inside,off]

/-- Count only slot-vs-ceiling tests made by the prefix traversal. -/
def ceilingTests (ceiling : Nat) : List Nat → Nat
  | [] => 0
  | i::tail => 1 + if i < ceiling then ceilingTests ceiling tail else 0

theorem ceiling_budget (ceiling : Nat) (slots : List Nat) :
    ceilingTests ceiling slots ≤ (slots.takeWhile (fun i => decide (i < ceiling))).length + 1 := by
  induction slots with
  | nil => simp [ceilingTests]
  | cons i tail ih =>
    by_cases inside : i < ceiling
    · simp [ceilingTests,inside]; omega
    · simp [ceilingTests,inside]

/-- Stop at the first slot born past the reader's ceiling, then fetch
only historically live payloads from the store. A waiting reader need
not scan an arbitrarily long chain added after it opened. -/
def chain (s : Store V) (idx : Index K) (r : Reader) (col : Nat) (k : K) : Entries V :=
  ((idx.chain col k).takeWhile (fun id => decide (id < r.ceiling))).filterMap (atTime s r.time)

theorem chain_exact (keys : V → Tuple K) (s : Store V) (idx : Index K)
    (ok : Valid (encode keys s) idx) (r : Reader) (covered : r.ceiling ≤ idx.coverage)
    (col : Nat) (k : K) :
    chain s idx r col k = (entries s r).filter (fun a => readsKey keys col k a.2) := by
  unfold chain
  rw [cutoff_exact r.ceiling _ (chain_ordered (encode keys s) idx ok col k)]
  change (chainCandidates idx r col k).filterMap _ = _
  rw [chain_candidates_exact (encode keys s) idx ok r covered]
  simp only [desiredChain,List.filterMap_filter,entries,snapshot,List.filterMap_map,Function.id_comp,
    List.filter_filterMap]
  apply List.filterMap_congr
  intro i _
  cases found : s.row i with
  | none => simp [atTime,found]
  | some row =>
    by_cases valid : visible r.time row = true <;>
      simp [eligibleKey,payload,encode,encodeRow,readsKey,atTime,found,valid,Option.filter]; rfl


theorem slot_order (s : Store V) (r : Reader) :
    (entries s r).Pairwise (fun a b => a.1 < b.1) := by
  simp only [entries,snapshot,List.filterMap_map,Function.id_comp,List.pairwise_filterMap]
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro i j lt a ha b hb
  obtain ⟨k,x⟩ := a
  obtain ⟨l,y⟩ := b
  simpa only [time_id s ha,time_id s hb] using lt

def read (s : Store V) (idx : Index K) (r : Reader) (col : Nat) (k : K) : Option (Entries V) :=
  if r.ceiling ≤ idx.coverage then some (chain s idx r col k) else none

theorem read_exact (keys : V → Tuple K) (s : Store V) (idx : Index K)
    (ok : Valid (encode keys s) idx) (r : Reader) (col : Nat) (k : K) :
    read s idx r col k =
      if r.ceiling ≤ idx.coverage then some ((entries s r).filter (fun a => readsKey keys col k a.2)) else none := by
  unfold read
  split
  · rw [chain_exact keys s idx ok r ‹_›]
  · rfl

theorem historical_read (keys : V → Tuple K) (m : Machine V) (idx : Index K)
    (ok : Valid (encode keys m.store) idx) (covered : idx.coverage = m.store.next)
    (events : List (Event V)) (r : Reader) (entry : Admissible m.store r) (col : Nat) (k : K) :
    read (run m events).1.store (events.foldl (maintain keys) idx) r col k = read m.store idx r col k := by
  obtain ⟨valid,complete⟩ := maintain_run keys m idx ok covered events
  obtain ⟨admissible,same⟩ := historical m events entry
  rw [read_exact keys _ _ valid,read_exact keys _ _ ok,same,
    complete,covered,ite_eq_left admissible.2,ite_eq_left entry.2]

end Mettapedia.Machines.Cursor.ProjectedStampedIndex
