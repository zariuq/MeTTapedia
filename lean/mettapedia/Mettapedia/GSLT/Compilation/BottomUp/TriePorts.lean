module

public import Mettapedia.GSLT.Compilation.BottomUp.CursorViews
public import Mettapedia.Machines.Cursor.PollingBuckets
public import Mettapedia.Machines.Cursor.PollingResidual
public import Mettapedia.OSLF.PathMap.Trie.ZipperPollingHuet
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingTrie
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingRestore

/-!
# Replacing a source port by an incremental counted trie

The consumer sees a payload extracted at each hit. All three admission
tests below are bidirectional. The source order is observable for a
stream, only its head for first success, and the per-key multiplicities
for a bag over entries. Projection is pure. An effectful continuation,
or a continuation needing the positions of the original occurrences,
must retain that information in the answer type.

No list is constructed in order to choose the next transition. The
lists in the statements describe the meaning of the iterator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.TriePorts

open AnswerSearch AnswerSearch.PortUse Cursor
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.OSLF.PathMap.Trie
open ZipperPolling (Entry)
open Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling (offer offer_bag counted_iff)

variable {V A : Type}

abbrev State (V : Type) := Occurrences.State (ZipperPolling.State V) (Entry V)

def root (t : FTrie V) : State V := .seek (ZipperPolling.start t)

variable (count : Entry V → Nat) (read : Entry V → A)

def pull : Pull (State V) A :=
  project (read ∘ Prod.fst) (Occurrences.pull ZipperPolling.pull count)

def port (t : FTrie V) : Search A := answers (pull count read) (root t)

def grouped (t : FTrie V) : List A :=
  t.entries.flatMap fun x => List.replicate (count x) (read x)

private theorem projected_block (x : Entry V) (n : Nat) :
    (Occurrences.block x n).map (read ∘ Prod.fst) = List.replicate n (read x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Occurrences.block,List.map_cons,ih,List.replicate_succ]
    rfl

theorem decoded (t : FTrie V) :
    (Occurrences.expand count t.entries).map (read ∘ Prod.fst) = grouped count read t := by
  unfold grouped
  induction t.entries with
  | nil => rfl
  | cons a xs ih =>
    change (Occurrences.block a (count a) ++ Occurrences.expand count xs).map _ = _
    rw [List.map_append,projected_block,ih,List.flatMap_cons]

theorem drain (t : FTrie V) :
    Reads (pull count read) .all (root t)
      (2 * ZipperPolling.nodes t + (t.entries.map count).sum)
      (grouped count read t) .exhausted (.seek (.leave [])) := by
  have observed := (Occurrences.lift _ count (ZipperPolling.drain t)).projected (read ∘ Prod.fst)
  rw [Occurrences.length,decoded] at observed
  exact observed

/-- The extra inspection is made by the scheduler. The producer's
poll count includes empty buckets and the final exhaustion. -/
theorem finish_iff (t : FTrie V) (fuel : Nat) :
    (∃ n xs final, start (pull count read) .all fuel (root t) =
       result (pull count read) .all n xs .exhausted final) ↔
      2 * ZipperPolling.nodes t + (t.entries.map count).sum < fuel := by
  constructor
  · rintro ⟨_,_,_,out⟩
    obtain ⟨lt,h⟩ := (finishes_iff _).mp out
    rwa [← (h.unique (drain count read t)).1]
  · exact fun lt => ⟨_,_,_,(finishes_iff _).mpr ⟨lt,drain count read t⟩⟩

private theorem live :
    Live (pull count read)
      (fun s => (Occurrences.remaining count ZipperPolling.visible s).map (read ∘ Prod.fst))
      (budget ZipperPolling.visible ZipperPolling.cost 0 ∘ Occurrences.inner) 0 :=
  (Occurrences.live count ZipperPolling.live).projected _

theorem stream (t : FTrie V) (xs : List A) :
    Preserves (offer xs) (port count read t) .stream ↔ xs = grouped count read t := by
  rw [port,offer,stream_iff (Snapshot.live _) (live count read),List.filter_true]
  change xs = (Occurrences.expand count t.entries).map (read ∘ Prod.fst) ↔ _
  rw [decoded]

theorem first (t : FTrie V) (xs : List A) :
    Preserves (offer xs) (port count read t) .first ↔ xs.take 1 = (grouped count read t).take 1 := by
  rw [port,offer,first_iff (Snapshot.live _) (live count read),List.filter_true]
  change xs.take 1 = ((Occurrences.expand count t.entries).map (read ∘ Prod.fst)).take 1 ↔ _
  rw [decoded]

theorem bag (t : FTrie V) (xs : List A) :
    Preserves (offer xs) (port count read t) .bag ↔ xs.Perm (grouped count read t) := by
  rw [port,offer,bag_iff (Snapshot.live _) (live count read),List.filter_true]
  change xs.Perm ((Occurrences.expand count t.entries).map (read ∘ Prod.fst)) ↔ _
  rw [decoded]

theorem distinct (t : FTrie V) (sorted : t.Sorted) :
    (Occurrences.expand count t.entries).Nodup :=
  Occurrences.distinct _ _ (List.Nodup.of_map _ (t.entries_keys_nodup sorted))

/-- The physical lookup test does not quantify over an evaluator or a
complete client. It tests one local count at each potential entry. -/
theorem admit_bag [DecidableEq V] (t : FTrie V) (sorted : t.Sorted)
    (xs : List (Entry V)) :
    Preserves (offer xs) (port count id t) .bag ↔ ∀ q v,
      (if t.lookup q = some v then count (q,v) else 0) = xs.count (q,v) := by
  rw [bag,← offer_bag]
  have nodup := List.Nodup.of_map _ (t.entries_keys_nodup sorted)
  refine (counted_iff nodup count xs).trans ?_
  have mem (q v) : (q,v) ∈ t.entries ↔ t.lookup q = some v :=
    ⟨t.entries_mem_lookup q v sorted,t.lookup_mem_entries q v⟩
  rw [Prod.forall]
  simp only [mem,List.count_eq_countP,Bool.beq_eq_decide_eq]

/-- After a first answer, the caller can resume inside a bucket.
Any split of the budget at that point has exactly this suffix. -/
theorem first_and_rest {t : FTrie V} {x : A} {xs : List A}
    (hit : grouped count read t = x::xs) :
    ∃ k l u, 2 * ZipperPolling.nodes t + (t.entries.map count).sum = k+l ∧
      start (pull count read) .first (k+1) (root t) =
        result (pull count read) .first k [x] .cut u ∧
      start (pull count read) .all (l+1) u =
        result (pull count read) .all l xs .exhausted (.seek (.leave [])) := by
  have reading := drain count read t
  rw [hit] at reading
  obtain ⟨k,l,u,e,c,r⟩ := reading.uncons
  exact ⟨k,l,u,e,c.exact,r.exact⟩

end Mettapedia.GSLT.Compilation.BottomUp.TriePorts
