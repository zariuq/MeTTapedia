module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingIndex
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingSplits
public import Mettapedia.Machines.Cursor.PollingOccurrences

/-!
# Polling product occurrences from a Zippy support trie

Each path has one physical key. Its multiplicity sums the right
residual count over all compatible left occurrences. The counted
cursor emits a separate occurrence per ordinal. The ordinal belongs
to the key, in contrast to the global ordinal required to replay the
source order.

The poll count treats the supplied multiplicity as one lookup. It
does not measure construction of that lookup table or byte decoding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling.Bytes

open Mettapedia.OSLF.PathMap.Trie
open Trie.ZipperPolling (Entry)
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse (Preserves)

abbrev Copy := Entry Unit × Nat

def payload (r : Copy) := path r.1

def multiplicity (xs ys : List Word) (p : Word) : Nat :=
  (xs.map fun x => if Zippy.PathPrefix x p then ys.count (Zippy.dropPrefix x p) else 0).sum

theorem decoded_block (entry : Entry Unit) (n : Nat) :
    (Occurrences.block entry n).map payload = List.replicate n (path entry) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Occurrences.block,List.map_cons,ih,List.replicate_succ]
    rfl

theorem decoded_expansion (count : Word → Nat) (keys : List (Entry Unit)) :
    (Occurrences.expand (count ∘ path) keys).map payload =
      (keys.map path).flatMap (fun x => List.replicate (count x) x) := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons]
    change (Occurrences.block x (count (path x)) ++ Occurrences.expand _ xs).map _ = _
    rw [List.map_append,decoded_block,ih]

variable {t : FTrie Unit} {xs ys : List Word}

/-- Arbitrary physical counts can be checked locally, only on the
keys that the zipper actually visits. Nothing is required at other
keys. In particular a precomputed count index has the same test. -/
theorem counts_iff (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset) (lookup : Word → Nat) :
    ((Occurrences.expand (lookup ∘ path) t.entries).map payload).Perm (products xs ys) ↔
      ∀ p ∈ words t, lookup p = multiplicity xs ys p := by
  rw [decoded_expansion,List.perm_comm,← offer_bag]
  change Preserves (offer (products xs ys))
    (offer ((words t).flatMap fun p => List.replicate (lookup p) p)) .bag ↔ _
  rw [counted_iff (words_nodup t valid)]
  constructor
  · intro test p hit
    have eq := test p
    rw [ite_eq_left hit,products_count] at eq
    exact eq
  · intro ok p
    split
    · rename_i hit
      exact (ok _ hit).trans (products_count xs ys p).symm
    · rename_i miss
      refine (List.count_eq_zero_of_not_mem ?_).symm
      rw [← List.mem_toFinset,products_support,← rep,List.mem_toFinset]
      exact miss

/-- The constructed multiplicities, projected back to bare words,
give the full occurrence bag of the nested loops. -/
theorem counted_words (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset) :
    ((Occurrences.expand (multiplicity xs ys ∘ path) t.entries).map payload).Perm
      (products xs ys) := by
  rw [decoded_expansion]
  exact ((offer_bag ..).mp (counted_product xs ys (words t) (words_nodup t valid) rep)).symm

/-- Concrete depth-first traversal, with terminal state and exact
charge. No assumption of unique factorization or unique input rows. -/
theorem indexed_product_drain (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset) (lookup : Word → Nat)
    (correct : ∀ p ∈ words t, lookup p = multiplicity xs ys p) :
    let count := lookup ∘ path
    let copies := Occurrences.expand count t.entries
    Reads (Occurrences.pull ZipperPolling.pull count) .all
      (.seek (ZipperPolling.start t)) (2 * ZipperPolling.nodes t + xs.length * ys.length)
      copies .exhausted (.seek (.leave [])) ∧
    copies.Nodup ∧ (copies.map payload).Perm (products xs ys) := by
  intro count copies
  have perm := (counts_iff valid rep lookup).mpr correct
  have size : copies.length = xs.length * ys.length := by
    have length : (copies.map payload).length = (products xs ys).length := perm.length_eq
    rwa [List.length_map,products,List.length_map,List.length_product] at length
  refine ⟨?_,Occurrences.distinct count t.entries ((words_nodup t valid).of_map path),perm⟩
  rw [← size]
  exact Occurrences.lift ZipperPolling.pull count (ZipperPolling.drain t)

theorem product_drain (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset) :
    let count := multiplicity xs ys ∘ path
    let copies := Occurrences.expand count t.entries
    Reads (Occurrences.pull ZipperPolling.pull count) .all
      (.seek (ZipperPolling.start t)) (2 * ZipperPolling.nodes t + xs.length * ys.length)
      copies .exhausted (.seek (.leave [])) ∧
    copies.Nodup ∧ (copies.map payload).Perm (products xs ys) :=
  indexed_product_drain valid rep _ (fun _ _ => rfl)

/-- For ordered replay, the global positions stored at each path are
validated against the two source coordinates and the right width.
The ordinals emitted by the counted cursor alone need no such order. -/
theorem positioned_replay (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset)
    (postings : Word → List (Word × Nat)) (keyed : ∀ a, ∀ r ∈ postings a, r.1 = a) :
    (∃ result, Mettapedia.Data.List.PositionedOccurrences.readEnumeration
        ((words t).flatMap postings) = some result ∧
        Preserves (offer (products xs ys)) (offer result) .stream) ↔
      ∀ p ∈ words t, (postings p).Perm
        (((xs.zipIdx ×ˢ ys.zipIdx).map (located ys.length)).filter (fun r => r.1 == p)) :=
  positioned_product_iff xs ys (words t) (words_nodup t valid) rep postings keyed

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling.Bytes
