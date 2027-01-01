module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingPrefix
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingProduct
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingTrie
public import Mettapedia.OSLF.PathMap.Trie.ZipperPolling

/-!
# Zippy operations on a finite trie and its polling zipper

The target throughout is the one-step depth-first cursor over actual
trie nodes. There is no materialized enumeration in the poll function.
An extensional path set suffices to determine the stream of a sorted
unit trie. It does not determine the original producer order.

Restriction preserves even a payload-bearing trie traversal, skipping
whole subtrees while keeping the order of the surviving entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

open Mettapedia.GSLT.Compilation
open AnswerSearch AnswerSearch.PortUse
open BottomUp.Cursor
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.OSLF.PathMap.Trie
open Trie.ZipperPolling (Entry)

variable {V : Type}

/-- The implementation port starts at the root and pulls incrementally. -/
def visit (t : FTrie V) : Search (Entry V) :=
  answers ZipperPolling.pull (ZipperPolling.start t)

theorem restrict_stream (source selector : FTrie V)
    (left : source.Sorted) (right : selector.Sorted) (d : Need) :
    Preserves (answers (Snapshot.scan (fun r : Entry V => selector.hasValuedPrefix r.1))
        source.entries) (visit (source.restrict selector)) d := by
  apply of_stream _ d
  apply refines (Snapshot.sound _) ZipperPolling.live
  exact (FTrie.entries_restrict _ _ left right).symm

namespace Bytes

abbrev Word := FreeMonoid UInt8

def item (p : Word) : Entry Unit := (p.toList,())
def path (r : Entry Unit) : Word := FreeMonoid.ofList r.1

theorem item_path (r : Entry Unit) : item (path r) = r := rfl
theorem path_item (p : Word) : path (item p) = p := rfl

theorem item_injective : Function.Injective item := Function.LeftInverse.injective path_item
theorem path_injective : Function.Injective path := Function.LeftInverse.injective item_path

def words (t : FTrie Unit) : List Word := t.entries.map path

theorem recover (t : FTrie Unit) : (words t).map item = t.entries := by
  rw [words,List.map_map]
  exact (List.map_congr_left (g := id) (fun x _ => item_path x)).trans (List.map_id _)

theorem words_sorted (t : FTrie Unit) (valid : t.Sorted) :
    (words t).Pairwise (fun a b => a.toList < b.toList) :=
  List.pairwise_map.mpr (t.entries_increasing valid)

theorem words_nodup (t : FTrie Unit) (valid : t.Sorted) : (words t).Nodup :=
  (words_sorted t valid).imp (S := Ne) fun {_ _} h => by
    rintro rfl
    exact paths_asymm h h

theorem member (t : FTrie Unit) (valid : t.Sorted) (p : Word) :
    p ∈ words t ↔ t.lookup p.toList = some () := by
  constructor
  · intro h
    obtain ⟨⟨k,⟨⟩⟩,inside,rfl⟩ := List.mem_map.mp h
    exact t.entries_mem_lookup _ _ valid inside
  · intro found
    exact List.mem_map.mpr ⟨item p,t.lookup_mem_entries _ _ found,rfl⟩

theorem admits (selector : FTrie Unit) (valid : selector.Sorted) (p : Word) :
    Zippy.Allows (words selector).toFinset p ↔ selector.hasValuedPrefix p.toList = true := by
  have same : (words selector).toFinset.image FreeMonoid.toList = selector.pathSupport := by
    ext x
    simp [FTrie.pathSupport,FTrie.pathList,words,path]
  rw [Zippy.allows_iff_bytes,same]
  exact selector.allows_pathSupport_iff_hasValuedPrefix _ valid

theorem words_restrict (source selector : FTrie Unit)
    (left : source.Sorted) (right : selector.Sorted) :
    words (source.restrict selector) = select (words selector).toFinset (words source) := by
  rw [words,FTrie.entries_restrict _ _ left right]
  change _ = (source.entries.map path).filter
    (fun p => decide (Zippy.Allows (words selector).toFinset p))
  induction source.entries with
  | nil => rfl
  | cons r rs ih =>
    have test : decide (Zippy.Allows (words selector).toFinset (path r)) =
        selector.hasValuedPrefix r.1 := Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_iff]
      exact admits selector right (path r))
    simp only [List.map_cons,List.filter_cons,test]
    split <;> simp [ih]

theorem restrict_language (source selector : FTrie Unit)
    (left : source.Sorted) (right : selector.Sorted) :
    (words (source.restrict selector)).toFinset =
      Zippy.restrict (words source).toFinset (words selector).toFinset := by
  rw [words_restrict _ _ left right,select_support]

/-- Any sorted realization of a set expression has the same observable
stream as every other sorted realization of that expression. -/
theorem equal_language {t u : FTrie Unit} (a : t.Sorted) (b : u.Sorted)
    (same : (words t).toFinset = (words u).toFinset) (d : Need) :
    Preserves (visit t) (visit u) d := by
  have perm : (words t).Perm (words u) :=
    (List.perm_ext_iff_of_nodup (words_nodup t a) (words_nodup u b)).mpr fun x => by
      rw [← List.mem_toFinset,← List.mem_toFinset,same]
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (paths_asymm h g).elim)
    (words_sorted t a) (words_sorted u b) perm
  apply of_stream _ d
  apply refines ZipperPolling.sound ZipperPolling.live
  rw [ZipperPolling.start_visible,ZipperPolling.start_visible,← recover t,eq,recover]

variable {xs : List Word} {t : FTrie Unit}

/-- Arbitrary sorted support implementation, including a virtual
operation whose semantics was proved by algebraic simplification. -/
theorem bag_iff_distinct (valid : t.Sorted) (rep : (words t).toFinset = xs.toFinset) :
    Preserves (offer (xs.map item)) (visit t) .bag ↔ xs.Nodup := by
  rw [offer,visit,bag_iff (Snapshot.live _) ZipperPolling.live,ZipperPolling.start_visible,
    List.filter_true,← recover]
  have h := (offer_bag xs (words t)).symm.trans (bag_of_support (words_nodup t valid) rep)
  constructor
  · intro perm
    exact (List.nodup_map_iff item_injective).mp
      (perm.symm.nodup ((words_nodup t valid).map item_injective))
  · exact fun unique => (h.mpr unique).map item

/-- A raw stream can use the one-visit-per-word traversal exactly
when it was already strictly ordered by the serialized paths. -/
theorem stream_iff_sorted (valid : t.Sorted) (rep : (words t).toFinset = xs.toFinset) :
    Preserves (offer (xs.map item)) (visit t) .stream ↔
      xs.Pairwise (fun a b => a.toList < b.toList) := by
  rw [offer,visit,stream_iff (Snapshot.live _) ZipperPolling.live,ZipperPolling.start_visible,
    List.filter_true,← recover]
  constructor
  · intro eq
    have same := List.map_injective_iff.mpr item_injective eq
    exact same ▸ words_sorted t valid
  · intro ordered
    have unique : xs.Nodup := ordered.imp (S := Ne) fun {_ _} h => by
      rintro rfl
      exact paths_asymm h h
    have perm := ((offer_bag xs (words t)).symm.trans
      (bag_of_support (words_nodup t valid) rep)).mpr unique
    rw [List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (paths_asymm h g).elim)
      ordered (words_sorted t valid) perm]

/-- A first-only question needs only the initial source word to
be a least path. Later duplicates make no difference. -/
theorem first_iff_least (valid : t.Sorted) (x : Word)
    (rep : (words t).toFinset = (x::xs).toFinset) :
    Preserves (offer ((x::xs).map item)) (visit t) .first ↔
      ∀ p ∈ xs, p = x ∨ x.toList < p.toList := by
  rw [offer,visit,first_iff (Snapshot.live _) ZipperPolling.live,ZipperPolling.start_visible,
    List.filter_true,← recover]
  have present (p : Word) : p ∈ words t ↔ p = x ∨ p ∈ xs := by
    rw [← List.mem_toFinset,rep,List.mem_toFinset,List.mem_cons]
  have sorted := words_sorted t valid
  cases h : words t with
  | nil => exact ((List.not_mem_nil ((h ▸ (present x).mpr (.inl rfl)) : x ∈ []))).elim
  | cons a rest =>
    rw [h] at sorted
    have before := (List.pairwise_cons.mp sorted).1
    change [item x] = [item a] ↔ _
    rw [List.singleton_inj,item_injective.eq_iff]
    constructor
    · rintro rfl p hp
      have mem := (present p).mpr (.inr hp)
      rw [h,List.mem_cons] at mem
      exact mem.imp_right (before p)
    · intro minimal
      have xmem := (present x).mpr (.inl rfl)
      rw [h,List.mem_cons] at xmem
      rcases xmem with same|later
      · exact same
      have amem := (present a).mp (by rw [h]; simp)
      rcases amem with same|inSource
      · exact same.symm
      rcases minimal a inSource with same|lt
      · exact same.symm
      · exact (paths_asymm lt (before x later)).elim

/-- The concrete trie constructor is one such support implementation. -/
def table (xs : List Word) := FTrie.fromPathList (xs.map FreeMonoid.toList)

theorem table_sorted (xs : List Word) : (table xs).Sorted := FTrie.fromPathList_sorted _

theorem table_support (xs : List Word) : (words (table xs)).toFinset = xs.toFinset := by
  ext p
  rw [List.mem_toFinset,member _ (table_sorted _),table,FTrie.fromPathList_exact,
    List.mem_toFinset]
  exact List.mem_map_of_injective FreeMonoid.toListEquiv.injective

theorem product_admission {xs ys : List Word} (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset) :
    Preserves (offer ((products xs ys).map item)) (visit t) .bag ↔
      xs = [] ∨ ys = [] ∨ (xs.Nodup ∧ ys.Nodup ∧ UniqueSplit xs.toFinset ys.toFinset) := by
  rw [bag_iff_distinct valid (rep.trans (products_support xs ys).symm),products_nodup_iff]

/-- In a prefix-free left factor, comparison of distinct left words
is decided before either right word starts. The sorted nested loops
then already have the exact depth-first order. -/
theorem product_sorted {xs ys : List Word}
    (left : xs.Pairwise (fun a b => a.toList < b.toList))
    (right : ys.Pairwise (fun a b => a.toList < b.toList))
    (free : ∀ a ∈ xs, ∀ b ∈ xs, Zippy.PathPrefix a b → a = b) :
    (products xs ys).Pairwise (fun a b => a.toList < b.toList) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have step : products (x::xs) ys = ys.map (x * ·) ++ products xs ys := by
      simp [products,List.map_map,Function.comp]
    rw [step,List.pairwise_append]
    obtain ⟨less,ordered⟩ := List.pairwise_cons.mp left
    refine ⟨List.pairwise_map.mpr ?_,ih ordered (fun a ha b hb =>
      free a (.tail _ ha) b (.tail _ hb)),?_⟩
    · exact right.imp fun {_ _} h => List.append_left_lt h
    · intro _ earlier _ later
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp earlier
      obtain ⟨⟨a,b⟩,hit,rfl⟩ := List.mem_map.mp later
      have member := (List.mem_product.mp hit).1
      refine List.append_lt_append_of_lt_of_not_prefix (less a member) ?_
      intro comparable
      have same := free x (.head _) a (.tail _ member) comparable
      subst a
      exact paths_asymm (less _ member) (less _ member)

theorem product_stream {xs ys : List Word} (valid : t.Sorted)
    (rep : (words t).toFinset = Zippy.product xs.toFinset ys.toFinset)
    (left : xs.Pairwise (fun a b => a.toList < b.toList))
    (right : ys.Pairwise (fun a b => a.toList < b.toList))
    (free : ∀ a ∈ xs, ∀ b ∈ xs, Zippy.PathPrefix a b → a = b) (d : Need) :
    Preserves (offer ((products xs ys).map item)) (visit t) d :=
  of_stream ((stream_iff_sorted valid (rep.trans (products_support xs ys).symm)).mpr
    (product_sorted left right free)) d

end Bytes
end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
