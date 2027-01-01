module

public import Mettapedia.GSLT.Compilation.BottomUp.TriePorts
public import Mettapedia.GSLT.Compilation.BottomUp.PortMatching
public import Mettapedia.Machines.Cursor.PollingProductBounds
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingCounted

/-!
# Choosing between nested traversal, distinct keys and counted keys

Two tries can be read directly as ordered pairs of occurrences. At
the boundary we concatenate their paths. This still observes every
possible split and the order of the splits. The left input need not be
prefix-free. The right root is a frozen value.

An index may instead hold the set product. That index can supply all
bags directly precisely in the absence of collisions, with the usual
exception for an empty factor. A counted index also handles collisions.
For streams, sorting and grouping must agree with the pair order.
The different admission conditions apply to *the actual two providers*.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ProductPorts

open AnswerSearch AnswerSearch.PortUse Cursor
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.OSLF.PathMap.Trie
open ZipperPolling (Entry nodes)
open Mettapedia.OSLF.PathMap.PathAlgebra
open ZippyPolling
open Bytes

abbrev Pair := Entry Unit × Entry Unit
abbrev State := Product.State (ZipperPolling.State Unit) (ZipperPolling.State Unit) (Entry Unit)

variable (l r : FTrie Unit)

def combine (ab : Pair) : Entry Unit := item (path ab.1 * path ab.2)

def pull : Pull State (Entry Unit) :=
  project combine (Product.pull ZipperPolling.pull ZipperPolling.pull (ZipperPolling.start r))

def root : State := .outer (ZipperPolling.start l)

def direct : Search (Entry Unit) := answers (pull r) (root l)

def pairs := products (words l) (words r)

def polls := 2 * nodes l + l.entries.length * (2 * nodes r)

theorem flatten :
    (l.entries ×ˢ r.entries).map combine = (pairs l r).map item := by
  unfold pairs products words
  induction l.entries with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.product_cons,List.map_append,List.map_map,List.map_cons] at ih ⊢
    rw [ih]
    simp only [Function.comp_def,combine]

theorem drain :
    Reads (pull r) .all (root l) (polls l r) ((pairs l r).map item)
      .exhausted (.outer (.leave [])) := by
  rw [← flatten]
  exact (Product.drain (ZipperPolling.drain l) (ZipperPolling.drain r)).projected combine

theorem first {x y : Entry Unit} {s t : ZipperPolling.State Unit} {i j : Nat}
    (a : Reads ZipperPolling.pull .first (ZipperPolling.start l) i [x] .cut s)
    (b : Reads ZipperPolling.pull .first (ZipperPolling.start r) j [y] .cut t) :
    Reads (pull r) .first (root l) (i+j) [combine (x,y)] .cut (.inner s x t) :=
  (Product.first a b).projected combine

/-- The order on the left is the order of the factors' snapshots,
not the lexicographic order of the resulting byte words. -/
theorem baseline (d : Need) :
    Preserves (offer ((pairs l r).map item)) (direct l r) d ∧
    Preserves (direct l r) (offer ((pairs l r).map item)) d := by
  have law := (Product.live (ZipperPolling.start r)
    (ZipperPolling.live (V := Unit)) ZipperPolling.live).projected combine
  rw [← flatten]
  constructor <;> apply of_stream _ d
  · apply refines (Snapshot.sound _) law
    rw [List.filter_true]
    rfl
  · apply refines law.toSound (Snapshot.live _)
    rw [List.filter_true]
    rfl

variable {l r : FTrie Unit} {index : FTrie Unit}

/-- The order result lets a selector compare a candidate with the
simple specification even when it has a very different private state. -/
theorem compare (target : Search (Entry Unit)) (d : Need) :
    Preserves (direct l r) target d ↔
      Preserves (offer ((pairs l r).map item)) target d :=
  ⟨Matches.preserve_trans (baseline l r d).1,Matches.preserve_trans (baseline l r d).2⟩

theorem keys_bag (valid : index.Sorted)
    (rep : (words index).toFinset = Zippy.product (words l).toFinset (words r).toFinset) :
    Preserves (direct l r) (visit index) .bag ↔
      words l = [] ∨ words r = [] ∨
        ((words l).Nodup ∧ (words r).Nodup ∧ UniqueSplit (words l).toFinset (words r).toFinset) := by
  rw [compare]
  exact product_admission valid rep

theorem keys_stream (valid : index.Sorted)
    (rep : (words index).toFinset = Zippy.product (words l).toFinset (words r).toFinset) :
    Preserves (direct l r) (visit index) .stream ↔
      (pairs l r).Pairwise (fun a b => a.toList < b.toList) := by
  rw [compare]
  exact stream_iff_sorted valid (rep.trans (products_support ..).symm)

theorem keys_first (valid : index.Sorted)
    (rep : (words index).toFinset = Zippy.product (words l).toFinset (words r).toFinset)
    {w : Word} {ws : List Word} (order : pairs l r = w :: ws) :
    Preserves (direct l r) (visit index) .first ↔
      ∀ p ∈ ws, p = w ∨ w.toList < p.toList := by
  rw [compare,order]
  have support : (words index).toFinset = (pairs l r).toFinset :=
    rep.trans (products_support ..).symm
  rw [order] at support
  exact first_iff_least valid w support

/-- The counted-key implementation discharges the bag obligation
exactly when the stored counts reflect the admissible splits. -/
theorem counted_bag (valid : index.Sorted)
    (rep : (words index).toFinset = Zippy.product (words l).toFinset (words r).toFinset)
    (count : Word → Nat) :
    Preserves (direct l r) (TriePorts.port (count ∘ path) id index) .bag ↔
      ∀ w ∈ words index, count w = multiplicity (words l) (words r) w := by
  rw [compare,TriePorts.bag,← TriePorts.decoded,
    List.perm_comm,← counts_iff valid rep]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have eq := h.map path
    rw [List.map_map,List.map_map,show path ∘ item = id from funext path_item,List.map_id] at eq
    exact eq
  · have eq := h.map item
    rw [List.map_map,show item ∘ payload = id ∘ Prod.fst from funext fun x => item_path x.1] at eq
    exact eq

end Mettapedia.GSLT.Compilation.BottomUp.ProductPorts
