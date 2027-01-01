module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgePolling

/-!
# Order and ambiguity at the two composed cursor views

With one nonempty key per factor the product cursor visits every
cumulative boundary, in order. With prefix-related keys it switches
factors only at leaves. Two intended decompositions of a byte string
can thus lose their distinction, even with perfectly sorted factors.
Overlay collisions instead denote a single key with local priority.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingControls

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.OSLF.PathMap.Trie.FTrie

abbrev Key := List UInt8

def factor (p : Key) : FTrie Unit := .singleton p ()

def boundaries : List Key → List (Key × Unit)
  | [] => []
  | p :: ps => (p, ()) :: (boundaries ps).map (fun c => (p ++ c.1, c.2))

private theorem singleton_entries (p : Key) : (factor p).entries = [(p, ())] := by
  unfold factor
  induction p with
  | nil => rfl
  | cons b rest ih => simp [FTrie.singleton, entries, entriesChildren, ih]

private theorem graft_singleton (p : Key) (next : ProductCursor.Edges) :
    (ProductCursor.graft next (factor p)).entries =
      (p, ()) :: (entriesChildren next).map (fun c => (p ++ c.1, c.2)) := by
  unfold factor
  induction p with
  | nil => simp [FTrie.singleton, ProductCursor.graft, entries]
  | cons b rest ih =>
    simp [FTrie.singleton, ProductCursor.graft, ProductCursor.graftEdges, entries, entriesChildren,
      ih, List.map_map, Function.comp_def]

private theorem factor_suffix (ps : List Key) (positive : ∀ p ∈ ps, p ≠ []) :
    entriesChildren (ProductCursor.suffix (ps.map factor)) = boundaries ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have nonempty := positive p List.mem_cons_self
    have later := ih fun q h => positive q (List.mem_cons_of_mem _ h)
    cases p with
    | nil => exact (nonempty rfl).elim
    | cons b rest =>
      cases ps with
      | nil =>
        change (factor (b :: rest)).entries = [(b :: rest, ())]
        exact singleton_entries _
      | cons q qs =>
        have step := graft_singleton (b :: rest) (ProductCursor.suffix ((q :: qs).map factor))
        rw [later] at step
        exact step

/-- Each nonempty singleton factor contributes one more reached
boundary. This computes the entire written order, not just membership. -/
theorem singleton_factors (p : Key) (ps : List Key)
    (primary : p ≠ []) (positive : ∀ q ∈ ps, q ≠ []) :
    (BridgeProductCursorState.mk (factor p) (ps.map factor) []).snapshotSubspace.entries =
      boundaries (p :: ps) := by
  cases p with
  | nil => exact (primary rfl).elim
  | cons b rest =>
    exact factor_suffix ((b :: rest) :: ps) (List.forall_mem_cons.mpr ⟨primary, positive⟩)

theorem boundaries_length (ps : List Key) : (boundaries ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [boundaries, ih]

/-- At each factor boundary a value is visited before its continuation. -/
theorem two_factors (p q : Key) (hp : p ≠ []) (hq : q ≠ []) :
    (BridgeProductCursorState.mk (factor p) [factor q] []).snapshotSubspace.entries =
      [(p, ()), (p ++ q, ())] := by
  exact singleton_factors p [q] hp (by simpa)

/-- A primary root with the empty key has no byte descent at which
to stitch the next factor. -/
theorem empty_primary (ps : List (FTrie Unit)) :
    (BridgeProductCursorState.mk (factor []) ps []).snapshotSubspace.entries = [([], ())] := by
  cases ps <;> rfl

/-- An empty tail root cannot replace the completed factor's value. -/
theorem hidden_empty_tail (b : UInt8) :
    let bc := BridgeProductCursorState.mk (.node none [(b, .node none [])]) [factor []] [b]
    bc.pathExists = true ∧ bc.isVal = false ∧ bc.snapshotSubspace.entries = [] := by
  simp [BridgeProductCursorState.pathExists, BridgeProductCursorState.isVal,
    BridgeProductCursorState.focusedCursor, BridgeProductCursorState.rootCursor,
    BridgeProductCursorState.snapshotSubspace, ProductCursor.descendPath,
    ProductCursor.ofFactors, ProductCursor.descendByte, ProductCursor.stitch,
    ProductCursor.atFactorEnd, ProductCursor.pathExists, ProductCursor.isVal,
    ProductCursor.snapshot, ProductCursor.suffix, ProductCursor.edges, factor,
    rootPathExists, rootIsVal, subtreeAt, FTrie.singleton, entries, entriesChildren]

def first : FTrie Unit := .node none [(1, .node (some ()) [(2, .node (some ()) [])])]
def second : FTrie Unit := .node none [(2, factor [3]), (3, factor [])]

theorem sorted_example : first.Sorted ∧ second.Sorted := by
  simp [first, second, factor, FTrie.singleton, Sorted, childrenSorted]

/-- The two cuts of 1,2,3 are both factorizations. The cursor cannot
cross to the second factor at the internal value 1. -/
theorem split_ambiguity :
    let bc := BridgeProductCursorState.mk first [second] []
    first.lookup [1] = some () ∧ second.lookup [2, 3] = some () ∧
    first.lookup [1, 2] = some () ∧ second.lookup [3] = some () ∧
    bc.snapshotSubspace.entries =
      [([1], ()), ([1, 2], ()), ([1, 2, 2, 3], ()), ([1, 2, 3], ())] ∧
    bc.snapshotSubspace.lookup [1, 3] = none := by
  decide +kernel

/-- Overlap at byte 3 yields one value in its merged position. -/
theorem overlay_occurrences :
    let base : FTrie Unit := .node none [(2, factor []), (3, factor [])]
    let localTrie : FTrie Unit := .node none [(1, factor []), (3, factor [])]
    (BridgeOverlayCursorState.mk base localTrie []).snapshotSubspace.entries =
      [([1], ()), ([2], ()), ([3], ())] := by
  simp [BridgeOverlayCursorState.snapshotSubspace, BridgeOverlayCursorState.focusedOverlay,
    BridgeOverlayCursorState.rootOverlay, OverlayTrie.descendPath, OverlayTrie.virtualTrie,
    factor, FTrie.singleton, FTrie.join, joinChildren, entries, entriesChildren]

/-- An unordered overlay can hide a key from lookup in the merged
view. Its two byte-1 children no longer merge. -/
theorem unordered_overlay :
    let base := factor [1, 4]
    let localTrie : FTrie Unit := .node none [(2, factor []), (1, factor [3])]
    let bc := BridgeOverlayCursorState.mk base localTrie []
    bc.rootOverlay.lookup [1, 3] = some () ∧ bc.snapshotSubspace.lookup [1, 3] = none := by
  simp [BridgeOverlayCursorState.snapshotSubspace, BridgeOverlayCursorState.focusedOverlay,
    BridgeOverlayCursorState.rootOverlay, OverlayTrie.descendPath, OverlayTrie.virtualTrie,
    OverlayTrie.lookup, factor, FTrie.singleton, FTrie.join, joinChildren, lookup, lookupChild]

end Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingControls
