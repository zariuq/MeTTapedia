module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeCursorInterfaceRefinement

/-!
# A finite trie view of the MORK product cursor

The cursor enters a new factor at a leaf reached by a byte descent.
At the boundary the completed leaf supplies the value and the next
factor supplies the children. An internal value is still visible,
and an empty path at the next root does not supply a second value.

Work from the last factor towards the first. Its continuation is one
shared child spine, attached beneath every reached leaf. There is no
enumeration of key tuples or conversion to an entry list. The equations
below relate every byte move, even through valueless leaves, to the
existing cursor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.OSLF.PathMap.Trie.FTrie

namespace ProductCursor

abbrev Edges := List (UInt8 × FTrie Unit)

def edges : FTrie Unit → Edges
  | .empty => []
  | .node _ cs => cs

mutual

/-- Install one shared suffix after a byte has been consumed. -/
def graft (next : Edges) : FTrie Unit → FTrie Unit
  | .empty => .empty
  | .node v [] => .node v next
  | .node v (c :: cs) => .node v (graftEdges next (c :: cs))

def graftEdges (next : Edges) : Edges → Edges
  | [] => []
  | (key, child) :: cs => (key, graft next child) :: graftEdges next cs

end

/-- A terminal factor is reused unchanged. A factor with successors
shares their entire continuation across its leaves. -/
def suffix : List (FTrie Unit) → Edges
  | [] => []
  | [t] => edges t
  | t :: u :: us => graftEdges (suffix (u :: us)) (edges t)

private def below : List (FTrie Unit) → FTrie Unit → FTrie Unit
  | [], t => t
  | u :: us, t => graft (suffix (u :: us)) t

private theorem suffix_cons (t : FTrie Unit) (rest : List (FTrie Unit)) :
    suffix (t :: rest) = (edges t).map (fun c => (c.1, below rest c.2)) := by
  cases rest with
  | nil => simp [suffix, below]
  | cons u us =>
    rw [suffix]
    induction edges t with
    | nil => rfl
    | cons c cs ih => rw [graftEdges, ih]; rfl

/-- Freeze the current focus. Only a completed factor contributes its
root value at a boundary. Its children have already been replaced. -/
def snapshot (pc : ProductCursor) : FTrie Unit :=
  match pc.completed?, pc.active with
  | none, .empty => .empty
  | none, .node v _ => .node v (suffix (pc.active :: pc.rest))
  | some done, _ => .node done.rootVal? (suffix (pc.active :: pc.rest))

theorem snapshot_root (pc : ProductCursor) :
    rootIsVal (snapshot pc) = pc.isVal := by
  obtain ⟨done, active, rest⟩ := pc
  cases done <;> cases active <;> rfl

/-- Child order is literally the active factor's order, even when key
uniqueness has not been established. -/
theorem snapshot_keys (pc : ProductCursor) :
    (edges (snapshot pc)).map Prod.fst = (edges pc.active).map Prod.fst := by
  obtain ⟨done, active, rest⟩ := pc
  cases done <;> cases active <;> simp [snapshot, suffix_cons, edges, List.map_map,
    Function.comp_def]

theorem snapshot_childCount (pc : ProductCursor) :
    (snapshot pc).childCount = pc.childCount := by
  obtain ⟨done, active, rest⟩ := pc
  cases done <;> cases active <;> simp [snapshot, suffix_cons, edges, ProductCursor.childCount]

private theorem below_eq (t : FTrie Unit) (rest : List (FTrie Unit)) :
    below rest t = snapshot (ProductCursor.stitch ⟨none, t, rest⟩) := by
  cases rest with
  | nil => cases t <;> rfl
  | cons u us =>
    cases t with
    | empty => rfl
    | node v cs =>
      cases cs with
      | nil => rfl
      | cons c cs => rfl

private theorem byte_map (v : Option Unit) (children : Edges) (rest : List (FTrie Unit))
    (key : UInt8) :
    (FTrie.node v (children.map (fun c => (c.1, below rest c.2)))).subtreeAt [key] =
      below rest ((FTrie.node none children).subtreeAt [key]) := by
  induction children with
  | nil => cases rest <;> rfl
  | cons c cs ih =>
    obtain ⟨k, child⟩ := c
    by_cases same : k = key
    · simp [subtreeAt, List.find?, same, subtreeAt_nil]
    · have diff : (k == key) = false := by simpa using same
      simpa only [subtreeAt, List.map_cons, List.find?, diff] using ih

theorem snapshot_byte (pc : ProductCursor) (key : UInt8) :
    (snapshot pc).subtreeAt [key] = snapshot (pc.descendByte key) := by
  unfold ProductCursor.descendByte
  rw [← below_eq]
  obtain ⟨done, active, rest⟩ := pc
  cases done <;> cases active <;> simp only [snapshot, suffix_cons, edges]
  · cases rest <;> rfl
  · exact byte_map _ _ _ _
  · cases rest <;> rfl
  · exact byte_map _ _ _ _

/-- A single frozen root suffices for arbitrary seeks and forks. -/
theorem snapshot_descendPath (pc : ProductCursor) (p : List UInt8) :
    (snapshot pc).subtreeAt p = snapshot (descendPath pc p) := by
  induction p generalizing pc with
  | nil => exact subtreeAt_nil _
  | cons b rest ih =>
    rw [show b :: rest = [b] ++ rest from rfl, ← FTrie.subtreeAt_append, snapshot_byte]
    exact ih _

theorem snapshot_lookup_isSome (pc : ProductCursor) (p : List UInt8) :
    ((snapshot pc).lookup p).isSome = (descendPath pc p).isVal := by
  rw [← FTrie.rootVal?_subtreeAt_eq_lookup, snapshot_descendPath]
  exact snapshot_root _

/-- A completed focus of a reachable cursor was a node, possibly
without a value. An arbitrary hand-built cursor need not satisfy this. -/
def LiveBoundary (pc : ProductCursor) : Prop :=
  ∀ t, pc.completed? = some t → rootPathExists t = true

theorem snapshot_path (pc : ProductCursor) (live : LiveBoundary pc) :
    rootPathExists (snapshot pc) = pc.pathExists := by
  obtain ⟨done, active, rest⟩ := pc
  cases done with
  | none => cases active <;> rfl
  | some t => exact (live t rfl).symm

theorem live_byte (pc : ProductCursor) (key : UInt8) :
    LiveBoundary (pc.descendByte key) := by
  obtain ⟨done, active, rest⟩ := pc
  cases rest with
  | nil => simp [LiveBoundary, ProductCursor.descendByte, ProductCursor.stitch]
  | cons u us =>
    simp only [ProductCursor.descendByte, ProductCursor.stitch]
    split
    · rename_i h
      intro t ht
      cases ht
      exact (Bool.and_eq_true _ _ |>.mp h).2
    · simp [LiveBoundary]

theorem live_descendPath (pc : ProductCursor) (p : List UInt8) (live : LiveBoundary pc) :
    LiveBoundary (descendPath pc p) := by
  induction p generalizing pc with
  | nil => exact live
  | cons b rest ih => exact ih _ (live_byte pc b)

private def Ordered (cs : Edges) : Prop :=
  List.Pairwise (fun a b : UInt8 × FTrie Unit => a.1 < b.1) cs ∧ childrenSorted cs

private theorem ordered_nil : Ordered [] := ⟨.nil, trivial⟩

private theorem edges_ordered (t : FTrie Unit) (h : t.Sorted) : Ordered (edges t) := by
  cases t with
  | empty => exact ordered_nil
  | node => exact h

private theorem graftEdges_map (next cs : Edges) :
    graftEdges next cs = cs.map (fun entry => (entry.1, graft next entry.2)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [graftEdges, ih]; rfl

mutual

private theorem graft_sorted (next : Edges) (ready : Ordered next) (t : FTrie Unit)
    (ht : t.Sorted) : (graft next t).Sorted := by
  cases t with
  | empty => exact ht
  | node v cs =>
    cases cs with
    | nil => exact ready
    | cons c cs =>
      constructor
      · rw [graftEdges_map, List.pairwise_map]
        exact ht.1
      · exact graftEdges_sorted next ready _ ht.2

private theorem graftEdges_sorted (next : Edges) (ready : Ordered next) (cs : Edges)
    (ht : childrenSorted cs) : childrenSorted (graftEdges next cs) := by
  cases cs with
  | nil => exact ht
  | cons c cs =>
    obtain ⟨key, child⟩ := c
    exact ⟨graft_sorted next ready child ht.1, graftEdges_sorted next ready cs ht.2⟩

end

private theorem suffix_ordered (ts : List (FTrie Unit)) (valid : ∀ t ∈ ts, t.Sorted) :
    Ordered (suffix ts) := by
  induction ts with
  | nil => exact ordered_nil
  | cons t ts ih =>
    have root := edges_ordered t (valid t List.mem_cons_self)
    have tail := ih (fun u hu => valid u (List.mem_cons_of_mem _ hu))
    cases ts with
    | nil => exact root
    | cons u us =>
      rw [suffix]
      constructor
      · rw [graftEdges_map, List.pairwise_map]
        exact root.1
      · exact graftEdges_sorted _ tail _ root.2

theorem snapshot_sorted (pc : ProductCursor) (active : pc.active.Sorted)
    (rest : ∀ t ∈ pc.rest, t.Sorted) : (snapshot pc).Sorted := by
  have sorted := suffix_ordered (pc.active :: pc.rest) (List.forall_mem_cons.mpr ⟨active, rest⟩)
  obtain ⟨done, activeTrie, others⟩ := pc
  cases done with
  | some => exact sorted
  | none =>
    cases activeTrie with
    | empty => exact active
    | node => exact sorted

theorem descendPath_append (pc : ProductCursor) (p q : List UInt8) :
    descendPath pc (p ++ q) = descendPath (descendPath pc p) q := by
  induction p generalizing pc with
  | nil => rfl
  | cons b _ ih => exact ih (pc.descendByte b)

end ProductCursor

namespace BridgeProductCursorState

/-- A value-preserving snapshot relative to the current bridge position. -/
def snapshotSubspace (bc : BridgeProductCursorState) : FTrie Unit :=
  ProductCursor.snapshot bc.focusedCursor

theorem snapshotSubspace_eq_subtree (bc : BridgeProductCursorState) :
    bc.snapshotSubspace = (ProductCursor.snapshot bc.rootCursor).subtreeAt bc.path :=
  (ProductCursor.snapshot_descendPath _ _).symm

theorem snapshotSubspace_sorted (bc : BridgeProductCursorState)
    (primary : bc.primary.Sorted) (rest : ∀ t ∈ bc.rest, t.Sorted) :
    bc.snapshotSubspace.Sorted := by
  rw [snapshotSubspace_eq_subtree]
  exact FTrie.subtreeAt_sorted _ _ (ProductCursor.snapshot_sorted bc.rootCursor primary rest)

theorem snapshotSubspace_lookup_isSome (bc : BridgeProductCursorState) (q : List UInt8) :
    (bc.snapshotSubspace.lookup q).isSome =
      (ProductCursor.descendPath bc.focusedCursor q).isVal :=
  ProductCursor.snapshot_lookup_isSome _ _

theorem snapshotSubspace_lookup_absolute (bc : BridgeProductCursorState) (q : List UInt8) :
    (bc.snapshotSubspace.lookup q).isSome =
      (ProductCursor.descendPath bc.rootCursor (bc.path ++ q)).isVal := by
  rw [snapshotSubspace_lookup_isSome, ProductCursor.descendPath_append]
  rfl

theorem snapshotSubspace_pathExists (bc : BridgeProductCursorState) :
    rootPathExists bc.snapshotSubspace = bc.pathExists := by
  apply ProductCursor.snapshot_path
  exact ProductCursor.live_descendPath bc.rootCursor bc.path
    (by simp [rootCursor, ProductCursor.LiveBoundary, ProductCursor.ofFactors])

theorem snapshotSubspace_isVal (bc : BridgeProductCursorState) :
    rootIsVal bc.snapshotSubspace = bc.isVal := ProductCursor.snapshot_root _

theorem snapshotSubspace_childCount (bc : BridgeProductCursorState) :
    bc.snapshotSubspace.childCount = bc.childCount := ProductCursor.snapshot_childCount _

end BridgeProductCursorState

end Mettapedia.Languages.ProcessCalculi.MORK
