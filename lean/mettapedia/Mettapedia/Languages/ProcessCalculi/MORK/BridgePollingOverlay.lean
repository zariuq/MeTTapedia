module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeCursorInterfaceRefinement

/-!
# Overlay bridge snapshots

A frozen overlay is the existing left-biased merge at the current
focus. Both inputs must be ordered for a merge to implement lookup.
Each byte key occurs at its merged position, with the local value
taking priority at shared addresses. Structural nodes without values
remain relevant to navigation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeOverlayCursorState

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.OSLF.PathMap.Trie.FTrie
open Mettapedia.OSLF.PathMap.OverlayZipperRefinement

/-- Descend before merging. Unvisited regions of the two frozen
sources need not be merged to poll a subspace. -/
def snapshotSubspace (bc : BridgeOverlayCursorState) : FTrie Unit :=
  bc.focusedOverlay.virtualTrie

theorem focused_sorted (bc : BridgeOverlayCursorState)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    bc.focusedOverlay.base.Sorted ∧ bc.focusedOverlay.local_.Sorted := by
  rw [focusedOverlay_eq_subtreeOverlay bc.base bc.overlay bc.path]
  exact ⟨subtreeAt_sorted _ _ base, subtreeAt_sorted _ _ overlay⟩

theorem snapshotSubspace_sorted (bc : BridgeOverlayCursorState)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    bc.snapshotSubspace.Sorted := by
  obtain ⟨hb, hl⟩ := focused_sorted bc base overlay
  exact bc.focusedOverlay.virtualTrie_sorted hl hb

theorem snapshotSubspace_lookup (bc : BridgeOverlayCursorState) (q : List UInt8)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    bc.snapshotSubspace.lookup q = bc.rootOverlay.lookup (bc.path ++ q) := by
  obtain ⟨hb, hl⟩ := focused_sorted bc base overlay
  rw [snapshotSubspace, ← bc.focusedOverlay.lookup_eq_virtualTrie_lookup q hl hb]
  exact overlay_descendPath_lookup _ _ _

theorem snapshotSubspace_lookup_isSome (bc : BridgeOverlayCursorState) (q : List UInt8)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    (bc.snapshotSubspace.lookup q).isSome =
      overlay_is_val (bc.focusedOverlay.descendPath q) := by
  obtain ⟨hb, hl⟩ := focused_sorted bc base overlay
  rw [snapshotSubspace, ← bc.focusedOverlay.lookup_eq_virtualTrie_lookup q hl hb,
    overlay_is_val_after_descent]
  rfl

theorem snapshotSubspace_lookup_iff (bc : BridgeOverlayCursorState) (q : List UInt8)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    (bc.snapshotSubspace.lookup q).isSome = true ↔
      (bc.overlay.lookup (bc.path ++ q)).isSome = true ∨
      (bc.base.lookup (bc.path ++ q)).isSome = true := by
  rw [snapshotSubspace_lookup bc q base overlay]
  exact overlay_lookup_exists_or bc.rootOverlay _

theorem snapshotSubspace_isVal (bc : BridgeOverlayCursorState) :
    rootIsVal bc.snapshotSubspace = bc.isVal := by
  change rootIsVal bc.focusedOverlay.virtualTrie = overlay_is_val bc.focusedOverlay
  generalize bc.focusedOverlay = ot
  obtain ⟨bt, lt⟩ := ot
  cases bt <;> cases lt <;> simp [rootIsVal, OverlayTrie.virtualTrie, FTrie.join,
    overlay_is_val, overlay_lookup_exists, OverlayTrie.lookup, FTrie.lookup]

theorem snapshotSubspace_pathExists (bc : BridgeOverlayCursorState) :
    rootPathExists bc.snapshotSubspace = bc.pathExists := by
  change rootPathExists bc.focusedOverlay.virtualTrie = overlay_path_exists bc.focusedOverlay []
  generalize bc.focusedOverlay = ot
  obtain ⟨bt, lt⟩ := ot
  cases bt <;> cases lt <;> simp [rootPathExists, OverlayTrie.virtualTrie, FTrie.join,
    overlay_path_exists, trie_root_path_exists, subtreeAt_nil]

theorem snapshotSubspace_childCount (bc : BridgeOverlayCursorState) :
    bc.snapshotSubspace.childCount = bc.childCount := by
  simp only [childCount, overlay_child_count, OverlayTrie.childCountAt, subtreeAt_nil, snapshotSubspace]

theorem snapshotSubspace_descendUntilTarget (bc : BridgeOverlayCursorState) :
    bc.path ++ bc.snapshotSubspace.descendUntilSuffix = bc.descendUntilTarget := by
  simp only [descendUntilTarget, overlay_descend_until_target, OverlayTrie.descendUntilPath,
    FTrie.descendUntilPath, List.nil_append, subtreeAt_nil, snapshotSubspace]

/-! ## Preservation of the actual subtree, including valueless nodes -/

private abbrev Children (V : Type) := List (UInt8 × FTrie V)

private def step {V : Type} (cs : Children V) (b : UInt8) : FTrie V :=
  match cs.find? (fun edge => edge.1 == b) with
  | none => .empty
  | some (_, child) => child

private theorem step_cons {V : Type} (cs : Children V) (key b : UInt8) (child : FTrie V) :
    step ((key, child) :: cs) b = if key = b then child else step cs b := by
  by_cases same : key = b
  · simp [step, List.find?, same]
  · have diff : (key == b) = false := by simpa using same
    simp [step, List.find?, diff, same]

private theorem earlier {V : Type} (cs : Children V) (b : UInt8)
    (lt : ∀ c ∈ cs, b < c.1) : step cs b = .empty := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨key, child⟩ := c
    have diff : key ≠ b := by
      have h : b < key := lt _ List.mem_cons_self
      intro eq
      subst key
      exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp h)
    rw [step_cons, ite_eq_right diff]
    exact ih fun c hc => lt c (List.mem_cons_of_mem _ hc)

/-- Sorted siblings allow a byte to be sought in both operands before
the merge, including at a byte discarded because both children are empty. -/
private theorem step_join {V : Type} (xs ys : Children V) (b : UInt8)
    (hx : List.Pairwise (fun a c => a.1 < c.1) xs)
    (hy : List.Pairwise (fun a c => a.1 < c.1) ys) :
    step (joinChildren xs ys) b = join (step xs b) (step ys b) := by
  match xs, ys with
  | [], _ => simp [joinChildren, show step ([] : Children V) b = .empty from rfl, join_empty_left]
  | _ :: _, [] => simp [joinChildren, show step ([] : Children V) b = .empty from rfl, join_empty_right]
  | (i, t) :: ts, (j, u) :: us =>
    obtain ⟨firstX, tailX⟩ := List.pairwise_cons.mp hx
    obtain ⟨firstY, tailY⟩ := List.pairwise_cons.mp hy
    rw [joinChildren]
    by_cases lower : i < j
    · rw [ite_eq_left lower, step_cons, step_cons ts]
      by_cases same : i = b
      · subst b
        have clear := earlier ((j, u) :: us) i (by
          rw [List.forall_mem_cons]
          exact ⟨lower, fun x h => Trans.trans lower (firstY x h)⟩)
        simp [clear, join_empty_right]
      · rw [ite_eq_right same, ite_eq_right same]
        exact step_join ts ((j, u) :: us) b tailX hy
    rw [ite_eq_right lower]
    by_cases upper : j < i
    · rw [ite_eq_left upper, step_cons, step_cons us]
      by_cases same : j = b
      · subst b
        have clear := earlier ((i, t) :: ts) j (by
          rw [List.forall_mem_cons]
          exact ⟨upper, fun x h => Trans.trans upper (firstX x h)⟩)
        simp [clear, join_empty_left]
      · rw [ite_eq_right same, ite_eq_right same]
        exact step_join ((i, t) :: ts) us b hx tailY
    rw [ite_eq_right upper]
    have same : j = i := by
      rw [UInt8.lt_iff_toNat_lt, Nat.not_lt] at lower upper
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.le_antisymm lower upper))
    subst j
    have ih := step_join ts us b tailX tailY
    rw [step_cons ts, step_cons us]
    cases merged : join t u with
    | empty =>
      by_cases key : i = b
      · subst b
        rw [ite_eq_left rfl, ite_eq_left rfl, merged]
        simpa only [earlier ts i firstX, earlier us i firstY, join_empty_left] using ih
      · rw [ite_eq_right key, ite_eq_right key]
        exact ih
    | node v cs =>
      rw [step_cons]
      split
      · exact merged.symm
      · exact ih
termination_by xs.length + ys.length
decreasing_by
  all_goals simp
  omega

private theorem step_node {V : Type} (val : Option V) (cs : Children V) (b : UInt8) :
    (FTrie.node val cs).subtreeAt [b] = step cs b := by
  simp only [subtreeAt, step, subtreeAt_nil]
  cases cs.find? (fun edge => edge.1 == b) with
  | none => rfl
  | some entry => rfl

private theorem join_byte {V : Type} (x y : FTrie V) (b : UInt8) (hx : x.Sorted) (hy : y.Sorted) :
    (join x y).subtreeAt [b] = join (x.subtreeAt [b]) (y.subtreeAt [b]) := by
  cases x with
  | empty => simp [subtreeAt, join_empty_left]
  | node v xs =>
    cases y with
    | empty => simp [subtreeAt, join_empty_right]
    | node w ys =>
      rw [join, step_node, step_node, step_node]
      exact step_join xs ys b hx.1 hy.1

theorem subtree_join {V : Type} (x y : FTrie V) (q : List UInt8)
    (hx : x.Sorted) (hy : y.Sorted) :
    (join x y).subtreeAt q = join (x.subtreeAt q) (y.subtreeAt q) := by
  induction q generalizing x y with
  | nil => simp only [subtreeAt_nil]
  | cons b rest ih =>
    rw [show b :: rest = [b] ++ rest from rfl, ← FTrie.subtreeAt_append,
      ← FTrie.subtreeAt_append, ← FTrie.subtreeAt_append, join_byte x y b hx hy]
    exact ih _ _ (subtreeAt_sorted _ _ hx) (subtreeAt_sorted _ _ hy)

/-- Direct navigation before freezing and navigation in the frozen
view agree structurally. This is stronger than pointwise lookup. -/
theorem snapshotSubspace_subtree (bc : BridgeOverlayCursorState) (q : List UInt8)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    bc.snapshotSubspace.subtreeAt q = (bc.focusedOverlay.descendPath q).virtualTrie := by
  obtain ⟨hb, hl⟩ := focused_sorted bc base overlay
  obtain ⟨left, right⟩ := OverlayZipperRefinement.OverlayTrie.descendPath_components bc.focusedOverlay q
  rw [snapshotSubspace, OverlayTrie.virtualTrie, subtree_join _ _ _ hl hb,
    OverlayTrie.virtualTrie, left, right]

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeOverlayCursorState
