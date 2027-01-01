module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingOverlay
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingProduct

/-!
# Polling overlay and product views through the plain MORK bridge

Each bridge can be frozen at its current position and then navigated as
a plain rooted subspace. The theorems below identify the underlying trie
at every relative position and all four cursor observations there.
In particular, structural navigation does not discard dangling leaves.

A product view is the support of the stitched cursor. It need not agree
with concatenating all combinations of factor keys. An overlay is a
left-biased merge, so supplying the same key twice does not give it two
occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.OSLF.PathMap.Trie.FTrie

namespace ProductCursor

private theorem mass_stitch (pc : ProductCursor) : pc.stitch.totalMass ≤ pc.totalMass := by
  obtain ⟨done, active, rest⟩ := pc
  cases done with
  | some => exact Nat.le_refl _
  | none =>
    cases rest with
    | nil => exact Nat.le_refl _
    | cons t ts =>
      simp only [ProductCursor.stitch]
      split
      · simp only [ProductCursor.totalMass, List.foldr_cons]
        omega
      · exact Nat.le_refl _

private theorem mass_descend (pc : ProductCursor) (b : UInt8) (v : Option Unit)
    (t : FTrie Unit) (unary : pc.active = .node v [(b, t)]) :
    (pc.descendByte b).totalMass < pc.totalMass := by
  unfold ProductCursor.descendByte
  refine Nat.lt_of_le_of_lt (mass_stitch _) ?_
  simp [ProductCursor.totalMass, unary, subtreeAt, subtreeAt_nil]
  omega

private theorem singleton_focus (pc : ProductCursor) (single : pc.childCount = 1) :
    ∃ b v t w, pc.active = .node v [(b, t)] ∧
      snapshot pc = .node w [(b, snapshot (pc.descendByte b))] := by
  obtain ⟨done, active, rest⟩ := pc
  cases active with
  | empty => simp [ProductCursor.childCount] at single
  | node v cs =>
    have length : cs.length = 1 := single
    obtain ⟨⟨b, t⟩, rfl⟩ := List.length_eq_one_iff.mp length
    let current : ProductCursor := ⟨done, .node v [(b, t)], rest⟩
    have order := snapshot_keys current
    have child := snapshot_byte current b
    change ∃ b' v' t' w, current.active = .node v' [(b', t')] ∧
      snapshot current = .node w [(b', snapshot (current.descendByte b'))]
    have keys : (edges (snapshot current)).map Prod.fst = [b] := order
    cases h : snapshot current with
    | empty => rw [h] at keys; cases keys
    | node w out =>
      rw [h] at keys child
      have size := congrArg List.length keys
      simp only [edges, List.length_map, List.length_cons, List.length_nil] at size
      obtain ⟨⟨k, u⟩, rfl⟩ := List.length_eq_one_iff.mp size
      have key : k = b := by simpa [edges] using keys
      subst k
      simp [subtreeAt, subtreeAt_nil] at child
      exact ⟨b, v, t, w, rfl, by rw [child]⟩

/-- The stitched cursor's fuel bound always reaches the same first
internal value, branch point or leaf as the frozen trie. -/
theorem snapshot_descendUntilFuel (fuel : Nat) (pc : ProductCursor)
    (enough : pc.totalMass ≤ fuel) :
    (snapshot pc).descendUntilSuffix = ProductCursor.descendUntilSuffixFuel fuel pc := by
  induction fuel generalizing pc with
  | zero =>
    have positive : 0 < pc.totalMass := by
      unfold ProductCursor.totalMass
      cases pc.active <;> simp
    omega
  | succ n ih =>
    by_cases single : pc.childCount = 1
    · obtain ⟨b, v, t, w, active, frozen⟩ := singleton_focus pc single
      have smaller := mass_descend pc b v t active
      have step := ih (pc.descendByte b) (by omega)
      rw [frozen, FTrie.descendUntilSuffix, ProductCursor.descendUntilSuffixFuel, single, active]
      change (if rootIsVal (snapshot (pc.descendByte b)) then [b]
        else b :: (snapshot (pc.descendByte b)).descendUntilSuffix) = _
      rw [snapshot_root, step]
      simp only
    · rw [ProductCursor.descendUntilSuffixFuel_eq_nil_of_childCount_ne_one _ pc single]
      exact FTrie.descendUntilSuffix_eq_nil_of_childCount_ne_one _
        (by rwa [snapshot_childCount])

theorem snapshot_descendUntil (pc : ProductCursor) :
    (snapshot pc).descendUntilSuffix = pc.descendUntilSuffix :=
  snapshot_descendUntilFuel pc.totalMass pc le_rfl

end ProductCursor

namespace BridgeOverlayCursorState

/-- Reuse the frozen subtree with a relative path. -/
def frozenAt (bc : BridgeOverlayCursorState) (q : List UInt8) : BridgeCursorState :=
  ⟨bc.snapshotSubspace, q⟩

/-- Seek the same path directly on the two original factors. -/
def seek (bc : BridgeOverlayCursorState) (q : List UInt8) : BridgeOverlayCursorState :=
  { bc with path := bc.path ++ q }

theorem frozenAt_focus (bc : BridgeOverlayCursorState) (q : List UInt8)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    (bc.frozenAt q).focusTrie = (bc.seek q).snapshotSubspace := by
  have commute (t : OverlayTrie Unit) (p : List UInt8) :
      (t.descendPath p).descendPath q = t.descendPath (p ++ q) := by
    induction p generalizing t with
    | nil => rfl
    | cons b _ ih => exact ih (t.descendByte b)
  change bc.snapshotSubspace.subtreeAt q = (bc.seek q).focusedOverlay.virtualTrie
  rw [snapshotSubspace_subtree bc q base overlay]
  exact congrArg OverlayTrie.virtualTrie (commute bc.rootOverlay bc.path)

theorem frozenAt_observations (bc : BridgeOverlayCursorState) (q : List UInt8)
    (base : bc.base.Sorted) (overlay : bc.overlay.Sorted) :
    (bc.frozenAt q).pathExists = (bc.seek q).pathExists ∧
    (bc.frozenAt q).isVal = (bc.seek q).isVal ∧
    (bc.frozenAt q).childCount = (bc.seek q).childCount ∧
    bc.path ++ (bc.frozenAt q).descendUntilTarget = (bc.seek q).descendUntilTarget := by
  have focus := frozenAt_focus bc q base overlay
  have target : (bc.frozenAt q).descendUntilTarget =
      q ++ (bc.frozenAt q).focusTrie.descendUntilSuffix := rfl
  rw [BridgeCursorState.pathExists, BridgeCursorState.isVal, BridgeCursorState.childCount,
    target, focus, snapshotSubspace_pathExists, snapshotSubspace_isVal,
    snapshotSubspace_childCount, ← List.append_assoc]
  exact ⟨rfl, rfl, rfl, snapshotSubspace_descendUntilTarget (bc.seek q)⟩

end BridgeOverlayCursorState

namespace BridgeProductCursorState

def frozenAt (bc : BridgeProductCursorState) (q : List UInt8) : BridgeCursorState :=
  ⟨bc.snapshotSubspace, q⟩

def seek (bc : BridgeProductCursorState) (q : List UInt8) : BridgeProductCursorState :=
  { bc with path := bc.path ++ q }

theorem frozenAt_focus (bc : BridgeProductCursorState) (q : List UInt8) :
    (bc.frozenAt q).focusTrie = (bc.seek q).snapshotSubspace := by
  simp only [BridgeCursorState.focusTrie, frozenAt, snapshotSubspace, focusedCursor, seek,
    ProductCursor.snapshot_descendPath, ProductCursor.descendPath_append, rootCursor]

theorem snapshotSubspace_descendUntilTarget (bc : BridgeProductCursorState) :
    bc.path ++ bc.snapshotSubspace.descendUntilSuffix = bc.descendUntilTarget :=
  congrArg (bc.path ++ ·) (ProductCursor.snapshot_descendUntil _)

theorem frozenAt_observations (bc : BridgeProductCursorState) (q : List UInt8) :
    (bc.frozenAt q).pathExists = (bc.seek q).pathExists ∧
    (bc.frozenAt q).isVal = (bc.seek q).isVal ∧
    (bc.frozenAt q).childCount = (bc.seek q).childCount ∧
    bc.path ++ (bc.frozenAt q).descendUntilTarget = (bc.seek q).descendUntilTarget := by
  have focus := frozenAt_focus bc q
  have target : (bc.frozenAt q).descendUntilTarget =
      q ++ (bc.frozenAt q).focusTrie.descendUntilSuffix := rfl
  rw [BridgeCursorState.pathExists, BridgeCursorState.isVal, BridgeCursorState.childCount,
    target, focus, snapshotSubspace_pathExists, snapshotSubspace_isVal,
    snapshotSubspace_childCount, ← List.append_assoc]
  exact ⟨rfl, rfl, rfl, snapshotSubspace_descendUntilTarget (bc.seek q)⟩

end BridgeProductCursorState

end Mettapedia.Languages.ProcessCalculi.MORK
