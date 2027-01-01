module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingOverlay
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingProduct
public import Mettapedia.OSLF.PathMap.Trie.ZipperPollingHuet
public import Mettapedia.OSLF.PathMap.Trie.ZipperPollingSpace
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingTrie

/-!
# Observable enumeration at three MORK bridge foci

A completed poll sequence is characterized by the query at each relative
key and strict increasing order. The query side has independent meanings
for plain, overlay and product foci. In particular product means the
bridge's own descent convention, not unrestricted word concatenation.

These are laws for the frozen view. The number of polls does not include
the cost of constructing that view from its factors. Unit tries record
presence. Per-key multiplicities require additional data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.OrderedBridgePolling

open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.Machines.Cursor.Polling

abbrev Key := List UInt8
abbrev Word := List Key

def Enumerates (tree : FTrie Unit) (keys : Word) : Prop :=
  ∃ fuel n out final, start ZipperPolling.pull .all fuel (ZipperPolling.start tree) =
    result ZipperPolling.pull .all n out .exhausted final ∧ out.map Prod.fst = keys

def Specification (test : Key → Prop) (keys : Word) : Prop :=
  keys.Pairwise (· < ·) ∧ ∀ q, q ∈ keys ↔ test q

theorem ordered (tree : FTrie Unit) (keys : Word) :
    Enumerates tree keys ↔ keys = tree.pathList := by
  constructor
  · rintro ⟨fuel,n,out,final,obs,rfl⟩
    obtain ⟨_,h⟩ := (finishes_iff _).mp obs
    rw [(h.unique (ZipperPolling.drain tree)).2.1]
    rfl
  · rintro rfl
    exact ⟨_,_,_,_,(ZipperPolling.drain tree).exact,rfl⟩

theorem inspection_count (tree : FTrie Unit) (n fuel : Nat)
    (out : List (Key × Unit)) (t : ZipperPolling.State Unit) :
    start ZipperPolling.pull .all fuel (ZipperPolling.start tree) =
      result ZipperPolling.pull .all n out .exhausted t ↔
      2 * ZipperPolling.nodes tree < fuel ∧ n = 2 * ZipperPolling.nodes tree ∧
        out = tree.entries ∧ t = .leave [] := by
  rw [finishes_iff]
  constructor
  · rintro ⟨enough,h⟩
    obtain ⟨rfl,rfl,_,rfl⟩ := h.unique (ZipperPolling.drain tree)
    exact ⟨enough,rfl,rfl,rfl⟩
  · rintro ⟨lt,rfl,rfl,rfl⟩
    exact ⟨lt,ZipperPolling.drain tree⟩

private theorem characterize (tree : FTrie Unit) (sorted : tree.Sorted)
    (holds : Key → Prop) (law : ∀ q, (tree.lookup q).isSome = true ↔ holds q)
    (keys : Word) : Enumerates tree keys ↔ Specification holds keys := by
  have membership (q : Key) : q ∈ tree.pathList ↔ holds q := by
    rw [← law, Option.isSome_iff_exists]
    constructor
    · intro h
      obtain ⟨⟨k,v⟩,mem,e⟩ := List.mem_map.mp h
      change k = q at e
      subst k
      exact ⟨v,tree.entries_mem_lookup q v sorted mem⟩
    · rintro ⟨v,hit⟩
      exact List.mem_map.mpr ⟨(q,v),tree.lookup_mem_entries _ _ hit,rfl⟩
  rw [ordered]
  constructor
  · rintro rfl
    exact ⟨tree.entries_keys_sorted sorted,membership⟩
  · rintro ⟨strict,same⟩
    have unique : keys.Nodup := strict.imp (S := Ne) fun {_ _} h => by
      rintro rfl
      exact paths_asymm h h
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ l r => (paths_asymm l r).elim)
      strict (tree.entries_keys_sorted sorted)
    apply (List.perm_ext_iff_of_nodup unique (tree.pathList_nodup sorted)).mpr
    exact fun q => (same q).trans (membership q).symm

theorem plain (bc : BridgeCursorState) (sorted : bc.snapshot.Sorted) (keys : Word) :
    Enumerates bc.snapshotSubspace keys ↔
      Specification (fun q => (bc.snapshot.lookup (bc.path ++ q)).isSome = true) keys :=
  characterize bc.snapshotSubspace (FTrie.subtreeAt_sorted _ _ sorted) _
    (fun q => by rw [bc.snapshotSubspace_lookup]) keys

theorem overlay (bc : BridgeOverlayCursorState)
    (base : bc.base.Sorted) (extra : bc.overlay.Sorted) (keys : Word) :
    Enumerates bc.snapshotSubspace keys ↔ Specification
      (fun q => (bc.overlay.lookup (bc.path ++ q)).isSome = true ∨
                (bc.base.lookup (bc.path ++ q)).isSome = true) keys :=
  characterize _ (bc.snapshotSubspace_sorted base extra) _
    (fun q => bc.snapshotSubspace_lookup_iff q base extra) keys

theorem product (bc : BridgeProductCursorState) (primary : bc.primary.Sorted)
    (rest : ∀ tree ∈ bc.rest, tree.Sorted) (keys : Word) :
    Enumerates bc.snapshotSubspace keys ↔ Specification
      (fun q => (ProductCursor.descendPath bc.rootCursor (bc.path ++ q)).isVal = true) keys :=
  characterize _ (bc.snapshotSubspace_sorted primary rest) _
    (fun q => by rw [bc.snapshotSubspace_lookup_absolute]) keys

/-- Keeping the focus's own value is observable even when it has no
descendants. Structural subtree export drops precisely this candidate. -/
theorem fork_vs_children (bc : BridgeCursorState) (sorted : bc.snapshot.Sorted)
    (value : bc.isVal = true) :
    ∀ ks, Enumerates bc.snapshotSubspace ks → ¬Enumerates bc.structuralSubspace ks := by
  intro ks run children
  have mem := ((plain bc sorted ks).mp run).2 []
  dsimp only at mem
  rw [List.append_nil, ← bc.isVal_eq_lookup,value] at mem
  have present := mem.mpr rfl
  rw [(ordered _ _).mp children] at present
  obtain ⟨⟨k,v⟩,hit,hk⟩ := List.mem_map.mp present
  change k = [] at hk
  subst k
  have hs : bc.structuralSubspace.Sorted := by
    change (bc.snapshot.structuralSubtrieAt bc.path).Sorted
    have sub := FTrie.subtreeAt_sorted bc.snapshot bc.path sorted
    unfold FTrie.structuralSubtrieAt
    cases e : bc.snapshot.subtreeAt bc.path with
    | empty => trivial
    | node v cs =>
      rw [e] at sub
      cases cs with
      | nil => trivial
      | cons => exact sub
  have bad := bc.structuralSubspace.entries_mem_lookup _ _ hs hit
  rw [bc.structuralSubspace_lookup_nil] at bad
  cases bad

end Mettapedia.Languages.ProcessCalculi.MORK.OrderedBridgePolling
