module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission
public import Mettapedia.Machines.Cursor.PollingSelection

/-!
# Guarding intermediate values of a stitched product

When the first factor stores only nonempty leaf keys, a completed
left key has a pending transition to the right. Once at least one
further byte is consumed, the focus is in the last factor. Include the
boundary itself precisely if the right factor accepts the empty key.
This uses the factor of the *value*, not the number of saved cuts.

The test is specified extensionally by descent. An incremental
realization can inspect the focus it already carries. The poll count
does not price reconstructing the focus by replay from the root.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie FTrie
open Mettapedia.GSLT.Compilation.BottomUp
open Mettapedia.GSLT.Compilation.AnswerSearch
open PortUse Mettapedia.Machines.Cursor.Polling
open ZipperPolling (Entry Path)

variable {l r : FTrie Unit}

theorem Leaves.child (coded : Leaves l) (b : UInt8) : Leaves (l.subtreeAt [b]) := by
  cases coded with
  | empty | tip => exact .empty
  | @fork h ts all =>
    rw [subtreeAt]
    split
    · rename_i k t found
      rw [subtreeAt_nil]
      exact all (k,t) (List.mem_of_find?_eq_some found)
    · exact .empty

def boundary (r : FTrie Unit) (tail : List (FTrie Unit)) : ProductCursor :=
  ⟨some (.node (some ()) []),r,tail⟩

theorem at_boundary (coded : Leaves l) (proper : l.rootVal? = none)
    (r : FTrie Unit) (tail : List (FTrie Unit)) (p : Path) (hit : l.lookup p = some ()) :
    ProductCursor.descendPath (ProductCursor.ofFactors l (r::tail)) p = boundary r tail := by
  induction p generalizing l with
  | nil => cases l <;> simp_all [lookup,rootVal?]
  | cons b rest ih =>
    let t := l.subtreeAt [b]
    have child := coded.child b
    have read : t.lookup rest = some () := by
      rw [show t = l.subtreeAt [b] from rfl,subtreeAt_lookup]
      exact hit
    change ProductCursor.descendPath (ProductCursor.stitch ⟨none,t,r::tail⟩) rest = _
    change Leaves t at child
    generalize t = u at child read ⊢
    cases child with
    | empty => cases read
    | tip =>
      cases rest with
      | nil => rfl
      | cons => cases read
    | fork all => exact ih (.fork all) rfl read

/-- All two-factor positions in the last factor, excluding the join
itself. At the join the completed first factor still supplies the value. -/
def lastFactor (pc : ProductCursor) : Bool := pc.rest.isEmpty && pc.completed?.isNone

theorem after_boundary (r : FTrie Unit) (q : Path) :
    lastFactor (ProductCursor.descendPath (boundary r []) q) = !q.isEmpty := by
  have inside (u : FTrie Unit) (p : Path) :
      lastFactor (ProductCursor.descendPath ⟨none,u,[]⟩ p) = true := by
    induction p generalizing u with
    | nil => rfl
    | cons b p ih => exact ih _
  cases q with
  | nil => rfl
  | cons => exact inside _ _

def complete (l r : FTrie Unit) (e : Entry Unit) : Bool :=
  r.rootVal?.isSome || lastFactor (BridgeProductCursorState.mk l [r] e.1).focusedCursor

theorem selected_pair (coded : Leaves l) (proper : l.rootVal? = none)
    (sorted : l.Sorted) (x : Entry Unit) (hx : x ∈ l.entries) (y : Entry Unit) :
    complete l r (ProductPorts.combine (x,y)) = (r.rootVal?.isSome || !y.1.isEmpty) := by
  have hit : l.lookup x.1 = some () := l.entries_mem_lookup x.1 x.2 sorted hx
  change (r.rootVal?.isSome || lastFactor (ProductCursor.descendPath
    (ProductCursor.ofFactors l [r]) (x.1 ++ y.1))) = _
  rw [ProductCursor.descendPath_append,at_boundary coded proper _ _ _ hit,after_boundary]

private theorem factor (r : FTrie Unit) :
    ((r.withRootValue ()).entries.filter fun y => r.rootVal?.isSome || !y.1.isEmpty) = r.entries := by
  cases r with
  | empty => rfl
  | node v cs =>
    cases v with
    | some => simp [rootVal?,withRootValue]
    | none =>
      change (entriesChildren cs).filter (fun y => !y.1.isEmpty) = _
      apply List.filter_eq_self.mpr
      rintro ⟨_|⟨b,rest⟩,v⟩ hit
      · exact (entriesChildren_nil_path_absurd cs hit).elim
      · rfl

theorem complete_rows (coded : Leaves l) (proper : l.rootVal? = none)
    (sorted : l.Sorted) (r : FTrie Unit) :
    (stitched l r).entries.filter (complete l r) = rows l.entries r.entries := by
  rw [visible coded proper]
  suffices ∀ xs, (∀ x ∈ xs, x ∈ l.entries) →
      (rows xs (r.withRootValue ()).entries).filter (complete l r) =
        rows xs r.entries from this _ (fun _ h => h)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro included
    have head : x ∈ l.entries := included x List.mem_cons_self
    have eq : complete l r ∘ (ProductPorts.combine ∘ (fun y => (x,y))) =
        fun y => r.rootVal?.isSome || !y.1.isEmpty :=
      funext fun y => selected_pair coded proper sorted x head y
    have tail := ih fun _ h => included _ (List.mem_cons_of_mem _ h)
    simp only [rows,List.product_cons,List.map_append,List.map_map,List.filter_append] at tail ⊢
    rw [tail,List.filter_map,eq,factor]

def selected (l r : FTrie Unit) : Search (Entry Unit) :=
  Cursor.answers (select (complete l r) ZipperPolling.pull) (ZipperPolling.start (stitched l r))

theorem all_demands (coded : Leaves l) (proper : l.rootVal? = none)
    (sorted : l.Sorted) (r : FTrie Unit) (d : Need) :
    Preserves (ProductPorts.direct l r) (selected l r) d := by
  rw [ProductPorts.compare,← ProductPorts.flatten]
  refine of_stream (Cursor.refines (Snapshot.sound _)
    (ZipperPolling.live.selected (complete l r)) ?_) d
  rw [List.filter_true,ZipperPolling.start_visible,complete_rows coded proper sorted]
  rfl

theorem charged (coded : Leaves l) (proper : l.rootVal? = none)
    (sorted : l.Sorted) (r : FTrie Unit) :
    Reads (select (complete l r) ZipperPolling.pull) .all (ZipperPolling.start (stitched l r))
      (2 * ZipperPolling.nodes (stitched l r)) (rows l.entries r.entries)
      .exhausted (.leave []) := by
  rw [← complete_rows coded proper sorted]
  exact (ZipperPolling.drain _).selected _

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission
