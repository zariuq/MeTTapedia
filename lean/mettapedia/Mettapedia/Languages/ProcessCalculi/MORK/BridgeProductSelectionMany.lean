module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductSelection

/-!
# The complete tuples of a nonempty sequence of factors

Every factor other than the last has nonempty leaf keys and ordered
siblings. All factors exclude the empty key. An empty *factor* is fine.
A single last-factor guard on the stitched traversal yields exactly the
nested loops, including their order. A last factor may contain internal
values and dangling paths. It does not have to justify a further switch.

This is the case of term factors whose encodings consume at least one
byte. The two-factor result in BridgeProductSelection separately covers
an optional empty path in the second factor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Many

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie FTrie
open Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling (offer)
open Mettapedia.GSLT.Compilation.BottomUp
open Mettapedia.GSLT.Compilation.AnswerSearch
open PortUse Mettapedia.Machines.Cursor.Polling
open ZipperPolling (Entry)
open ProductCursor (edges suffix)

inductive Ready : FTrie Unit → List (FTrie Unit) → Prop
  | last {l} (proper : l.rootVal? = none) : Ready l []
  | push {l r rs} (coded : Leaves l) (proper : l.rootVal? = none)
      (sorted : l.Sorted) (later : Ready r rs) : Ready l (r::rs)

variable {l r : FTrie Unit} {rs : List (FTrie Unit)}

def table (l : FTrie Unit) (rs : List (FTrie Unit)) : FTrie Unit :=
  (BridgeProductCursorState.mk l rs []).snapshotSubspace

def tuples : FTrie Unit → List (FTrie Unit) → List (Entry Unit)
  | t, [] => t.entries
  | t, u::us => rows t.entries (tuples u us)

def accept (l : FTrie Unit) (rs : List (FTrie Unit)) (e : Entry Unit) : Bool :=
  lastFactor (BridgeProductCursorState.mk l rs e.1).focusedCursor

theorem proper (ready : Ready l rs) : l.rootVal? = none := by cases ready <;> assumption

theorem from_edges (root : l.rootVal? = none) :
    (table l rs).entries = entriesChildren (suffix (l::rs)) := by
  cases l with
  | empty => cases rs <;> rfl
  | node v cs =>
    obtain rfl : v = none := root
    rfl

theorem nonzero (ready : Ready l rs) (e : Entry Unit) (hit : e ∈ (table l rs).entries) :
    e.1 ≠ [] := by
  rw [from_edges (proper ready)] at hit
  obtain ⟨p,v⟩ := e
  change p ≠ []
  rintro rfl
  exact entriesChildren_nil_path_absurd _ hit

theorem step (codes : Leaves l) (root : l.rootVal? = none) (next : Ready r rs) :
    (table l (r::rs)).entries = rows l.entries (([],())::(table r rs).entries) := by
  rw [from_edges root,from_edges (proper next),suffix]
  cases codes with
  | empty => rfl
  | tip => cases root
  | fork children => exact graft_rows (.fork children) _

theorem switch (codes : Leaves l) (root : l.rootVal? = none)
    (sorted : l.Sorted) (x : Entry Unit) (mem : x ∈ l.entries) (y : Entry Unit) :
    accept l (r::rs) (ProductPorts.combine (x,y)) = (!y.1.isEmpty && accept r rs y) := by
  have hit := l.entries_mem_lookup x.1 x.2 sorted mem
  change lastFactor (ProductCursor.descendPath
    (ProductCursor.ofFactors l (r::rs)) (x.1 ++ y.1)) = _
  rw [ProductCursor.descendPath_append,at_boundary codes root _ _ _ hit]
  obtain ⟨_|⟨b,rest⟩,v⟩ := y
  · cases rs <;> rfl
  · rfl

private theorem filter_step (codes : Leaves l) (root : l.rootVal? = none)
    (sorted : l.Sorted) (next : Ready r rs) (xs : List (Entry Unit))
    (ok : ∀ x ∈ xs, x ∈ l.entries) :
    (rows xs (([],())::(table r rs).entries)).filter (accept l (r::rs)) =
      rows xs ((table r rs).entries.filter (accept r rs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih fun _ h => ok _ (List.mem_cons_of_mem _ h)
    have agree :
        ((([],())::(table r rs).entries).filter
          (accept l (r::rs) ∘ ProductPorts.combine ∘ (x,·))) =
          (table r rs).entries.filter (accept r rs) := by
      have head := switch (r := r) (rs := rs) codes root sorted x (ok x List.mem_cons_self) ([],())
      rw [List.filter_cons_of_neg (by simpa using head)]
      apply List.filter_congr
      intro y h
      rw [Function.comp_apply,Function.comp_apply,switch codes root sorted x (ok _ List.mem_cons_self)]
      cases e : y.1 with
      | nil => exact (nonzero next y h e).elim
      | cons => rfl
    simp only [rows,List.product_cons,List.map_append,List.map_map,List.filter_append] at tail ⊢
    rw [tail,List.filter_map,agree]

theorem complete (ready : Ready l rs) :
    (table l rs).entries.filter (accept l rs) = tuples l rs := by
  induction ready with
  | @last t _ =>
    have same : table t [] = t := by cases t <;> rfl
    rw [same,tuples]
    refine List.filter_eq_self.mpr fun e _ => ?_
    have last (a : FTrie Unit) (p : List UInt8) :
        lastFactor (ProductCursor.descendPath ⟨none,a,[]⟩ p) = true := by
      induction p generalizing a with
      | nil => rfl
      | cons _ _ ih => exact ih _
    exact last t e.1
  | push codes root sorted next ih =>
    rw [step codes root next,filter_step codes root sorted next _ (fun _ h => h),ih,tuples]

theorem length (l : FTrie Unit) (rs : List (FTrie Unit)) :
    (tuples l rs).length = ((l::rs).map (fun t => t.entries.length)).prod := by
  induction rs generalizing l with
  | nil => simp [tuples]
  | cons r rs ih => rw [tuples,rows,List.length_map,List.length_product,ih]; rfl

theorem selected (ready : Ready l rs) (d : Need) :
    let source := offer (tuples l rs)
    let target := Cursor.answers (select (accept l rs) ZipperPolling.pull)
      (ZipperPolling.start (table l rs))
    Preserves source target d ∧ Preserves target source d := by
  intro source target
  have law := ZipperPolling.live.selected (accept l rs)
  constructor <;> apply of_stream _ d
  · apply Cursor.refines (Snapshot.sound _) law
    rw [List.filter_true,ZipperPolling.start_visible,complete ready]
  · apply Cursor.refines law.toSound (Snapshot.live _)
    rw [List.filter_true,ZipperPolling.start_visible,complete ready]

theorem charge (ready : Ready l rs) :
    Reads (select (accept l rs) ZipperPolling.pull) .all (ZipperPolling.start (table l rs))
      (2 * ZipperPolling.nodes (table l rs)) (tuples l rs) .exhausted (.leave []) := by
  rw [← complete ready]
  exact (ZipperPolling.drain _).selected _

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Many
