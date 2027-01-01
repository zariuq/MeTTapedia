module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.IndexedReads
public import Mettapedia.Machines.TIsa.Cursors.MatchInBytes

/-!
# From a store enumeration to the columns of a two-read match

Build both arrays from the same stable sequence of match results. A key
is already a word. Whether equality of two such keys decides agreement
of the substitutions remains a property of the encoding.

The source of the rows is the matcher on the store. A client supplies
addresses, and the memory theorem requires the generated words at those
addresses. It need not assume any ordering or completeness property of
the arrays. Those follow from construction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.MatchColumns

open StoreInstructions
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

/-- Storage for a run of `n` keys and payloads. The extra word at the
front of the value column permits the post-increment addressing mode. -/
structure Storage (n : ℕ) where
  header : NativePostingCursor.Header
  slot : X86PlacedMemory.Cell header.pointer 24
  keys : Region n
  payload : Region (n + 1)

theorem Storage.fits {n : ℕ} (a : Storage n) : n < 2 ^ 64 := by
  have bound := a.keys.area.1
  omega

variable {α : Type*}

def layout (xs : List α) (key : α → Word) : PackedIndex.Layout :=
  ⟨#[(0, BitVec.ofNat 64 xs.length)], (xs.map key).toArray⟩

def window (xs : List α) (key : α → Word) (a : Storage xs.length) :
    Window (layout xs key) 0 :=
  ⟨0, BitVec.ofNat 64 xs.length, rfl, by
    change 0 + (BitVec.ofNat 64 xs.length).toNat ≤ (xs.map key).toArray.size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.fits, List.size_toArray, List.length_map, Nat.zero_add]⟩

def place (xs : List α) (key : α → Word) (a : Storage xs.length) : Place :=
  ⟨a.header, a.keys, window xs key a⟩

theorem count (xs : List α) (key : α → Word) (a : Storage xs.length) :
    (place xs key a).window.count = xs.length := by
  change (BitVec.ofNat 64 xs.length).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.fits]

theorem keys (xs : List α) (key : α → Word) (a : Storage xs.length) :
    ordinals (place xs key a).window = xs.map (fun x => (key x).toNat) := by
  unfold ordinals NativePostingWindow.Window.entries
  rw [count, show (place xs key a).window.offset = 0 from rfl, Nat.zero_add]
  change (((xs.map key).toArray.extract 0 xs.length).toList.map BitVec.toNat) = _
  simp [List.extract, Function.comp_def]

/-- Array construction lies outside the per-answer read. -/
def values (xs : List α) (value : α → Word) : Array Word :=
  (xs.map value).toArray

def column (xs : List α) (key value : α → Word) (a : Storage xs.length) :
    Column (place xs key a) where
  region := a.payload
  front := 0
  room := by rw [count, Nat.zero_add]; exact Nat.lt_succ_self _
  slot := a.slot
  values := let cells := values xs value; fun i => cells[i]?.getD 0

theorem at_row (xs : List α) (key value : α → Word) (a : Storage xs.length)
    {i : ℕ} {x : α} (atIndex : xs[i]? = some x) :
    (column xs key value a).values i = value x := by
  simp [column, values, atIndex]

universe uO uV uP uT

variable {O : Type uO} {V : Type uV} {T : Type uT} {P : Type uP}

def number (key : Subst V T → Word) (s : Subst V T) : ℕ := (key s).toNat

variable (m : Matcher V T P) (label : O → T) (xs : List O)
    (p : P) (key value : Subst V T → Word)

abbrev entries := Indexed.rows m label p (number key) xs

abbrev build (a : Storage (entries m label xs p key).length) :=
  column (entries m label xs p key) key value a

/-- This discharges all four semantic requirements on each sorted index
from just an enumeration without repeated occurrence identifiers. -/
def sorted [DecidableEq O] (distinct : xs.Nodup)
    (a : Storage (entries m label xs p key).length) :
    SortedIndex m label xs.toFinset p (number key) value (build m label xs p key value a) where
  rows := entries m label xs p key
  once := Indexed.once_per_occurrence m label p (number key) distinct
  keys := keys _ _ _
  values := fun _ _ h => at_row _ _ _ _ h
  ascends := by
    rw [keys]
    exact Indexed.ascends m label p (number key) xs

end Mettapedia.Machines.TIsa.Cursors.MatchColumns
