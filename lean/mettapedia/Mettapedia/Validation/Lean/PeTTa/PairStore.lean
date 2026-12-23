module

public import Mettapedia.Validation.Lean.PeTTa.Names

/-!
# Interned pairs

A pair and a term draw numbers from the same supply. No assumption is
made that the numbers of pairs are consecutive. The two directions of
lookup count occurrences, so both a repeated key and a reused identifier
are excluded. Later allocations preserve earlier names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


open Serial (rowsAt replaceRows)

namespace Intern

structure Link where
  left : Atom
  right : Atom
  id : Nat

def Link.row (e : Link) := form "Pair" [e.left, e.right, number e.id]

structure Table where
  next : Nat
  links : List Link

def find (links : List Link) (x y : Atom) : List Atom :=
  links.filterMap fun e =>
    if e.left = x ∧ e.right = y then some (number e.id) else none

def expand (links : List Link) (c : Atom) : List Atom :=
  links.filterMap fun e =>
    if number e.id = c then some (pair e.left e.right) else none

structure Valid (m : Table) : Prop where
  positive : 0 < m.next
  bounds : ∀ l ∈ m.links, 0 < l.id ∧ l.id < m.next
  byKey : ∀ l ∈ m.links, find m.links l.left l.right = [number l.id]
  byId : ∀ l ∈ m.links, expand m.links (number l.id) = [pair l.left l.right]

structure Holds (m : Table) (s : State) : Prop extends Valid m where
  cell : s.cells "&kernel:next" = some (number m.next)
  rows : rowsAt s pairSlot = m.links.map Link.row

variable {m q r : Table} {s : State} {x y a b c d : Atom} {n i : Nat}

theorem number_inj : number i = number n ↔ i = n := by simp [number]

def initial : Table := ⟨1, []⟩

theorem from_start (init : Initial s) : Holds initial s where
  positive := by decide
  bounds := by simp [initial]
  byKey := by simp [initial]
  byId := by simp [initial]
  cell := init.next
  rows := init.empty (by decide +kernel) (by decide +kernel)

def Table.push (m : Table) (x y : Atom) : Table :=
  ⟨m.next + 1, m.links ++ [⟨x, y, m.next⟩]⟩

def Table.reserve (m : Table) : Table := { m with next := m.next + 1 }

theorem Valid.reserve (ok : Valid m) : Valid m.reserve :=
  ⟨Nat.zero_lt_succ _, fun l member =>
    ⟨(ok.bounds l member).1, Nat.lt_succ_of_lt (ok.bounds l member).2⟩, ok.byKey, ok.byId⟩

theorem expand_missing (ls : List Link) (c : Atom) :
    expand ls c = [] ↔ ∀ l ∈ ls, number l.id ≠ c := by
  simp [expand, List.filterMap_eq_nil_iff]

theorem find_missing (ls : List Link) (x y : Atom) :
    find ls x y = [] ↔ ∀ l ∈ ls, ¬ (l.left = x ∧ l.right = y) := by
  simp [find, List.filterMap_eq_nil_iff]

theorem Valid.push (ok : Valid m) (unused : find m.links x y = []) :
    Valid (m.push x y) where
  positive := Nat.zero_lt_succ _
  bounds := by
    intro l mem
    simp only [Table.push, List.mem_append, List.mem_singleton] at mem
    rcases mem with prev | rfl
    · exact ok.reserve.bounds _ prev
    · exact ⟨ok.positive, Nat.lt_succ_self _⟩
  byKey := by
    intro l mem
    simp only [Table.push, List.mem_append, List.mem_singleton] at mem
    rcases mem with prev | rfl
    · have diff : ¬ (x = l.left ∧ y = l.right) := by
        rintro ⟨rfl,rfl⟩
        exact (find_missing _ _ _ |>.mp unused) l prev ⟨rfl,rfl⟩
      have old := ok.byKey l prev
      simpa [Table.push, find, List.filterMap_append, diff] using old
    · unfold find at unused
      simp [Table.push, find, List.filterMap_append, unused]
  byId := by
    intro l mem
    simp only [Table.push, List.mem_append, List.mem_singleton] at mem
    rcases mem with prev | rfl
    · have diff := Nat.ne_of_gt (ok.bounds l prev).2
      have old := ok.byId l prev
      simpa [Table.push, expand, List.filterMap_append, number_inj, diff] using old
    · have unusedId : expand m.links (number m.next) = [] :=
        (expand_missing _ _).mpr fun l mem eq =>
          (Nat.ne_of_lt (ok.bounds l mem).2) (number_inj.mp eq)
      unfold expand at unusedId
      simp [Table.push, expand, List.filterMap_append, unusedId]

/-- A later table contains all old entries. Numbers in holes below the old
frontier have already been reserved for terms. -/
structure Grows (m q : Table) : Prop where
  monotone : m.next ≤ q.next
  earlier : ∀ l ∈ m.links, l ∈ q.links
  privateIds : ∀ l ∈ q.links, l.id < m.next → l ∈ m.links

theorem Grows.refl (m : Table) : Grows m m :=
  ⟨le_rfl, fun _ h => h, fun _ h _ => h⟩

theorem Grows.trans (h : Grows m q) (j : Grows q r) : Grows m r where
  monotone := h.monotone.trans j.monotone
  earlier _ mem := j.earlier _ (h.earlier _ mem)
  privateIds l mem lt := h.privateIds _ (j.privateIds l mem (lt_of_lt_of_le lt h.monotone)) lt

theorem Grows.reserve (m : Table) : Grows m m.reserve :=
  ⟨Nat.le_succ _, fun _ h => h, fun _ h _ => h⟩

theorem Grows.push (m : Table) (x y : Atom) : Grows m (m.push x y) where
  monotone := Nat.le_succ _
  earlier l mem := List.mem_append_left _ mem
  privateIds := by
    simp only [Table.push, List.mem_append, List.mem_singleton]
    rintro l (prev|rfl) h
    · exact prev
    · exact (Nat.lt_irrefl _ h).elim

/-- The allocated identifier of these two fields. -/
def Linked (m : Table) (x y c : Atom) : Prop :=
  ∃ n, Link.mk x y n ∈ m.links ∧ c = number n

theorem Linked.more (h : Linked m x y c) (step : Grows m q) : Linked q x y c := by
  obtain ⟨i, mem, rfl⟩ := h
  exact ⟨i, step.earlier _ mem, rfl⟩

theorem Linked.nonzero (h : Linked m x y c) (ok : Valid m) : c ≠ number 0 := by
  obtain ⟨i, mem, rfl⟩ := h
  exact fun eq => (Nat.ne_of_gt (ok.bounds _ mem).1) (number_inj.mp eq)

theorem Linked.key (h : Linked m x y c) (ok : Valid m) : find m.links x y = [c] := by
  obtain ⟨i, mem, rfl⟩ := h
  exact ok.byKey _ mem

theorem Linked.id (h : Linked m x y c) (ok : Valid m) : expand m.links c = [pair x y] := by
  obtain ⟨i, mem, rfl⟩ := h
  exact ok.byId _ mem

theorem Linked.injective (h : Linked m x y c) (ok : Valid m) (k : Linked m a b c) :
    x = a ∧ y = b := by
  have eq := (h.id ok).symm.trans (k.id ok)
  simpa [pair, form] using eq

theorem Linked.unique (h : Linked m x y c) (ok : Valid m) (k : Linked m x y d) : c = d := by
  have eq := (h.key ok).symm.trans (k.key ok)
  simpa using eq

theorem linked_of_found (h : find m.links x y = [c]) : Linked m x y c := by
  have mem : c ∈ find m.links x y := by simp [h]
  obtain ⟨l, prev, eq⟩ := List.mem_filterMap.mp mem
  split at eq
  · rename_i fields
    rcases l with ⟨left,right,i⟩
    obtain ⟨rfl,rfl⟩ := fields
    exact ⟨i, prev, (Option.some.inj eq).symm⟩
  · contradiction

theorem Holds.reverse (view : Holds m s) (c : Atom) :
    reversePairs s c = expand m.links c := by
  unfold reversePairs
  rw [view.rows]
  generalize m.links = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [expand, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    simp [Link.row, form, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, Subst.lookup, applySubst]

end Intern

end Mettapedia.Validation.Lean.PeTTa
