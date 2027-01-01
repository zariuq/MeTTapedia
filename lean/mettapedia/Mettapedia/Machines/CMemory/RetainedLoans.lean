module

public import Mettapedia.Machines.CMemory.Borrowing
public import Mettapedia.Machines.ArenaHeldResources

/-!
# Shared borrows carried by unique owners

A retained reference has two observations. Its region determines which writes
and releases it excludes. Its occurrence and revision determine whether an
arena still denotes the storage originally borrowed. A declaration may
conservatively enlarge the region but cannot change the occurrence.

The positions of the outstanding reservations give them distinct local loan
names. Neither copying a reference nor projecting a subregion grants release
authority. The statements below concern permissions and histories, independently
of any representation of a program or of its input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.Retained

open Mettapedia.Machines.CMemory.Borrowing
open Mettapedia.Machines.ArenaHeldResources

variable {A I : Type}

/-- An occurrence in an arena, with the revision of the protected allocation. -/
structure Origin (A : Type) where
  arena : A
  slot : Nat
  revision : Nat
  region : Region
  deriving DecidableEq, Repr

abbrev Stamp := Nat × Nat
abbrev World (A : Type) := State A Stamp

def Origin.stamp (d : Origin A) : Stamp := (d.region.root, d.revision)

/-- An allocation may hold more than one resource. The relevant stamp must
still occur at this position, even if a different position has an equal value. -/
def Live (s : World A) (d : Origin A) : Prop :=
  ∃ entry, (s.arenas d.arena)[d.slot]? = some entry ∧ d.stamp ∈ entry

def Current (s : World A) (ds : List (Origin A)) : Prop :=
  ∀ d ∈ ds, Live s d

variable {s : World A} {d e f : Origin A} {xs ys zs : List (Origin A)}

theorem Live.held (h : Live s d) : Held s d.stamp := by
  obtain ⟨entry, atSlot, member⟩ := h
  exact ⟨d.arena, entry, List.mem_of_getElem? atSlot, member⟩

theorem Live.unreleased (h : Live s d) (inv : Inv s) : d.stamp ∉ s.released := by
  obtain ⟨a, entry, found, member⟩ := h.held
  exact inv a entry found _ member

@[simp] theorem current_nil (w : World A) : Current w [] := by
  simp [Current]

@[simp] theorem current_cons : Current s (d :: xs) ↔ Live s d ∧ Current s xs := by
  simp [Current]

@[simp] theorem current_append : Current s (xs ++ ys) ↔ Current s xs ∧ Current s ys := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
      fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨left, right⟩ d hd
    exact (List.mem_append.mp hd).elim (left d) (right d)

/-- The conservative footprint must be from the very same occurrence. -/
def Origin.Covers (outer inner : Origin A) : Prop :=
  outer.arena = inner.arena ∧ outer.slot = inner.slot ∧
  outer.revision = inner.revision ∧ outer.region.Contains inner.region

theorem Origin.Covers.refl (d : Origin A) : d.Covers d :=
  ⟨rfl, rfl, rfl, d.region.contains_refl⟩

theorem Origin.Covers.trans (a : d.Covers e) (b : e.Covers f) : d.Covers f :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1,
    Region.contains_trans a.2.2.2 b.2.2.2⟩

theorem Origin.Covers.live (cover : d.Covers e) (h : Live s d) : Live s e := by
  obtain ⟨entry, atSlot, member⟩ := h
  refine ⟨entry, ?_, ?_⟩
  · rw [← cover.1, ← cover.2.1]
    exact atSlot
  · simpa only [Origin.stamp, cover.2.2.1, cover.2.2.2.1] using member

/-- Each actual borrow is justified separately. Repeated occurrences are
allowed and several smaller borrows may share one declared footprint. -/
def Covers (declared actual : List (Origin A)) : Prop :=
  ∀ small ∈ actual, ∃ large ∈ declared, large.Covers small

theorem Covers.refl (ds : List (Origin A)) : Covers ds ds :=
  fun d hd => ⟨d, hd, .refl d⟩

theorem Covers.trans (a : Covers xs ys) (b : Covers ys zs) : Covers xs zs := by
  intro small hs
  obtain ⟨mid, hm, lower⟩ := b small hs
  obtain ⟨large, hl, upper⟩ := a mid hm
  exact ⟨large, hl, upper.trans lower⟩

theorem Covers.current (h : Covers xs ys) (valid : Current s xs) : Current s ys := by
  intro small hs
  obtain ⟨large, hl, cover⟩ := h small hs
  exact cover.live (valid large hl)

/-- Substitution through an interface. The callee can name fewer input
parts, and each actual argument can use a smaller footprint. -/
theorem covers_flatMap {declared used : List I} {advertised actual : I → List (Origin A)}
    (parts : ∀ i ∈ used, i ∈ declared)
    (argument : ∀ i ∈ used, Covers (advertised i) (actual i)) :
    Covers (declared.flatMap advertised) (used.flatMap actual) := by
  intro small hs
  obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp hs
  obtain ⟨large, hl, cover⟩ := argument i hi small hit
  exact ⟨large, List.mem_flatMap.mpr ⟨i, parts i hi, hl⟩, cover⟩

def Origin.reservation (d : Origin A) (id : Nat) : Loan := ⟨id, d.region, .shared, []⟩

/-- The names count from the end, so adding a new head leaves all existing
names unchanged. Equal origins remain separate reservations. -/
def reservations : List (Origin A) → List Loan
  | [] => []
  | x :: rest => x.reservation rest.length :: reservations rest

theorem reservation_of_mem (hd : d ∈ xs) :
    ∃ i < xs.length, d.reservation i ∈ reservations xs := by
  induction xs with
  | nil => simp at hd
  | cons h t ih =>
    rcases List.mem_cons.mp hd with rfl | m
    · exact ⟨t.length, by simp, List.mem_cons_self⟩
    · obtain ⟨i, hi, hi'⟩ := ih m
      exact ⟨i, by simp; omega, List.mem_cons_of_mem _ hi'⟩

theorem mem_reservations {l : Loan} (h : l ∈ reservations xs) :
    ∃ d ∈ xs, ∃ i < xs.length, l = d.reservation i := by
  induction xs with
  | nil => simp [reservations] at h
  | cons d t ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨d, List.mem_cons_self, t.length, by simp, rfl⟩
    · obtain ⟨e, he, i, hi, hl⟩ := ih m
      exact ⟨e, List.mem_cons_of_mem _ he, i, by simp; omega, hl⟩

theorem reservations_ordered (ds : List (Origin A)) : Ordered (reservations ds) := by
  intro l mem p hp
  obtain ⟨_, _, _, _, rfl⟩ := mem_reservations mem
  simp [Origin.reservation] at hp

theorem reservation_names (ds : List (Origin A)) :
    ((reservations ds).map LoanOf.id).Nodup := by
  induction ds with
  | nil => simp [reservations]
  | cons d t ih =>
    rw [reservations, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hit
    obtain ⟨l, hl, eq⟩ := List.mem_map.mp hit
    obtain ⟨_, _, i, hi, rfl⟩ := mem_reservations hl
    exact (Nat.ne_of_lt hi) eq

/-- Add a fresh exclusive permission for precisely the proposed write.
The ordinary borrow discipline then decides its compatibility. -/
def Writable (ds : List (Origin A)) (part : Region) : Prop :=
  Access (⟨ds.length, part, .exclusive, []⟩ :: reservations ds) ds.length part true

theorem writable_iff (ds : List (Origin A)) (part : Region) :
    Writable ds part ↔ ∀ d ∈ ds, part.Disjoint d.region := by
  constructor
  · rintro ⟨l, mem, _, _, mode, others⟩ d hd
    rcases List.mem_cons.mp mem with rfl | old
    · obtain ⟨i, hi, hloan⟩ := reservation_of_mem hd
      by_contra clash
      rcases others _ (List.mem_cons_of_mem _ hloan) (Nat.ne_of_lt hi) clash with h | h
      · simp at h
      · cases h.1
    · obtain ⟨_, _, _, _, rfl⟩ := mem_reservations old
      cases mode rfl
  · intro separated
    refine ⟨⟨ds.length, part, .exclusive, []⟩, List.mem_cons_self, rfl,
      part.contains_refl, fun _ => rfl, ?_⟩
    intro other present different overlap
    rcases List.mem_cons.mp present with rfl | old
    · exact (different rfl).elim
    · obtain ⟨d, hd, _, _, rfl⟩ := mem_reservations old
      exact (overlap (separated d hd)).elim

theorem Covers.writable {part : Region} (cover : Covers xs ys) (permitted : Writable xs part) :
    Writable ys part := by
  rw [writable_iff] at permitted ⊢
  intro small hs
  obtain ⟨large, hl, within⟩ := cover small hs
  exact Region.disjoint_subregions (permitted large hl) part.contains_refl within.2.2.2

theorem mayRelease_iff (frame : List Loan) (ds : List (Origin A))
    (authority : ReleaseAuthority) (actor family : Nat) :
    MayRelease (frame ++ reservations ds) authority actor family ↔
      MayRelease frame authority actor family ∧ ∀ d ∈ ds, d.region.root ≠ authority.root := by
  constructor
  · rintro ⟨holder, allocator, safe⟩
    refine ⟨⟨holder, allocator, fun l h => safe l (List.mem_append_left _ h)⟩, ?_⟩
    intro d hd
    obtain ⟨_, _, hl⟩ := reservation_of_mem hd
    exact safe _ (List.mem_append_right _ hl)
  · rintro ⟨⟨holder, allocator, safe⟩, separate⟩
    refine ⟨holder, allocator, ?_⟩
    intro l mem
    rcases List.mem_append.mp mem with old | retained
    · exact safe l old
    · obtain ⟨d, hd, _, _, rfl⟩ := mem_reservations retained
      exact separate d hd

end Mettapedia.Machines.CMemory.Retained
