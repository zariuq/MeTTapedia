module

public import Mettapedia.Machines.RowRetirement

/-!
# Online storage for a chronological reader

A suffix mentions some rows of the prefix. A previous cut need never
be reconsidered if the forecast protected all the prefix rows actually
needed by the suffix. This is an exact requirement on closure, so a
forecast may omit a direct mention already implied by a retained parent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RowRetirement

open Mettapedia.Logic.TierZero.ChronologicalClosure

variable {α V : Type*} {pc i j : Nat} {xs ys : List α} {p q : α → List Nat}
    {roots forecast : Finset Nat} {store : Nat → Option V}

theorem earlier_append :
    Earlier p pc (xs ++ ys) ↔ Earlier p pc xs ∧ Earlier p (pc + xs.length) ys := by
  induction xs generalizing pc with
  | nil => simp [Earlier]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, Earlier, ih, and_assoc]
    rw [show pc + 1 + xs.length = pc + (xs.length + 1) by omega]

/-- A backwards pass never introduces a new demand on a later row. -/
theorem beyond (ok : Earlier p pc xs) (after : pc + xs.length ≤ i) :
    i ∈ live p roots pc xs ↔ i ∈ roots := by
  induction xs generalizing pc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at after
    have no : i ∉ (p x).toFinset := by
      intro h
      have := ok.1 _ (List.mem_toFinset.mp h)
      omega
    rw [live]
    split <;> simpa only [Finset.mem_union, no, or_false] using ih ok.2 (by omega)

/-- Exact two-batch decomposition, with the live demands of the second
batch supplied to the first pass. The release sets are disjoint. -/
theorem release_split (ok : Earlier p pc xs) :
    release p roots pc (xs ++ ys) =
      release p (live p roots (pc + xs.length) ys) pc xs ∪
        release p roots (pc + xs.length) ys := by
  ext i
  simp only [release,Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_union,
    split, List.length_append, ← Nat.add_assoc]
  by_cases lt : i < pc + xs.length
  · have no := Nat.not_le.mpr lt
    have bound : i < pc + xs.length + ys.length := by omega
    simp [lt,no,bound]
  · have after := Nat.le_of_not_gt lt
    have start : pc ≤ i := by omega
    simp [beyond ok after,lt,after,start]

theorem batch_exact (ok : Earlier p pc xs) (store : Nat → Option V) :
    retire (retire store (release p (live p roots (pc + xs.length) ys) pc xs))
        (release p roots (pc + xs.length) ys) =
      retire store (release p roots pc (xs ++ ys)) := by
  rw [retire_union,release_split ok]

/-- The forecast may use a coarser dependency graph for the first
batch. The later batch reads only its own interval and its retained links. -/
def online (p q : α → List Nat) (roots forecast : Finset Nat)
    (pc : Nat) (xs ys : List α) :=
  release q forecast pc xs ∪ release p roots (pc + xs.length) ys

theorem online_iff (ok : Earlier p pc (xs ++ ys))
    (present : ∀ i ∈ Finset.Ico pc (pc + xs.length), store i ≠ none) :
    Preserves store p roots pc (xs ++ ys) (online p q roots forecast pc xs ys) ↔
      ∀ i ∈ Finset.Ico pc (pc + xs.length),
        i ∈ live p roots pc (xs ++ ys) → i ∈ live q forecast pc xs := by
  rw [preserves_iff]
  constructor
  · intro h i old used
    by_contra miss
    have gone : i ∈ online p q roots forecast pc xs ys :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨old,miss⟩)
    exact present i old (h _ ((reaches_iff ok).mp used) gone)
  · intro h i path hit
    have used := (reaches_iff ok).mpr path
    rcases Finset.mem_union.mp hit with old | later
    · obtain ⟨within,miss⟩ := Finset.mem_sdiff.mp old
      exact (miss (h _ within used)).elim
    · obtain ⟨within,miss⟩ := Finset.mem_sdiff.mp later
      rw [split,beyond (earlier_append.mp ok).1 (Finset.mem_Ico.mp within).1] at used
      exact (miss used).elim

theorem Edge.source (edge : Edge p pc xs i j) :
    i ∈ Finset.Ico pc (pc + xs.length) := by
  induction edge with
  | here =>
    rw [Finset.mem_Ico,List.length_cons]
    omega
  | later _ ih =>
    rw [Finset.mem_Ico] at ih
    rw [Finset.mem_Ico,List.length_cons]
    omega

/-- Only links starting inside the current batch can be followed
during this pass. Its forecast can omit all later addresses. -/
theorem forecast_covers (path : Accessible p roots pc xs i)
    (edges : ∀ a, p a ⊆ q a)
    (more : ∀ j ∈ Finset.Ico pc (pc + xs.length), j ∈ roots → j ∈ forecast)
    (within : i ∈ Finset.Ico pc (pc + xs.length)) :
    Accessible q forecast pc xs i := by
  induction path with
  | root h => exact .root (more _ within h)
  | step _ e ih => exact .step (ih e.source) (e.over edges)

/-- A sufficient local rule. The forecast need only cover the direct
demands on this batch, including references from retained later rows.
Extra demands and extra edges are harmless. -/
theorem online_safe (ok : Earlier p pc (xs ++ ys)) (estimate : Earlier q pc xs)
    (edges : ∀ a, p a ⊆ q a)
    (more : ∀ i ∈ Finset.Ico pc (pc + xs.length),
      i ∈ live p roots (pc + xs.length) ys → i ∈ forecast)
    (store : Nat → Option V) :
    Preserves store p roots pc (xs ++ ys) (online p q roots forecast pc xs ys) := by
  apply preserves_iff.mpr
  intro i path gone
  have used := (reaches_iff ok).mpr path
  rw [split] at used
  have walk := (reaches_iff (earlier_append.mp ok).1).mp used
  rcases Finset.mem_union.mp gone with old | later
  · obtain ⟨within,miss⟩ := Finset.mem_sdiff.mp old
    exact (miss ((reaches_iff estimate).mpr (forecast_covers walk edges more within))).elim
  · obtain ⟨within,miss⟩ := Finset.mem_sdiff.mp later
    rw [beyond (earlier_append.mp ok).1 (Finset.mem_Ico.mp within).1] at used
    exact (miss used).elim

end Mettapedia.Machines.RowRetirement
