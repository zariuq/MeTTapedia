module

public import Mettapedia.Logic.TierZero.ChronologicalClosure
public import Mettapedia.Machines.ReadOnlyQuerySupport
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Retiring an interval of a numbered source

A reader can request a row still mentioned by the input, a retained
declaration, or anything reached by following their links. The proof
uses the same backwards closure as proof slicing. It identifies exactly
which rows can disappear without changing any such adaptive reader,
including its order of reads and all negative answers.

Storage is indexed by stable row numbers. Reconstructing a value from a
different representation is outside the lower bound on removed lookups.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RowRetirement

open Mettapedia.Logic.TierZero.ChronologicalClosure
open ReadOnlyQuery

variable {α V : Type*} {pc i j : Nat} {xs : List α} {p q : α → List Nat}
    {roots extra kept drop : Finset Nat}

/-- A dependency of an address in a batch starting at pc. Destinations
can be earlier than the batch itself. -/
inductive Edge (p : α → List Nat) : Nat → List α → Nat → Nat → Prop where
  | here {x xs pc j} : j ∈ p x → Edge p pc (x :: xs) pc j
  | later {x xs pc i j} : Edge p (pc+1) xs i j → Edge p pc (x :: xs) i j

inductive Accessible (p : α → List Nat) (roots : Finset Nat) (pc : Nat) (xs : List α) :
    Nat → Prop where
  | root {i : Nat} : i ∈ roots → Accessible p roots pc xs i
  | step {i j : Nat} : Accessible p roots pc xs i → Edge p pc xs i j → Accessible p roots pc xs j

theorem closed_iff : Closed p kept pc xs ↔
    ∀ i j, Edge p pc xs i j → i ∈ kept → j ∈ kept := by
  induction xs generalizing pc with
  | nil => exact ⟨(fun _ _ _ e => nomatch e),fun _ => trivial⟩
  | cons x xs ih =>
    constructor
    · intro h i j e mem
      cases e with
      | here hit => exact h.1 mem j hit
      | later edge => exact ih.mp h.2 _ _ edge mem
    · intro h
      exact ⟨fun mem j hit => h _ _ (.here hit) mem,
        ih.mpr fun i j e => h i j (.later e)⟩

theorem reaches_iff (ok : Earlier p pc xs) :
    i ∈ live p roots pc xs ↔ Accessible p roots pc xs i := by
  classical
  obtain ⟨start,closed,least⟩ := least_closed p roots pc xs ok
  constructor
  · intro mem
    let visible := (live p roots pc xs).filter (Accessible p roots pc xs)
    have cover : roots ⊆ visible :=
      fun _ h => Finset.mem_filter.mpr ⟨start h,.root h⟩
    have stays : Closed p visible pc xs := by
      apply closed_iff.mpr
      intro a b edge found
      obtain ⟨used,path⟩ := Finset.mem_filter.mp found
      exact Finset.mem_filter.mpr ⟨closed_iff.mp closed a b edge used,.step path edge⟩
    exact (Finset.mem_filter.mp (least visible cover stays mem)).2
  · intro path
    induction path with
    | root h => exact start h
    | step _ edge ih => exact closed_iff.mp closed _ _ edge ih

theorem Edge.over (e : Edge p pc xs i j) (cover : ∀ a, p a ⊆ q a) :
    Edge q pc xs i j := by
  induction e with
  | here hit => exact .here (cover _ hit)
  | later _ ih => exact .later ih

theorem Accessible.over (path : Accessible p roots pc xs i)
    (cover : ∀ a, p a ⊆ q a) (more : roots ⊆ extra) :
    Accessible q extra pc xs i := by
  induction path with
  | root h => exact .root (more h)
  | step _ e ih => exact .step ih (e.over cover)

theorem split (p : α → List Nat) (roots : Finset Nat) (pc : Nat) (xs ys : List α) :
    live p roots pc (xs ++ ys) =
      live p (live p roots (pc + xs.length) ys) pc xs := by
  induction xs generalizing pc with
  | nil => simp [live]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, live, ih]
    rw [show pc + 1 + xs.length = pc + (xs.length + 1) by omega]

/-- Remove only the selected cells, leaving the other addresses stable. -/
def retire (store : Nat → Option V) (drop : Finset Nat) (i : Nat) :=
  if i ∈ drop then none else store i

theorem retire_union (store : Nat → Option V) (a b : Finset Nat) :
    retire (retire store a) b = retire store (a ∪ b) := by
  funext k
  by_cases h : k ∈ b <;> simp [retire,h]

/-- A store-relative property. Only the complete reader's demands
are restricted. No hypothesis is needed about how it reacts to a miss. -/
def Preserves (store : Nat → Option V) (p : α → List Nat) (roots : Finset Nat)
    (pc : Nat) (xs : List α) (drop : Finset Nat) : Prop :=
  ∀ query : Program Nat (Option V) (Option V),
    (∀ pair ∈ (run store query).reads, Accessible p roots pc xs pair.1) →
    run (retire store drop) query = run store query

variable {store : Nat → Option V}

theorem observations {A : Type*}
    (keep : ∀ i, Accessible p roots pc xs i → i ∈ drop → store i = none)
    (query : Program Nat (Option V) A)
    (reads : ∀ pair ∈ (run store query).reads, Accessible p roots pc xs pair.1) :
    run (retire store drop) query = run store query := by
  apply run_eq_of_agrees
  intro pair mem
  rw [← run_agrees store query pair mem]
  unfold retire
  split
  · exact (keep _ (reads _ mem) ‹_›).symm
  · rfl

theorem preserves_iff :
    Preserves store p roots pc xs drop ↔
      ∀ i, Accessible p roots pc xs i → i ∈ drop → store i = none := by
  refine ⟨?_,fun keep => observations keep⟩
  intro h i path hit
  have same := h (.read i .pure) (by
    intro pair mem
    simp only [run,List.mem_singleton] at mem
    exact mem.symm ▸ path)
  have answer := congrArg Observation.answer same
  simpa [run,retire,hit] using answer.symm

theorem answers {A : Type*} (safe : Preserves store p roots pc xs drop)
    (query : Program Nat (Option V) A)
    (reads : ∀ pair ∈ (run store query).reads, Accessible p roots pc xs pair.1) :
    run (retire store drop) query = run store query :=
  observations (preserves_iff.mp safe) query reads

/-- Drop a row in the chosen interval precisely when the backwards
pass does not mark its address. -/
def release (p : α → List Nat) (roots : Finset Nat) (pc : Nat) (xs : List α) :=
  Finset.Ico pc (pc + xs.length) \ live p roots pc xs

theorem greatest (ok : Earlier p pc xs)
    (present : ∀ i ∈ Finset.Ico pc (pc + xs.length), store i ≠ none)
    (within : drop ⊆ Finset.Ico pc (pc + xs.length)) :
    Preserves store p roots pc xs drop ↔ drop ⊆ release p roots pc xs := by
  rw [preserves_iff]
  constructor
  · intro safe i hit
    exact Finset.mem_sdiff.mpr ⟨within hit,fun mark =>
      present i (within hit) (safe i ((reaches_iff ok).mp mark) hit)⟩
  · intro safe i path hit
    exact ((Finset.mem_sdiff.mp (safe hit)).2 ((reaches_iff ok).mpr path)).elim

/-- Overestimate both the dependencies and the future mentions.
This still works for a sparse backing store. -/
theorem conservative (ok : Earlier q pc xs)
    (cover : ∀ a, p a ⊆ q a) (more : roots ⊆ extra) :
    Preserves store p roots pc xs (release q extra pc xs) := by
  apply preserves_iff.mpr
  intro i path gone
  exact ((Finset.mem_sdiff.mp gone).2 ((reaches_iff ok).mpr (path.over cover more))).elim

end Mettapedia.Machines.RowRetirement
