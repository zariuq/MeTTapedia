module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Shared syntax along ground fact paths

A frame describes the constructor, which child continues the path and
the constant on the other side. The final frame describes both leaves.
An arbitrary, possibly colliding address function proposes reuse of a
node. Checking the frame and the complete child position suffices to
preserve every earlier path and to represent the new path.

A fact owns a private root, even if its entire tail is reused. Within
one path each non-leaf position has exactly one depth. Its exposed
occurrence can therefore use the root and depth as its identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FactPaths

variable {F Key : Type}

abbrev Node (F : Type) := F × Option Nat

structure Store (F Key : Type) where
  size : Nat
  cell : Nat → Option (Node F)
  hint : Key → Option Nat

def empty : Store F Key := ⟨0, fun _ => none, fun _ => none⟩

def Extends (s t : Store F Key) : Prop :=
  s.size ≤ t.size ∧ ∀ i, i < s.size → t.cell i = s.cell i

variable {s t u : Store F Key} {path : List F} {atRoot : Option Nat}

theorem extends_refl (s : Store F Key) : Extends s s :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem extends_trans (h : Extends s t) (k : Extends t u) : Extends s u :=
  ⟨Nat.le_trans h.1 k.1, fun i small =>
    (k.2 i (Nat.lt_of_lt_of_le small h.1)).trans (h.2 i small)⟩

inductive Reads (s : Store F Key) : Option Nat → List F → Prop
  | stop : Reads s none []
  | next {i x child xs} : i < s.size → s.cell i = some (x, child) →
      Reads s child xs → Reads s (some i) (x :: xs)

theorem reads_mono (later : Extends s t) (read : Reads s atRoot path) : Reads t atRoot path := by
  induction read with
  | stop => exact .stop
  | next small eq _ ih =>
    exact .next (Nat.lt_of_lt_of_le small later.1) ((later.2 _ small).trans eq) ih

def fresh (s : Store F Key) (x : Node F) : Store F Key :=
  {s with size := s.size + 1, cell := Function.update s.cell s.size (some x)}

theorem fresh_extends (s : Store F Key) (x : Node F) : Extends s (fresh s x) := by
  refine ⟨Nat.le_succ _, ?_⟩
  intro i small
  exact Function.update_of_ne (Nat.ne_of_lt small) _ _

variable [DecidableEq F] [DecidableEq Key] (key : Node F → Key)

def put (s : Store F Key) (x : Node F) : Store F Key × Nat :=
  let alloc := ({fresh s x with hint := Function.update s.hint (key x) (some s.size)}, s.size)
  match s.hint (key x) with
  | none => alloc
  | some i => if i < s.size ∧ s.cell i = some x then (s, i) else alloc

theorem put_valid (s : Store F Key) (x : Node F) :
    let (t, i) := put key s x
    Extends s t ∧ t.size ≤ s.size + 1 ∧ i < t.size ∧ t.cell i = some x := by
  have added : ∀ hints, Extends s {fresh s x with hint := hints} :=
    fun _ => fresh_extends s x
  cases h : s.hint (key x) with
  | none =>
    simp only [put, h]
    exact ⟨added _, Nat.le_refl _, Nat.lt_succ_self _, by simp [fresh]⟩
  | some i =>
    by_cases valid : i < s.size ∧ s.cell i = some x
    · simp [put, h, valid, extends_refl]
    · simp only [put, h, ite_eq_right valid]
      exact ⟨added _, Nat.le_refl _, Nat.lt_succ_self _, by simp [fresh]⟩

def store (s : Store F Key) : List F → Store F Key × Option Nat
  | [] => (s, none)
  | x :: xs =>
    let (t, child) := store s xs
    let (u, i) := put key t (x, child)
    (u, some i)

theorem store_valid (s : Store F Key) (xs : List F) :
    let (t, i) := store key s xs
    Extends s t ∧ t.size ≤ s.size + xs.length ∧ Reads t i xs := by
  induction xs with
  | nil => exact ⟨extends_refl s, Nat.le_refl _, .stop⟩
  | cons x xs ih =>
    cases h : store key s xs with
    | mk t child =>
      rw [h] at ih
      have valid := put_valid key t (x, child)
      cases h' : put key t (x, child) with
      | mk u i =>
        rw [h'] at valid
        simp only [store, h, h', List.length_cons]
        exact ⟨extends_trans ih.1 valid.1,
          Nat.le_trans valid.2.1 (Nat.succ_le_succ ih.2.1),
          .next valid.2.2.1 valid.2.2.2 (reads_mono valid.1 ih.2.2)⟩

def publish (s : Store F Key) (head : F) (xs : List F) : Store F Key × Nat :=
  let (t, child) := store key s xs
  (fresh t (head, child), t.size)

theorem publish_valid (s : Store F Key) (head : F) (xs : List F) :
    let (t, i) := publish key s head xs
    Extends s t ∧ s.size ≤ i ∧ i < t.size ∧ Reads t (some i) (head :: xs) := by
  have valid := store_valid key s xs
  cases h : store key s xs with
  | mk t child =>
    rw [h] at valid
    simp only [publish, h]
    have ext := fresh_extends t (head, child)
    exact ⟨extends_trans valid.1 ext, valid.1.1, Nat.lt_succ_self _,
      .next (Nat.lt_succ_self _) (by simp [fresh]) (reads_mono ext valid.2.2)⟩

theorem separate_occurrences (s : Store F Key) (head : F) (xs : List F) (d e : Nat) :
    let (t, i) := publish key s head xs
    let (u, j) := publish key t head xs
    (i, d) ≠ (j, e) ∧ Reads u (some i) (head :: xs) ∧ Reads u (some j) (head :: xs) := by
  have a := publish_valid key s head xs
  cases h : publish key s head xs with
  | mk t i =>
    rw [h] at a
    dsimp only
    have b := publish_valid key t head xs
    cases h' : publish key t head xs with
    | mk u j =>
      rw [h'] at b
      have lt : i < j := Nat.lt_of_lt_of_le a.2.2.1 b.2.1
      exact ⟨fun eq => Nat.ne_of_lt lt (congrArg Prod.fst eq), reads_mono b.1 a.2.2.2, b.2.2.2⟩

/-- Even a single cache slot can keep an exact match and must
replace a hint when only the child or constructor changes. -/
def oneSlot (_ : Node Nat) := false

theorem eviction : (store oneSlot empty [2,1]).1.size = 2 := by decide
theorem reuse : (put oneSlot (store oneSlot empty [1]).1 (1,none)).1.size = 1 := by decide
theorem losing_the_child : (store oneSlot empty [1,1]).1.size = 2 := by decide

end Mettapedia.Machines.FactPaths
