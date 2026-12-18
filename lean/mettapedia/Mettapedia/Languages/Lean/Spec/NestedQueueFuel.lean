module

public import Mettapedia.Languages.Lean.Spec.NestedScan

/-!
# Stability of the ordered discovery queue under larger bounds
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

namespace Fuel

/-- Name and queue exhaustion are explicit. Inference also has a partial
interface and can fail before the bound suffices. Every other outcome
must be literally unchanged. -/
def Refines {α : Type} (x y : Except Error α) : Prop :=
  x = .error .exhausted ∨ x = .error .inference ∨ x = y

variable {α β : Type}

theorem Refines.refl (x : Except Error α) : Refines x x := .inr (.inr rfl)

theorem Refines.bind {x y : Except Error α} {f g : α → Except Error β}
    (first : Refines x y) (next : ∀ a, Refines (f a) (g a)) :
    Refines (x >>= f) (y >>= g) := by
  rcases first with timeout | partialAnswer | eq
  · rw [timeout]
    exact .inl rfl
  · rw [partialAnswer]
    exact .inr (.inl rfl)
  · subst y
    cases x with
    | ok a => exact next a
    | error err => exact .refl _

theorem Refines.mapM {f g : α → Except Error β} (step : ∀ a, Refines (f a) (g a))
    (xs : List α) : Refines (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => simp only [List.mapM_nil]; exact .refl _
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (step x).bind fun _ => ih.bind fun _ => .refl _

/-- State is part of the result, including every name already chosen. -/
private def Effects (x y : StateT Queue (Except Error) α) : Prop :=
  ∀ q, Refines (x.run q) (y.run q)

private theorem Effects.refl (x : StateT Queue (Except Error) α) : Effects x x :=
  fun _ => .refl _

private theorem Effects.bind {x y : StateT Queue (Except Error) α}
    {f g : α → StateT Queue (Except Error) β}
    (first : Effects x y) (next : ∀ a, Effects (f a) (g a)) :
    Effects (x >>= f) (y >>= g) := by
  intro q
  rw [StateT.run_bind, StateT.run_bind]
  exact (first q).bind fun p => next p.1 p.2

variable {E : Env} {src : InductDecl} {f g : Nat}

theorem nextName_le (le : f ≤ g) (I : Name) (i : Nat) :
    Refines (nextName E I f i) (nextName E I g i) := by
  induction f generalizing i g with
  | zero => exact .inl rfl
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [nextName, nextName]
      split
      · exact .refl _
      · exact ih (by omega) _

theorem enqueue_le (le : f ≤ g) (C : Container) (names : List Name) (q : Queue) :
    Refines (enqueue E f C names q) (enqueue E g C names q) := by
  induction names generalizing q with
  | nil => exact .refl _
  | cons I names ih =>
    simp only [enqueue]
    split
    · exact .refl _
    · apply Refines.bind (nextName_le le I q.next)
      rintro ⟨n,i⟩
      exact ih _

private theorem register_le (le : f ≤ g) (C : Container) :
    Effects (register E f C) (register E g C) := by
  intro q
  simp only [register, StateT.run]
  split
  · exact .refl _
  · split
    · exact (enqueue_le le _ _ _).bind fun _ => .refl _
    · exact .refl _

private theorem walk_le (le : f ≤ g) (k : Nat) (e : Expr) :
    Effects (walk E src (register E f) k e) (walk E src (register E g) k e) := by
  induction e generalizing k with
  | app fn a ihf iha =>
    simp only [walk]
    split
    · exact .refl _
    · apply Effects.bind (register_le le _)
      intro n
      exact .refl _
    · exact (ihf k).bind fun _ => (iha k).bind fun _ => .refl _
  | lam _ _ ihA ihb | forallE _ _ ihA ihb =>
    simp only [walk]
    exact (ihA k).bind fun _ => (ihb (k+1)).bind fun _ => .refl _
  | letE _ _ _ ihA ihv ihb =>
    simp only [walk]
    exact (ihA k).bind fun _ => (ihv k).bind fun _ => (ihb (k+1)).bind fun _ => .refl _
  | proj _ _ _ ih =>
    simp only [walk]
    exact (ih k).bind fun _ => .refl _
  | bvar | const | sort | lit => simp only [walk]; exact .refl _

theorem scan_le (le : f ≤ g) (ts : List Telescope) (q : Queue) :
    Refines (scan E src f ts q) (scan E src g ts q) := by
  induction ts generalizing q with
  | nil => exact .refl _
  | cons t ts ih =>
    rw [scan, scan]
    apply Refines.bind (walk_le le 0 t.body q)
    rintro ⟨_,mid⟩
    exact ih mid

/-- The suffix search and the number of unprocessed rows have independent
bounds. Increasing either cannot change a queue that closed successfully. -/
theorem close_le {i j : Nat} (le : f ≤ g) (more : i ≤ j) (pos : Nat) (q : Queue) :
    Refines (close E src f i pos q) (close E src g j pos q) := by
  induction i generalizing j pos q with
  | zero =>
    rw [close]
    split
    · next done =>
      cases j with
      | zero => rw [close, ite_eq_left done]; exact .refl _
      | succ j =>
        rw [close, done, List.getElem?_eq_none (Nat.le_refl _)]
        exact .refl _
    · exact .inl rfl
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [close, close]
      split
      · exact .refl _
      · apply Refines.bind (.refl _)
        intro d
        apply Refines.bind (scan_le le _ _)
        intro mid
        exact ih (by omega) _ _

theorem gather_le (le : f ≤ g) :
    Refines (gather E src f) (gather E src g) := by
  unfold gather
  exact (scan_le le _ _).bind fun _ => close_le le le _ _

end Fuel

end Mettapedia.Languages.Lean.Spec.Nested
