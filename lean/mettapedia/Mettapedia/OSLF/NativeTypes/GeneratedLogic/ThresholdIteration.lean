module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedModal
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Finite

/-!
# Finite Boolean iteration for a vector of threshold predicates

A coordinate is one register, one world and one threshold. A round
computes its entire output before the next substitutions are made.
Thus different thresholds and different registers can depend on one
another. The bound is the number of listed coordinates. Repetitions
in the world or threshold lists only enlarge the bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

abbrev Cells (X : Type z) (V : Type a) (k : ℕ) := Fin k × X × V

variable {X : Type z} {V : Type a} {k : ℕ}

def cells (k : ℕ) (worlds : List X) (values : List V) : List (Cells X V k) :=
  (List.finRange k).flatMap fun i => worlds.flatMap fun x => values.map fun v => (i,x,v)

theorem covered_cells {worlds : List X} {values : List V}
    (points : ∀ x, x ∈ worlds) (cuts : ∀ v, v ∈ values) (c : Cells X V k) :
    c ∈ cells k worlds values := by
  obtain ⟨i,x,t⟩ := c
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨x,points x,List.mem_map_of_mem (cuts t)⟩⟩

private theorem flat_length {A B : Type*} (xs : List A) (f : A → List B) (m : ℕ)
      (sizes : ∀ x, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [sizes,ih,Nat.succ_mul,Nat.add_comm]

theorem cell_count (k : ℕ) (worlds : List X) (values : List V) :
    (cells k worlds values).length = k * (worlds.length * values.length) := by
  rw [cells,flat_length _ _ (worlds.length * values.length),List.length_finRange]
  intro i
  apply flat_length
  intro x
  exact List.length_map _

def bits (b : V → Bool) : Bits V := fun t => b t = true

def valuesOf (r : Cells X V k → Bool) : Env X (V → Bool) k :=
  fun i x t => r (i,x,t)

def expand (r : Cells X V k → Bool) : Env X (Bits V) k := change bits (valuesOf r)

/-- Materializing each finite round avoids recomputing a whole prior
round separately for every register read. -/
def rows {C : Type*} [DecidableEq C] (positions : List C) (mode : Fixpoint)
    (step : (C → Bool) → C → Bool) : ℕ → List C
  | 0 => if mode = .least then [] else positions
  | n+1 =>
    let active := rows positions mode step n
    positions.filter (step active.contains)

theorem rows_eq {C : Type*} [DecidableEq C] {positions : List C}
    (full : ∀ c, c ∈ positions) (mode : Fixpoint) (step : (C → Bool) → C → Bool) (n : ℕ) :
    (rows positions mode step n).contains =
      if mode = .least then Listed.up step n else Listed.down step n := by
  induction n with
  | zero =>
    funext c
    cases mode <;> simp [rows,Listed.up,Listed.down,full c]
  | succ n ih =>
    funext c
    rw [rows]
    simp only [ih]
    cases mode <;> simp [Listed.up,Listed.down,full c]

def iterate {C : Type*} [DecidableEq C] (positions : List C) (mode : Fixpoint)
    (step : (C → Bool) → C → Bool) : C → Bool :=
  (rows positions mode step positions.length).contains

variable {F : Env X (Bits V) k →o Env X (Bits V) k}
    {step : (Cells X V k → Bool) → Cells X V k → Bool}
    (square : ∀ r, expand (step r) = F (expand r))

include square

theorem step_mono : ∀ small large, Listed.Le small large → Listed.Le (step small) (step large) := by
  intro small large h
  have base : expand small ≤ expand large := fun i x t => h (i,x,t)
  have above : expand (step small) ≤ expand (step large) := by
    rw [square,square]
    exact F.monotone base
  rintro ⟨i,x,t⟩
  exact above i x t

theorem iterate_exact [DecidableEq X] [DecidableEq V] {positions : List (Cells X V k)}
    (full : ∀ c, c ∈ positions) (mode : Fixpoint) :
    expand (iterate positions mode step) = mode.solve F := by
  rw [iterate,rows_eq full]
  cases mode with
  | least =>
    rw [ite_eq_left rfl,Fixpoint.solve]
    have stable := Listed.up_stable (step_mono square) full
    apply le_antisymm
    · generalize positions.length = n
      induction n with
      | zero => exact fun _ _ _ h => False.elim (Bool.false_ne_true h)
      | succ n ih =>
        rw [Listed.up,square]
        exact le_trans (F.monotone ih) (OrderHom.map_lfp _).le
    · apply OrderHom.lfp_le
      rw [← square,stable]
  | greatest =>
    rw [ite_eq_right (by decide),Fixpoint.solve]
    have stable := Listed.down_stable (step_mono square) full
    apply le_antisymm
    · apply OrderHom.le_gfp
      rw [← square,stable]
    · generalize positions.length = n
      induction n with
      | zero => exact fun _ _ _ _ => rfl
      | succ n ih =>
        rw [Listed.down,square]
        exact le_trans (OrderHom.map_gfp _).ge (F.monotone ih)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
