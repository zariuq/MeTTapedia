module

public import Mathlib.Control.Lawful

/-!
# Selecting among computations before substituting their continuations

A decision has a fixed observation type: it might be an occurrence,
a ranking, or an instruction to defer. Push an arbitrary common
continuation into a menu. Invariance of a *decision* under every
such substitution is stronger than algebraicity of the operation
which offers the menu. Compare Plotkin and Power, Algebraic Operations
and Generic Effects, 2003. The generic menu below returns its indices.

When a decision can change, there is still a largest sound domain
of early decisions, with a different criterion for mere relabelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.SelectionUnderSubstitution

universe u v w

variable {M : Type u → Type v} [Monad M] [LawfulMonad M] {I : Type u} {D : Type w}
  {A B : Type u}

abbrev Selector (M : Type u → Type v) (I : Type u) (D : Type w) :=
  ∀ {A : Type u}, (I → M A) → D

def extend (m : I → M A) (f : A → M B) : I → M B := fun i => m i >>= f

@[simp] theorem extend_return (m : I → M A) : extend (pure : I → M I) m = m := by
  funext i
  simp [extend]

@[simp] theorem return_extend (m : I → M A) : extend m (pure : A → M A) = m := by
  funext i
  simp [extend]

theorem extend_extend {C : Type u} (m : I → M A) (f : A → M B) (g : B → M C) :
    extend (extend m f) g = extend m (fun x => f x >>= g) := by
  funext i
  simp [extend, bind_assoc]

variable (s : Selector M I D)

/-- The only fully substitution-invariant decisions at fixed external
context are independent of the alternatives. No finiteness assumption. -/
theorem uniform_iff :
    (∀ {X Y : Type u} (m : I → M X) (f : X → M Y), s (extend m f) = s m) ↔
    ∀ {X : Type u} (m : I → M X), s m = s (pure : I → M I) := by
  constructor
  · intro h X m
    simpa using h (pure : I → M I) m
  · intro h X Y m f
    exact (h _).trans (h m).symm

/-- Relabelling the return values, even non-injectively, can preserve
a decision that uses the computation's effects. -/
theorem relabel_iff :
    (∀ {X Y : Type u} (m : I → M X) (f : X → Y),
      s (extend m (fun x => pure (f x))) = s m) ↔
    ∃ read : (I → M PUnit.{u+1}) → D, ∀ {X : Type u} (m : I → M X),
      s m = read (extend m (fun _ => pure PUnit.unit)) := by
  constructor
  · intro h
    exact ⟨fun m => s m, fun m => (h m (fun _ => PUnit.unit)).symm⟩
  · rintro ⟨read, h⟩ X Y m f
    rw [h, h m]
    simp [extend_extend]

/-- Can the compiler issue d before it knows the continuation? -/
def Safe (m : I → M A) (d : D) : Prop :=
  ∀ {Y : Type u} (f : A → M Y), s (extend m f) = d

theorem now {m : I → M A} {d : D} (ok : Safe @s m d) : s m = d := by
  simpa using ok (pure : A → M A)

theorem later {m : I → M A} {d : D} (ok : Safe @s m d) (f : A → M B) :
    Safe @s (extend m f) d := by
  intro Y g
  rw [extend_extend]
  exact ok (fun x => f x >>= g)

/-- This is the greatest partial judgement which is correct immediately
and remains a judgement under each further extension. No decision procedure
for arbitrary selectors is implied. -/
theorem greatest (claim : ∀ {X : Type u}, (I → M X) → D → Prop)
    (stable : ∀ {X Y : Type u} (m : I → M X) d, claim m d →
        ∀ f : X → M Y, claim (extend m f) d) :
    (∀ {X : Type u} (m : I → M X) d, claim m d → Safe @s m d) ↔
    (∀ {X : Type u} (m : I → M X) d, claim m d → s m = d) := by
  constructor
  · intro h X m d ok
    exact now @s (h m d ok)
  · intro h X m d ok Y f
    exact h _ _ (stable m d ok f)

end Mettapedia.CategoryTheory.SelectionUnderSubstitution
