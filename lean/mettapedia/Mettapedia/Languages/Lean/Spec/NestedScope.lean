module

public import Mettapedia.Languages.Lean.Spec.NestedExpansion
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Scope and capture-free sharing keys for nested inductives
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

/-- The kernel reserves the root namespace `_nested` for temporary declarations. -/
def reservedName : Name → Bool
  | .anonymous => false
  | .str p s => nameEqB (.str p s) `_nested || reservedName p
  | .num p _ => reservedName p

/-- Check projection names too, even though `Expr.mentions` reads only their arguments. -/
def reserved : Expr → Bool
  | .const n _ => reservedName n
  | .app f a | .lam f a | .forallE f a => reserved f || reserved a
  | .letE t v b => reserved t || reserved v || reserved b
  | .proj n _ s => reservedName n || reserved s
  | _ => false

theorem mentions_false_of_clean {names : List Name} (hn : ∀ n ∈ names, reservedName n = true)
    {e : Expr} (he : reserved e = false) : e.mentions names = false := by
  induction e with
  | const n us =>
    rw [Expr.mentions, List.any_eq_false]
    intro m hm
    intro h
    have := nameEqB_iff.mp h
    subst m
    exact Bool.false_ne_true (he.symm.trans (hn _ hm))
  | app _ _ ihf iha | lam _ _ ihf iha | forallE _ _ ihf iha =>
    simp only [reserved, Bool.or_eq_false_iff] at he
    simp [Expr.mentions, ihf he.1, iha he.2]
  | letE _ _ _ iht ihv ihb =>
    simp only [reserved, Bool.or_eq_false_iff] at he
    simp [Expr.mentions, iht he.1.1, ihv he.1.2, ihb he.2]
  | proj _ _ _ ih =>
    simp only [reserved, Bool.or_eq_false_iff] at he
    exact ih he.2
  | bvar | lit | sort => rfl

/-- Closed over the original parameters, without escaping local variables,
unbound universes or references to temporary declarations. -/
structure Copy.Scoped (U n : Nat) (c : Copy) : Prop where
  levels : ∀ l ∈ c.container.levels, l.WF U
  closed : ∀ a ∈ c.container.args, a.ClosedN n
  universes : ∀ a ∈ c.container.args, a.LevelWF U
  clean : ∀ a ∈ c.container.args, reserved a = false

instance (U n : Nat) (c : Copy) : Decidable (Copy.Scoped U n c) :=
  decidable_of_iff
    ((∀ l ∈ c.container.levels, l.WF U) ∧ (∀ a ∈ c.container.args, a.ClosedN n) ∧
     (∀ a ∈ c.container.args, a.LevelWF U) ∧ (∀ a ∈ c.container.args, reserved a = false))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
     fun h => ⟨h.levels, h.closed, h.universes, h.clean⟩⟩

/-- Undo the weakening incurred on entering `k` fields or binders.
A parameter using any of these variables cannot be reconstructed by lift. -/
def lowerArgs (k : Nat) (xs : List Expr) : Option (List Expr) :=
  let ys := xs.map (Check.lowerBy k)
  if ys.map (·.liftN k) = xs then some ys else none

theorem lowerBy_liftN (a : Expr) (k : Nat) : Check.lowerBy k (a.liftN k) = a := by
  induction k with
  | zero => rw [Expr.liftN_zero, Check.lowerBy]
  | succ k ih =>
    rw [Check.lowerBy, Expr.inst_liftN_gap a _ _ 0 0 (Nat.le_refl _) (by omega), ih]

/-- Exactly the lists weakened from outside the fields have an answer. -/
theorem lowerArgs_iff {k : Nat} {xs ys : List Expr} :
    lowerArgs k xs = some ys ↔ xs = ys.map (·.liftN k) := by
  constructor
  · intro h
    simp only [lowerArgs] at h
    split at h
    · next eq =>
      cases h
      exact eq.symm
    · contradiction
  · rintro rfl
    have eq : (ys.map (·.liftN k)).map (Check.lowerBy k) = ys := by
      simp [List.map_map, Function.comp_def, lowerBy_liftN]
    simp only [lowerArgs, eq, ↓reduceIte]

theorem lowerArgs_refuses_local {k i : Nat} (hi : i < k) {xs : List Expr} {a : Expr}
    (mem : a ∈ xs) (uses : a.hasLooseBVar i = true) : lowerArgs k xs = none := by
  cases h : lowerArgs k xs with
  | none => rfl
  | some ys =>
    rw [lowerArgs_iff.mp h] at mem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    rw [Expr.hasLooseBVar_liftN_gap a (Nat.zero_le i) (by omega)] at uses
    contradiction

end Mettapedia.Languages.Lean.Spec.Nested
