module

public import Mettapedia.OSLF.MeTTaIL.PassageComparison

/-!
# When every binding environment permits direct movement

The operand evaluator reads only the written syntax and the supplied
environment. If it can already produce all the argument terms without
a binding, the result is independent of every later assignment. Direct
movement always accepts an empty collection, so an unavailable argument
already separates the two operations in the empty environment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax Match ReferenceStep

variable (f g : Frame) (bs : Bindings)

mutual
theorem expression_uniform : ∀ (d : ℕ) (p t : Pattern), f.expression [] d p = some t →
    g.expression bs d p = some t
  | _, .fvar _, _, ok => by cases ok
  | _, .bvar _, _, ok => ok
  | d, .apply c xs, t, ok => by
    have ordinary : (f.expressions [] d xs).map (.apply c) = some t →
        (g.expressions bs d xs).map (.apply c) = some t := by
      intro got
      obtain ⟨ys, read, rfl⟩ := Option.map_eq_some_iff.mp got
      rw [expressions_uniform d xs ys read]
      rfl
    cases xs with
    | nil => exact ordinary ok
    | cons x xs =>
      cases x with
      | fvar x =>
        rw [Frame.expression] at ok ⊢
        by_cases call : c == Pattern.evalHead
        · simp only [call, ↓reduceIte] at ok
          cases h : f.expressions [] d xs <;> rw [h] at ok <;> cases ok
        · simp only [call] at ok ⊢
          exact ordinary ok
      | _ => exact ordinary ok
  | d, .lambda n t, _, ok => by
    rw [Frame.expression] at ok ⊢
    obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [expression_uniform (d + 1) t v h]
    rfl
  | d, .multiLambda k ns t, _, ok => by
    rw [Frame.expression] at ok ⊢
    obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [expression_uniform (d + k) t v h]
    rfl
  | d, .subst p q, _, ok => by
    rw [Frame.expression] at ok ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨v, hv, w, hw, rfl⟩ := ok
    rw [expression_uniform (d + 1) p v hv, expression_uniform d q w hw]
    rfl
  | d, .collection k xs rest, _, ok => by
    rw [Frame.expression] at ok ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨ys, hy, zs, hz, rfl⟩ := ok
    rw [expressions_uniform d xs ys hy]
    cases rest with
    | none => cases hz; rfl
    | some => cases hz
termination_by structural _ p _ _ => p

theorem expressions_uniform : ∀ (d : ℕ) (ps ts : List Pattern), f.expressions [] d ps = some ts →
    g.expressions bs d ps = some ts
  | _, [], _, ok => ok
  | d, p :: ps, _, ok => by
    rw [Frame.expressions] at ok ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨t, h, ts, ht, rfl⟩ := ok
    rw [expression_uniform d p t h, expressions_uniform d ps ts ht]
    rfl
termination_by structural _ ps _ _ => ps
end

theorem resolve_uniform {p : Passage} (available : f.resolveUse [] p ≠ .blocked) :
    g.resolveUse bs p = f.resolveUse [] p := by
  cases p with
  | apply ds d xs e ys outer =>
    rw [Frame.resolveUse] at available ⊢
    cases h : f.expressions [] e ys with
    | none => simp [h] at available
    | some values => rw [Frame.resolveUse, h, expressions_uniform f g bs e ys values h]
  | _ => rfl

/-- This includes the compatibility of the resolved operands with
movement. An unavailable operand always fails this universal test. -/
def uniformMove (f : Frame) (p : Passage) (origin use : ℕ) : Bool :=
  transports (f.resolveUse [] p) origin use

theorem uniformMove_iff (p : Passage) (origin use : ℕ) :
    uniformMove f p origin use ↔
      ∀ (g : Frame) (bs : Bindings) (t : Pattern), (g.resolveUse bs p).act t = moveBVars origin use t := by
  rw [uniformMove, transports_iff]
  refine ⟨?_, fun every => every f []⟩
  intro valid g bs t
  have available : f.resolveUse [] p ≠ .blocked := by
    intro impossible
    have atEmpty := valid (.collection .vec [] none)
    rw [impossible, moveBVars] at atEmpty
    split at atEmpty <;> cases atEmpty
  rw [resolve_uniform f g bs available]
  exact valid _

theorem uniformMove_refuted (p : Passage) (origin use : ℕ) :
    uniformMove f p origin use = false ↔
      ∃ t, (f.resolveUse [] p).act t ≠ moveBVars origin use t := by
  rw [uniformMove, ← Bool.not_eq_true, transports_iff, not_forall]

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
