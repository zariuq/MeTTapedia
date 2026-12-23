module

public import Mathlib.Data.Nat.Notation
public import Mettapedia.Languages.Lean.Spec.Telescope

/-!
# Walking along a telescope is substitution

The specification states the type of a projection by a walk along the constructor's type `∀ Δ, B`: the type before the
first step is `∀ Δ, B` at the given universe levels, each step takes the type `∀ x : D, R` apart, and the next type is
`R` with the step's argument put in for `x` (`Walk`). Nothing is lost or gained against substitution:

* before step `k` the type is `∀ Δ', B`, where `Δ'` is `Δ` from position `k` on, with the first `k` arguments put in
  for the variables bound before (`Walk.type`);
* the domain of step `k` is the type at position `k` of `Δ` with the first `k` arguments put in (`Walk.domain`), and
  the body of step `k` has its variable exactly when the rest of the telescope has it (`Walk.depends`);
* a walk with any number of arguments up to the length of `Δ` exists (`walk_exists`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel substArgs)

/-! ## Substitution under binders -/

/-- Put arguments in for the outer variables of a term that has `d` further variables, bound more recently. The first
argument is for the outermost variable. -/
def substArgsAt (d : ℕ) (B : Expr) : List Expr → Expr
  | [] => B
  | a :: as => substArgsAt d (B.inst a (as.length + d)) as

theorem substArgsAt_zero : ∀ (B : Expr) (as : List Expr), substArgsAt 0 B as = B.substArgs as
  | _, [] => rfl
  | B, a :: as => substArgsAt_zero (B.inst a as.length) as

theorem substArgsAt_forallE (d : ℕ) : ∀ (A B : Expr) (as : List Expr),
    substArgsAt d (.forallE A B) as = .forallE (substArgsAt d A as) (substArgsAt (d + 1) B as)
  | _, _, [] => rfl
  | A, B, a :: as => substArgsAt_forallE d (A.inst a (as.length + d)) (B.inst a (as.length + d + 1)) as

/-- The last argument is put in for the innermost variable after the others. -/
theorem substArgs_append_one : ∀ (B : Expr) (as : List Expr) (a : Expr),
    B.substArgs (as ++ [a]) = (substArgsAt 1 B as).inst a
  | _, [], _ => rfl
  | B, b :: as, a => by
    rw [List.cons_append, Expr.substArgs_cons, substArgs_append_one, List.length_append]
    rfl

theorem hasLooseBVar_substArgsAt {d j : ℕ} (below : j < d) :
    ∀ (B : Expr) (as : List Expr), (substArgsAt d B as).hasLooseBVar j = B.hasLooseBVar j
  | _, [] => rfl
  | B, a :: as => (hasLooseBVar_substArgsAt below _ as).trans (Expr.hasLooseBVar_inst_lt B a (by omega))

/-! ## The walk -/

/-- **The walk along `∀ Δ, B`** at the levels `ls` with the first `n` of the arguments `args`: the types before each
step, and the domain and the body that each step finds, as the specification writes them. -/
structure Walk (ls : List VLevel) (Δ : List Expr) (B : Expr) (args : List Expr) (n : ℕ)
    (types domains bodies : List Expr) : Prop where
  types_length : types.length = n + 1
  domains_length : domains.length = n
  bodies_length : bodies.length = n
  start : types[0]? = some ((forallTel Δ B).instL ls)
  step : ∀ k : Fin n,
    types[k.val]? = some (.forallE (domains.getD k.val (.sort .zero)) (bodies.getD k.val (.sort .zero)))
  next : ∀ k : Fin n,
    types[k.val + 1]? = some ((bodies.getD k.val (.sort .zero)).inst (args.getD k.val (.sort .zero)))

section Walk

variable {ls : List VLevel} {Δ : List Expr} {B : Expr} {args : List Expr} {n : ℕ} {types domains bodies : List Expr}

/-- The type before step `k`, by substitution. -/
def typeAt (ls : List VLevel) (Δ : List Expr) (B : Expr) (args : List Expr) (k : ℕ) : Expr :=
  ((forallTel (Δ.drop k) B).instL ls).substArgs (args.take k)

/-- The domain at step `k`, by substitution. -/
def domainAt (ls : List VLevel) (Δ args : List Expr) (k : ℕ) : Expr :=
  ((Δ.getD k (.sort .zero)).instL ls).substArgs (args.take k)

/-- The body at step `k`, by substitution. -/
def bodyAt (ls : List VLevel) (Δ : List Expr) (B : Expr) (args : List Expr) (k : ℕ) : Expr :=
  substArgsAt 1 ((forallTel (Δ.drop (k + 1)) B).instL ls) (args.take k)

theorem typeAt_step {k : ℕ} (inside : k < Δ.length) :
    typeAt ls Δ B args k = .forallE (domainAt ls Δ args k) (bodyAt ls Δ B args k) := by
  have here : Δ.getD k (.sort .zero) = Δ[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
  rw [typeAt, domainAt, bodyAt, here, List.drop_eq_getElem_cons inside, Expr.forallTel_cons, Expr.instL,
    ← substArgsAt_zero, substArgsAt_forallE, substArgsAt_zero]

theorem typeAt_next {k : ℕ} (inside : k < args.length) :
    typeAt ls Δ B args (k + 1) = (bodyAt ls Δ B args k).inst (args.getD k (.sort .zero)) := by
  have here : args.getD k (.sort .zero) = args[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
  rw [typeAt, bodyAt, here, List.take_succ_eq_append_getElem inside, substArgs_append_one]

/-- **A walk substitutes**: the type before step `k`. -/
theorem Walk.type (walk : Walk ls Δ B args n types domains bodies) (inΔ : n ≤ Δ.length) (inArgs : n ≤ args.length) :
    ∀ k ≤ n, types[k]? = some (typeAt ls Δ B args k)
  | 0, _ => walk.start.trans (by rw [typeAt, List.drop_zero, List.take_zero, Expr.substArgs_nil])
  | k + 1, small => by
    have before := walk.type inΔ inArgs k (by omega)
    rw [typeAt_step (by omega), walk.step ⟨k, by omega⟩] at before
    injection Option.some.inj before with _ body
    rw [walk.next ⟨k, by omega⟩, typeAt_next (by omega), ← body]

/-- The domain and the body of step `k`. -/
theorem Walk.parts (walk : Walk ls Δ B args n types domains bodies) (inΔ : n ≤ Δ.length) (inArgs : n ≤ args.length)
    {k : ℕ} (small : k < n) : domains.getD k (.sort .zero) = domainAt ls Δ args k ∧
      bodies.getD k (.sort .zero) = bodyAt ls Δ B args k := by
  have before := walk.type inΔ inArgs k (by omega)
  rw [typeAt_step (by omega), walk.step ⟨k, small⟩] at before
  injection Option.some.inj before with domain body
  exact ⟨domain, body⟩

/-- **The domain after the last step** of a walk that does not use up the telescope. -/
theorem Walk.final (walk : Walk ls Δ B args n types domains bodies) (inΔ : n < Δ.length) (inArgs : n ≤ args.length)
    {F R : Expr} (last : types[n]? = some (.forallE F R)) : F = domainAt ls Δ args n := by
  have before := walk.type (Nat.le_of_lt inΔ) inArgs n (Nat.le_refl n)
  rw [typeAt_step inΔ, last] at before
  injection Option.some.inj before

/-- **A step's body has its variable** exactly when the rest of the telescope has it, as declared. -/
theorem bodyAt_depends (k : ℕ) :
    (bodyAt ls Δ B args k).hasLooseBVar 0 = (forallTel (Δ.drop (k + 1)) B).hasLooseBVar 0 := by
  rw [bodyAt, hasLooseBVar_substArgsAt (by omega), Expr.hasLooseBVar_instL]

/-- **Every walk exists**: substitution gives its types, domains and bodies. -/
theorem walk_exists (inΔ : n ≤ Δ.length) (inArgs : n ≤ args.length) :
    Walk ls Δ B args n ((List.range (n + 1)).map (typeAt ls Δ B args)) ((List.range n).map (domainAt ls Δ args))
      ((List.range n).map (bodyAt ls Δ B args)) := by
  have at_types {k : ℕ} (small : k < n + 1) :
      ((List.range (n + 1)).map (typeAt ls Δ B args))[k]? = some (typeAt ls Δ B args k) := by
    rw [List.getElem?_map, List.getElem?_range small, Option.map_some]
  have at_parts (f : ℕ → Expr) {k : ℕ} (small : k < n) : ((List.range n).map f).getD k (.sort .zero) = f k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range small, Option.map_some, Option.getD_some]
  refine ⟨by simp, by simp, by simp, ?_, fun k => ?_, fun k => ?_⟩
  · rw [at_types (by omega), typeAt, List.drop_zero, List.take_zero, Expr.substArgs_nil]
  · rw [at_types (by omega), at_parts _ k.isLt, at_parts _ k.isLt, typeAt_step (by omega)]
  · rw [at_types (by omega), at_parts _ k.isLt, typeAt_next (by omega)]

end Walk

/-! ## One example

Along `(α : Type) (a : α), α` with the arguments `Nat` and `n` the second type is `(a : Nat) → Nat`, its domain is
`Nat`, and the rest of the telescope mentions `α` and does not mention `a`. -/

namespace WalkExample

/-- The telescope `(α : Type) (a : α)`. -/
def tel : List Expr := [.sort (.succ .zero), .bvar 0]

theorem second_type (nat n : Expr) (closed : nat.ClosedN 0) : typeAt [] tel (.bvar 1) [nat, n] 1 =
    .forallE nat nat := by
  show Expr.forallE (nat.liftN 0) (nat.liftN 1) = _
  rw [closed.liftN_eq (Nat.le_refl 0), closed.liftN_eq (Nat.le_refl 0)]

theorem first_is_mentioned : (forallTel (tel.drop 1) (.bvar 1)).hasLooseBVar 0 = true := rfl

theorem second_is_not_mentioned : (forallTel (tel.drop 2) (.bvar 1)).hasLooseBVar 0 = false := rfl

end WalkExample

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
