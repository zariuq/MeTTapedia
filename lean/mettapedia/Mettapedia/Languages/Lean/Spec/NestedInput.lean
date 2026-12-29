module

public import Mettapedia.Languages.Lean.Spec.NestedScope

/-!
# Uniform occurrences in the undeformed constructor telescopes
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- Failures during expansion. Inference is partial and has a separate
failure from a malformed constructor or a depleted work queue. -/
inductive Error where
  | source
  | localParameter
  | container
  | constructor
  | exhausted
  | missingCopy
  | positivity
  | inference
  deriving Repr, DecidableEq

/-- At the parameter prefix check the whole application, without treating
its partially applied subterms as additional occurrences. An overapplication
is visited again one argument down, so every index is inspected. -/
def prefixCheck (src : InductDecl) (k : Nat) (e : Expr) : Option Bool :=
  let (f, xs) := e.unApp
  match f with
  | .const n us =>
    if src.typeNames.any (nameEqB · n) && decide (xs.length ≤ src.nparams) then
      some (decide (src.nparams ≤ k ∧ us = VLevel.params src.uvars ∧
        xs = bvarsFrom (k - src.nparams) src.nparams))
    else none
  | _ => none

/-- Syntactic uniformity, checked before reducing or erasing any argument. -/
def uniform (src : InductDecl) : Nat → Expr → Bool
  | k, .const n us => (prefixCheck src k (.const n us)).getD true
  | k, .app f a =>
    (prefixCheck src k (.app f a)).getD (uniform src k f && uniform src k a)
  | k, .lam A b | k, .forallE A b => uniform src k A && uniform src (k+1) b
  | k, .letE A v b => uniform src k A && uniform src k v && uniform src (k+1) b
  | k, .proj _ _ s => uniform src k s
  | _, _ => true

theorem appN_unApp (e : Expr) : appN e.unApp.1 e.unApp.2 = e := by
  induction e with
  | app f a ih => simp only [unApp, appN_append, appN_cons, appN_nil, ih]
  | _ => rfl

private theorem prefixCheck_const {src : InductDecl} {n : Name} (hn : n ∈ src.typeNames)
    (k : Nat) (us : List VLevel) (xs : List Expr) :
    prefixCheck src k (appN (.const n us) xs) =
      if xs.length ≤ src.nparams then
        some (decide (src.nparams ≤ k ∧ us = VLevel.params src.uvars ∧
          xs = bvarsFrom (k - src.nparams) src.nparams))
      else none := by
  have hit : src.typeNames.any (nameEqB · n) = true :=
    List.any_eq_true.mpr ⟨n, hn, nameEqB_iff.mpr rfl⟩
  simp [prefixCheck, unApp_appN, unApp, hit]

theorem uniform_prefix {src : InductDecl} {n : Name} (hn : n ∈ src.typeNames)
    (k : Nat) (us : List VLevel) {xs : List Expr} (len : xs.length ≤ src.nparams) :
    uniform src k (appN (.const n us) xs) = true ↔
      src.nparams ≤ k ∧ us = VLevel.params src.uvars ∧
      xs = bvarsFrom (k - src.nparams) src.nparams := by
  have eq := prefixCheck_const hn k us xs
  rw [ite_eq_left len] at eq
  rw [← List.reverse_reverse xs] at eq ⊢
  generalize xs.reverse = back at eq ⊢
  cases back with
  | nil =>
    rw [List.reverse_nil, appN_nil] at eq ⊢
    simp only [uniform, eq, Option.getD_some, decide_eq_true_eq]
  | cons a ys =>
    rw [List.reverse_cons, appN_append, appN_cons, appN_nil] at eq ⊢
    simp only [uniform, eq, Option.getD_some, decide_eq_true_eq]

/-- Every residual index must itself be uniform, even under an erased
nested parameter. The application at the parameter prefix is exact. -/
theorem uniform_spine {src : InductDecl} {n : Name} (hn : n ∈ src.typeNames)
    (k : Nat) (us : List VLevel) {xs : List Expr} (len : xs.length = src.nparams)
    (indices : List Expr) :
    uniform src k (appN (.const n us) (xs ++ indices)) = true ↔
      src.nparams ≤ k ∧ us = VLevel.params src.uvars ∧
      xs = bvarsFrom (k - src.nparams) src.nparams ∧ (∀ i ∈ indices, uniform src k i = true) := by
  rw [← List.reverse_reverse indices]
  generalize indices.reverse = back
  induction back with
  | nil => simp [uniform_prefix hn k us (Nat.le_of_eq len)]
  | cons a ys ih =>
    have eq := prefixCheck_const hn k us (xs ++ ys.reverse ++ [a])
    rw [ite_eq_right (by simp [len]), appN_append, appN_cons, appN_nil] at eq
    rw [List.reverse_cons, ← List.append_assoc, appN_append, appN_cons, appN_nil, uniform, eq]
    simp [ih, and_assoc, or_imp, forall_and]

/-- Preflight on the declared types, before any nested parameter disappears.
The parameter count of every constructor must agree with the source block. -/
def SourceOK (src : InductDecl) : Prop :=
  src.norig = src.ntypes ∧ 0 < src.ntypes ∧
  (∀ t ∈ src.types, reservedName t.name = false ∧ reserved t.type = false ∧
      t.type.ClosedN 0 ∧ t.type.LevelWF src.uvars) ∧
  (∀ p ∈ src.ctors, p.2.params.length = src.nparams ∧ reservedName p.2.name = false ∧
      reserved (src.ctorType p.1 p.2) = false ∧ (src.ctorType p.1 p.2).ClosedN 0 ∧
      (src.ctorType p.1 p.2).LevelWF src.uvars ∧ uniform src 0 (src.ctorType p.1 p.2) = true)

instance (src : InductDecl) : Decidable (SourceOK src) := by
  unfold SourceOK
  infer_instance

end Mettapedia.Languages.Lean.Spec.Nested
