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
