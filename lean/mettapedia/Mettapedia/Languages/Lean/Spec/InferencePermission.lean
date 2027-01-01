module

public import Mettapedia.Languages.Lean.Spec.SourcePermission

/-!
# Computing the least permission for a successful inference

The same result can serve all three modes. Type inference at the
greatest permission gives the result, and an independent bound on its
constant lookups tells exactly where to return it. The bound includes
the constructor terms expanded by the literal rules.

These are results for the syntactic procedure `Spec.infer`. Its failure
does not by itself refute a declarative typing judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

/-- All direct names and the extra names introduced by expansions up
to this depth. A term which is not yet reached retains its direct bound. -/
def demand (E : Env) : Nat → Expr → Nat
  | 0, t => bound E (names t)
  | _+1, .const c _ => lookup E c
  | k+1, .app f a | k+1, .lam f a | k+1, .forallE f a =>
    max (demand E k f) (demand E k a)
  | k+1, .letE A v b =>
    max (max (demand E k A) (demand E k v)) (demand E k b)
  | k+1, .lit (.natVal n) => demand E k (natLitToConstructor n)
  | k+1, .lit (.strVal s) => max (lookup E stringName) (demand E k (strLitToConstructor s))
  | _+1, t => bound E (names t)

theorem direct_le (E : Env) (k : Nat) (t : Expr) : bound E (names t) ≤ demand E k t := by
  induction k generalizing t with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    cases t with
    | lit l => cases l <;> simp [names, bound]
    | app f a | lam f a | forallE f a =>
      simp only [names, bound_append, demand]
      have hf := ih f
      have ha := ih a
      omega
    | letE A v b =>
      simp only [names, bound_append, demand]
      have hA := ih A
      have hv := ih v
      have hb := ih b
      omega
    | _ => simp [names, bound, demand]

variable {ext : Bool} {E : Env} {U : Nat} {s : DefinitionSafety} {k : Nat}
  {Γ : List LocalDecl} {t A : Expr}

/-- Factoring out the permission test preserves both outcomes for every
fuel depth and every environment, including environments missing names. -/
theorem factor (ext : Bool) (E : Env) (U : Nat) (s : DefinitionSafety)
    (k : Nat) (Γ : List LocalDecl) (t : Expr) :
    infer ext E U s k Γ t =
      if demand E k t ≤ rank s then infer ext E U .unsafe k Γ t else none := by
  induction k generalizing Γ t with
  | zero => simp [infer]
  | succ k ih =>
    cases t with
    | bvar | sort => simp [infer, demand, names, bound]
    | proj => simp [infer]
    | const n ls =>
      cases h : E.lookup n with
      | none => simp [infer, h]
      | some ci =>
        by_cases ok : constAllowed s ci <;> simp [infer, demand, lookup, h, required, greatest, ok]
    | app f a =>
      by_cases fn : demand E k f ≤ rank s <;> by_cases arg : demand E k a ≤ rank s <;>
        simp [infer, demand, ih, Nat.max_le, fn, arg]
      split <;> simp
    | lam a b =>
      by_cases dom : demand E k a ≤ rank s <;> by_cases body : demand E k b ≤ rank s <;>
        simp [infer, demand, ih, Nat.max_le, dom, body]
      split <;> simp
    | forallE a b =>
      by_cases dom : demand E k a ≤ rank s <;> by_cases body : demand E k b ≤ rank s <;>
        simp [infer, demand, ih, Nat.max_le, dom, body] <;> split <;> simp_all
    | letE a v b =>
      by_cases dom : demand E k a ≤ rank s <;> by_cases val : demand E k v ≤ rank s <;>
        by_cases body : demand E k b ≤ rank s <;>
        simp [infer, demand, ih, Nat.max_le, dom, val, body]
      all_goals split <;> simp_all
      all_goals split <;> simp_all
    | lit l =>
      cases l with
      | natVal n =>
        cases h : E.lookup natName <;> by_cases ok : demand E k (natLitToConstructor n) ≤ rank s <;>
          simp [infer, demand, h, ih, ok]
      | strVal str =>
        cases h : E.lookup stringName with
        | none => simp [infer, h]
        | some ci =>
          by_cases ok : constAllowed s ci <;>
            by_cases body : demand E k (strLitToConstructor str) ≤ rank s <;>
            simp [infer, demand, lookup, h, required, greatest, ih, Nat.max_le, ok, body]

theorem minimum (highest : infer ext E U .unsafe k Γ t = some A) :
    infer ext E U s k Γ t = some A ↔ demand E k t ≤ rank s := by
  rw [factor, highest]
  split <;> simp_all

/-- In particular, even a dead let value with a forbidden constant
prevents successful inference at every fuel depth. -/
theorem denied (denial : rank s < bound E (names t)) :
    infer ext E U s k Γ t = none := by
  rw [factor, ite_eq_right (Nat.not_le.mpr (Nat.lt_of_lt_of_le denial (direct_le E k t)))]

theorem source_denied {us : List Name} {depth : Nat} {e : _root_.Lean.Expr}
    (readable : read us depth e = some t) (denial : rank s < raw E e) :
    infer ext E U s k Γ t = none := by
  rw [read_bound readable] at denial
  exact denied denial

end Mettapedia.Languages.Lean.Spec.Source.Permission
