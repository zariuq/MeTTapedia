module

public import Mettapedia.Machines.Places.DirectionalCast

/-!
# Retaining only reachable entries of a substitution

Environments are ordered from the newest binder outwards. A residual that
is closed after the first m slots depends only on these slots, including
when the residual is beneath further binders. The origin can then change
as well. The bound concerns loose variables of this residual, with its own
binders subtracted.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Places.RetainedEnvironment

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Machines.Places.LeanExpr

/-- Two substitutions whose accessible entries agree give the same result.
Neither the unused suffix nor the outer shift need agree. -/
theorem substAll_agree {e : Expr} {m j : Nat} {xs ys : List Expr}
    (closed : e.ClosedN (m + j)) (present : m ≤ xs.length)
    (agree : ∀ i < m, xs[i]? = ys[i]?) (k l : Nat) :
    e.substAll xs k j = e.substAll ys l j := by
  induction e generalizing j with
  | bvar i =>
    rw [Expr.substAll_bvar,Expr.substAll_bvar]
    by_cases h : i < j
    · simp [h]
    · change i < m + j at closed
      have hm : i - j < m := by omega
      rw [ite_eq_right h,ite_eq_right h,← agree _ hm,
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hm present)]
      rfl
  | sort | const | lit => rfl
  | app _ _ ihf iha => exact congrArg₂ Expr.app (ihf closed.1) (iha closed.2)
  | lam _ _ iha ihb =>
    exact congrArg₂ Expr.lam (iha closed.1) (ihb (by simpa [Nat.add_assoc] using closed.2))
  | forallE _ _ iha ihb =>
    exact congrArg₂ Expr.forallE (iha closed.1) (ihb (by simpa [Nat.add_assoc] using closed.2))
  | letE _ _ _ iha ihv ihb =>
    rw [Expr.substAll,Expr.substAll,iha closed.1,ihv closed.2.1,
        ihb (by simpa [Nat.add_assoc] using closed.2.2)]
  | proj _ _ _ ih => exact congrArg (Expr.proj _ _) (ih closed)

theorem substAll_prefix {e : Expr} {xs : List Expr} {j : Nat}
    (closed : e.ClosedN (xs.length + j)) (ys : List Expr) (k l : Nat) :
    e.substAll (xs ++ ys) k j = e.substAll xs l j := by
  apply substAll_agree closed (by simp) _ k l
  exact fun _ h => List.getElem?_append_left h

/-- When the bound exceeds the number of supplied arguments the entire
environment stays live. This case must keep its original outer shift. -/
theorem substAll_take {e : Expr} {m j : Nat} (closed : e.ClosedN (m + j))
    (xs : List Expr) (k : Nat) :
    e.substAll (xs.take m) k j = e.substAll xs k j := by
  rcases Nat.le_total xs.length m with h | h
  · rw [List.take_of_length_le h]
  · have cl : e.ClosedN ((xs.take m).length + j) := by
      simpa only [List.length_take, Nat.min_eq_left h] using closed
    have result := substAll_prefix cl (xs.drop m) k k
    rw [List.take_append_drop] at result
    exact result.symm

variable {B Node : Type} {d m orig : Nat} {node : Node} {env : List (Place Node ExprHead)}

theorem trim_valid (valid : (Place.clos node env orig).Valid exprSyntax d) :
    (Place.clos node (env.take m) orig).Valid exprSyntax d := by
  simp only [Place.Valid,Place.wf_clos,Place.wellShaped_clos] at *
  exact ⟨⟨valid.1.1, fun q h => valid.1.2 q (List.mem_of_mem_take h)⟩,
    fun q h => valid.2 q (List.mem_of_mem_take h)⟩

theorem trim_closure (v : Backing exprSyntax B Node) (b : B)
    (closed : (v.denoteNode b node).ClosedN m) :
    denoteAt v b d (.clos node (env.take m) orig) = denoteAt v b d (.clos node env orig) := by
  rw [denoteAt_clos_eq_substAll,denoteAt_clos_eq_substAll,List.map_take]
  exact substAll_take (m := m) (j := 0) closed _ _

/-- The dropped assignment really matters at the first unprotected
index. Both substitutions retain the innermost attached variable. -/
example : (Expr.bvar 1).substAll [.bvar 0,.bvar 3] 0 ≠
    (Expr.bvar 1).substAll [.bvar 0] 0 := by decide

end Mettapedia.Machines.Places.RetainedEnvironment
