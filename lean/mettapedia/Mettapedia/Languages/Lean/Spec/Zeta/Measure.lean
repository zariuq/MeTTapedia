module

public import Mettapedia.Languages.Lean.Spec.Zeta.Composition

/-!
# A decreasing measure for shared expansion

Substituting a normalized value into many occurrences can increase
the size of the syntax. It preserves the number of unexpanded lets.
Between let contractions, descending under binders decreases height,
which is independent of the numbers assigned to bound variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Zeta


variable {ρ τ : Values} {Γ Δ : List Expr} {P Q : Test} {e x f A v b : Expr}
  {n k m j : Nat}


def count : Expr → Nat
  | .app a b | .lam a b | .forallE a b => count a + count b
  | .letE a v b => count a + count v + count b + 1
  | .proj _ _ x => count x
  | _ => 0

def height : Expr → Nat
  | .app a b | .lam a b | .forallE a b => max (height a) (height b) + 1
  | .letE a v b => max (height a) (max (height v) (height b)) + 1
  | .proj _ _ x => height x + 1
  | _ => 0

theorem count_lift (e : Expr) (n k : Nat) : count (e.liftN n k) = count e := by
  induction e generalizing k <;> simp [Expr.liftN,count, *]

theorem height_lift (e : Expr) (n k : Nat) : height (e.liftN n k) = height e := by
  induction e generalizing k <;> simp [Expr.liftN,height, *]

theorem count_clear {e : Expr} (no : clear e = true) : count e = 0 := by
  induction e with
  | app _ _ l r | lam _ _ l r | forallE _ _ l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp no
    rw [count,l hl,r hr]
  | letE => cases no
  | proj _ _ _ ih => exact ih no
  | _ => rfl

theorem count_filled {args : List Expr} (ok : ∀ x ∈ args, clear x = true)
    (e : Expr) (i : Nat) : count (e.substAll args 0 i) = count e := by
  induction e generalizing i with
  | bvar v =>
    rw [Expr.substAll_bvar]
    split
    · rfl
    cases which : args[v-i]? with
    | none => rfl
    | some x => exact (count_lift x i 0).trans (count_clear (ok x (List.mem_of_getElem? which)))
  | _ => simp [Expr.substAll,count, *]

theorem size_changes :
    ∃ (e v : Expr), clear v = true ∧ height e < height (e.substAll [v] 0) ∧
      count e = count (e.substAll [v] 0) :=
  ⟨.app (.bvar 0) (.bvar 0),.lam (.sort .zero) (.bvar 0),rfl,by decide,rfl⟩

end Mettapedia.Languages.Lean.Spec.Zeta

