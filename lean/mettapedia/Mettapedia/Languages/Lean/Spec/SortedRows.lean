module

public import Mettapedia.Languages.Lean.Spec.SortedCode

/-!
# Reading a closure through its chosen representative

The stored text need not be dense. It may be any earlier text with
the same increasing-slot code. Reading the row at that representative
gives the exact substitution, including below local definitions.
The same construction works for a row of child-to-parent addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open NatWeakHead OpenTerms

variable {V : Type} {e f : Expr} {ρ : Nat → Nat}

def pack (e : Expr) (env : Nat → V) : Closure V :=
  ⟨code e,(ascending e).map env⟩

theorem read (draw : V → Expr) (e : Expr) (env : Nat → V) :
    (pack e env).read draw = esubst (draw ∘ env) e := by
  apply (retarget e (position (ascending e)) (draw ∘ env)
    (lookup (((ascending e).map env).map draw) 0)).mpr
  intro i used
  have live := (ascending_iff e i).mpr used
  simp only [position,lookup,List.getElem?_map,List.getElem?_idxOf live,
    Option.map_some,Option.getD_some,Function.comp_apply]

theorem ranks_equal (same : code e = code f) :
    (ascending e).map (transfer e f) = ascending f := by
  rw [← renamed (transfer_increasing same),recover same]

/-- Supply the original row to any chosen representative. The
default for a missing slot is never used in the readback. -/
theorem representative (same : code e = code f) (draw : V → Expr)
    (env : Nat → V) (defaultValue : Subst) :
    esubst (restore f draw ((ascending e).map env) defaultValue) f = esubst (draw ∘ env) e := by
  have row : (ascending f).map (env ∘ transfer f e) = (ascending e).map env := by
    rw [← List.map_map,ranks_equal same.symm]
  rw [← row,restore_exact]
  have atF := congrArg (esubst (draw ∘ env)) (recover same.symm)
  exact ((retarget f (transfer f e) (draw ∘ env ∘ transfer f e) (draw ∘ env)).mpr
    (fun _ _ => rfl)).symm.trans atF

theorem pack_iff (left right : Nat → V) :
    pack e left = pack f right ↔
      code e = code f ∧ ∀ i, e.hasLooseBVar i = true → left i = right (transfer e f i) := by
  simp only [pack,Closure.mk.injEq]
  apply and_congr_right
  intro same
  rw [← ranks_equal same,List.map_map,List.map_inj_left]
  simp only [ascending_iff,Function.comp_apply]

theorem value_iff (draw : V → Expr) (faithful : Function.Injective draw)
    (same : code e = code f) (left right : Nat → V) :
    pack e left = pack f right ↔ esubst (draw ∘ left) e = esubst (draw ∘ right) f := by
  rw [pack_iff,and_iff_right same]
  conv_rhs => rw [eq_comm]; lhs; rw [← recover same]
  rw [retarget]
  simp only [Function.comp_apply,faithful.eq_iff,eq_comm]

theorem literal (inc : Increasing (ascending e) ρ) :
    pack e ρ = pack (ren ρ e) id := by
  simp only [pack,invariant inc,renamed inc,List.map_id]

theorem ranks_read (e : Expr) (ρ : Nat → Nat) : (pack e ρ).read Expr.bvar = ren ρ e :=
  read _ _ _

theorem addresses {τ : Nat → Nat} (left : Increasing (ascending e) ρ)
    (right : Increasing (ascending f) τ) :
    pack e ρ = pack f τ ↔ ren ρ e = ren τ f := by
  constructor
  · intro h
    exact (ranks_read e ρ).symm.trans ((congrArg (Closure.read Expr.bvar) h).trans (ranks_read f τ))
  · intro h
    rw [literal left,literal right,h]

/-- An arbitrary permutation changes this representation, while the
occurrence layout can still make the two codes coincide. -/
theorem reversal :
    let a := Expr.app (.bvar 0) (.bvar 1)
    let b := Expr.app (.bvar 1) (.bvar 0)
    body a = body b ∧ ascending a = ascending b ∧ code a ≠ code b ∧
      (pack a id).read Expr.bvar ≠ (pack b id).read Expr.bvar := by
  decide +kernel

theorem gaps :
    let a := Expr.lam (.bvar 2) (.app (.bvar 0) (.bvar 66))
    let b := Expr.lam (.bvar 7) (.app (.bvar 0) (.bvar 102))
    code a = code b ∧ transfer a b 2 = 7 ∧ transfer a b 65 = 101 ∧
      code a = .lam (.bvar 0) (.app (.bvar 0) (.bvar 2)) := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
