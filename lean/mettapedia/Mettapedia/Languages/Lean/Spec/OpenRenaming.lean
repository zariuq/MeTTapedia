module

public import Mettapedia.Languages.Lean.Spec.NatWeakHead
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Naming the variables of a local context

Use the indices of a common context as names. This permits unrelated
variables in either scope and different orders of independent binders.
Entering a binder reserves zero and shifts the previous names. A
substitution by distinct variables preserves and reflects syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open NatWeakHead Lean4Lean

variable {ρ τ : Nat → Nat}

/-- The new bound variable is separate from all previously issued names. -/
def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

theorem up_injective (h : Function.Injective ρ) : Function.Injective (up ρ) := by
  intro i j
  cases i <;> cases j <;> simp [up, h.eq_iff]

def ren (ρ : Nat → Nat) : Expr → Expr := esubst (fun i => .bvar (ρ i))

theorem lifted (ρ : Nat → Nat) :
    Subst.lift (fun i => .bvar (ρ i)) = fun i => .bvar (up ρ i) := by
  funext i
  cases i <;> simp [up, Subst.lift, Expr.lift, Expr.lift_bvar]

theorem var (ρ : Nat → Nat) (i : Nat) : ren ρ (.bvar i) = .bvar (ρ i) := rfl
theorem sort (ρ : Nat → Nat) (u : VLevel) : ren ρ (.sort u) = .sort u := rfl
theorem const (ρ : Nat → Nat) (c : Name) (us : List VLevel) :
    ren ρ (.const c us) = .const c us := rfl
theorem lit (ρ : Nat → Nat) (l : _root_.Lean.Literal) : ren ρ (.lit l) = .lit l := rfl
theorem app (ρ : Nat → Nat) (f a : Expr) :
    ren ρ (.app f a) = .app (ren ρ f) (ren ρ a) := rfl
theorem proj (ρ : Nat → Nat) (t : Name) (n : Nat) (s : Expr) :
    ren ρ (.proj t n s) = .proj t n (ren ρ s) := rfl

theorem lam (ρ : Nat → Nat) (A b : Expr) :
    ren ρ (.lam A b) = .lam (ren ρ A) (ren (up ρ) b) := by
  simp only [ren, esubst, lifted]

theorem pi (ρ : Nat → Nat) (A B : Expr) :
    ren ρ (.forallE A B) = .forallE (ren ρ A) (ren (up ρ) B) := by
  simp only [ren, esubst, lifted]

theorem letE (ρ : Nat → Nat) (A v b : Expr) :
    ren ρ (.letE A v b) = .letE (ren ρ A) (ren ρ v) (ren (up ρ) b) := by
  simp only [ren, esubst, lifted]

theorem ren_id (e : Expr) : ren id e = e := esubst_id _

theorem compose (ρ τ : Nat → Nat) (e : Expr) :
    ren τ (ren ρ e) = ren (τ ∘ ρ) e := by
  unfold ren
  rw [esubst_comp]
  rfl

theorem closed (ρ : Nat → Nat) {e : Expr} (h : e.ClosedN 0) : ren ρ e = e :=
  closedN_esubst_zero h _

theorem ren_lift (ρ : Nat → Nat) (e : Expr) : ren (up ρ) e.lift = (ren ρ e).lift := by
  unfold ren
  rw [← lifted, lift_esubst]

theorem lift_eq (e : Expr) : e.lift = ren Nat.succ e := by
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
  rfl

theorem ren_inst (ρ : Nat → Nat) (b a : Expr) :
    (ren (up ρ) b).inst (ren ρ a) = ren ρ (b.inst a) := by
  unfold ren
  rw [← lifted, esubst_inst]

theorem ren_instL (ρ : Nat → Nat) (ls : List VLevel) (e : Expr) :
    ren ρ (e.instL ls) = (ren ρ e).instL ls :=
  instL_esubst _ _ _ (by intro i; rfl)

theorem ren_injective (h : Function.Injective ρ) : Function.Injective (ren ρ) := by
  intro e
  induction e generalizing ρ with
  | bvar i =>
    intro t eq
    cases t <;> simp [ren, esubst, h.eq_iff] at eq ⊢
    exact eq
  | sort | lit | const =>
    intro t eq
    cases t <;> simp only [ren, esubst] at eq ⊢ <;> first | contradiction | exact eq
  | app _ _ l r =>
    intro t eq
    cases t <;> simp only [app, var, sort, const, lit, lam, pi, letE, proj] at eq <;> try contradiction
    obtain ⟨a,b⟩ := Expr.app.inj eq
    rw [l h a, r h b]
  | lam _ _ l r | forallE _ _ l r =>
    intro t eq
    cases t <;> simp only [app, var, sort, const, lit, lam, pi, letE, proj] at eq <;> try contradiction
    simp only [Expr.lam.injEq, Expr.forallE.injEq] at eq
    rw [l h eq.1, r (up_injective h) eq.2]
  | letE _ _ _ l v r =>
    intro t eq
    cases t <;> simp only [app, var, sort, const, lit, lam, pi, letE, proj] at eq <;> try contradiction
    obtain ⟨a,b,c⟩ := Expr.letE.inj eq
    rw [l h a, v h b, r (up_injective h) c]
  | proj _ _ _ ih =>
    intro t eq
    cases t <;> simp only [app, var, sort, const, lit, lam, pi, letE, proj] at eq <;> try contradiction
    obtain ⟨rfl,rfl,v⟩ := Expr.proj.inj eq
    rw [ih h v]

theorem ren_eqB (h : Function.Injective ρ) (x y : Expr) :
    (ren ρ x).eqB (ren ρ y) = x.eqB y := by
  apply Bool.eq_iff_iff.mpr
  rw [Expr.eqB_iff, Expr.eqB_iff, (ren_injective h).eq_iff]

/-- At position zero of a product body, the projection guard sees
the same dependency after the outer variables have been renamed. -/
theorem occurrence (ρ : Nat → Nat) (e : Expr) (i : Nat)
    (fixes : ∀ j, ρ j = i ↔ j = i) :
    (ren ρ e).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i ρ with
  | bvar j =>
    apply Bool.eq_iff_iff.mpr
    simp only [var, Expr.hasLooseBVar, beq_iff_eq, fixes]
  | app _ _ f a => simp only [app, Expr.hasLooseBVar, f ρ i fixes, a ρ i fixes]
  | lam _ _ a b | forallE _ _ a b =>
    have step : ∀ j, up ρ j = i+1 ↔ j = i+1 := by
      intro j
      cases j <;> simp [up, fixes]
    simp only [lam, pi, Expr.hasLooseBVar, a ρ i fixes, b (up ρ) (i+1) step]
  | letE _ _ _ a v b =>
    have step : ∀ j, up ρ j = i+1 ↔ j = i+1 := by
      intro j
      cases j <;> simp [up, fixes]
    simp only [letE, Expr.hasLooseBVar, a ρ i fixes, v ρ i fixes, b (up ρ) (i+1) step]
  | proj _ _ _ ih => exact ih ρ i fixes
  | sort | lit | const => rfl

theorem uses (ρ : Nat → Nat) (e : Expr) :
    (ren (up ρ) e).hasLooseBVar 0 = e.hasLooseBVar 0 := by
  apply occurrence
  intro j
  cases j <;> simp [up]

end Mettapedia.Languages.Lean.Spec.OpenTerms
