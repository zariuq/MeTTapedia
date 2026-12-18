module

public import Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-!
# Scoped Binder-Apart MM0 Encoding for Non-Empty Contexts (`push`)

Extends `ApartEncoding` to judgments `Γ ⊢ l ≡ r : A` in a non-empty de Bruijn context
`Γ : List VExpr` (head = innermost binder, matching `Lean4Lean.VEnv.IsDefEq`).

Variable layout under `pubCtx bound` (with `0 = E : world`, `1 .. H` reserved for closed
world hypotheses `hs`):
- `H + 1 .. H + Γ.length`: pushed scope variables (`H + 1` = outermost `bvar (Γ.length - 1)`,
  `H + Γ.length` = innermost `bvar 0`);
- `H + Γ.length + 1 .. H + Γ.length + scopeBinderCount Γ`: internal `lam`/`pi` binders inside
  the types of `Γ`;
- `H + Γ.length + 1 + scopeBinderCount Γ ..`: internal `lam`/`pi` binders inside `l`, `r`, `A`.

This layout guarantees:
1. Every pushed variable `H + j + 1` is strictly disjoint from its prefix scope and type
   (satisfying `core.mm0`'s `here`/`there` DV constraints);
2. Every variable in `scopeApart H Γ` and `exprApartInScope H Γ e` is strictly above `H`,
   completely disjoint from closed world-hypothesis binders `1 .. H`;
3. Exact `Binding.Reads` readback (`exprApartInScope_reads`) and full injectivity on
   `(U, Γ, l, r, A)` (`judgmentApartInScope_injective`).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding

open Lean4Lean Kernel
open Mettapedia.Tools.Formats.Lean
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding

/-- Maximum internal `lam`/`forallE` binder nesting depth across all types in `Γ`. -/
def scopeBinderCount : List VExpr → Nat
  | [] => 0
  | A :: Γ => max (scopeBinderCount Γ) (binderCount A)

/-- Substitution mapping de Bruijn index `i < k` to pushed scope variable `H + k - i`
(`i = k - 1` outermost → `H + 1`, `i = 0` innermost → `H + k`). -/
def scopeVarSubst (H k : Nat) : Nat → Term :=
  fun i => .var (H + k - i)

/-- Encode `Γ` (head = innermost) pushing variables `H + 1 .. H + Γ.length` and allocating
scoped internal binders starting from `next` (reused across entries of `Γ`). -/
def scopeApartAux (H next : Nat) : List VExpr → Term × Nat
  | [] => (op .empty, next)
  | A :: Γ =>
    let (tG, n1) := scopeApartAux H next Γ
    let (tA, n2) := apartTerm (scopeVarSubst H Γ.length) next A
    (op .push [tG, .var (H + Γ.length + 1), tA], max n1 n2)

theorem scopeApartAux_snd (H next : Nat) (Γ : List VExpr) :
    (scopeApartAux H next Γ).2 = next + scopeBinderCount Γ := by
  induction Γ generalizing next with
  | nil => simp [scopeApartAux, scopeBinderCount]
  | cons A Γ ih =>
    simp only [scopeApartAux, scopeBinderCount, apartTerm_snd, ih]
    omega

/-- Binder-apart MM0 `scope` encoding `Γ` above `H` world-hypothesis slots. -/
def scopeApart (H : Nat) (Γ : List VExpr) : Term :=
  (scopeApartAux H (H + Γ.length + 1) Γ).1

/-- Binder-apart MM0 `expr` encoding `e` (closed under `Γ.length`) in `scopeApart H Γ`,
reusing scoped internal binder slots starting at `H + Γ.length + 1`. -/
def exprApartInScope (H : Nat) (Γ : List VExpr) (e : VExpr) : Term :=
  (apartTerm (scopeVarSubst H Γ.length) (H + Γ.length + 1) e).1

/-- Binder-apart scoped `eq` conclusion:
`eq E U (scopeApart H Γ) (exprApartInScope H Γ l) (exprApartInScope H Γ r) (exprApartInScope H Γ A)`. -/
def judgmentApartInScope (U H : Nat) (Γ : List VExpr) (l r A : VExpr) : Term :=
  op .eq [world, num U, scopeApart H Γ,
    exprApartInScope H Γ l, exprApartInScope H Γ r, exprApartInScope H Γ A]

/-- Variable budget covering `1 .. H`, pushed scope vars, and scoped binders of `Γ, l, r, A`. -/
def scopeJudgmentBound (H : Nat) (Γ : List VExpr) (l r A : VExpr) : Nat :=
  H + Γ.length + max (scopeBinderCount Γ) (max (binderCount l) (max (binderCount r) (binderCount A)))

/-! ## Variable range bounds and `ApartExpr` invariants -/

theorem apartTerm_allVarsIn_range {σ : Nat → Term} {lo m next : Nat} {e : VExpr}
    (hlo : lo ≤ next)
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, AllVarsIn lo next (σ i)) :
    AllVarsIn lo (next + binderCount e) (apartTerm σ next e).1 := by
  induction e generalizing σ m next with
  | bvar i => simpa [apartTerm, binderCount] using hσ i hcl
  | sort l =>
    exact allVarsIn_op (by intro t ht; simp at ht; subst ht; exact allVarsIn_level _ _ l)
  | const c ls =>
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact allVarsIn_encodeName _ _ c
      · exact allVarsIn_levels _ _ ls)
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm, binderCount]
    have h1 := ihf hlo hcl.1 hσ
    have h2 := iha hlo hcl.2 hσ
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact allVarsIn_mono le_rfl (by omega) h1
      · exact allVarsIn_mono le_rfl (by omega) h2)
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm, binderCount]
    have hσA : ∀ i < m, AllVarsIn lo (next + 1) (σ i) := fun i hi =>
      allVarsIn_mono le_rfl (by omega) (hσ i hi)
    have hA := ihA (by omega) hcl.1 hσA
    have hσ' : ∀ i < m + 1, AllVarsIn lo (next + 1) (bind (.var next) σ i) := by
      rintro (_ | i) hi
      · exact ⟨by omega, by omega⟩
      · exact allVarsIn_mono le_rfl (by omega) (hσ i (by omega))
    have hb := ihb (by omega) hcl.2 hσ'
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
      · exact ⟨by omega, by omega⟩
      · exact allVarsIn_mono le_rfl (by omega) hA
      · exact allVarsIn_mono le_rfl (by omega) hb)

theorem scopeApartAux_allVarsIn {H next : Nat} {Γ : List VExpr}
    (hnext : H + Γ.length + 1 ≤ next) (hΓ : ArenaNDJSON.CtxClosed Γ) :
    AllVarsIn (H + 1) (next + scopeBinderCount Γ) (scopeApartAux H next Γ).1 := by
  induction Γ with
  | nil => exact allVarsIn_op (by simp)
  | cons A Γ ih =>
    simp only [ArenaNDJSON.CtxClosed] at hΓ
    simp only [scopeApartAux, scopeBinderCount]
    have hG := ih (by simp at hnext; omega) hΓ.2
    have hA := apartTerm_allVarsIn_range (σ := scopeVarSubst H Γ.length) (lo := H + 1)
      (next := next) (by simp at hnext; omega) hΓ.1 fun i hi => by
      simp only [List.length_cons] at hnext
      exact ⟨by omega, by omega⟩
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
      · exact allVarsIn_mono le_rfl (by omega) hG
      · simp only [List.length_cons] at hnext
        exact ⟨by omega, by omega⟩
      · exact allVarsIn_mono le_rfl (by omega) hA)

theorem scopeApart_allVarsIn {H : Nat} {Γ : List VExpr} (hΓ : ArenaNDJSON.CtxClosed Γ) :
    AllVarsIn (H + 1) (H + Γ.length + 1 + scopeBinderCount Γ) (scopeApart H Γ) :=
  scopeApartAux_allVarsIn le_rfl hΓ

theorem exprApartInScope_allVarsIn {H : Nat} {Γ : List VExpr} {e : VExpr}
    (hcl : e.ClosedN Γ.length) :
    AllVarsIn (H + 1) (H + Γ.length + 1 + binderCount e)
      (exprApartInScope H Γ e) :=
  apartTerm_allVarsIn_range (by omega) hcl fun i hi => by
    simp only [scopeVarSubst, AllVarsIn]; omega

theorem exprApartInScope_apartExpr {H : Nat} {Γ : List VExpr} {e : VExpr}
    (hcl : e.ClosedN Γ.length) :
    ApartExpr (exprApartInScope H Γ e) :=
  apartTerm_apartExpr (by omega) hcl fun i hi =>
    ⟨H + Γ.length - i, rfl, by omega, by omega⟩

/-! ## Exact `Binding.Reads` readback and injectivity -/

/-- `Binding.Scope` assigning pushed variable `H + j + 1` (`0 ≤ j < Γ.length`) to
de Bruijn index `Γ.length - 1 - j` (matching `scopeVarSubst`). -/
def bindingScopeOf (H : Nat) : List VExpr → Binding.Scope
  | [] => Binding.ambient 0
  | _ :: Γ => Binding.push (H + Γ.length + 1) (bindingScopeOf H Γ)

theorem bindingScopeOf_var (H : Nat) (Γ : List VExpr) {i : Nat} (hi : i < Γ.length) :
    bindingScopeOf H Γ (H + Γ.length - i) = some i := by
  induction Γ generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons A Γ ih =>
    cases i with
    | zero =>
      simp [bindingScopeOf, Binding.push]
      omega
    | succ i =>
      have hi' : i < Γ.length := Nat.lt_of_succ_lt_succ hi
      have heq : H + (Γ.length + 1) - (i + 1) = H + Γ.length - i := by omega
      have hne : H + Γ.length - i ≠ H + Γ.length + 1 := by omega
      simp only [bindingScopeOf, List.length_cons, Binding.push, heq, hne, ↓reduceIte, ih hi',
        Option.map_some]

theorem exprApartInScope_reads {H : Nat} {Γ : List VExpr} {e : VExpr}
    (hcl : e.ClosedN Γ.length) :
    Binding.Reads (bindingScopeOf H Γ) (exprApartInScope H Γ e) e :=
  apartTerm_reads (by omega) hcl fun i hi =>
    ⟨H + Γ.length - i, rfl, by omega, by omega, bindingScopeOf_var H Γ hi⟩

theorem exprApartInScope_injective {H : Nat} {Γ : List VExpr} {e₁ e₂ : VExpr}
    (h₁ : e₁.ClosedN Γ.length) (h₂ : e₂.ClosedN Γ.length)
    (heq : exprApartInScope H Γ e₁ = exprApartInScope H Γ e₂) : e₁ = e₂ :=
  (exprApartInScope_reads h₁).unique (exprApartInScope_reads h₂) heq

private theorem scopeApartAux_injective {H n₁ n₂ : Nat} {Γ₁ Γ₂ : List VExpr}
    (hn₁ : H + Γ₁.length + 1 ≤ n₁) (hn₂ : H + Γ₂.length + 1 ≤ n₂)
    (h₁ : ArenaNDJSON.CtxClosed Γ₁) (h₂ : ArenaNDJSON.CtxClosed Γ₂)
    (heq : (scopeApartAux H n₁ Γ₁).1 = (scopeApartAux H n₂ Γ₂).1) :
    Γ₁ = Γ₂ := by
  induction Γ₁ generalizing Γ₂ with
  | nil =>
    cases Γ₂ with
    | nil => rfl
    | cons _ _ => simp [scopeApartAux, op] at heq
  | cons A₁ Γ₁ ih =>
    cases Γ₂ with
    | nil => simp [scopeApartAux, op] at heq
    | cons A₂ Γ₂ =>
      simp only [ArenaNDJSON.CtxClosed] at h₁ h₂
      simp only [scopeApartAux, op, List.foldl_cons, List.foldl_nil, Preterm.app.injEq] at heq
      obtain ⟨⟨⟨_, hGeq⟩, _⟩, hAeq⟩ := heq
      have hΓeq : Γ₁ = Γ₂ :=
        ih (by simp at hn₁; omega) (by simp at hn₂; omega) h₁.2 h₂.2 hGeq
      subst hΓeq
      have hRead1 : Binding.Reads (bindingScopeOf H Γ₁)
          (apartTerm (scopeVarSubst H Γ₁.length) n₁ A₁).1 A₁ :=
        apartTerm_reads (by omega) h₁.1 fun i hi =>
          ⟨H + Γ₁.length - i, rfl, by omega, by simp at hn₁; omega, bindingScopeOf_var H Γ₁ hi⟩
      have hRead2 : Binding.Reads (bindingScopeOf H Γ₁)
          (apartTerm (scopeVarSubst H Γ₁.length) n₂ A₂).1 A₂ :=
        apartTerm_reads (by omega) h₂.1 fun i hi =>
          ⟨H + Γ₁.length - i, rfl, by omega, by simp at hn₂; omega, bindingScopeOf_var H Γ₁ hi⟩
      have hA : A₁ = A₂ := hRead1.unique hRead2 hAeq
      subst hA; rfl

theorem scopeApart_injective {H : Nat} {Γ₁ Γ₂ : List VExpr}
    (h₁ : ArenaNDJSON.CtxClosed Γ₁) (h₂ : ArenaNDJSON.CtxClosed Γ₂)
    (heq : scopeApart H Γ₁ = scopeApart H Γ₂) : Γ₁ = Γ₂ :=
  scopeApartAux_injective le_rfl le_rfl h₁ h₂ heq

/-- Full injectivity of `judgmentApartInScope` on `(U, Γ, l, r, A)` at fixed `H`. -/
theorem judgmentApartInScope_injective {U₁ U₂ H : Nat} {Γ₁ Γ₂ : List VExpr}
    {l₁ r₁ A₁ l₂ r₂ A₂ : VExpr}
    (hΓ₁ : ArenaNDJSON.CtxClosed Γ₁) (hΓ₂ : ArenaNDJSON.CtxClosed Γ₂)
    (hl₁ : l₁.ClosedN Γ₁.length) (hr₁ : r₁.ClosedN Γ₁.length) (hA₁ : A₁.ClosedN Γ₁.length)
    (hl₂ : l₂.ClosedN Γ₂.length) (hr₂ : r₂.ClosedN Γ₂.length) (hA₂ : A₂.ClosedN Γ₂.length)
    (heq : judgmentApartInScope U₁ H Γ₁ l₁ r₁ A₁ = judgmentApartInScope U₂ H Γ₂ l₂ r₂ A₂) :
    U₁ = U₂ ∧ Γ₁ = Γ₂ ∧ l₁ = l₂ ∧ r₁ = r₂ ∧ A₁ = A₂ := by
  simp only [judgmentApartInScope, op, List.foldl_cons, List.foldl_nil, Preterm.app.injEq] at heq
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hU⟩, hG⟩, hl⟩, hr⟩, hA⟩ := heq
  have hΓ : Γ₁ = Γ₂ := scopeApart_injective hΓ₁ hΓ₂ hG
  subst hΓ
  exact ⟨Universe.num_injective hU, rfl,
    exprApartInScope_injective hl₁ hl₂ hl,
    exprApartInScope_injective hr₁ hr₂ hr,
    exprApartInScope_injective hA₁ hA₂ hA⟩

#print axioms scopeApart_allVarsIn
#print axioms exprApartInScope_allVarsIn
#print axioms exprApartInScope_apartExpr
#print axioms exprApartInScope_reads
#print axioms exprApartInScope_injective
#print axioms scopeApart_injective
#print axioms judgmentApartInScope_injective

end Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
