module

public import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Declarations as written, with native literals

Lean checks a declaration as written. A `let x : A := v; b` requires `v : A` in the
context of the `let`, and the body is then checked with `x` unfolded: this is the
premise of the `letE` case of lean4lean's translation `TrExprS`
(`Lean4Lean/Theory/Typing/Basic.lean`). A replay checks the zeta-expanded declaration
and, separately, one typing obligation per `let`, in the order the reader collects
them. `Tr` states what the two establish together.

Literals are kept: `Tr` relates a literal to itself. In the unary literal mode the
reader removes literals before the obligations are collected, so the theorems below
hold in every literal mode.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.AsWritten

open Lean4Lean
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

/-- An as-written expression and its zeta-expansion under the `let` and binder context `Δ`,
with every `let` value typed at its annotation in the context of that `let`. -/
inductive Tr (E : Spec.Env) (eqs : Spec.Equation → Prop) (U : Nat) :
    SpecZetaCtx → Spec.Expr → Spec.Expr → Prop where
  | bvar {Δ : SpecZetaCtx} {i : Nat} {e A : Spec.Expr} :
      SpecZetaCtx.find? Δ i = some (e, A) →
      Tr E eqs U Δ (.bvar i) e
  | sort {Δ : SpecZetaCtx} {l : VLevel} :
      l.WF U →
      Tr E eqs U Δ (.sort l) (.sort l)
  | const {Δ : SpecZetaCtx} {c : Lean.Name} {ls : List VLevel} :
      (∀ l ∈ ls, l.WF U) →
      Tr E eqs U Δ (.const c ls) (.const c ls)
  | lit {Δ : SpecZetaCtx} {l : Lean.Literal} :
      Tr E eqs U Δ (.lit l) (.lit l)
  | app {Δ : SpecZetaCtx} {f a f' a' : Spec.Expr} :
      Tr E eqs U Δ f f' →
      Tr E eqs U Δ a a' →
      Tr E eqs U Δ (.app f a) (.app f' a')
  | lam {Δ : SpecZetaCtx} {ty body ty' body' : Spec.Expr} :
      Tr E eqs U Δ ty ty' →
      Tr E eqs U (.vlam ty' :: Δ) body body' →
      Tr E eqs U Δ (.lam ty body) (.lam ty' body')
  | forallE {Δ : SpecZetaCtx} {ty body ty' body' : Spec.Expr} :
      Tr E eqs U Δ ty ty' →
      Tr E eqs U (.vlam ty' :: Δ) body body' →
      Tr E eqs U Δ (.forallE ty body) (.forallE ty' body')
  | letE {Δ : SpecZetaCtx} {ty val body ty' val' body' : Spec.Expr} :
      Spec.TypedHasType true .strictNeverZero E eqs U .safe
        ((SpecZetaCtx.toCtx Δ).map Spec.LocalDecl.cdecl) val' ty' →
      Tr E eqs U Δ ty ty' →
      Tr E eqs U Δ val val' →
      Tr E eqs U (.vlet ty' val' :: Δ) body body' →
      Tr E eqs U Δ (.letE ty val body) body'
  | proj {Δ : SpecZetaCtx} {tn : Lean.Name} {i : Nat} {s s' : Spec.Expr} :
      Tr E eqs U Δ s s' →
      Tr E eqs U Δ (.proj tn i s) (.proj tn i s')

variable {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}

/-- The translation of an expression is its zeta-expansion. -/
theorem Tr.deterministic {Δ : SpecZetaCtx} {e e' : Spec.Expr} (h : Tr E eqs U Δ e e') :
    e' = specZetaEnv Δ e := by
  induction h with
  | bvar hf => simpa [specZetaEnv] using find?_fst_eq_lookupSpecZeta hf
  | sort _ => rfl
  | const _ => rfl
  | lit => rfl
  | app _ _ ihf iha => simp [specZetaEnv, ihf, iha]
  | lam _ _ ihA ihb =>
      subst ihA
      simp [specZetaEnv, ihb]
  | forallE _ _ ihA ihb =>
      subst ihA
      simp [specZetaEnv, ihb]
  | letE _ _ _ _ ihTy ihVal ihBody =>
      subst ihTy; subst ihVal
      simp [specZetaEnv, ihBody]
  | proj _ ihs => simp [specZetaEnv, ihs]

private theorem allows_bin {mode : LitMode} {e₁ e₂ : Spec.Expr} {k : Spec.Expr → Spec.Expr → Spec.Expr}
    (shape : ∀ m : LitMode, m.allowsLit (k e₁ e₂) = (m.allowsLit e₁ && m.allowsLit e₂))
    (h : mode.allowsLit (k e₁ e₂) = true) :
    mode.allowsLit e₁ = true ∧ mode.allowsLit e₂ = true := by
  rw [shape] at h
  exact (Bool.and_eq_true _ _).mp h

private theorem allows_shape (k : Spec.Expr → Spec.Expr → Spec.Expr)
    (hk : ∀ a b, specNoLit (k a b) = (specNoLit a && specNoLit b))
    (hs : ∀ a b, specNoStr (k a b) = (specNoStr a && specNoStr b))
    (a b : Spec.Expr) (m : LitMode) :
    m.allowsLit (k a b) = (m.allowsLit a && m.allowsLit b) := by
  cases m with
  | unary _ => exact hk a b
  | compactNat _ => exact hs a b
  | compact _ _ => rfl

private theorem allows_app {mode : LitMode} {f a : Spec.Expr}
    (h : mode.allowsLit (.app f a) = true) :
    mode.allowsLit f = true ∧ mode.allowsLit a = true :=
  allows_bin (k := .app) (allows_shape .app (fun _ _ => rfl) (fun _ _ => rfl) f a) h

private theorem allows_lam {mode : LitMode} {A b : Spec.Expr}
    (h : mode.allowsLit (.lam A b) = true) :
    mode.allowsLit A = true ∧ mode.allowsLit b = true :=
  allows_bin (k := .lam) (allows_shape .lam (fun _ _ => rfl) (fun _ _ => rfl) A b) h

private theorem allows_forallE {mode : LitMode} {A b : Spec.Expr}
    (h : mode.allowsLit (.forallE A b) = true) :
    mode.allowsLit A = true ∧ mode.allowsLit b = true :=
  allows_bin (k := .forallE) (allows_shape .forallE (fun _ _ => rfl) (fun _ _ => rfl) A b) h

private theorem allows_letE {mode : LitMode} {ty val body : Spec.Expr}
    (h : mode.allowsLit (.letE ty val body) = true) :
    mode.allowsLit ty = true ∧ mode.allowsLit val = true ∧ mode.allowsLit body = true := by
  cases mode with
  | unary _ | compactNat _ =>
      have h1 := (Bool.and_eq_true _ _).mp h
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      exact ⟨h2.1, h2.2, h1.2⟩
  | compact _ _ => exact ⟨rfl, rfl, rfl⟩

private theorem allows_proj {mode : LitMode} {tn : Lean.Name} {i : Nat} {s : Spec.Expr}
    (h : mode.allowsLit (.proj tn i s) = true) : mode.allowsLit s = true := by
  cases mode <;> exact h

/-- **Obligations to translation.** When every `let` obligation the reader collects from
`e` holds, `e` translates to its zeta-expansion. -/
theorem tr_of_letObligations {mode : LitMode} :
    ∀ {Δ : SpecZetaCtx} (hΔc : SpecZetaCtxClosed Δ) (hΔl : SpecZetaCtxLevelWF U Δ)
      (hΔn : SpecZetaCtxTargetOk mode Δ) {e : Spec.Expr}
      (hcl : e.ClosedN Δ.length) (hlw : e.LevelWF U) (hnl : mode.allowsLit e = true),
      (∀ ob ∈ collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn e hcl hlw hnl,
        Spec.TypedHasType true .strictNeverZero E eqs U .safe
          (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type) →
      Tr E eqs U Δ e (specZetaEnv Δ e)
  | Δ, _, _, _, .bvar i, hcl, _, _, _ =>
      let ⟨_, hfind⟩ := lookupSpecZeta_eq_find? (Δ := Δ) (i := i) hcl
      .bvar hfind
  | _, _, _, _, .sort _, _, hlw, _, _ => .sort hlw
  | _, _, _, _, .const _ _, _, hlw, _, _ => .const hlw
  | _, _, _, _, .lit _, _, _, _, _ => .lit
  | _, hΔc, hΔl, hΔn, .app f a, hcl, hlw, hnl, hlets =>
      have hn := allows_app hnl
      .app
        (tr_of_letObligations hΔc hΔl hΔn hcl.1 hlw.1 hn.1 fun ob hob => hlets ob (by
          simp only [collectSpecLetObligationsM, List.mem_append]
          exact .inl hob))
        (tr_of_letObligations hΔc hΔl hΔn hcl.2 hlw.2 hn.2 fun ob hob => hlets ob (by
          simp only [collectSpecLetObligationsM, List.mem_append]
          exact .inr hob))
  | Δ, hΔc, hΔl, hΔn, .lam ty body, hcl, hlw, hnl, hlets =>
      have hn := allows_lam hnl
      .lam
        (tr_of_letObligations hΔc hΔl hΔn hcl.1 hlw.1 hn.1 fun ob hob => hlets ob (by
          simp only [collectSpecLetObligationsM, List.mem_append]
          exact .inl hob))
        (tr_of_letObligations (Δ := .vlam (specZetaEnv Δ ty) :: Δ)
          ⟨specZetaEnv_closedN hΔc hcl.1, hΔc⟩ ⟨specZetaEnv_levelWF hΔl hlw.1, hΔl⟩
          ⟨specZetaEnv_targetOk hΔn hn.1, hΔn⟩ hcl.2 hlw.2 hn.2 fun ob hob => hlets ob (by
            simp only [collectSpecLetObligationsM, List.mem_append]
            exact .inr hob))
  | Δ, hΔc, hΔl, hΔn, .forallE ty body, hcl, hlw, hnl, hlets =>
      have hn := allows_forallE hnl
      .forallE
        (tr_of_letObligations hΔc hΔl hΔn hcl.1 hlw.1 hn.1 fun ob hob => hlets ob (by
          simp only [collectSpecLetObligationsM, List.mem_append]
          exact .inl hob))
        (tr_of_letObligations (Δ := .vlam (specZetaEnv Δ ty) :: Δ)
          ⟨specZetaEnv_closedN hΔc hcl.1, hΔc⟩ ⟨specZetaEnv_levelWF hΔl hlw.1, hΔl⟩
          ⟨specZetaEnv_targetOk hΔn hn.1, hΔn⟩ hcl.2 hlw.2 hn.2 fun ob hob => hlets ob (by
            simp only [collectSpecLetObligationsM, List.mem_append]
            exact .inr hob))
  | Δ, hΔc, hΔl, hΔn, .letE ty val body, hcl, hlw, hnl, hlets =>
      have hn := allows_letE hnl
      let ty' := specZetaEnv Δ ty
      let val' := specZetaEnv Δ val
      let ob : ProjLetObligationM mode := {
        uvars := U
        ctx := SpecZetaCtx.toCtx Δ
        val := val'
        type := ty'
        ctxClosed := hΔc.toCtxClosed
        valClosed := specZetaEnv_closedN hΔc hcl.2.1
        typeClosed := specZetaEnv_closedN hΔc hcl.1
        ctxLevelWF := hΔl.toCtxLevelWF
        valLevelWF := specZetaEnv_levelWF hΔl hlw.2.1
        typeLevelWF := specZetaEnv_levelWF hΔl hlw.1
        ctxNoLetLit := hΔn.toCtxTargetOk
        valNoLetLit := specZetaEnv_targetOk hΔn hn.2.1
        typeNoLetLit := specZetaEnv_targetOk hΔn hn.1
      }
      have own : ob ∈ collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn (.letE ty val body)
          hcl hlw hnl := by
        simp only [collectSpecLetObligationsM, List.mem_append, List.mem_singleton]
        exact .inl (.inr rfl)
      .letE (hlets ob own)
        (tr_of_letObligations hΔc hΔl hΔn hcl.1 hlw.1 hn.1 fun ob' hob => hlets ob' (by
          simp only [collectSpecLetObligationsM, List.mem_append]
          exact .inl (.inl (.inl hob))))
        (tr_of_letObligations hΔc hΔl hΔn hcl.2.1 hlw.2.1 hn.2.1 fun ob' hob => hlets ob' (by
          simp only [collectSpecLetObligationsM, List.mem_append]
          exact .inl (.inl (.inr hob))))
        (tr_of_letObligations (Δ := .vlet ty' val' :: Δ)
          ⟨specZetaEnv_closedN hΔc hcl.1, specZetaEnv_closedN hΔc hcl.2.1, hΔc⟩
          ⟨specZetaEnv_levelWF hΔl hlw.1, specZetaEnv_levelWF hΔl hlw.2.1, hΔl⟩
          ⟨specZetaEnv_targetOk hΔn hn.1, specZetaEnv_targetOk hΔn hn.2.1, hΔn⟩
          hcl.2.2 hlw.2.2 hn.2.2 fun ob' hob => hlets ob' (by
            simp only [collectSpecLetObligationsM, List.mem_append]
            exact .inr hob))
  | _, hΔc, hΔl, hΔn, .proj _ _ s, hcl, hlw, hnl, hlets =>
      .proj (tr_of_letObligations hΔc hΔl hΔn (e := s) hcl hlw (allows_proj hnl) hlets)

/-- **Translation to obligations.** Every `let` obligation collected from `e` holds
whenever `e` translates. With `tr_of_letObligations`, the obligations characterize
the translation exactly. -/
theorem Tr.letObligations {mode : LitMode} {Δ : SpecZetaCtx} {e e' : Spec.Expr}
    (h : Tr E eqs U Δ e e') :
    ∀ (hΔc : SpecZetaCtxClosed Δ) (hΔl : SpecZetaCtxLevelWF U Δ) (hΔn : SpecZetaCtxTargetOk mode Δ)
      (hcl : e.ClosedN Δ.length) (hlw : e.LevelWF U) (hnl : mode.allowsLit e = true),
      ∀ ob ∈ collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn e hcl hlw hnl,
        Spec.TypedHasType true .strictNeverZero E eqs U .safe
          (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type := by
  induction h with
  | bvar _ | sort _ | const _ =>
      intro _ _ _ _ _ _ ob hob
      simp [collectSpecLetObligationsM] at hob
  | @lit _ l =>
      intro _ _ _ _ _ hnl ob hob
      cases mode with
      | unary _ => cases hnl
      | compactNat _ =>
          cases l with
          | natVal _ => simp [collectSpecLetObligationsM] at hob
          | strVal _ => cases hnl
      | compact _ _ => simp [collectSpecLetObligationsM] at hob
  | app _ _ ihf iha =>
      intro hΔc hΔl hΔn hcl hlw hnl ob hob
      have hn := allows_app hnl
      simp only [collectSpecLetObligationsM, List.mem_append] at hob
      rcases hob with hob | hob
      · exact ihf hΔc hΔl hΔn hcl.1 hlw.1 hn.1 ob hob
      · exact iha hΔc hΔl hΔn hcl.2 hlw.2 hn.2 ob hob
  | lam hty _ ihTy ihBody =>
      intro hΔc hΔl hΔn hcl hlw hnl ob hob
      have hn := allows_lam hnl
      have htyEq := hty.deterministic
      simp only [collectSpecLetObligationsM, List.mem_append] at hob
      rcases hob with hob | hob
      · exact ihTy hΔc hΔl hΔn hcl.1 hlw.1 hn.1 ob hob
      · subst htyEq
        exact ihBody ⟨specZetaEnv_closedN hΔc hcl.1, hΔc⟩ ⟨specZetaEnv_levelWF hΔl hlw.1, hΔl⟩
          ⟨specZetaEnv_targetOk hΔn hn.1, hΔn⟩ hcl.2 hlw.2 hn.2 ob hob
  | forallE hty _ ihTy ihBody =>
      intro hΔc hΔl hΔn hcl hlw hnl ob hob
      have hn := allows_forallE hnl
      have htyEq := hty.deterministic
      simp only [collectSpecLetObligationsM, List.mem_append] at hob
      rcases hob with hob | hob
      · exact ihTy hΔc hΔl hΔn hcl.1 hlw.1 hn.1 ob hob
      · subst htyEq
        exact ihBody ⟨specZetaEnv_closedN hΔc hcl.1, hΔc⟩ ⟨specZetaEnv_levelWF hΔl hlw.1, hΔl⟩
          ⟨specZetaEnv_targetOk hΔn hn.1, hΔn⟩ hcl.2 hlw.2 hn.2 ob hob
  | letE hvalT hty hval _ ihTy ihVal ihBody =>
      intro hΔc hΔl hΔn hcl hlw hnl ob hob
      have hn := allows_letE hnl
      have htyEq := hty.deterministic
      have hvalEq := hval.deterministic
      simp only [collectSpecLetObligationsM, List.mem_append, List.mem_singleton] at hob
      rcases hob with ((hob | hob) | rfl) | hob
      · exact ihTy hΔc hΔl hΔn hcl.1 hlw.1 hn.1 ob hob
      · exact ihVal hΔc hΔl hΔn hcl.2.1 hlw.2.1 hn.2.1 ob hob
      · subst htyEq; subst hvalEq
        exact hvalT
      · subst htyEq; subst hvalEq
        exact ihBody
          ⟨specZetaEnv_closedN hΔc hcl.1, specZetaEnv_closedN hΔc hcl.2.1, hΔc⟩
          ⟨specZetaEnv_levelWF hΔl hlw.1, specZetaEnv_levelWF hΔl hlw.2.1, hΔl⟩
          ⟨specZetaEnv_targetOk hΔn hn.1, specZetaEnv_targetOk hΔn hn.2.1, hΔn⟩
          hcl.2.2 hlw.2.2 hn.2.2 ob hob
  | proj _ ihs =>
      intro hΔc hΔl hΔn hcl hlw hnl ob hob
      exact ihs hΔc hΔl hΔn hcl hlw (allows_proj hnl) ob hob

/-- A read declaration body translates to the zeta-expansion the reader computed, once
its `let` obligations hold. -/
theorem tr_of_raw {mode : LitMode} {target : Spec.Expr} (r : SpecRawExprM mode U target)
    (typed : ∀ ob ∈ collectSpecLetObligationsM mode U [] trivial trivial trivial r.expr
        r.closed r.levelWF r.noLit,
      Spec.TypedHasType true .strictNeverZero E eqs U .safe
        (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type) :
    Tr E eqs U [] r.expr target := by
  have h := tr_of_letObligations (E := E) (eqs := eqs) (Δ := []) trivial trivial trivial
    r.closed r.levelWF r.noLit typed
  rw [show specZetaEnv [] r.expr = target from r.zeta_eq] at h
  exact h

/-! ## Controls -/

/-- `let x : Sort 1 := Sort 0; 5`: the `let` is typed, and the literal survives the
translation unchanged. -/
theorem positive_typed_let_keeps_literal :
    Tr E eqs U [] (.letE (.sort (.succ .zero)) (.sort .zero) (.lit (.natVal 5)))
      (.lit (.natVal 5)) := by
  refine .letE ?_ (.sort trivial) (.sort trivial) .lit
  exact .sortDF trivial trivial rfl

/-- An unused `let` whose value does not have its annotation has no translation. -/
theorem negative_illTyped_unused_let {ty val body e' : Spec.Expr}
    (illTyped : ¬ Spec.TypedHasType true .strictNeverZero E eqs U .safe []
      (specZetaEnv [] val) (specZetaEnv [] ty)) :
    ¬ Tr E eqs U [] (.letE ty val body) e' := by
  intro h
  cases h with
  | letE hvalT hty hval _ =>
      rw [hty.deterministic, hval.deterministic] at hvalT
      exact illTyped hvalT

/-- A literal translates to no other literal. -/
theorem negative_literal_changed :
    ¬ Tr E eqs U [] (.lit (.natVal 5)) (.lit (.natVal 6)) := by
  intro h
  have := h.deterministic
  simp [specZetaEnv] at this

end Mettapedia.Validation.Lean.AsWritten
