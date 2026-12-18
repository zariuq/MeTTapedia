module

public import Mettapedia.Languages.MM0.LeanLogic.World
public import Mettapedia.Languages.MM0.LeanLogic.Binding

/-!
# Rule-by-rule soundness of `metta/mm0/lean/alpha.mm0`

Establishes semantic soundness for each of the 8 axioms of `alpha.mm0` against
the `Binding.Reads` de Bruijn reading and `Lean4Lean.VEnv.IsDefEq`, under the
exact disjoint-variable (DV) conditions of `alpha.mm0`, and proves that
`World.checkTable` (hence `World.reflect_constant` and `World.reflect_equation`)
applies unchanged to the `core.mm0` + `alpha.mm0` table.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.MM0.LeanLogic

/-! ## Extended symbol and rule inventory for `core.mm0` + `alpha.mm0` -/

/-- Symbol index of `alpha` immediately following `core.mm0`'s 44 terms. -/
def alphaSymbolIdx : Nat := Symbol.names.size

def allSymbolNames : Array String :=
  Symbol.names.push "alpha"

def alphaOp (a b : Term) : Term :=
  Preterm.app (Preterm.app (.term alphaSymbolIdx) a) b

inductive AlphaRule where
  | alphaRefl
  | alphaTrans
  | alphaApp
  | alphaLamCong
  | alphaPiCong
  | alphaLamRename
  | alphaPiRename
  | eqAlpha
  deriving DecidableEq

def AlphaRule.idx (r : AlphaRule) : Nat :=
  Rule.names.size + r.ctorIdx

def AlphaRule.names : Array String :=
  #["alphaRefl", "alphaTrans", "alphaApp", "alphaLamCong", "alphaPiCong",
    "alphaLamRename", "alphaPiRename", "eqAlpha"]

def allRuleNames : Array String :=
  Rule.names ++ AlphaRule.names

def fireAlpha (r : AlphaRule) (args : List Term) (children : List Proof := []) : Proof :=
  .theoremApp r.idx args children

/-! ## Syntactic occurrence predicate (MM0 DV semantics) -/

/-- Variable `v` occurs (free or bound) anywhere in preterm `t`. -/
def Occurs (v : Nat) : Term → Prop
  | .var i => i = v
  | .term _ => False
  | .app f a => Occurs v f ∨ Occurs v a

private theorem occurs_op_iff (v : Nat) (s : Symbol) (xs : List Term) :
    Occurs v (op s xs) ↔ ∃ t ∈ xs, Occurs v t := by
  unfold op
  suffices ∀ acc, Occurs v (xs.foldl Preterm.app acc) ↔ Occurs v acc ∨ ∃ t ∈ xs, Occurs v t by
    simpa [Occurs] using this (.term s.ctorIdx)
  intro acc
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Occurs, List.mem_cons, exists_eq_or_imp]
    tauto

/-- `Binding.Reads` depends only on the values of the scope at variables occurring in `t`. -/
theorem reads_congr_occurs {t : Term} {ρ₁ ρ₂ : Binding.Scope} {e : VExpr}
    (h : ∀ w, Occurs w t → ρ₁ w = ρ₂ w) :
    Binding.Reads ρ₁ t e ↔ Binding.Reads ρ₂ t e := by
  have mp : ∀ {τ₁ τ₂ : Binding.Scope} {u : Term} {a : VExpr},
      (∀ w, Occurs w u → τ₁ w = τ₂ w) → Binding.Reads τ₁ u a → Binding.Reads τ₂ u a := by
    intro τ₁ τ₂ u a hEq hr
    induction hr generalizing τ₂ with
    | @var ρ x i hx =>
      exact .var (by rw [← hEq x rfl]; exact hx)
    | sort l => exact .sort l
    | const c ls => exact .const c ls
    | @app ρ f a' g b _ _ ihf iha =>
      refine .app (ihf fun w hw => hEq w ?_) (iha fun w hw => hEq w ?_)
      · exact (occurs_op_iff w .app [f, a']).mpr ⟨f, List.mem_cons_self .., hw⟩
      · exact (occurs_op_iff w .app [f, a']).mpr ⟨a', List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩
    | @lam ρ x A body B u hx _ _ ihA ihb =>
      refine .lam hx (ihA fun w hw => hEq w ?_) (ihb fun w hw => ?_)
      · exact (occurs_op_iff w .lam [.var x, A, body]).mpr
          ⟨A, List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩
      · unfold Binding.push
        split
        · rfl
        · rw [hEq w ((occurs_op_iff w .lam [.var x, A, body]).mpr
            ⟨body, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hw⟩)]
    | @pi ρ x A body B u hx _ _ ihA ihb =>
      refine .pi hx (ihA fun w hw => hEq w ?_) (ihb fun w hw => ?_)
      · exact (occurs_op_iff w .pi [.var x, A, body]).mpr
          ⟨A, List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩
      · unfold Binding.push
        split
        · rfl
        · rw [hEq w ((occurs_op_iff w .pi [.var x, A, body]).mpr
            ⟨body, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hw⟩)]
  exact ⟨mp h, mp fun w hw => (h w hw).symm⟩

/-! ## `core.mm0`'s `subst` restricted to variable renaming `subst x y b c` -/

/-- Exact syntactic inductive semantics of `core.mm0`'s 5 `subst` axioms applied to
a bound-variable renaming `subst x y b c`, with MM0's DV constraints explicit. -/
inductive SubstRename (x y : Nat) : Term → Term → Prop where
  | substVar : x ≠ y → SubstRename x y (.var x) (.var y)
  | substFresh {b : Term} : x ≠ y → ¬ Occurs x b → SubstRename x y b b
  | substApp {f t g u : Term} :
      SubstRename x y f g → SubstRename x y t u →
      SubstRename x y (op .app [f, t]) (op .app [g, u])
  | substLam {z : Nat} {b c s t : Term} :
      0 < z → z ≠ x → z ≠ y →
      SubstRename x y b c → SubstRename x y s t →
      SubstRename x y (op .lam [.var z, b, s]) (op .lam [.var z, c, t])
  | substPi {z : Nat} {b c s t : Term} :
      0 < z → z ≠ x → z ≠ y →
      SubstRename x y b c → SubstRename x y s t →
      SubstRename x y (op .pi [.var z, b, s]) (op .pi [.var z, c, t])

private theorem op_inj_app {f₁ a₁ f₂ a₂ : Term}
    (h : op .app [f₁, a₁] = op .app [f₂, a₂]) : f₁ = f₂ ∧ a₁ = a₂ := by
  simp only [op, List.foldl_cons, List.foldl_nil, Preterm.app.injEq] at h
  exact ⟨h.1.2, h.2⟩

private theorem op_inj_lam {x₁ A₁ b₁ x₂ A₂ b₂ : Term}
    (h : op .lam [x₁, A₁, b₁] = op .lam [x₂, A₂, b₂]) : x₁ = x₂ ∧ A₁ = A₂ ∧ b₁ = b₂ := by
  simp only [op, List.foldl_cons, List.foldl_nil, Preterm.app.injEq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

private theorem op_inj_pi {x₁ A₁ b₁ x₂ A₂ b₂ : Term}
    (h : op .pi [x₁, A₁, b₁] = op .pi [x₂, A₂, b₂]) : x₁ = x₂ ∧ A₁ = A₂ ∧ b₁ = b₂ := by
  simp only [op, List.foldl_cons, List.foldl_nil, Preterm.app.injEq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

private theorem reads_app_iff {ρ : Binding.Scope} {f a : Term} {e : VExpr} :
    Binding.Reads ρ (op .app [f, a]) e ↔
      ∃ g b, e = .app g b ∧ Binding.Reads ρ f g ∧ Binding.Reads ρ a b := by
  constructor
  · intro h
    cases h with
    | app hf ha => exact ⟨_, _, rfl, hf, ha⟩
  · rintro ⟨g, b, rfl, hf, ha⟩
    exact .app hf ha

private theorem reads_lam_iff {ρ : Binding.Scope} {x : Nat} {A b : Term} {e : VExpr} :
    Binding.Reads ρ (op .lam [.var x, A, b]) e ↔
      ∃ B u, e = .lam B u ∧ 0 < x ∧ Binding.Reads ρ A B ∧ Binding.Reads (Binding.push x ρ) b u := by
  constructor
  · intro h
    cases h with
    | lam hx hA hb => exact ⟨_, _, rfl, hx, hA, hb⟩
  · rintro ⟨B, u, rfl, hx, hA, hb⟩
    exact .lam hx hA hb

private theorem reads_pi_iff {ρ : Binding.Scope} {x : Nat} {A b : Term} {e : VExpr} :
    Binding.Reads ρ (op .pi [.var x, A, b]) e ↔
      ∃ B u, e = .forallE B u ∧ 0 < x ∧ Binding.Reads ρ A B ∧ Binding.Reads (Binding.push x ρ) b u := by
  constructor
  · intro h
    cases h with
    | pi hx hA hb => exact ⟨_, _, rfl, hx, hA, hb⟩
  · rintro ⟨B, u, rfl, hx, hA, hb⟩
    exact .pi hx hA hb

/-- Core renaming lemma for `SubstRename`: under DV `¬ Occurs y b`, `SubstRename x y b c`
preserves `Binding.Reads` across any pair of scopes agreeing everywhere except `ρ₁ x = ρ₂ y`. -/
theorem substRename_reads {x y : Nat} {b c : Term}
    (hs : SubstRename x y b c) (hy : ¬ Occurs y b) :
    ∀ {ρ₁ ρ₂ : Binding.Scope} {e : VExpr},
      ρ₁ x = ρ₂ y →
      (∀ w, w ≠ x → w ≠ y → ρ₁ w = ρ₂ w) →
      (Binding.Reads ρ₁ b e ↔ Binding.Reads ρ₂ c e) := by
  induction hs with
  | substVar _ =>
    intro ρ₁ ρ₂ e hxy _
    constructor
    · intro h; cases h with
      | var hx => exact .var (hxy ▸ hx)
    · intro h; cases h with
      | var hy' => exact .var (hxy.symm ▸ hy')
  | @substFresh b' _ hx =>
    intro ρ₁ ρ₂ e _ hother
    apply reads_congr_occurs
    intro w hw
    have hwx : w ≠ x := fun h => hx (h ▸ hw)
    have hwy : w ≠ y := fun h => hy (h ▸ hw)
    exact hother w hwx hwy
  | @substApp f t g u _ _ ihf iht =>
    intro ρ₁ ρ₂ e hxy hother
    have hyf : ¬ Occurs y f := fun h =>
      hy ((occurs_op_iff y .app [f, t]).mpr ⟨f, List.mem_cons_self .., h⟩)
    have hyt : ¬ Occurs y t := fun h =>
      hy ((occurs_op_iff y .app [f, t]).mpr ⟨t, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)
    simp only [reads_app_iff, ihf hyf hxy hother, iht hyt hxy hother]
  | @substLam z b' c' s t hz hzx hzy _ _ ihb ihs =>
    intro ρ₁ ρ₂ e hxy hother
    have hyb : ¬ Occurs y b' := fun h =>
      hy ((occurs_op_iff y .lam [.var z, b', s]).mpr
        ⟨b', List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)
    have hys : ¬ Occurs y s := fun h =>
      hy ((occurs_op_iff y .lam [.var z, b', s]).mpr
        ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩)
    have hpush_xy : Binding.push z ρ₁ x = Binding.push z ρ₂ y := by
      simp [Binding.push, hzx.symm, hzy.symm, hxy]
    have hpush_other : ∀ w, w ≠ x → w ≠ y → Binding.push z ρ₁ w = Binding.push z ρ₂ w := by
      intro w hwx hwy
      unfold Binding.push
      split
      · rfl
      · rw [hother w hwx hwy]
    simp only [reads_lam_iff, ihb hyb hxy hother, ihs hys hpush_xy hpush_other]
  | @substPi z b' c' s t hz hzx hzy _ _ ihb ihs =>
    intro ρ₁ ρ₂ e hxy hother
    have hyb : ¬ Occurs y b' := fun h =>
      hy ((occurs_op_iff y .pi [.var z, b', s]).mpr
        ⟨b', List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)
    have hys : ¬ Occurs y s := fun h =>
      hy ((occurs_op_iff y .pi [.var z, b', s]).mpr
        ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩)
    have hpush_xy : Binding.push z ρ₁ x = Binding.push z ρ₂ y := by
      simp [Binding.push, hzx.symm, hzy.symm, hxy]
    have hpush_other : ∀ w, w ≠ x → w ≠ y → Binding.push z ρ₁ w = Binding.push z ρ₂ w := by
      intro w hwx hwy
      unfold Binding.push
      split
      · rfl
      · rw [hother w hwx hwy]
    simp only [reads_pi_iff, ihb hyb hxy hother, ihs hys hpush_xy hpush_other]

/-! ## Semantic reading of `alpha` and rule-by-rule soundness of all 8 axioms -/

/-- Semantic meaning of `alpha a b`: equal `Binding.Reads` readings in every scope. -/
def AlphaReads (a b : Term) : Prop :=
  ∀ (ρ : Binding.Scope) (e : VExpr), Binding.Reads ρ a e ↔ Binding.Reads ρ b e

/-- Axiom 1 (`alphaRefl`): reflexivity. -/
theorem alphaRefl_sound (a : Term) : AlphaReads a a :=
  fun _ _ => Iff.rfl

/-- Axiom 2 (`alphaTrans`): transitivity. -/
theorem alphaTrans_sound {a b c : Term} (hab : AlphaReads a b) (hbc : AlphaReads b c) :
    AlphaReads a c :=
  fun ρ e => (hab ρ e).trans (hbc ρ e)

/-- Axiom 3 (`alphaApp`): application congruence. -/
theorem alphaApp_sound {f g a b : Term} (hfg : AlphaReads f g) (hab : AlphaReads a b) :
    AlphaReads (op .app [f, a]) (op .app [g, b]) := by
  intro ρ e
  simp only [reads_app_iff, hfg ρ, hab ρ]

/-- Axiom 4 (`alphaLamCong`): lambda congruence (no DV restriction on `A, B` relative to `x`). -/
theorem alphaLamCong_sound {x : Nat} {A B b d : Term}
    (hAB : AlphaReads A B) (hbd : AlphaReads b d) :
    AlphaReads (op .lam [.var x, A, b]) (op .lam [.var x, B, d]) := by
  intro ρ e
  simp only [reads_lam_iff, hAB ρ, hbd (Binding.push x ρ)]

/-- Axiom 5 (`alphaPiCong`): pi congruence (no DV restriction on `A, B` relative to `x`). -/
theorem alphaPiCong_sound {x : Nat} {A B b d : Term}
    (hAB : AlphaReads A B) (hbd : AlphaReads b d) :
    AlphaReads (op .pi [.var x, A, b]) (op .pi [.var x, B, d]) := by
  intro ρ e
  simp only [reads_pi_iff, hAB ρ, hbd (Binding.push x ρ)]

/-- Axiom 6 (`alphaLamRename`): capture-avoiding lambda binder rename under exact DV `¬ Occurs y b`. -/
theorem alphaLamRename_sound {x y : Nat} (hx : 0 < x) (hy : 0 < y) {A b c : Term}
    (hno : ¬ Occurs y b) (hs : SubstRename x y b c) :
    AlphaReads (op .lam [.var x, A, b]) (op .lam [.var y, A, c]) := by
  intro ρ e
  have hbody : ∀ u, Binding.Reads (Binding.push x ρ) b u ↔ Binding.Reads (Binding.push y ρ) c u := by
    intro u
    apply substRename_reads hs hno
    · simp [Binding.push]
    · intro w hwx hwy
      simp [Binding.push, hwx, hwy]
  simp only [reads_lam_iff, hx, hy, hbody]

/-- Axiom 7 (`alphaPiRename`): capture-avoiding pi binder rename under exact DV `¬ Occurs y b`. -/
theorem alphaPiRename_sound {x y : Nat} (hx : 0 < x) (hy : 0 < y) {A b c : Term}
    (hno : ¬ Occurs y b) (hs : SubstRename x y b c) :
    AlphaReads (op .pi [.var x, A, b]) (op .pi [.var y, A, c]) := by
  intro ρ e
  have hbody : ∀ u, Binding.Reads (Binding.push x ρ) b u ↔ Binding.Reads (Binding.push y ρ) c u := by
    intro u
    apply substRename_reads hs hno
    · simp [Binding.push]
    · intro w hwx hwy
      simp [Binding.push, hwx, hwy]
  simp only [reads_pi_iff, hx, hy, hbody]

/-- Semantic reading of `eq E n G a b A` connecting `Binding.Reads` to `Lean4Lean.VEnv.IsDefEq`,
the exact reading used by `Encoding`/`Binding`/`Compiler`. -/
def EqMeaning (env : VEnv) (U : Nat) (Γ : List VExpr) (a b A : Term) : Prop :=
  ∃ ea eb eA,
    Binding.Reads (Binding.ambient Γ.length) a ea ∧
    Binding.Reads (Binding.ambient Γ.length) b eb ∧
    Binding.Reads (Binding.ambient Γ.length) A eA ∧
    env.IsDefEq U Γ ea eb eA

/-- On canonical `Encoding.expr` terms, `EqMeaning` is equivalent to `VEnv.IsDefEq`. -/
theorem eqMeaning_canonical_iff {env : VEnv} {U : Nat} {Γ : List VExpr} {l r A : VExpr}
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length) :
    EqMeaning env U Γ (expr Γ.length l) (expr Γ.length r) (expr Γ.length A) ↔
      env.IsDefEq U Γ l r A := by
  constructor
  · rintro ⟨ea, eb, eA, ha, hb, hT, hdef⟩
    have h1 := ha.unique (Binding.canonical hl) rfl
    have h2 := hb.unique (Binding.canonical hr) rfl
    have h3 := hT.unique (Binding.canonical hA) rfl
    rwa [← h1, ← h2, ← h3]
  · intro hdef
    exact ⟨l, r, A, Binding.canonical hl, Binding.canonical hr, Binding.canonical hA, hdef⟩

/-- Axiom 8 (`eqAlpha`): `eqAlpha` preserves `EqMeaning` (hence `VEnv.IsDefEq`). -/
theorem eqAlpha_sound {env : VEnv} {U : Nat} {Γ : List VExpr} {a b a1 b1 A B : Term}
    (heq : EqMeaning env U Γ a b A)
    (ha : AlphaReads a a1) (hb : AlphaReads b b1) (hA : AlphaReads A B) :
    EqMeaning env U Γ a1 b1 B := by
  obtain ⟨ea, eb, eA, hra, hrb, hrA, hdef⟩ := heq
  exact ⟨ea, eb, eA, (ha _ _).mp hra, (hb _ _).mp hrb, (hA _ _).mp hrA, hdef⟩

/-! ## Non-alpha semantic separation control -/

/-- Negative semantic control: `pi x0 A (pi x1 x0 x0)` and `pi x0 A (pi x1 x1 x1)` do not
satisfy `AlphaReads` (`x0` is bound in the inner domain of the first, whereas `x1` is unbound
in the inner domain of the second). -/
theorem nonAlpha_refused (A : Term) (eA : VExpr) (hA : Binding.Reads (Binding.ambient 0) A eA) :
    ¬ AlphaReads
      (op .pi [.var 1, A, op .pi [.var 2, .var 1, .var 1]])
      (op .pi [.var 1, A, op .pi [.var 2, .var 2, .var 2]]) := by
  intro halp
  have h1 : Binding.Reads (Binding.ambient 0)
      (op .pi [.var 1, A, op .pi [.var 2, .var 1, .var 1]])
      (.forallE eA (.forallE (.bvar 0) (.bvar 1))) :=
    .pi (by decide) hA (.pi (by decide) (.var (by simp [Binding.push])) (.var (by simp [Binding.push])))
  have h2 := (halp (Binding.ambient 0) _).mp h1
  cases h2 with
  | pi _ _ hinner =>
    cases hinner with
    | pi _ hdom _ =>
      cases hdom with
      | var hv => simp [Binding.push, Binding.ambient] at hv

/-- Negative semantic control (both well-scoped): `pi x0 A (pi x1 x0 x0)` and
`pi x0 A (pi x1 x0 x1)` read to distinct de Bruijn terms (`bvar 1` vs `bvar 0` in the body). -/
theorem nonAlpha_scoped_refused (A : Term) (eA : VExpr) (hA : Binding.Reads (Binding.ambient 0) A eA) :
    ¬ AlphaReads
      (op .pi [.var 1, A, op .pi [.var 2, .var 1, .var 1]])
      (op .pi [.var 1, A, op .pi [.var 2, .var 1, .var 2]]) := by
  intro halp
  have h1 : Binding.Reads (Binding.ambient 0)
      (op .pi [.var 1, A, op .pi [.var 2, .var 1, .var 1]])
      (.forallE eA (.forallE (.bvar 0) (.bvar 1))) :=
    .pi (by decide) hA (.pi (by decide) (.var (by simp [Binding.push])) (.var (by simp [Binding.push])))
  have h2 := (halp (Binding.ambient 0) _).mp h1
  have h3 : Binding.Reads (Binding.ambient 0)
      (op .pi [.var 1, A, op .pi [.var 2, .var 1, .var 2]])
      (.forallE eA (.forallE (.bvar 0) (.bvar 0))) :=
    .pi (by decide) hA (.pi (by decide) (.var (by simp [Binding.push])) (.var (by simp [Binding.push])))
  have heq := h2.unique h3 rfl
  simp at heq

/-! ## `World.checkTable` preservation for `core.mm0` + `alpha.mm0` -/

def v (i : Nat) : Term := .var i

/-- Exact `Kernel.TheoremDecl` shapes of the 8 axioms in `metta/mm0/lean/alpha.mm0`. -/
def alphaRuleDecls : List TheoremDecl :=
  let reg9 := Binder.regular 9 ∅
  let bnd9 := Binder.bound 9
  -- 0: alphaRefl (a: expr)
  [⟨[reg9], [], alphaOp (v 0) (v 0)⟩,
   -- 1: alphaTrans (a b c: expr)
   ⟨[reg9, reg9, reg9], [alphaOp (v 0) (v 1), alphaOp (v 1) (v 2)], alphaOp (v 0) (v 2)⟩,
   -- 2: alphaApp (f g a b: expr)
   ⟨[reg9, reg9, reg9, reg9], [alphaOp (v 0) (v 1), alphaOp (v 2) (v 3)],
     alphaOp (op .app [v 0, v 2]) (op .app [v 1, v 3])⟩,
   -- 3: alphaLamCong {x: expr} (A B: expr x) (b d: expr x)
   ⟨[bnd9, .regular 9 {0}, .regular 9 {0}, .regular 9 {0}, .regular 9 {0}],
     [alphaOp (v 1) (v 2), alphaOp (v 3) (v 4)],
     alphaOp (op .lam [v 0, v 1, v 3]) (op .lam [v 0, v 2, v 4])⟩,
   -- 4: alphaPiCong {x: expr} (A B: expr x) (b d: expr x)
   ⟨[bnd9, .regular 9 {0}, .regular 9 {0}, .regular 9 {0}, .regular 9 {0}],
     [alphaOp (v 1) (v 2), alphaOp (v 3) (v 4)],
     alphaOp (op .pi [v 0, v 1, v 3]) (op .pi [v 0, v 2, v 4])⟩,
   -- 5: alphaLamRename {x y: expr} (A: expr x y) (b: expr x) (c: expr y)
   ⟨[bnd9, bnd9, .regular 9 {0, 1}, .regular 9 {0}, .regular 9 {1}],
     [op .subst [v 0, v 1, v 3, v 4]],
     alphaOp (op .lam [v 0, v 2, v 3]) (op .lam [v 1, v 2, v 4])⟩,
   -- 6: alphaPiRename {x y: expr} (A: expr x y) (b: expr x) (c: expr y)
   ⟨[bnd9, bnd9, .regular 9 {0, 1}, .regular 9 {0}, .regular 9 {1}],
     [op .subst [v 0, v 1, v 3, v 4]],
     alphaOp (op .pi [v 0, v 2, v 3]) (op .pi [v 1, v 2, v 4])⟩,
   -- 7: eqAlpha (E: world) (n: num) (G: scope) (a b a1 b1 A B: expr)
   ⟨[.regular 7 ∅, .regular 1 ∅, .regular 8 ∅, reg9, reg9, reg9, reg9, reg9, reg9],
     [op .eq [v 0, v 1, v 2, v 3, v 4, v 7],
      alphaOp (v 3) (v 5), alphaOp (v 4) (v 6), alphaOp (v 7) (v 8)],
     op .eq [v 0, v 1, v 2, v 5, v 6, v 8]⟩]

/-- All 8 axioms of `alpha.mm0` have non-world conclusion heads (`alpha` or `eq`). -/
theorem alphaRuleDecls_checkTable : World.checkTable alphaRuleDecls = true := by
  decide

/-- Extending any `World.checkTable`-safe rule table with `alpha.mm0` stays `World.checkTable`-safe. -/
theorem world_checkTable_core_plus_alpha {coreRules : List TheoremDecl}
    (hcore : World.checkTable coreRules = true) :
    World.checkTable (coreRules ++ alphaRuleDecls) = true := by
  simp only [World.checkTable, List.all_append, Bool.and_eq_true]
  exact ⟨hcore, alphaRuleDecls_checkTable⟩

/-- `World.reflect_constant` applies unchanged to `core.mm0` + `alpha.mm0`. -/
theorem world_reflect_constant_core_plus_alpha
    {sig : TermSignature} {coreRules : List TheoremDecl} {ctx : Kernel.Context}
    {hs : List Term} {env : VEnv}
    (hcore : World.checkTable coreRules = true)
    (closed : Mettapedia.Logic.TierZero.Adequacy.LeanCore.EnvClosed env)
    (licensed : World.Licensed env hs)
    {c : Lean.Name} {ci : VConstant} (scopedType : ci.type.ClosedN)
    (proof : Kernel.Derives sig (fun _ => none) (fun i => (coreRules ++ alphaRuleDecls)[i]?)
      ctx hs (declaration c ci)) :
    env.constants c = some ci :=
  World.reflect_constant (world_checkTable_core_plus_alpha hcore) closed licensed scopedType proof

/-- `World.reflect_equation` applies unchanged to `core.mm0` + `alpha.mm0`. -/
theorem world_reflect_equation_core_plus_alpha
    {sig : TermSignature} {coreRules : List TheoremDecl} {ctx : Kernel.Context}
    {hs : List Term} {env : VEnv}
    (hcore : World.checkTable coreRules = true)
    (closed : Mettapedia.Logic.TierZero.Adequacy.LeanCore.EnvClosed env)
    (licensed : World.Licensed env hs)
    {df : VDefEq} (scopedTerms : df.lhs.ClosedN ∧ df.rhs.ClosedN ∧ df.type.ClosedN)
    (proof : Kernel.Derives sig (fun _ => none) (fun i => (coreRules ++ alphaRuleDecls)[i]?)
      ctx hs (equation df)) :
    env.defeqs df :=
  World.reflect_equation (world_checkTable_core_plus_alpha hcore) closed licensed scopedTerms proof

#print axioms substRename_reads
#print axioms alphaRefl_sound
#print axioms alphaTrans_sound
#print axioms alphaApp_sound
#print axioms alphaLamCong_sound
#print axioms alphaPiCong_sound
#print axioms alphaLamRename_sound
#print axioms alphaPiRename_sound
#print axioms eqMeaning_canonical_iff
#print axioms eqAlpha_sound
#print axioms nonAlpha_refused
#print axioms alphaRuleDecls_checkTable
#print axioms world_checkTable_core_plus_alpha
#print axioms world_reflect_constant_core_plus_alpha
#print axioms world_reflect_equation_core_plus_alpha

end Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
