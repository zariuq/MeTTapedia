module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Substitution
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Group

/-!
# Markers that finite models cannot see

Let `h` be a term that every finite model of `E` identifies with a neutral term `e`, while some
infinite model does not. Multiplying one side of a query with `h` keeps finite separation unchanged
and makes the query underivable.

* `FreeFinResidual`: the pairs of elements of the free algebra that every finite model identifies.
* `general_marker_finSep_iff`, `not_derives_of_neutral_subst`: the criterion, for any laws `E` and
  any binary term `W` with `W u e ≈ u`.
* `div_marker_upgrade`: the case of a single law whose models are groups under right division.
  Products and inverses are defined by terms, from Tarski's identity `epsLaw`; one infinite model
  and one assignment separate all marked pairs.
* `counterexample_drop_fin_invisibility`, `counterexample_drop_nontrivial_marker`,
  `counterexample_drop_disjoint_vars`: none of the three hypotheses can be dropped.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.NeutralMarkers

/-! ## 1. Pairs identified by all finite models, and markers -/

/-- Two terms are finitely indistinguishable modulo `E` iff no finite model of `E` separates them. -/
def FreeFinResidual (E : List (MagmaTerm × MagmaTerm)) : Set (FreeE E × FreeE E) :=
  {p | ∀ (M : Type) (_ : Finite M) (op : M → M → M) (hM : MModels op E) (γ : ℕ → M),
    Quotient.liftOn p.1 (fun t => t.eval op γ) (fun _ _ h => sound h op hM γ) =
    Quotient.liftOn p.2 (fun t => t.eval op γ) (fun _ _ h => sound h op hM γ)}

theorem mem_freeFinResidual_iff (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    (cls E s, cls E t) ∈ FreeFinResidual E ↔ ¬ FinSepM E s t := by
  constructor
  · rintro h ⟨M, _, op, hM, γ, hne⟩
    exact hne (h M inferInstance op hM γ)
  · intro hns M _ op hM γ
    by_contra hne
    exact hns ⟨M, inferInstance, op, hM, γ, hne⟩

/-- Congruence on `MagmaTerm` in any fixed model: if `a` and `b` evaluate identically, then substituting
`a` vs `b` into any term context gives the same value. -/
theorem eval_congr_term {M : Type} (op : M → M → M) (γ : ℕ → M) {x : ℕ} {a b : MagmaTerm}
    (hab : a.eval op γ = b.eval op γ) :
    ∀ C : MagmaTerm,
      (C.subst (Function.update MagmaTerm.var x a)).eval op γ =
      (C.subst (Function.update MagmaTerm.var x b)).eval op γ
  | .var k => by
      by_cases hk : k = x
      · subst hk; simp [MagmaTerm.subst, hab]
      · simp [MagmaTerm.subst, Function.update_of_ne hk]
  | .ap l r => by
      simp only [MagmaTerm.subst, MagmaTerm.eval, eval_congr_term op γ hab l, eval_congr_term op γ hab r]

/-- Abstract Marker Upgrade Theorem.
For any theory `E`, binary context `W(u, h) := C[x₀ := u, x₁ := h]` (or general `W : MagmaTerm → MagmaTerm → MagmaTerm`),
marker `hTerm`, and neutral `eTerm`:
1. If in every finite model of `E` we have `(W u hTerm).eval = u.eval` (for instance, when
   `(cls E hTerm, cls E eTerm) ∈ FreeFinResidual E`, `W` is built by substituting `hTerm` into a
   term context, and `Derives E (W u eTerm) u`), then `FinSepM E (W u hTerm) v ↔ FinSepM E u v`.
2. If a neutral specialization `σ` yields `Derives E (u.subst σ) (v.subst σ)` while
   `¬ Derives E ((W u hTerm).subst σ) (v.subst σ)`, then `¬ Derives E (W u hTerm) v`. -/
theorem general_marker_finSep_iff (E : List (MagmaTerm × MagmaTerm)) (W : MagmaTerm → MagmaTerm → MagmaTerm)
    (hTerm : MagmaTerm) (u v : MagmaTerm)
    (hfin : ∀ (M : Type) (_ : Finite M) (op : M → M → M), MModels op E → ∀ γ : ℕ → M,
      (W u hTerm).eval op γ = u.eval op γ) :
    FinSepM E (W u hTerm) v ↔ FinSepM E u v := by
  constructor
  · rintro ⟨M, hF, op, hM, γ, hne⟩
    refine ⟨M, hF, op, hM, γ, ?_⟩
    rwa [← hfin M hF op hM γ]
  · rintro ⟨M, hF, op, hM, γ, hne⟩
    refine ⟨M, hF, op, hM, γ, ?_⟩
    rwa [hfin M hF op hM γ]

/-- Derived finite invisibility from `(cls E hTerm, cls E eTerm) ∈ FreeFinResidual E` and
`Derives E (W u eTerm) u`, for any syntactic context `C` with marker slot `mSlot`. -/
theorem fin_invis_of_residual (E : List (MagmaTerm × MagmaTerm)) (C : MagmaTerm) (mSlot : ℕ) (hTerm eTerm u : MagmaTerm)
    (hres : (cls E hTerm, cls E eTerm) ∈ FreeFinResidual E)
    (hneut : Derives E (C.subst (Function.update MagmaTerm.var mSlot eTerm)) u) :
    ∀ (M : Type) (_ : Finite M) (op : M → M → M), MModels op E → ∀ γ : ℕ → M,
      (C.subst (Function.update MagmaTerm.var mSlot hTerm)).eval op γ = u.eval op γ := by
  intro M hF op hM γ
  have hhe : hTerm.eval op γ = eTerm.eval op γ := hres M hF op hM γ
  rw [eval_congr_term op γ hhe C]
  exact sound hneut op hM γ

/-- Ordinary separation via neutral specialization `σ : ℕ → MagmaTerm`. -/
theorem not_derives_of_neutral_subst (E : List (MagmaTerm × MagmaTerm)) (W : MagmaTerm → MagmaTerm → MagmaTerm)
    (hTerm u v : MagmaTerm) (σ : ℕ → MagmaTerm)
    (hnd : ¬ Derives E ((W u hTerm).subst σ) (v.subst σ)) :
    ¬ Derives E (W u hTerm) v :=
  fun hd => hnd (derives_subst_all hd σ)

/-! ## 2. Tarski's equation for right division, and group operations from it -/

/-- Tarski's equation `(ε)`: `y ≈ ((z ÷ z) ÷ (x ÷ y)) ÷ ((w ÷ w) ÷ x)`.
Variables: `0 = x`, `1 = y`, `2 = z`, `3 = w`. -/
def epsLaw : MagmaTerm × MagmaTerm :=
  (.var 1,
    .ap (.ap (.ap (.var 2) (.var 2)) (.ap (.var 0) (.var 1)))
        (.ap (.ap (.var 3) (.var 3)) (.var 0)))

/-- Every group with right division `a ÷ b = a * b⁻¹` satisfies Tarski's `(ε)`. -/
theorem group_models_epsLaw {G : Type} [Group G] :
    MModels (fun a b : G => a * b⁻¹) [epsLaw] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  simp only [epsLaw, MagmaTerm.eval]
  group

section TarskiLemmas

variable {M : Type} {op : M → M → M}

/-- Tarski Lemma 6(a): left cancellation from `(ε)`. -/
theorem eps_left_cancel (hM : MModels op [epsLaw]) {p s t : M} (h : op p s = op p t) : s = t := by
  have h1 := hM epsLaw (List.mem_singleton.2 rfl) (fun n => match n with | 0 => p | 1 => s | _ => p)
  have h2 := hM epsLaw (List.mem_singleton.2 rfl) (fun n => match n with | 0 => p | 1 => t | _ => p)
  simp only [epsLaw, MagmaTerm.eval] at h1 h2
  rw [h1, h, ← h2]

/-- Tarski Lemma 6(b): right cancellation from `(ε)`. -/
theorem eps_right_cancel (hM : MModels op [epsLaw]) {p s t : M} (h : op s p = op t p) : s = t := by
  have h1 := hM epsLaw (List.mem_singleton.2 rfl) (fun n => match n with | 0 => s | 1 => p | _ => p)
  have h2 := hM epsLaw (List.mem_singleton.2 rfl) (fun n => match n with | 0 => t | 1 => p | _ => p)
  simp only [epsLaw, MagmaTerm.eval] at h1 h2
  have h3 : op (op (op p p) (op t p)) (op (op p p) s) =
            op (op (op p p) (op t p)) (op (op p p) t) := by
    calc op (op (op p p) (op t p)) (op (op p p) s)
        = op (op (op p p) (op s p)) (op (op p p) s) := by rw [h]
      _ = p := h1.symm
      _ = op (op (op p p) (op t p)) (op (op p p) t) := h2
  exact eps_left_cancel hM (eps_left_cancel hM h3)

/-- Tarski Lemma 7: `(ε)` implies constant self-division `y ÷ y = z ÷ z`, right identity
`x ÷ (z ÷ z) = x`, and involution `(z ÷ z) ÷ ((z ÷ z) ÷ x) = x`. -/
theorem eps_identities (hM : MModels op [epsLaw]) :
    (∀ y z : M, op y y = op z z) ∧
    (∀ x z : M, op x (op z z) = x) ∧
    (∀ x z : M, op (op z z) (op (op z z) x) = x) := by
  have inst := fun x y z w : M =>
    hM epsLaw (List.mem_singleton.2 rfl) (fun n => match n with | 0 => x | 1 => y | 2 => z | _ => w)
  -- Step 1: `x = x ÷ ((w ÷ w) ÷ (w ÷ w))`
  have hstar2 : ∀ x w : M, x = op x (op (op w w) (op w w)) := fun x w => by
    have i1 := inst (op w w) x (op x x) w
    have i2 := inst x x x w
    simp only [epsLaw, MagmaTerm.eval] at i1 i2
    -- The left factor of `i1` is the right side of `i2`.
    rw [← i2] at i1
    exact i1
  -- Step 2: `y ÷ y = z ÷ z`
  have hconst : ∀ y z : M, op y y = op z z := fun y z => by
    have i3 := inst (op y y) (op y y) z y
    simp only [epsLaw, MagmaTerm.eval] at i3
    -- `i3`: `y ÷ y = ((z ÷ z) ÷ ((y ÷ y) ÷ (y ÷ y))) ÷ ((y ÷ y) ÷ (y ÷ y))`
    rw [← hstar2 (op (op z z) (op (op y y) (op y y))) y] at i3
    rw [← hstar2 (op z z) y] at i3
    exact i3
  -- Step 3: `x ÷ (z ÷ z) = x`
  have hrid : ∀ x z : M, op x (op z z) = x := fun x z => by
    have h1 := hstar2 x z
    rw [hconst (op z z) z] at h1
    exact h1.symm
  -- Step 4: `(z ÷ z) ÷ ((z ÷ z) ÷ x) = x`
  have hinv : ∀ x z : M, op (op z z) (op (op z z) x) = x := fun x z => by
    have i2 := inst x x x z
    simp only [epsLaw, MagmaTerm.eval] at i2
    rw [hconst x z, hconst (op z z) z] at i2
    exact i2.symm
  exact ⟨hconst, hrid, hinv⟩

end TarskiLemmas

/-- Constant-free right-division encodings of `1`, `t⁻¹`, and `a · b`. -/
def oneT (z : ℕ) : MagmaTerm := .ap (.var z) (.var z)
def invT (t : MagmaTerm) : MagmaTerm := .ap (.ap t t) t
def mulT (a b : MagmaTerm) : MagmaTerm := .ap a (invT b)

theorem eval_div_oneT {G : Type} [Group G] (z : ℕ) (γ : ℕ → G) :
    (oneT z).eval (fun a b => a * b⁻¹) γ = 1 := by
  simp [oneT, MagmaTerm.eval]

theorem eval_div_invT {G : Type} [Group G] (t : MagmaTerm) (γ : ℕ → G) :
    (invT t).eval (fun a b => a * b⁻¹) γ = (t.eval (fun a b => a * b⁻¹) γ)⁻¹ := by
  simp [invT, MagmaTerm.eval]

theorem eval_div_mulT {G : Type} [Group G] (a b : MagmaTerm) (γ : ℕ → G) :
    (mulT a b).eval (fun x y => x * y⁻¹) γ =
      a.eval (fun x y => x * y⁻¹) γ * b.eval (fun x y => x * y⁻¹) γ := by
  simp [mulT, invT, MagmaTerm.eval]

/-- Any `÷`-term over variables `< n` evaluates to `1` when all variables `< n` are set to `1`. -/
theorem eval_div_all_one {G : Type} [Group G] {n : ℕ} {γ : ℕ → G}
    (h1 : ∀ i < n, γ i = 1) :
    ∀ t : MagmaTerm, (∀ i, t.occurs i = true → i < n) → t.eval (fun a b => a * b⁻¹) γ = 1
  | .var i, ht => h1 i (ht i (by simp [MagmaTerm.occurs]))
  | .ap a b, ht => by
      simp only [MagmaTerm.eval]
      rw [eval_div_all_one h1 a (fun i hi => ht i (by simp [MagmaTerm.occurs, hi])),
          eval_div_all_one h1 b (fun i hi => ht i (by simp [MagmaTerm.occurs, hi])), inv_one, mul_one]

/-- A single binary law `L` axiomatizes a variety of groups in right division `÷` when every
magma model `(M, op)` of `[L]` carries a group structure with `op a b = a * b⁻¹`. -/
def IsDivGroupLaw (L : MagmaTerm × MagmaTerm) : Prop :=
  ∀ (M : Type) (op : M → M → M), MModels op [L] →
    ∃ (_ : Group M), ∀ a b : M, op a b = @HMul.hMul M M M _ a (@Inv.inv M _ b)

/-- Markers for a single law whose models are groups under right division `÷`. Let `hTerm` be a term
in variables `≥ n` that has the value `1` in every finite model of `L`, and another value in the
model `(G_∞, ÷)` at the assignment `γ_mark`. Then for all terms `u`, `v` in variables `< n`:
1. `FinSepM [L] (mulT u hTerm) v ↔ FinSepM [L] u v`;
2. `FinSepM [L] (mulT (.ap u v) hTerm) (oneT n) ↔ FinSepM [L] u v`;
3. the model `(G_∞, ÷)`, with the assignment that sends variables `< n` to
   `1` and the others to their values under `γ_mark`, separates both pairs, so neither is derivable
   from `L`. -/
theorem div_marker_upgrade (L : MagmaTerm × MagmaTerm) (hGrp : IsDivGroupLaw L) (n : ℕ)
    (hTerm : MagmaTerm) (hvars : ∀ i, hTerm.occurs i = true → n ≤ i)
    (hFinTriv : ∀ (M : Type) (_ : Finite M) (op : M → M → M), MModels op [L] →
      ∀ γ : ℕ → M, ∀ z : M, hTerm.eval op γ = op z z)
    (Ginf : Type) [Group Ginf] (hGinf : MModels (fun a b : Ginf => a * b⁻¹) [L])
    (γmark : ℕ → Ginf) (hne : hTerm.eval (fun a b => a * b⁻¹) γmark ≠ 1) :
    let γinf : ℕ → Ginf := fun i => if i < n then 1 else γmark i
    ∀ u v : MagmaTerm,
      (∀ i, u.occurs i = true → i < n) →
      (∀ i, v.occurs i = true → i < n) →
      (FinSepM [L] (mulT u hTerm) v ↔ FinSepM [L] u v) ∧
      (FinSepM [L] (mulT (.ap u v) hTerm) (oneT n) ↔ FinSepM [L] u v) ∧
      ((mulT u hTerm).eval (fun a b => a * b⁻¹) γinf ≠ v.eval (fun a b => a * b⁻¹) γinf) ∧
      ((mulT (.ap u v) hTerm).eval (fun a b => a * b⁻¹) γinf ≠
        (oneT n).eval (fun a b => a * b⁻¹) γinf) ∧
      ¬ Derives [L] (mulT u hTerm) v ∧
      ¬ Derives [L] (mulT (.ap u v) hTerm) (oneT n) := by
  intro γinf u v hu hv
  have hfin_mul : ∀ (M : Type) (hF : Finite M) (op : M → M → M) (hM : MModels op [L]) (γ : ℕ → M)
      (a : MagmaTerm), (mulT a hTerm).eval op γ = a.eval op γ := by
    intro M hF op hM γ a
    obtain ⟨inst, hop⟩ := hGrp M op hM
    let _ : Group M := inst
    have hop' : op = fun x y : M => x * y⁻¹ := funext fun x => funext fun y => hop x y
    subst hop'
    rw [eval_div_mulT]
    have hh : hTerm.eval (fun x y : M => x * y⁻¹) γ = 1 := by
      simpa using hFinTriv M hF _ hM γ 1
    rw [hh, mul_one]
  have hsep1 : FinSepM [L] (mulT u hTerm) v ↔ FinSepM [L] u v :=
    general_marker_finSep_iff [L] mulT hTerm u v (fun M hF op hM γ => hfin_mul M hF op hM γ u)
  have hsep2 : FinSepM [L] (mulT (.ap u v) hTerm) (oneT n) ↔ FinSepM [L] u v := by
    constructor
    · rintro ⟨M, hF, op, hM, γ, hne'⟩
      rw [hfin_mul M hF op hM γ (.ap u v)] at hne'
      obtain ⟨inst, hop⟩ := hGrp M op hM
      let _ : Group M := inst
      have hop' : op = fun x y : M => x * y⁻¹ := funext fun x => funext fun y => hop x y
      subst hop'
      refine ⟨M, hF, fun x y => x * y⁻¹, hM, γ, fun heq => hne' ?_⟩
      simp only [MagmaTerm.eval, eval_div_oneT, heq, mul_inv_cancel]
    · rintro ⟨M, hF, op, hM, γ, hne'⟩
      obtain ⟨inst, hop⟩ := hGrp M op hM
      let _ : Group M := inst
      have hop' : op = fun x y : M => x * y⁻¹ := funext fun x => funext fun y => hop x y
      subst hop'
      refine ⟨M, hF, fun x y => x * y⁻¹, hM, γ, ?_⟩
      rw [hfin_mul M hF _ hM γ (.ap u v)]
      simp only [MagmaTerm.eval, eval_div_oneT]
      intro h1
      exact hne' (mul_inv_eq_one.1 h1)
  have hmark_eq : hTerm.eval (fun a b => a * b⁻¹) γinf = hTerm.eval (fun a b => a * b⁻¹) γmark := by
    have hcongr : ∀ t : MagmaTerm, (∀ i, t.occurs i = true → γinf i = γmark i) →
        t.eval (fun a b => a * b⁻¹) γinf = t.eval (fun a b => a * b⁻¹) γmark := by
      intro t
      induction t with
      | var i => intro h; exact h i (by simp [MagmaTerm.occurs])
      | ap a b iha ihb =>
          intro h
          simp only [MagmaTerm.eval]
          rw [iha (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
              ihb (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))]
    refine hcongr hTerm fun i hi => ?_
    have hge := hvars i hi
    simp only [γinf, show ¬ i < n by omega, ↓reduceIte]
  have hu1 : u.eval (fun a b => a * b⁻¹) γinf = 1 :=
    eval_div_all_one (fun i hi => by simp [γinf, hi]) u hu
  have hv1 : v.eval (fun a b => a * b⁻¹) γinf = 1 :=
    eval_div_all_one (fun i hi => by simp [γinf, hi]) v hv
  have hinf1 : (mulT u hTerm).eval (fun a b => a * b⁻¹) γinf ≠
      v.eval (fun a b => a * b⁻¹) γinf := by
    rw [eval_div_mulT, hu1, hv1, one_mul, hmark_eq]
    exact hne
  have hinf2 : (mulT (.ap u v) hTerm).eval (fun a b => a * b⁻¹) γinf ≠
      (oneT n).eval (fun a b => a * b⁻¹) γinf := by
    rw [eval_div_mulT, MagmaTerm.eval, hu1, hv1, eval_div_oneT, inv_one, mul_one, one_mul, hmark_eq]
    exact hne
  refine ⟨hsep1, hsep2, hinf1, hinf2,
    fun hd => hinf1 (sound hd _ hGinf γinf),
    fun hd => hinf2 (sound hd _ hGinf γinf)⟩

/-! ## 3. None of the hypotheses can be dropped -/

/-- If `hTerm` may have a value other than `1` in a finite model, finite separation can change. For
the law `epsLaw`, which holds for right division in every group, take `hTerm = var
2`: no model separates `var 0` from itself, but `ℤ/2` separates `mulT (var 0) (var 2)` from `var 0`.
-/
theorem counterexample_drop_fin_invisibility :
    ¬ FinSepM [epsLaw] (.var 0) (.var 0) ∧
    FinSepM [epsLaw] (mulT (.var 0) (.var 2)) (.var 0) := by
  constructor
  · rintro ⟨_, _, _, _, _, hne⟩
    exact hne rfl
  · let _ : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
    refine ⟨Multiplicative (ZMod 2), inferInstance, fun a b => a * b⁻¹, group_models_epsLaw,
      fun i => if i = 2 then Multiplicative.ofAdd (1 : ZMod 2) else 1, ?_⟩
    rw [eval_div_mulT]
    simp only [MagmaTerm.eval, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, one_mul]
    decide

/-- If `hTerm` is trivial in all models, the marked pair can still be derivable: for `hTerm = oneT
2`, that is `var 2 ÷ var 2`, finite separation does not change, but `mulT (.var 0) (oneT 2) ≈ .var
0` follows from `epsLaw`. -/
theorem counterexample_drop_nontrivial_marker :
    Derives [epsLaw] (mulT (.var 0) (oneT 2)) (.var 0) := by
  refine (derives_iff_valid [epsLaw] _ _).2 fun M op hM γ => ?_
  obtain ⟨hconst, hrid, _⟩ := eps_identities hM
  simp only [mulT, invT, oneT, MagmaTerm.eval]
  -- `op (γ 0) (op (op (op (γ 2) (γ 2)) (op (γ 2) (γ 2))) (op (γ 2) (γ 2))) = γ 0`
  rw [hrid (op (γ 2) (γ 2)) (γ 2), hconst (op (γ 2) (γ 2)) (γ 2), hrid (γ 0) (γ 2)]

/-- If `hTerm` shares variables with `u`, the marked pair can be derivable even for a nontrivial
marker: with `u := invT hTerm` and `v := oneT 0`, the equation `mulT u hTerm ≈ v` holds in every
group. -/
theorem counterexample_drop_disjoint_vars (hTerm : MagmaTerm) :
    ∀ (G : Type) [Group G] (γ : ℕ → G),
      (mulT (invT hTerm) hTerm).eval (fun a b => a * b⁻¹) γ =
      (oneT 0).eval (fun a b => a * b⁻¹) γ := by
  intro G _ γ
  rw [eval_div_mulT, eval_div_invT, eval_div_oneT, inv_mul_cancel]

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.NeutralMarkers
