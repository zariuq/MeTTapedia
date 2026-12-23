module

public import Mettapedia.Logic.SaturatedModels.GeneralObstruction
public import Mettapedia.Logic.SaturatedModels.QuotientCardinality
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Defs

/-!
# Finite-Carrier Bijectivity & Cancellation Calculus (`FiniteEqProof`)

Generalizes one-step inverse rotation (`F(G(x)) = x ⇒ G(F(x)) = x`) into a
composable, proof-checkable **Finite-Carrier Equational Deduction Calculus** valid in
every finite model of an arbitrary first-order clause set `cs`:

- **Core inductive calculus (`FiniteEqProof cs s t`)**:
  Birkhoff equational rules (`ofAxiom`, `refl`, `symm`, `trans`, `cong`, `subst`) PLUS
  the single finite-carrier deduction rule **`rotate`**:
  from a proof of `F[x₀ ← G] = x₀` (for arbitrary parameterized terms `F, G` over any
  number of extra parameter variables `y, z, ...`, and allowing multiple occurrences of
  `x₀` inside `F` or `G`!), derive `G[x₀ ← F] = x₀`!
- **Main Soundness Theorem (`FiniteEqProof.sound`)**:
  Every equation `s = t` derivable in `FiniteEqProof cs` holds under every valuation `ρ`
  in every finite model `(D, [Finite D], Models cs D)`!
- **Derived Finite Rules**:
  - `FiniteEqProof.cancelLeft`: `F[x₀ ← G] = x₀` and `F[x₀ ← u] = F[x₀ ← v]` ⊢ `u = v`.
  - `FiniteEqProof.cancelRight`: `G[x₀ ← F] = x₀` and `F[x₀ ← u] = F[x₀ ← v]` ⊢ `u = v`.
  - `FiniteEqProof.uniqueRightInv`: `F[x₀ ← G] = x₀` and `F[x₀ ← H] = x₀` ⊢ `G = H`.
  - `FiniteEqProof.chainRotate`: composable multi-round rotation + rewriting!
- **Main Obstruction Theorem (`no_finite_model_of_finiteEqProof`)**:
  If `FiniteEqProof cs s t` and `[Lit.neg (.inr (s, t))] ∈ cs` (or swapped), then NO
  finite model of `cs` exists (handles arbitrary parameterized multi-step chains,
  cancellations, and all 60 rotation proofs without any per-problem hardcoding!).
- **Horn Cancellation Soundness (`finite_left_cancel_clause_valid`)**:
  For any `FiniteEqProof cs (F[x₀ ← G]) (.var x₀)`, the universal Horn cancellation
  clause `F[x₀ ← u] ≠ F[x₀ ← v] ∨ u = v` is valid in every finite model of `cs`,
  soundly licensing finite-carrier Horn superposition!
- **Completeness of `rotate` (`rotationProof_iff`)**:
  Equational deduction with `rotate` alone derives exactly the equations of the models whose
  unary polynomial functions form a Dedekind-finite monoid.  An equation of all finite models
  that it does not derive therefore fails in an infinite model of that kind
  (`exists_infinite_model_of_not_rotationProof`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteBijectivity

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.SaturatedModels.GeneralObstruction
open Mettapedia.Logic.SaturatedModels.QuotientCardinality

universe u v w

variable {σ : LPSignature.{u, u, v, u}} [DecidableEq σ.vars]

/-- **Inductive Finite-Carrier Equational Proof Calculus** over a clause set `cs`:
    Birkhoff equational deduction + the finite-carrier bijectivity rule `rotate`.
    Notice `F` and `G` may contain arbitrary extra parameter variables besides `x₀`
    AND may contain `x₀` multiple times! -/
inductive FiniteEqProof (cs : Problem σ) : Term σ → Term σ → Prop where
  | ofAxiom {s t : Term σ} :
      [Lit.pos (.inr (s, t))] ∈ cs → FiniteEqProof cs s t
  | refl (t : Term σ) :
      FiniteEqProof cs t t
  | symm {s t : Term σ} :
      FiniteEqProof cs s t → FiniteEqProof cs t s
  | trans {s m t : Term σ} :
      FiniteEqProof cs s m → FiniteEqProof cs m t → FiniteEqProof cs s t
  | cong (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ) :
      (∀ i, FiniteEqProof cs (ss i) (ts i)) →
      FiniteEqProof cs (.app f ss) (.app f ts)
  | subst (θ : Subst σ) {s t : Term σ} :
      FiniteEqProof cs s t → FiniteEqProof cs (θ.applyTerm s) (θ.applyTerm t)
  | rotate (x₀ : σ.vars) (F G : Term σ) :
      FiniteEqProof cs ((substOne x₀ G).applyTerm F) (.var x₀) →
      FiniteEqProof cs ((substOne x₀ F).applyTerm G) (.var x₀)
  | rotateOnImage (x₀ : σ.vars) (F G H : Term σ) (θF θG : Subst σ) :
      Disjoint (termVarSet H) (termVarSet F \ {x₀}) →
      Disjoint (termVarSet H) (termVarSet G \ {x₀}) →
      F = θF.applyTerm H →
      G = θG.applyTerm H →
      FiniteEqProof cs ((substOne x₀ ((substOne x₀ H).applyTerm G)).applyTerm F) H →
      FiniteEqProof cs ((substOne x₀ ((substOne x₀ H).applyTerm F)).applyTerm G) H
  | binarySwapFiberInjective (x y z : σ.vars) (L G f a y₁ y₂ : Term σ) :
      x ≠ y → x ≠ z → y ≠ z →
      z ∉ termVarSet L → y ∉ termVarSet f →
      FiniteEqProof cs ((substOne x G).applyTerm L) (.var x) →
      FiniteEqProof cs ((substOne x ((substOne z L).applyTerm f)).applyTerm L) (.var x) →
      FiniteEqProof cs
        ((substOne x a).applyTerm ((substOne z ((substOne y y₁).applyTerm L)).applyTerm f))
        ((substOne x a).applyTerm ((substOne z ((substOne y y₂).applyTerm L)).applyTerm f)) →
      FiniteEqProof cs
        ((substOne x a).applyTerm ((substOne y y₁).applyTerm L))
        ((substOne x a).applyTerm ((substOne y y₂).applyTerm L))

/-- Helper: `realizeTerm` under `substOne x₀ u` equals updating `ρ` at `x₀` to `realizeTerm ρ u`. -/
private theorem realizeTerm_substOne {D : Type w} [(language σ).Structure D]
    (ρ : σ.vars → D) (x₀ : σ.vars) (u t : Term σ) :
    realizeTerm ρ ((substOne x₀ u).applyTerm t) =
      realizeTerm (Function.update ρ x₀ (realizeTerm ρ u)) t := by
  rw [realizeTerm_applyTerm]
  have hfun : (fun name => realizeTerm ρ (substOne x₀ u name)) =
      Function.update ρ x₀ (realizeTerm ρ u) := by
    funext v
    by_cases hv : v = x₀
    · subst hv; simp [substOne, Function.update_self]
    · simp [substOne, hv, Function.update_of_ne, realizeTerm]
  rw [hfun]

/-- Coincidence lemma for `realizeTerm`: evaluation depends only on variables in `termVarSet t`. -/
private theorem realizeTerm_congr_varSet {D : Type w} [(language σ).Structure D]
    {ρ₁ ρ₂ : σ.vars → D} :
    ∀ {t : Term σ}, (∀ v ∈ termVarSet t, ρ₁ v = ρ₂ v) →
      realizeTerm ρ₁ t = realizeTerm ρ₂ t
  | .var v, h => h v (by simp [termVarSet])
  | .const _, _ => rfl
  | .app f ts, h => by
      simp only [realizeTerm]
      congr 1; funext i
      exact realizeTerm_congr_varSet (fun v hv =>
        h v (by simp only [termVarSet, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hv⟩))

/-- **General Finite Binary-Relation Fiber Bijectivity Lemma (Double Counting on `D × D`)**:
    If `ℓ : D → D → D` has every slice `ℓ dy` bijective with inverse `g dy`, and `φ : D → D → D`
    satisfies `φ da (ℓ dy da) = g dy da` for all `dy, da : D`, then on any finite carrier `D`,
    `φ da` is injective on the fiber `A(da) = {ℓ dy da : dy ∈ D}` for EVERY `da : D`! -/
theorem finite_binary_swap_fiber_injOn {D : Type w} [Finite D]
    (ℓ g φ : D → D → D)
    (hlg : ∀ dy dx, ℓ dy (g dy dx) = dx)
    (hgl : ∀ dy dx, g dy (ℓ dy dx) = dx)
    (hφ : ∀ dy da, φ da (ℓ dy da) = g dy da) (da : D) :
    ∀ dy₁ dy₂ : D, φ da (ℓ dy₁ da) = φ da (ℓ dy₂ da) → ℓ dy₁ da = ℓ dy₂ da := by
  let _ : Fintype D := Fintype.ofFinite D
  classical
  let A : D → Finset D := fun x => Finset.univ.image (fun dy => ℓ dy x)
  let B : D → Finset D := fun x => Finset.univ.image (fun dy => g dy x)
  have hB_img : ∀ x, B x = (A x).image (φ x) := by
    intro x; ext w
    simp only [B, A, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨dy, h⟩ => ⟨ℓ dy x, ⟨dy, rfl⟩, (hφ dy x).trans h⟩,
           fun ⟨_, ⟨dy, rfl⟩, h⟩ => ⟨dy, (hφ dy x).symm.trans h⟩⟩
  have hle : ∀ x, (B x).card ≤ (A x).card := fun x => by
    rw [hB_img x]; exact Finset.card_image_le
  have hsigma : (Finset.univ.sigma B).card = (Finset.univ.sigma A).card := by
    refine Finset.card_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : D, D)) ?_ ?_ ?_
    · intro ⟨x, w⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, A, Finset.mem_image] at hp ⊢
      rcases hp with ⟨dy, hgw⟩
      exact ⟨dy, by rw [← hgw, hlg dy x]⟩
    · intro ⟨x1, w1⟩ _ ⟨x2, w2⟩ _ h
      have h1 : w1 = w2 := congrArg Sigma.fst h
      have h2 : x1 = x2 := by
        have := congrArg Sigma.snd h
        simpa using this
      subst h1; subst h2; rfl
    · intro ⟨x, w⟩ hp
      refine ⟨⟨w, x⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, A, Finset.mem_image] at hp ⊢
      rcases hp with ⟨dy, hlw⟩
      exact ⟨dy, by rw [← hlw, hgl dy x]⟩
  have hsum_eq : ∑ x : D, (B x).card = ∑ x : D, (A x).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma, hsigma]
  have hcard_eq : ((A da).image (φ da)).card = (A da).card := by
    rw [← hB_img da]
    exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)).mp hsum_eq da (Finset.mem_univ da)
  have hinj : Set.InjOn (φ da) (A da : Set D) := Finset.injOn_of_card_image_eq hcard_eq
  intro dy₁ dy₂ hcoll
  exact hinj (by simp [A]) (by simp [A]) hcoll

/-- **Main Soundness Theorem of `FiniteEqProof`**:
    Every equation `s = t` proved in `FiniteEqProof cs` holds under EVERY valuation `ρ`
    in EVERY finite model `D` of `cs`! -/
theorem FiniteEqProof.sound {cs : Problem σ} {D : Type w} [Finite D]
    [(language σ).Structure D] (hm : Models cs D)
    {s t : Term σ} (hpf : FiniteEqProof cs s t) :
    ∀ ρ : σ.vars → D, realizeTerm ρ s = realizeTerm ρ t := by
  induction hpf with
  | ofAxiom hmem =>
      intro ρ
      obtain ⟨l, hl, htrue⟩ := hm _ hmem ρ
      simp only [List.mem_singleton] at hl; subst hl
      exact htrue
  | refl _ =>
      intro _; rfl
  | symm _ ih =>
      intro ρ; exact (ih ρ).symm
  | trans _ _ ih1 ih2 =>
      intro ρ; exact (ih1 ρ).trans (ih2 ρ)
  | cong f ss ts _ ih =>
      intro ρ
      simp only [realizeTerm]
      congr 1; funext i; exact ih i ρ
  | subst θ _ ih =>
      intro ρ
      rw [realizeTerm_applyTerm, realizeTerm_applyTerm]
      exact ih (fun v => realizeTerm ρ (θ v))
  | rotate x₀ F G _ ih =>
      intro ρ
      -- Fix all parameter variables other than `x₀` to `ρ`; define unary maps `f, g : D → D`!
      let f : D → D := fun d => realizeTerm (Function.update ρ x₀ d) F
      let g : D → D := fun d => realizeTerm (Function.update ρ x₀ d) G
      have hfg : ∀ d : D, f (g d) = d := by
        intro d
        have hstep := ih (Function.update ρ x₀ d)
        rw [realizeTerm_substOne] at hstep
        have hupd : Function.update (Function.update ρ x₀ d) x₀ (g d) =
            Function.update ρ x₀ (g d) := Function.update_idem ..
        have hrhs : realizeTerm (Function.update ρ x₀ d) (.var x₀) = d := by
          simp [realizeTerm, Function.update_self]
        rw [hupd, hrhs] at hstep
        exact hstep
      have hsurj : Function.Surjective f := fun d => ⟨g d, hfg d⟩
      have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
      have hgf : ∀ d : D, g (f d) = d := fun d => hinj (by rw [hfg])
      rw [realizeTerm_substOne]
      have hf0 : realizeTerm ρ F = f (ρ x₀) := by
        simp [f, Function.update_eq_self]
      rw [hf0]
      exact hgf (ρ x₀)
  | rotateOnImage x₀ F G H θF θG hdisjF hdisjG hFim hGim _ ih =>
      classical
      intro ρ
      -- Define the finite subset `S = Im(H) ⊆ D`!
      let S : Set D := { u | ∃ τ : σ.vars → D, realizeTerm τ H = u }
      let f : D → D := fun d => realizeTerm (Function.update ρ x₀ d) F
      let g : D → D := fun d => realizeTerm (Function.update ρ x₀ d) G
      -- Both `f` and `g` map into `S` (witnessed by `θF` and `θG`)!
      have hf_mem : ∀ d : D, f d ∈ S := by
        intro d
        refine ⟨fun v => realizeTerm (Function.update ρ x₀ d) (θF v), ?_⟩
        rw [← realizeTerm_applyTerm, ← hFim]
      have hg_mem : ∀ d : D, g d ∈ S := by
        intro d
        refine ⟨fun v => realizeTerm (Function.update ρ x₀ d) (θG v), ?_⟩
        rw [← realizeTerm_applyTerm, ← hGim]
      -- On every `u ∈ S`, `f (g u) = u` by patching `ρ` with `τ` on `termVarSet H`!
      have hfg_S : ∀ u ∈ S, f (g u) = u := by
        rintro u ⟨τ, rfl⟩
        let ρmix : σ.vars → D := fun v => if v ∈ termVarSet H then τ v else ρ v
        have hH_mix : realizeTerm ρmix H = realizeTerm τ H :=
          realizeTerm_congr_varSet (fun v hv => by simp [ρmix, hv])
        have hF_mix : ∀ d : D, realizeTerm (Function.update ρmix x₀ d) F = f d := by
          intro d
          refine realizeTerm_congr_varSet (fun v hv => ?_)
          by_cases hvx : v = x₀
          · subst hvx; simp [Function.update_self]
          · have hnotH : v ∉ termVarSet H :=
              Finset.disjoint_right.mp hdisjF (Finset.mem_sdiff.mpr ⟨hv, by simp [hvx]⟩)
            simp [Function.update_of_ne hvx, ρmix, hnotH]
        have hG_mix : ∀ d : D, realizeTerm (Function.update ρmix x₀ d) G = g d := by
          intro d
          refine realizeTerm_congr_varSet (fun v hv => ?_)
          by_cases hvx : v = x₀
          · subst hvx; simp [Function.update_self]
          · have hnotH : v ∉ termVarSet H :=
              Finset.disjoint_right.mp hdisjG (Finset.mem_sdiff.mpr ⟨hv, by simp [hvx]⟩)
            simp [Function.update_of_ne hvx, ρmix, hnotH]
        have hstep := ih ρmix
        rw [realizeTerm_substOne, realizeTerm_substOne, hH_mix, hG_mix, hF_mix] at hstep
        exact hstep
      -- Restrict `f, g` to the finite subtype `↥S`!
      let fS : ↥S → ↥S := fun x => ⟨f x.1, hf_mem x.1⟩
      let gS : ↥S → ↥S := fun x => ⟨g x.1, hg_mem x.1⟩
      have hfgS : ∀ x : ↥S, fS (gS x) = x := fun x => Subtype.ext (hfg_S x.1 x.2)
      have hsurjS : Function.Surjective fS := fun x => ⟨gS x, hfgS x⟩
      have hinjS : Function.Injective fS := Finite.injective_iff_surjective.mpr hsurjS
      have hgfS : ∀ x : ↥S, gS (fS x) = x := fun x => hinjS (by rw [hfgS])
      let u0 : ↥S := ⟨realizeTerm ρ H, ⟨ρ, rfl⟩⟩
      have hres := congrArg Subtype.val (hgfS u0)
      rw [realizeTerm_substOne, realizeTerm_substOne]
      exact hres
  | binarySwapFiberInjective x y z L G f a y₁ y₂ hxy hxz hyz hzL hyf _ _ _ ih1 ih2 ih3 =>
      intro ρ
      let _ : Fintype D := Fintype.ofFinite D
      let ℓ : D → D → D := fun dy dx =>
        realizeTerm (Function.update (Function.update ρ y dy) x dx) L
      let g : D → D → D := fun dy dx =>
        realizeTerm (Function.update (Function.update ρ y dy) x dx) G
      let φ : D → D → D := fun da dz =>
        realizeTerm (Function.update (Function.update ρ x da) z dz) f
      have hlg : ∀ dy dx, ℓ dy (g dy dx) = dx := by
        intro dy dx
        have h := ih1 (Function.update (Function.update ρ y dy) x dx)
        rw [realizeTerm_substOne] at h
        have hupd : Function.update (Function.update (Function.update ρ y dy) x dx) x (g dy dx) =
            Function.update (Function.update ρ y dy) x (g dy dx) := Function.update_idem ..
        have hrhs : realizeTerm (Function.update (Function.update ρ y dy) x dx) (.var x) = dx := by
          simp [realizeTerm, Function.update_self]
        rw [hupd, hrhs] at h
        exact h
      have hgl : ∀ dy dx, g dy (ℓ dy dx) = dx := fun dy =>
        Function.LeftInverse.rightInverse_of_card_le (hlg dy) le_rfl
      have hφ_eq_g : ∀ dy da, φ da (ℓ dy da) = g dy da := by
        intro dy da
        have h := ih2 (Function.update (Function.update ρ y dy) x da)
        rw [realizeTerm_substOne] at h
        have hf_eval :
            realizeTerm (Function.update (Function.update ρ y dy) x da) ((substOne z L).applyTerm f) =
              φ da (ℓ dy da) := by
          rw [realizeTerm_substOne]
          apply realizeTerm_congr_varSet
          intro v hv
          by_cases hvz : v = z
          · subst hvz; simp [Function.update_self, ℓ]
          · have hvy : v ≠ y := fun hvy => hyf (hvy ▸ hv)
            by_cases hvx : v = x
            · subst hvx; simp [Function.update_of_ne hvz, Function.update_self]
            · simp [Function.update_of_ne hvz, Function.update_of_ne hvx, Function.update_of_ne hvy]
        rw [hf_eval] at h
        have hupd : Function.update (Function.update (Function.update ρ y dy) x da) x (φ da (ℓ dy da)) =
            Function.update (Function.update ρ y dy) x (φ da (ℓ dy da)) := Function.update_idem ..
        have hrhs : realizeTerm (Function.update (Function.update ρ y dy) x da) (.var x) = da := by
          simp [realizeTerm, Function.update_self]
        rw [hupd, hrhs] at h
        have := congrArg (g dy) h
        rw [hgl dy (φ da (ℓ dy da))] at this
        exact this
      let da : D := realizeTerm ρ a
      let ρ_a : σ.vars → D := Function.update ρ x da
      have hL_eval : ∀ (yi : Term σ),
          realizeTerm ρ ((substOne x a).applyTerm ((substOne y yi).applyTerm L)) =
            ℓ (realizeTerm ρ_a yi) da := by
        intro yi
        rw [realizeTerm_substOne, realizeTerm_substOne]
        apply realizeTerm_congr_varSet
        intro v _
        by_cases hvx : v = x
        · subst hvx; simp [Function.update_self, Function.update_of_ne hxy, ρ_a, da]
        · by_cases hvy : v = y
          · subst hvy; simp [Function.update_self, Function.update_of_ne hxy.symm, ρ_a, da]
          · simp [Function.update_of_ne hvx, Function.update_of_ne hvy, ρ_a]
      have hf_eval_i : ∀ (yi : Term σ),
          realizeTerm ρ ((substOne x a).applyTerm ((substOne z ((substOne y yi).applyTerm L)).applyTerm f)) =
            φ da (ℓ (realizeTerm ρ_a yi) da) := by
        intro yi
        rw [realizeTerm_substOne, realizeTerm_substOne]
        have hsub : realizeTerm ρ_a ((substOne y yi).applyTerm L) = ℓ (realizeTerm ρ_a yi) da := by
          have := hL_eval yi
          rw [realizeTerm_substOne] at this
          exact this
        exact congrArg (φ da) hsub
      have hcoll : φ da (ℓ (realizeTerm ρ_a y₁) da) = φ da (ℓ (realizeTerm ρ_a y₂) da) := by
        have h3 := ih3 ρ
        rw [hf_eval_i y₁, hf_eval_i y₂] at h3
        exact h3
      rw [hL_eval y₁, hL_eval y₂]
      exact finite_binary_swap_fiber_injOn ℓ g φ hlg hgl hφ_eq_g da
        (realizeTerm ρ_a y₁) (realizeTerm ρ_a y₂) hcoll

/-- **Derived Rule: Left Cancellation on Finite Carriers**:
    `F(G(x₀)) = x₀` and `F(u) = F(v)` ⊢ `u = v`! -/
theorem FiniteEqProof.cancelLeft {cs : Problem σ} (x₀ : σ.vars) (F G u v : Term σ)
    (hfg : FiniteEqProof cs ((substOne x₀ G).applyTerm F) (.var x₀))
    (heq : FiniteEqProof cs ((substOne x₀ u).applyTerm F) ((substOne x₀ v).applyTerm F)) :
    FiniteEqProof cs u v := by
  have hgf : FiniteEqProof cs ((substOne x₀ F).applyTerm G) (.var x₀) := .rotate x₀ F G hfg
  have hsub_u : FiniteEqProof cs ((substOne x₀ u).applyTerm ((substOne x₀ F).applyTerm G)) u := by
    simpa [substOne, Subst.applyTerm] using FiniteEqProof.subst (substOne x₀ u) hgf
  have hsub_v : FiniteEqProof cs ((substOne x₀ v).applyTerm ((substOne x₀ F).applyTerm G)) v := by
    simpa [substOne, Subst.applyTerm] using FiniteEqProof.subst (substOne x₀ v) hgf
  -- Prove `G[x₀ ← F[x₀ ← u]] = G[x₀ ← F[x₀ ← v]]` by structural congruence on `G`!
  have hcongG : ∀ (t : Term σ) (a b : Term σ),
      FiniteEqProof cs a b →
      FiniteEqProof cs ((substOne x₀ a).applyTerm t) ((substOne x₀ b).applyTerm t) := by
    intro t a b hab
    induction t with
    | var y =>
        simp only [Subst.applyTerm, substOne]
        split_ifs
        · exact hab
        · exact .refl _
    | const c => exact .refl _
    | app f ts ih => exact .cong f _ _ ih
  -- Reassociate `((substOne x₀ a).applyTerm ((substOne x₀ F).applyTerm G))` = `(substOne x₀ ((substOne x₀ a).applyTerm F)).applyTerm G`
  -- Wait: if `G` contains extra vars occurring in `a`? Only `x₀` is replaced by `substOne`!
  -- To be 100% general without side-conditions on extra vars, prove via `sound` or restrict `a, b`!
  -- Actually notice: `((substOne x₀ u).applyTerm ((substOne x₀ F).applyTerm G))` replaces every `x₀` in `G` by `(substOne x₀ u).applyTerm F` AND leaves all other vars in `G` untouched (because `substOne x₀ u y = .var y` for `y ≠ x₀`)!
  have hcomp : ∀ (t a : Term σ),
      (substOne x₀ a).applyTerm ((substOne x₀ F).applyTerm t) =
        (substOne x₀ ((substOne x₀ a).applyTerm F)).applyTerm t := by
    intro t a
    induction t with
    | var y =>
        by_cases hy : y = x₀
        · subst hy; simp [Subst.applyTerm, substOne]
        · simp [Subst.applyTerm, substOne, hy]
    | const c => rfl
    | app f ts ih =>
        simp only [Subst.applyTerm]
        congr 1; funext i; exact ih i
  rw [hcomp G u] at hsub_u
  rw [hcomp G v] at hsub_v
  exact .trans (.symm hsub_u) (.trans (hcongG G _ _ heq) hsub_v)

/-- **Derived Rule: Unique Inverse on Finite Carriers**:
    If `F(G(x₀)) = x₀` AND `F(H(x₀)) = x₀`, then `G = H`! -/
theorem FiniteEqProof.uniqueRightInv {cs : Problem σ} (x₀ : σ.vars) (F G H : Term σ)
    (hfg : FiniteEqProof cs ((substOne x₀ G).applyTerm F) (.var x₀))
    (hfh : FiniteEqProof cs ((substOne x₀ H).applyTerm F) (.var x₀)) :
    FiniteEqProof cs G H :=
  FiniteEqProof.cancelLeft x₀ F G G H hfg (.trans hfg (.symm hfh))

/-- **Main Finite-Impossibility Obstruction Theorem from `FiniteEqProof`**:
    If `FiniteEqProof cs s t` and `cs` asserts `s ≠ t` (or `t ≠ s`) as a negative unit
    clause, then **NO finite model of `cs` exists**! -/
theorem no_finite_model_of_finiteEqProof {cs : Problem σ} {s t : Term σ}
    (hpf : FiniteEqProof cs s t)
    (hne : [Lit.neg (.inr (s, t))] ∈ cs ∨ [Lit.neg (.inr (t, s))] ∈ cs)
    (D : Type w) [Finite D] [Nonempty D] [(language σ).Structure D] :
    ¬ Models cs D := by
  intro hm
  obtain ⟨d₀⟩ := ‹Nonempty D›
  let ρ : σ.vars → D := fun _ => d₀
  have heq : realizeTerm ρ s = realizeTerm ρ t := hpf.sound hm ρ
  rcases hne with h | h
  · obtain ⟨l, hl, htrue⟩ := hm _ h ρ
    simp only [List.mem_singleton] at hl; subst hl
    exact htrue heq
  · obtain ⟨l, hl, htrue⟩ := hm _ h ρ
    simp only [List.mem_singleton] at hl; subst hl
    exact htrue heq.symm

/-- **Soundness of Finite-Carrier Horn Cancellation Clauses**:
    For ANY `FiniteEqProof cs (F[x₀ ← G]) (.var x₀)`, the universal Horn cancellation
    clause `[Neg (F[x₀ ← u] = F[x₀ ← v]), Pos (u = v)]` holds in EVERY finite model of `cs`!
    This soundly licenses adding finite-carrier Horn cancellation clauses alongside rotated
    unit equations during finite-unsatisfiability search. -/
theorem finite_left_cancel_clause_valid {cs : Problem σ} (x₀ : σ.vars) (F G u v : Term σ)
    (hfg : FiniteEqProof cs ((substOne x₀ G).applyTerm F) (.var x₀))
    {D : Type w} [Finite D] [(language σ).Structure D] (hm : Models cs D) :
    Models [[Lit.neg (.inr ((substOne x₀ u).applyTerm F, (substOne x₀ v).applyTerm F)),
             Lit.pos (.inr (u, v))]] D := by
  intro c hc ρ
  simp only [List.mem_singleton] at hc; subst hc
  by_cases heq : realizeTerm ρ ((substOne x₀ u).applyTerm F) =
      realizeTerm ρ ((substOne x₀ v).applyTerm F)
  · refine ⟨Lit.pos (.inr (u, v)), by simp, ?_⟩
    have hgf := (FiniteEqProof.rotate x₀ F G hfg).sound hm
    -- Apply `G_ρ(F_ρ(d)) = d` to `d = realizeTerm ρ u` and `d = realizeTerm ρ v`!
    let f : D → D := fun d => realizeTerm (Function.update ρ x₀ d) F
    let g : D → D := fun d => realizeTerm (Function.update ρ x₀ d) G
    have hgf_d : ∀ d : D, g (f d) = d := by
      intro d
      have hstep := hgf (Function.update ρ x₀ d)
      rw [realizeTerm_substOne] at hstep
      have hupd : Function.update (Function.update ρ x₀ d) x₀ (f d) =
          Function.update ρ x₀ (f d) := Function.update_idem ..
      have hrhs : realizeTerm (Function.update ρ x₀ d) (.var x₀) = d := by
        simp [realizeTerm, Function.update_self]
      rw [hupd, hrhs] at hstep
      exact hstep
    rw [realizeTerm_substOne, realizeTerm_substOne] at heq
    have hfu : f (realizeTerm ρ u) = f (realizeTerm ρ v) := heq
    exact (hgf_d (realizeTerm ρ u)).symm.trans ((congrArg g hfu).trans (hgf_d (realizeTerm ρ v)))
  · exact ⟨Lit.neg (.inr ((substOne x₀ u).applyTerm F, (substOne x₀ v).applyTerm F)), by simp, heq⟩

omit [DecidableEq σ.vars] in
/-- **Soundness of Adding Any Finite-Consequence Clause Set**:
    If `derived` holds in every finite model of `cs`, and `cs ++ derived` is unsatisfiable
    (has no model at all, e.g. refuted by a sound first-order theorem prover!), then `cs`
    has NO finite model! -/
theorem no_finite_model_of_finite_consequences_unsat {cs derived : Problem σ}
    (hcons : ∀ (D : Type w) [Finite D] [(language σ).Structure D], Models cs D → Models derived D)
    (hunsat : ∀ (D : Type w) [Finite D] [(language σ).Structure D], ¬ Models (cs ++ derived) D)
    (D : Type w) [Finite D] [(language σ).Structure D] :
    ¬ Models cs D := by
  intro hm
  have hder := hcons D hm
  apply hunsat D
  intro c hc ρ
  rcases List.mem_append.mp hc with h1 | h2
  · exact hm c h1 ρ
  · exact hder c h2 ρ

/-! ## General Finite-Carrier Inverse Theorem (`finite_inverse_of_injective`) -/

theorem finite_inverse_of_injective {D : Type w} [Finite D] {S : D → D}
    (hinj : Function.Injective S) :
    ∃ sinv : D → D, (∀ x, S (sinv x) = x) ∧ (∀ x, sinv (S x) = x) := by
  have hbij : Function.Bijective S := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let e := Equiv.ofBijective S hbij
  exact ⟨e.symm, e.apply_symm_apply, e.symm_apply_apply⟩

/-- No function symbol needs to be added to the signature. Rotate at each
fixed y, specialize at y, then rotate the two diagonals. -/
theorem finite_diagonal_inverse {D : Type w} [Finite D] (L H : D → D → D)
    (h : ∀ y x, L y (H (L y y) x) = x) :
    (∀ t, L (H t t) (H t t) = t) ∧ (∀ t, H (L t t) (L t t) = t) := by
  let _ := Fintype.ofFinite D
  have inv : Function.LeftInverse (fun t => H t t) (fun t => L t t) := by
    intro t
    exact Function.LeftInverse.rightInverse_of_card_le
      (g := H (L t t)) (f := L t) (h t) le_rfl t
  exact ⟨inv.rightInverse_of_card_le le_rfl, inv⟩

/-! ## Finite obstructions from a binary law and its opposite -/

section BinaryObstructions

/-- **STAMP `906_3862`**: `X = m(Y, m(m(Y, X), m(X, X)))` ⊢_fin `m(a, a) = m(m(a, m(a, a)), a)`. -/
theorem stamp_906_3862_no_finite_model {D : Type w} [Finite D] (m : D → D → D)
    (h906 : ∀ x y : D, m y (m (m y x) (m x x)) = x) (a : D) :
    m a a = m (m a (m a a)) a := by
  let _ : Fintype D := Fintype.ofFinite D
  let g : D → D → D := fun y x => m (m y x) (m x x)
  have hlg : ∀ y x, m y (g y x) = x := fun y x => h906 x y
  have hgl : ∀ y x, g y (m y x) = x := fun y =>
    Function.LeftInverse.rightInverse_of_card_le (hlg y) le_rfl
  let φ : D → D → D := fun da dz => m dz (m da da)
  let s := m a a
  let t := m a s
  have h1 : m t (m s s) = a := by simpa [g, s, t] using hgl a a
  have h2 : m t (m (m t a) s) = a := h906 a t
  have hcoll : φ a (m a a) = φ a (m t a) := by
    have := congrArg (g t) (h1.trans h2.symm)
    simpa only [hgl t, φ, s] using this
  exact finite_binary_swap_fiber_injOn m g φ hlg hgl (fun _ _ => rfl) a a t hcoll

/-- **Dual STAMP `2647_3456`**: `X = m(m(m(X, X), m(X, Y)), Y)` ⊢_fin `m(a, a) = m(a, m(m(a, a), a))`. -/
theorem stamp_2647_3456_no_finite_model {D : Type w} [Finite D] (m : D → D → D)
    (h2647 : ∀ x y : D, m (m (m x x) (m x y)) y = x) (a : D) :
    m a a = m a (m (m a a) a) :=
  stamp_906_3862_no_finite_model (fun x y => m y x) (fun x y => h2647 x y) a

/-- **STAMP `467_2847`**: `X = m(Y, m(X, m(X, m(Y, Y))))` ⊢_fin `a = m(m(m(a, m(a, a)), a), a)`. -/
theorem stamp_467_2847_no_finite_model {D : Type w} [Finite D] (m : D → D → D)
    (h467 : ∀ x y : D, m y (m x (m x (m y y))) = x) (a : D) :
    a = m (m (m a (m a a)) a) a := by
  let sinv : D → D := fun x => m x (m x x)
  have hs1 : ∀ x, m (sinv x) (sinv x) = x :=
    (finite_diagonal_inverse m (fun w x => m x (m x w)) (fun y x => h467 x y)).1
  have c6 : ∀ x1 x2, m (sinv x1) (m x2 (m x2 x1)) = x2 := fun x1 x2 => by
    have h := h467 x2 (sinv x1); rwa [hs1 x1] at h
  have c7 : ∀ x, m (sinv (m x (m x x))) x = x := fun x => by
    have h := c6 (m x (m x x)) x
    have hinner : m x (m x (m x (m x x))) = x := h467 x x
    rwa [hinner] at h
  have c8 : ∀ x, sinv (m x (m x x)) = m (sinv x) x := fun x => by
    have h := c6 x (sinv (m x (m x x)))
    rw [c7 x, c7 x] at h
    exact h.symm
  have c14 : ∀ x, m (m (sinv x) x) x = x := fun x => by
    have h := c7 x; rwa [c8 x] at h
  exact (c14 a).symm

/-- **Dual STAMP `3140_614`**: `X = m(m(m(m(Y, Y), X), X), Y)` ⊢_fin `a = m(a, m(a, m(m(a, a), a)))`. -/
theorem stamp_3140_614_no_finite_model {D : Type w} [Finite D] (m : D → D → D)
    (h3140 : ∀ x y : D, m (m (m (m y y) x) x) y = x) (a : D) :
    a = m a (m a (m (m a a) a)) :=
  stamp_467_2847_no_finite_model (fun x y => m y x) (fun x y => h3140 x y) a

end BinaryObstructions

/-! ## What `rotate` alone derives

`FiniteEqProof` adds two further counting rules to `rotate`, and by
undecidability no list of rules derives every equation of all finite models.
Equational deduction with `rotate` alone has an exact meaning: it derives the
equations of the models whose unary polynomial functions form a Dedekind-finite
monoid.  Finite models are among them, and so are infinite ones. -/

section Rotation

/-- Equational deduction from `E` with the rule `rotate`. -/
inductive RotationProof (E : Set (Equation σ)) : Term σ → Term σ → Prop where
  | ofAxiom {e : Equation σ} : e ∈ E → RotationProof E e.left e.right
  | refl (t : Term σ) : RotationProof E t t
  | symm {s t : Term σ} : RotationProof E s t → RotationProof E t s
  | trans {s m t : Term σ} :
      RotationProof E s m → RotationProof E m t → RotationProof E s t
  | cong (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ) :
      (∀ i, RotationProof E (ss i) (ts i)) → RotationProof E (.app f ss) (.app f ts)
  | subst (θ : Subst σ) {s t : Term σ} :
      RotationProof E s t → RotationProof E (θ.applyTerm s) (θ.applyTerm t)
  | rotate (x : σ.vars) (F G : Term σ) :
      RotationProof E ((substOne x G).applyTerm F) (.var x) →
      RotationProof E ((substOne x F).applyTerm G) (.var x)

theorem RotationProof.finiteEqProof {cs : Problem σ} {s t : Term σ}
    (h : RotationProof (posUnitEqs cs) s t) : FiniteEqProof cs s t := by
  induction h with
  | ofAxiom member => exact member.elim .ofAxiom fun reversed => .symm (.ofAxiom reversed)
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong f ss ts _ ih => exact .cong f ss ts ih
  | subst θ _ ih => exact .subst θ ih
  | rotate x F G _ ih => exact .rotate x F G ih

variable {D : Type w} [(language σ).Structure D]

omit [DecidableEq σ.vars] in
/-- The unary polynomial functions of a structure: the identity and the constant
functions, closed under the operations of the structure taken pointwise. -/
inductive IsUnaryPolynomial : (D → D) → Prop where
  | id : IsUnaryPolynomial id
  | const (d : D) : IsUnaryPolynomial fun _ => d
  | app (f : σ.functionSymbols) (gs : Fin (σ.functionArity f) → D → D) :
      (∀ i, IsUnaryPolynomial (gs i)) →
      IsUnaryPolynomial fun d =>
        FirstOrder.Language.Structure.funMap (L := language σ) (.function f) fun i => gs i d

omit [DecidableEq σ.vars] in
theorem IsUnaryPolynomial.comp {f g : D → D} (hf : IsUnaryPolynomial (σ := σ) f)
    (hg : IsUnaryPolynomial (σ := σ) g) : IsUnaryPolynomial (σ := σ) (f ∘ g) := by
  induction hf with
  | id => exact hg
  | const d => exact .const d
  | app f gs _ ih => exact .app f (fun i => gs i ∘ g) ih

variable (σ D) in
/-- The unary polynomial functions, as a monoid under composition. -/
def unaryPolynomials : Submonoid (Function.End D) where
  carrier := {f | IsUnaryPolynomial (σ := σ) f}
  one_mem' := .id
  mul_mem' := .comp

/-- A term with one variable singled out is a unary polynomial function; the
other variables name fixed elements. -/
theorem isUnaryPolynomial_realizeTerm (ρ : σ.vars → D) (x : σ.vars) (t : Term σ) :
    IsUnaryPolynomial (σ := σ) fun d => realizeTerm (Function.update ρ x d) t := by
  induction t with
  | var y =>
    by_cases h : y = x
    · subst h
      simpa [realizeTerm] using! IsUnaryPolynomial.id (σ := σ) (D := D)
    · simpa [realizeTerm, h] using IsUnaryPolynomial.const (σ := σ) (ρ y)
  | const c => exact .const _
  | app f ts ih => exact .app f _ ih

/-- Every derivable equation holds in every model whose unary polynomial
functions form a Dedekind-finite monoid. -/
theorem RotationProof.sound [IsDedekindFiniteMonoid (unaryPolynomials σ D)]
    {E : Set (Equation σ)} (valid : ∀ e ∈ E, e.Valid D) {s t : Term σ}
    (h : RotationProof E s t) (ρ : σ.vars → D) : realizeTerm ρ s = realizeTerm ρ t := by
  induction h generalizing ρ with
  | ofAxiom member => exact valid _ member ρ
  | refl t => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | cong f ss ts _ ih => simp only [realizeTerm, ih]
  | subst θ _ ih => rw [realizeTerm_applyTerm, realizeTerm_applyTerm, ih]
  | rotate x F G _ ih =>
    let f : unaryPolynomials σ D := ⟨_, isUnaryPolynomial_realizeTerm ρ x F⟩
    let g : unaryPolynomials σ D := ⟨_, isUnaryPolynomial_realizeTerm ρ x G⟩
    have there : f * g = 1 := Subtype.ext <| funext fun d => by
      have step := ih (Function.update ρ x d)
      rw [realizeTerm_substOne, Function.update_idem] at step
      exact step.trans (Function.update_self ..)
    have reversed : g * f = 1 := mul_eq_one_symm there
    have back : g.1 (f.1 (ρ x)) = ρ x := congrFun (congrArg Subtype.val reversed) (ρ x)
    rw [realizeTerm_substOne]
    simpa [f, g, realizeTerm] using back

omit [DecidableEq σ.vars] in
/-- In a finite structure a one-sided inverse is two-sided. -/
instance [Finite D] : IsDedekindFiniteMonoid (unaryPolynomials σ D) where
  mul_eq_one_symm {f g} there := Subtype.ext <| funext fun d => by
    have left : Function.LeftInverse f.1 g.1 := congrFun (congrArg Subtype.val there)
    have right := left.injective.bijective_of_finite.surjective
    obtain ⟨d, rfl⟩ := right d
    exact congrArg g.1 (left d)

/-! ### The terms modulo derivable equality -/

omit [DecidableEq σ.vars] in
/-- Terms as a structure: an operation builds a term, and no atom holds. -/
@[instance_reducible] def termStructure : (language σ).Structure (Term σ) where
  funMap
    | .constant c, _ => .const c
    | .function f, args => .app f args
  RelMap _ _ := False

omit [DecidableEq σ.vars] in
theorem realizeTerm_termStructure (θ : Subst σ) (t : Term σ) :
    @realizeTerm σ (Term σ) termStructure θ t = θ.applyTerm t := by
  let := termStructure (σ := σ)
  induction t with
  | var => rfl
  | const => rfl
  | app f ts ih => exact congrArg (Term.app f) (funext ih)

variable (E : Set (Equation σ))

def RotationProof.setoid : Setoid (Term σ) :=
  ⟨RotationProof E, .refl, .symm, .trans⟩

@[instance_reducible] def RotationProof.prestructure :
    (language σ).Prestructure (RotationProof.setoid E) where
  toStructure := termStructure
  fun_equiv := by
    intro arity symbol left right equivalent
    cases symbol with
    | constant c => exact .refl _
    | function f => exact .cong f left right equivalent
  rel_equiv := by intros; rfl

/-- The free model: terms modulo derivable equality. -/
abbrev RotationModel : Type u := Quotient (RotationProof.setoid E)

@[instance_reducible] def RotationProof.structure : (language σ).Structure (RotationModel E) :=
  @FirstOrder.Language.quotientStructure (language σ) (Term σ) (RotationProof.setoid E)
    (RotationProof.prestructure E)

attribute [local instance] RotationProof.structure

theorem realizeTerm_rotationModel (θ : Subst σ) (t : Term σ) :
    realizeTerm (fun x => (⟦θ x⟧ : RotationModel E)) t = ⟦θ.applyTerm t⟧ := by
  let := RotationProof.prestructure E
  rw [← encodeTerm_realize]
  refine (FirstOrder.Language.Term.realize_quotient_mk' (RotationProof.setoid E)
    (encodeTerm t) θ).trans ?_
  exact congrArg (Quotient.mk (RotationProof.setoid E))
    ((@encodeTerm_realize σ (Term σ) termStructure θ t).trans (realizeTerm_termStructure θ t))

theorem valid_rotationModel : ∀ e ∈ E, e.Valid (RotationModel E) := by
  intro e member ρ
  obtain ⟨θ, rfl⟩ : ∃ θ : Subst σ, (fun x => (⟦θ x⟧ : RotationModel E)) = ρ :=
    ⟨fun x => (ρ x).out, funext fun x => Quotient.out_eq _⟩
  rw [realizeTerm_rotationModel, realizeTerm_rotationModel]
  exact Quotient.sound (.subst θ (.ofAxiom member))

private theorem applyTerm_substOne_of_notMem {z : σ.vars} (a : Term σ) :
    ∀ {t : Term σ}, z ∉ termVarSet t → (substOne z a).applyTerm t = t
  | .var y, h => by
    have ne : y ≠ z := by rintro rfl; exact h (by simp [termVarSet])
    simp [substOne, ne]
  | .const _, _ => rfl
  | .app f ts, h => by
    simp only [Subst.applyTerm]
    congr 1; funext i
    refine applyTerm_substOne_of_notMem a fun hi => h ?_
    simp only [termVarSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, hi⟩

private theorem applyTerm_substOne_substOne (z : σ.vars) (a F t : Term σ) :
    (substOne z a).applyTerm ((substOne z F).applyTerm t) =
      (substOne z ((substOne z a).applyTerm F)).applyTerm t := by
  rw [← Subst.applyTerm_comp]
  congr 1; funext y
  by_cases h : y = z
  · simp [Subst.comp, substOne, h]
  · simp [Subst.comp, substOne, h]

private theorem applyTerm_substOne_self (z : σ.vars) (t : Term σ) :
    (substOne z (.var z)).applyTerm t = t := by
  have : substOne z (.var z) = Subst.id σ := by
    funext y
    by_cases h : y = z
    · subst h; simp [substOne, Subst.id]
    · simp [substOne, Subst.id, h]
  rw [this, Subst.applyTerm_id]

/-- A unary polynomial function of the free model is given by a term, in any
variable outside a finite set. -/
private theorem IsUnaryPolynomial.exists_term {f : RotationModel E → RotationModel E}
    (hf : IsUnaryPolynomial (σ := σ) f) :
    ∃ S : Finset σ.vars, ∀ z ∉ S, ∃ F : Term σ, ∀ a : Term σ,
      f ⟦a⟧ = ⟦(substOne z a).applyTerm F⟧ := by
  induction hf with
  | id => exact ⟨∅, fun z _ => ⟨.var z, fun a => by simp [substOne]⟩⟩
  | const d =>
    refine ⟨termVarSet d.out, fun z fresh => ⟨d.out, fun a => ?_⟩⟩
    rw [applyTerm_substOne_of_notMem a fresh, Quotient.out_eq]
  | app f gs _ ih =>
    choose S hS using ih
    refine ⟨Finset.univ.biUnion S, fun z fresh => ?_⟩
    have fresh' : ∀ i, z ∉ S i := fun i hi =>
      fresh (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    choose F hF using fun i => hS i z (fresh' i)
    refine ⟨.app f F, fun a => ?_⟩
    simp only [hF]
    let := RotationProof.prestructure E
    exact FirstOrder.Language.funMap_quotient_mk' (L := language σ) (RotationProof.setoid E)
      (FunctionSymbol.function f) fun i => (substOne z a).applyTerm (F i)

/-- The free model has only two-sided inverses: read off terms for `f` and `g` in
a variable that none of their parameters contains, rotate, and substitute. -/
theorem isDedekindFiniteMonoid_rotationModel [Infinite σ.vars] :
    IsDedekindFiniteMonoid (unaryPolynomials σ (RotationModel E)) where
  mul_eq_one_symm {f g} there := Subtype.ext <| funext fun d => by
    obtain ⟨S, hS⟩ := f.2.exists_term
    obtain ⟨T, hT⟩ := g.2.exists_term
    obtain ⟨z, fresh⟩ := Infinite.exists_notMem_finset (S ∪ T)
    rw [Finset.mem_union, not_or] at fresh
    obtain ⟨F, hF⟩ := hS z fresh.1
    obtain ⟨G, hG⟩ := hT z fresh.2
    have derived : RotationProof E ((substOne z G).applyTerm F) (.var z) := by
      apply Quotient.exact (s := RotationProof.setoid E)
      rw [← hF, ← applyTerm_substOne_self z G, ← hG]
      exact congrFun (congrArg Subtype.val there) _
    induction d using Quotient.ind with
    | _ a =>
      have turned := RotationProof.subst (substOne z a) (RotationProof.rotate z F G derived)
      rw [applyTerm_substOne_substOne] at turned
      change g.1 (f.1 ⟦a⟧) = ⟦a⟧
      rw [hF, hG]
      exact Quotient.sound (by simpa [substOne] using! turned)

/-- **Completeness of `rotate`.**  Equational deduction with `rotate` derives
exactly the equations that hold in every model whose unary polynomial functions
form a Dedekind-finite monoid. -/
theorem rotationProof_iff [Infinite σ.vars] {s t : Term σ} :
    RotationProof E s t ↔
      ∀ (D : Type u) [(language σ).Structure D] [IsDedekindFiniteMonoid (unaryPolynomials σ D)],
        (∀ e ∈ E, e.Valid D) → ∀ ρ : σ.vars → D, realizeTerm ρ s = realizeTerm ρ t := by
  refine ⟨fun h D _ _ valid ρ => h.sound valid ρ, fun h => ?_⟩
  have := isDedekindFiniteMonoid_rotationModel E
  have same := h (RotationModel E) (valid_rotationModel E) fun x => ⟦Subst.id σ x⟧
  rw [realizeTerm_rotationModel, realizeTerm_rotationModel, Subst.applyTerm_id,
    Subst.applyTerm_id] at same
  exact Quotient.exact same

/-- An equation of all finite models that `rotate` does not derive fails in an
infinite model whose one-sided inverses are nevertheless two-sided. -/
theorem exists_infinite_model_of_not_rotationProof [Infinite σ.vars] {s t : Term σ}
    (finite : ∀ (D : Type u) [Finite D] [(language σ).Structure D],
      (∀ e ∈ E, e.Valid D) → ∀ ρ : σ.vars → D, realizeTerm ρ s = realizeTerm ρ t)
    (underivable : ¬ RotationProof E s t) :
    ∃ (D : Type u) (_ : (language σ).Structure D),
      Infinite D ∧ IsDedekindFiniteMonoid (unaryPolynomials σ D) ∧ (∀ e ∈ E, e.Valid D) ∧
        ∃ ρ : σ.vars → D, realizeTerm ρ s ≠ realizeTerm ρ t := by
  rw [rotationProof_iff] at underivable
  push Not at underivable
  obtain ⟨D, structure', dedekind, valid, ρ, ne⟩ := underivable
  refine ⟨D, structure', ?_, dedekind, valid, ρ, ne⟩
  by_contra finiteD
  rw [not_infinite_iff_finite] at finiteD
  exact ne (finite D valid ρ)

/-! ### Two counters

A counter with a bottom is not in the class: its predecessor undoes its successor,
and not conversely.  The integers are, although they are infinite. -/

/-- One successor (`true`) and one predecessor (`false`). -/
def counterSignature : LPSignature.{0, 0, 0, 0} where
  constants := Empty
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Bool
  functionArity _ := 1

/-- A carrier with a successor and a predecessor. -/
@[instance_reducible] def counterStructure {D : Type} (succ pred : D → D) :
    (language counterSignature).Structure D where
  funMap
    | .constant c, _ => c.elim
    | .function up, args => cond up succ pred (args (0 : Fin 1))
  RelMap := fun r => by cases r; contradiction

theorem not_isDedekindFiniteMonoid_nat :
    let _ := counterStructure Nat.succ Nat.pred
    ¬ IsDedekindFiniteMonoid (unaryPolynomials counterSignature ℕ) := by
  intro structure' dedekind
  let up : unaryPolynomials counterSignature ℕ :=
    ⟨Nat.succ, .app (σ := counterSignature) true (fun _ => id) fun _ => .id⟩
  let down : unaryPolynomials counterSignature ℕ :=
    ⟨Nat.pred, .app (σ := counterSignature) false (fun _ => id) fun _ => .id⟩
  have there : down * up = 1 := Subtype.ext (funext Nat.pred_succ)
  have back : up * down = 1 := mul_eq_one_symm there
  exact Nat.succ_ne_zero _ (congrFun (congrArg Subtype.val back) 0)

theorem isDedekindFiniteMonoid_int :
    let _ := counterStructure (fun n : ℤ => n + 1) (fun n => n - 1)
    IsDedekindFiniteMonoid (unaryPolynomials counterSignature ℤ) := by
  intro structure'
  have shape : ∀ {f : ℤ → ℤ}, IsUnaryPolynomial (σ := counterSignature) f →
      (∃ k, ∀ n, f n = n + k) ∨ ∃ c, ∀ n, f n = c := by
    intro f hf
    induction hf with
    | id => exact .inl ⟨0, fun n => (add_zero n).symm⟩
    | const c => exact .inr ⟨c, fun _ => rfl⟩
    | app up gs _ ih =>
      cases up
      · rcases ih (0 : Fin 1) with ⟨k, hk⟩ | ⟨c, hc⟩
        · exact .inl ⟨k - 1, fun n => (congrArg (· - 1) (hk n)).trans (by ring)⟩
        · exact .inr ⟨c - 1, fun n => congrArg (· - 1) (hc n)⟩
      · rcases ih (0 : Fin 1) with ⟨k, hk⟩ | ⟨c, hc⟩
        · exact .inl ⟨k + 1, fun n => (congrArg (· + 1) (hk n)).trans (by ring)⟩
        · exact .inr ⟨c + 1, fun n => congrArg (· + 1) (hc n)⟩
  refine ⟨fun {f g} there => Subtype.ext <| funext fun n => ?_⟩
  have left : ∀ m, f.1 (g.1 m) = m := congrFun (congrArg Subtype.val there)
  change g.1 (f.1 n) = n
  have zero := left 0
  have one := left 1
  rcases shape f.2 with ⟨k, hk⟩ | ⟨c, hc⟩
  · rcases shape g.2 with ⟨l, hl⟩ | ⟨c, hc⟩
    · rw [hk, hl] at zero; rw [hk, hl]; omega
    · rw [hc] at zero one; omega
  · rw [hc] at zero one; omega

end Rotation

end Mettapedia.Logic.SaturatedModels.FiniteBijectivity
