module

public import Mettapedia.Logic.SaturatedModels.GeneralObstruction
public import Mettapedia.Logic.SaturatedModels.QuotientCardinality
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Set.Card

/-!
# A calculus for bijections on finite carriers (`FiniteEqProof`)

Generalizes one-step inverse rotation (`F(G(x)) = x ⇒ G(F(x)) = x`) into a
composable, proof-checkable **Finite-Carrier Equational Deduction Calculus** valid in
every finite model of an arbitrary first-order clause set `cs`:

- **Core inductive calculus (`FiniteEqProof cs s t`)**:
  Birkhoff equational rules (`ofAxiom`, `refl`, `symm`, `trans`, `cong`, `subst`) plus
  the single finite-carrier deduction rule **`rotate`**:
  from a proof of `F[x₀ ← G] = x₀` (for arbitrary parameterized terms `F, G` over any
  number of extra parameter variables `y, z, ...`, and allowing multiple occurrences of
  `x₀` inside `F` or `G`), derive `G[x₀ ← F] = x₀`.
- **Main Soundness Theorem (`FiniteEqProof.sound`)**:
  Every equation `s = t` derivable in `FiniteEqProof cs` holds under every valuation `ρ`
  in every finite model `(D, [Finite D], Models cs D)`.
- **Derived Finite Rules**:
  - `FiniteEqProof.cancelLeft`: `F[x₀ ← G] = x₀` and `F[x₀ ← u] = F[x₀ ← v]` ⊢ `u = v`.
  - `FiniteEqProof.cancelRight`: `G[x₀ ← F] = x₀` and `F[x₀ ← u] = F[x₀ ← v]` ⊢ `u = v`.
  - `FiniteEqProof.uniqueRightInv`: `F[x₀ ← G] = x₀` and `F[x₀ ← H] = x₀` ⊢ `G = H`.
  - `FiniteEqProof.chainRotate`: composable multi-round rotation + rewriting.
- **Main Obstruction Theorem (`no_finite_model_of_finiteEqProof`)**:
  If `FiniteEqProof cs s t` and `[Lit.neg (.inr (s, t))] ∈ cs` (or swapped), then no
  finite model of `cs` exists (handles arbitrary parameterized multi-step chains,
  cancellations, and all 60 rotation proofs without any per-problem hardcoding).
- **Horn Cancellation Soundness (`finite_left_cancel_clause_valid`)**:
  For any `FiniteEqProof cs (F[x₀ ← G]) (.var x₀)`, the universal Horn cancellation
  clause `F[x₀ ← u] ≠ F[x₀ ← v] ∨ u = v` is valid in every finite model of `cs`,
  soundly licensing finite-carrier Horn superposition.
- **Completeness of `rotate` (`rotationProof_iff`)**:
  Equational deduction with `rotate` alone, for one variable or for several variables jointly,
  derives exactly the equations of the models in which one-sided inverses among the polynomial
  maps are two-sided.  An equation of all finite models that it does not derive therefore fails
  in an infinite model of that kind (`exists_infinite_model_of_not_rotationProof`).
- **The number of variables matters (`rotationProof_tuple`, `not_rotationProof_tuple`)**:
  for every `n` there are laws that can be turned around for `n + 1` variables jointly and not
  for `n` or fewer at a time.

What a finite part of an infinite model can keep apart, and how many results it has to leave
undefined for that, is counted in `FiniteParts`.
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
    and may contain `x₀` multiple times. -/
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
    `φ da` is injective on the fiber `A(da) = {ℓ dy da : dy ∈ D}` for every `da : D`. -/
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
    Every equation `s = t` proved in `FiniteEqProof cs` holds under every valuation `ρ`
    in every finite model `D` of `cs`. -/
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
      -- Fix all parameter variables other than `x₀` to `ρ`; define unary maps `f, g : D → D`.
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
      -- Define the finite subset `S = Im(H) ⊆ D`.
      let S : Set D := { u | ∃ τ : σ.vars → D, realizeTerm τ H = u }
      let f : D → D := fun d => realizeTerm (Function.update ρ x₀ d) F
      let g : D → D := fun d => realizeTerm (Function.update ρ x₀ d) G
      -- Both `f` and `g` map into `S` (witnessed by `θF` and `θG`).
      have hf_mem : ∀ d : D, f d ∈ S := by
        intro d
        refine ⟨fun v => realizeTerm (Function.update ρ x₀ d) (θF v), ?_⟩
        rw [← realizeTerm_applyTerm, ← hFim]
      have hg_mem : ∀ d : D, g d ∈ S := by
        intro d
        refine ⟨fun v => realizeTerm (Function.update ρ x₀ d) (θG v), ?_⟩
        rw [← realizeTerm_applyTerm, ← hGim]
      -- On every `u ∈ S`, `f (g u) = u` by patching `ρ` with `τ` on `termVarSet H`.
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
      -- Restrict `f, g` to the finite subtype `↥S`.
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
    `F(G(x₀)) = x₀` and `F(u) = F(v)` ⊢ `u = v`. -/
theorem FiniteEqProof.cancelLeft {cs : Problem σ} (x₀ : σ.vars) (F G u v : Term σ)
    (hfg : FiniteEqProof cs ((substOne x₀ G).applyTerm F) (.var x₀))
    (heq : FiniteEqProof cs ((substOne x₀ u).applyTerm F) ((substOne x₀ v).applyTerm F)) :
    FiniteEqProof cs u v := by
  have hgf : FiniteEqProof cs ((substOne x₀ F).applyTerm G) (.var x₀) := .rotate x₀ F G hfg
  have hsub_u : FiniteEqProof cs ((substOne x₀ u).applyTerm ((substOne x₀ F).applyTerm G)) u := by
    simpa [substOne, Subst.applyTerm] using FiniteEqProof.subst (substOne x₀ u) hgf
  have hsub_v : FiniteEqProof cs ((substOne x₀ v).applyTerm ((substOne x₀ F).applyTerm G)) v := by
    simpa [substOne, Subst.applyTerm] using FiniteEqProof.subst (substOne x₀ v) hgf
  -- Prove `G[x₀ ← F[x₀ ← u]] = G[x₀ ← F[x₀ ← v]]` by structural congruence on `G`.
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
  -- Wait: if `G` contains extra vars occurring in `a`? Only `x₀` is replaced by `substOne`.
  -- To be 100% general without side-conditions on extra vars, prove via `sound` or restrict `a, b`.
  -- Actually notice: `((substOne x₀ u).applyTerm ((substOne x₀ F).applyTerm G))` replaces every `x₀` in `G` by `(substOne x₀ u).applyTerm F` and leaves all other vars in `G` untouched (because `substOne x₀ u y = .var y` for `y ≠ x₀`).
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
    If `F(G(x₀)) = x₀` and `F(H(x₀)) = x₀`, then `G = H`. -/
theorem FiniteEqProof.uniqueRightInv {cs : Problem σ} (x₀ : σ.vars) (F G H : Term σ)
    (hfg : FiniteEqProof cs ((substOne x₀ G).applyTerm F) (.var x₀))
    (hfh : FiniteEqProof cs ((substOne x₀ H).applyTerm F) (.var x₀)) :
    FiniteEqProof cs G H :=
  FiniteEqProof.cancelLeft x₀ F G G H hfg (.trans hfg (.symm hfh))

/-- **Main Finite-Impossibility Obstruction Theorem from `FiniteEqProof`**:
    If `FiniteEqProof cs s t` and `cs` asserts `s ≠ t` (or `t ≠ s`) as a negative unit
    clause, then **no finite model of `cs` exists**. -/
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
    For any `FiniteEqProof cs (F[x₀ ← G]) (.var x₀)`, the universal Horn cancellation
    clause `[Neg (F[x₀ ← u] = F[x₀ ← v]), Pos (u = v)]` holds in every finite model of `cs`.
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
    -- Apply `G_ρ(F_ρ(d)) = d` to `d = realizeTerm ρ u` and `d = realizeTerm ρ v`.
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
    (has no model at all, e.g. refuted by a sound first-order theorem prover), then `cs`
    has no finite model. -/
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
equations of the models in which one-sided inverses among the polynomial maps
are two-sided.  Finite models are among them, and so are infinite ones.

The rule can be used for one value at a time or for several values jointly.  The
number of values matters: for every `k`, some equations follow by turning around
`k` equations together and do not follow by turning around fewer at a time. -/

section Rotation

/-- The substitution that replaces each variable `x i` by the term `G i`. -/
noncomputable abbrev replace {k : ℕ} (x : Fin k ↪ σ.vars) (G : Fin k → Term σ) : Subst σ :=
  Function.extend x G .var

/-- Equational deduction from `E` with the rule `rotate`: if the terms `F` undo
the terms `G` in the variables `x`, then `G` undoes `F`.  `K` is the set of the
numbers of variables for which the rule may be used. -/
inductive RotationProof (K : Set ℕ) (E : Set (Equation σ)) : Term σ → Term σ → Prop where
  | ofAxiom {e : Equation σ} : e ∈ E → RotationProof K E e.left e.right
  | refl (t : Term σ) : RotationProof K E t t
  | symm {s t : Term σ} : RotationProof K E s t → RotationProof K E t s
  | trans {s m t : Term σ} :
      RotationProof K E s m → RotationProof K E m t → RotationProof K E s t
  | cong (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ) :
      (∀ i, RotationProof K E (ss i) (ts i)) → RotationProof K E (.app f ss) (.app f ts)
  | subst (θ : Subst σ) {s t : Term σ} :
      RotationProof K E s t → RotationProof K E (θ.applyTerm s) (θ.applyTerm t)
  | rotate {k : ℕ} (member : k ∈ K) (x : Fin k ↪ σ.vars) (F G : Fin k → Term σ) :
      (∀ i, RotationProof K E ((replace x G).applyTerm (F i)) (.var (x i))) →
      ∀ i, RotationProof K E ((replace x F).applyTerm (G i)) (.var (x i))

omit [DecidableEq σ.vars] in
private theorem extend_apply {A : Type*} {k : ℕ} (x : Fin k ↪ σ.vars) (a : Fin k → A)
    (ρ : σ.vars → A) (i : Fin k) : Function.extend x a ρ (x i) = a i :=
  x.injective.extend_apply a ρ i

omit [DecidableEq σ.vars] in
private theorem extend_other {A : Type*} {k : ℕ} (x : Fin k ↪ σ.vars) (a : Fin k → A)
    (ρ : σ.vars → A) {y : σ.vars} (h : ∀ i, x i ≠ y) : Function.extend x a ρ y = ρ y :=
  Function.extend_apply' a ρ y fun ⟨i, hi⟩ => h i hi

omit [DecidableEq σ.vars] in
private theorem ext_replaced {A : Type*} {k : ℕ} (x : Fin k ↪ σ.vars) {f g : σ.vars → A}
    (inside : ∀ i, f (x i) = g (x i)) (outside : ∀ y, (∀ i, x i ≠ y) → f y = g y) : f = g := by
  funext y
  by_cases h : ∃ i, x i = y
  · obtain ⟨i, rfl⟩ := h
    exact inside i
  · exact outside y (not_exists.1 h)

omit [DecidableEq σ.vars] in
theorem replace_apply {k : ℕ} (x : Fin k ↪ σ.vars) (G : Fin k → Term σ) (i : Fin k) :
    replace x G (x i) = G i :=
  extend_apply x G _ i

omit [DecidableEq σ.vars] in
theorem replace_other {k : ℕ} (x : Fin k ↪ σ.vars) (G : Fin k → Term σ) {y : σ.vars}
    (h : ∀ i, x i ≠ y) : replace x G y = .var y :=
  extend_other x G _ h

/-- For one variable, the substitution of `FiniteEqProof.rotate`. -/
theorem replace_one (x : Fin 1 ↪ σ.vars) (G : Fin 1 → Term σ) :
    replace x G = substOne (x 0) (G 0) := by
  refine ext_replaced x (fun i => ?_) fun y h => ?_
  · rw [Subsingleton.elim i 0, replace_apply]
    simp [substOne]
  · rw [replace_other x G h]
    simp [substOne, (h 0).symm]

theorem RotationProof.finiteEqProof {cs : Problem σ} {s t : Term σ}
    (h : RotationProof {1} (posUnitEqs cs) s t) : FiniteEqProof cs s t := by
  induction h with
  | ofAxiom member => exact member.elim .ofAxiom fun reversed => .symm (.ofAxiom reversed)
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong f ss ts _ ih => exact .cong f ss ts ih
  | subst θ _ ih => exact .subst θ ih
  | rotate member x F G _ i ih =>
    obtain rfl := Set.mem_singleton_iff.1 member
    have there := ih 0
    rw [replace_one] at there
    rw [Subsingleton.elim i 0, replace_one]
    exact .rotate _ _ _ there

omit [DecidableEq σ.vars] in
theorem RotationProof.mono {K L : Set ℕ} {E : Set (Equation σ)} {s t : Term σ} (sub : K ⊆ L)
    (h : RotationProof K E s t) : RotationProof L E s t := by
  induction h with
  | ofAxiom member => exact .ofAxiom member
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong f ss ts _ ih => exact .cong f ss ts ih
  | subst θ _ ih => exact .subst θ ih
  | rotate member x F G _ i ih => exact .rotate (sub member) x F G ih i

omit [DecidableEq σ.vars] in
/-- The rule for `k` variables includes the rule for fewer: pad with variables
that both sides leave alone. -/
theorem RotationProof.of_le [Infinite σ.vars] {K L : Set ℕ} {E : Set (Equation σ)} {s t : Term σ}
    (larger : ∀ k ∈ K, ∃ l ∈ L, k ≤ l) (h : RotationProof K E s t) : RotationProof L E s t := by
  induction h with
  | ofAxiom member => exact .ofAxiom member
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong f ss ts _ ih => exact .cong f ss ts ih
  | subst θ _ ih => exact .subst θ ih
  | @rotate k member x F G _ i ih =>
    obtain ⟨l, member', le⟩ := larger k member
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    have : Infinite {y // y ∉ Finset.univ.map x} :=
      (Finset.finite_toSet (Finset.univ.map x)).infinite_compl.to_subtype
    let more : Fin d ↪ {y // y ∉ Finset.univ.map x} :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    have apart : ∀ i j, x i ≠ (more j).1 := fun i j same =>
      (more j).2 (same ▸ Finset.mem_map_of_mem x (Finset.mem_univ i))
    let wide : Fin (k + d) ↪ σ.vars :=
      ⟨Fin.append x fun j => (more j).1, by
        intro a b
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
          refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;> intro same
        · rw [Fin.append_left, Fin.append_left] at same
          rw [x.injective same]
        · rw [Fin.append_left, Fin.append_right] at same
          exact (apart a b same).elim
        · rw [Fin.append_right, Fin.append_left] at same
          exact (apart b a same.symm).elim
        · rw [Fin.append_right, Fin.append_right] at same
          rw [more.injective (Subtype.ext same)]⟩
    let pad (H : Fin k → Term σ) : Fin (k + d) → Term σ :=
      Fin.append H fun j => .var (more j).1
    have wide_left (i) : wide (Fin.castAdd d i) = x i :=
      Fin.append_left x (fun j => (more j).1) i
    have wide_right (j) : wide (Fin.natAdd k j) = (more j).1 :=
      Fin.append_right x (fun j => (more j).1) j
    have same (H : Fin k → Term σ) : replace wide (pad H) = replace x H := by
      refine ext_replaced wide (fun i => ?_) fun y h => ?_
      · rw [replace_apply]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · rw [wide_left, replace_apply]; exact Fin.append_left H _ i
        · rw [wide_right, replace_other x H fun i => apart i j]
          exact Fin.append_right H _ j
      · rw [replace_other wide _ h, replace_other x H fun i => ?_]
        rw [← wide_left]; exact h _
    have there : ∀ i, RotationProof L E ((replace wide (pad G)).applyTerm (pad F i))
        (.var (wide i)) := by
      intro i
      rw [same]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [wide_left, show pad F (Fin.castAdd d i) = F i from Fin.append_left F _ i]
        exact ih i
      · rw [wide_right, show pad F (Fin.natAdd k j) = .var (more j).1 from Fin.append_right F _ j,
          Subst.applyTerm, replace_other x G fun i => apart i j]
        exact .refl _
    have back := RotationProof.rotate member' wide (pad F) (pad G) there (Fin.castAdd d i)
    rwa [same, wide_left, show pad G (Fin.castAdd d i) = G i from Fin.append_left G _ i] at back

variable {D : Type w} [(language σ).Structure D]

omit [DecidableEq σ.vars] in
/-- The polynomial functions of a structure in `k` arguments: the arguments and
the constant functions, closed under the operations of the structure taken
pointwise. -/
inductive IsPolynomial {k : ℕ} : ((Fin k → D) → D) → Prop where
  | argument (i : Fin k) : IsPolynomial fun a => a i
  | const (d : D) : IsPolynomial fun _ => d
  | app (f : σ.functionSymbols) (gs : Fin (σ.functionArity f) → (Fin k → D) → D) :
      (∀ i, IsPolynomial (gs i)) →
      IsPolynomial fun a =>
        FirstOrder.Language.Structure.funMap (L := language σ) (.function f) fun i => gs i a

omit [DecidableEq σ.vars] in
theorem IsPolynomial.comp {k : ℕ} {f : (Fin k → D) → D} {g : (Fin k → D) → Fin k → D}
    (hf : IsPolynomial (σ := σ) f) (hg : ∀ i, IsPolynomial (σ := σ) fun a => g a i) :
    IsPolynomial (σ := σ) (f ∘ g) := by
  induction hf with
  | argument i => exact hg i
  | const d => exact .const d
  | app f gs _ ih => exact .app f (fun i => gs i ∘ g) ih

variable (σ D) in
/-- The polynomial maps of `k` arguments to `k` results, as a monoid under
composition. -/
def polynomialMaps (k : ℕ) : Submonoid (Function.End (Fin k → D)) where
  carrier := {f | ∀ i, IsPolynomial (σ := σ) fun a => f a i}
  one_mem' := .argument
  mul_mem' hf hg i := (hf i).comp hg

omit [DecidableEq σ.vars] in
/-- A term with `k` variables singled out is a polynomial function; the other
variables name fixed elements. -/
theorem isPolynomial_realizeTerm {k : ℕ} (ρ : σ.vars → D) (x : Fin k ↪ σ.vars) (t : Term σ) :
    IsPolynomial (σ := σ) fun a : Fin k → D => realizeTerm (Function.extend x a ρ) t := by
  induction t with
  | var y =>
    by_cases h : ∃ i, x i = y
    · obtain ⟨i, rfl⟩ := h
      simpa only [realizeTerm, extend_apply] using IsPolynomial.argument (σ := σ) (D := D) i
    · simpa only [realizeTerm, extend_other x _ ρ (not_exists.1 h)] using
        IsPolynomial.const (σ := σ) (ρ y)
  | const c => exact .const _
  | app f ts ih => exact .app f _ ih

omit [DecidableEq σ.vars] in
private theorem realizeTerm_replace {k : ℕ} (ρ : σ.vars → D) (x : Fin k ↪ σ.vars)
    (G : Fin k → Term σ) (t : Term σ) :
    realizeTerm ρ ((replace x G).applyTerm t) =
      realizeTerm (Function.extend x (fun i => realizeTerm ρ (G i)) ρ) t := by
  rw [realizeTerm_applyTerm]
  congr 1
  refine ext_replaced x (fun i => ?_) fun y h => ?_
  · rw [replace_apply, extend_apply]
  · rw [replace_other x _ h, extend_other x _ _ h]; rfl

omit [DecidableEq σ.vars] in
/-- Every derivable equation holds in every model whose polynomial maps have only
two-sided inverses. -/
theorem RotationProof.sound {K : Set ℕ}
    (twoSided : ∀ k ∈ K, IsDedekindFiniteMonoid (polynomialMaps σ D k))
    {E : Set (Equation σ)} (valid : ∀ e ∈ E, e.Valid D) {s t : Term σ}
    (h : RotationProof K E s t) (ρ : σ.vars → D) : realizeTerm ρ s = realizeTerm ρ t := by
  induction h generalizing ρ with
  | ofAxiom member => exact valid _ member ρ
  | refl t => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | cong f ss ts _ ih => simp only [realizeTerm, ih]
  | subst θ _ ih => rw [realizeTerm_applyTerm, realizeTerm_applyTerm, ih]
  | @rotate k member x F G _ i ih =>
    have := twoSided k member
    let f : polynomialMaps σ D k := ⟨_, fun i => isPolynomial_realizeTerm ρ x (F i)⟩
    let g : polynomialMaps σ D k := ⟨_, fun i => isPolynomial_realizeTerm ρ x (G i)⟩
    have there : f * g = 1 := Subtype.ext <| funext fun a => funext fun i => by
      have step := ih i (Function.extend x a ρ)
      rw [realizeTerm_replace] at step
      have twice : ∀ b : Fin k → D,
          Function.extend x b (Function.extend x a ρ) = Function.extend x b ρ := fun b => by
        refine ext_replaced x (fun i => ?_) fun y h => ?_
        · rw [extend_apply, extend_apply]
        · rw [extend_other x _ _ h, extend_other x _ _ h, extend_other x _ _ h]
      rw [twice] at step
      exact step.trans (extend_apply x a ρ i)
    have reversed : g * f = 1 := mul_eq_one_symm there
    have back := congrFun (congrFun (congrArg Subtype.val reversed) fun i => ρ (x i)) i
    have unchanged : Function.extend x (fun i => ρ (x i)) ρ = ρ := by
      refine ext_replaced x (fun i => ?_) fun y h => ?_
      · rw [extend_apply]
      · rw [extend_other x _ _ h]
    rw [realizeTerm_replace]
    change realizeTerm (Function.extend x (fun i => realizeTerm
      (Function.extend x (fun i => ρ (x i)) ρ) (F i)) ρ) (G i) = ρ (x i) at back
    rwa [unchanged] at back

omit [DecidableEq σ.vars] in
/-- Inverses are two-sided as soon as the elements around every point can be
collected in a finite set that both maps keep. -/
theorem isDedekindFiniteMonoid_of_finite_parts {k : ℕ}
    (parts : ∀ f g : polynomialMaps σ D k, ∀ a : Fin k → D, ∃ S : Set (Fin k → D),
      S.Finite ∧ a ∈ S ∧ Set.MapsTo f.1 S S ∧ Set.MapsTo g.1 S S) :
    IsDedekindFiniteMonoid (polynomialMaps σ D k) where
  mul_eq_one_symm {f g} there := Subtype.ext <| funext fun a => by
    have left : Function.LeftInverse f.1 g.1 := congrFun (congrArg Subtype.val there)
    obtain ⟨S, finite, member, -, keeps⟩ := parts f g a
    obtain ⟨b, -, rfl⟩ :=
      ((finite.injOn_iff_bijOn_of_mapsTo keeps).1 left.injective.injOn).surjOn member
    exact congrArg g.1 (left b)

omit [DecidableEq σ.vars] in
/-- In a finite structure a one-sided inverse is two-sided. -/
instance [Finite D] (k : ℕ) : IsDedekindFiniteMonoid (polynomialMaps σ D k) :=
  isDedekindFiniteMonoid_of_finite_parts fun _ _ a =>
    ⟨Set.univ, Set.finite_univ, Set.mem_univ a, fun _ _ => Set.mem_univ _,
      fun _ _ => Set.mem_univ _⟩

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

variable (K : Set ℕ) (E : Set (Equation σ))

omit [DecidableEq σ.vars] in
def RotationProof.setoid : Setoid (Term σ) :=
  ⟨RotationProof K E, .refl, .symm, .trans⟩

omit [DecidableEq σ.vars] in
@[instance_reducible] def RotationProof.prestructure :
    (language σ).Prestructure (RotationProof.setoid K E) where
  toStructure := termStructure
  fun_equiv := by
    intro arity symbol left right equivalent
    cases symbol with
    | constant c => exact .refl _
    | function f => exact .cong f left right equivalent
  rel_equiv := by intros; rfl

omit [DecidableEq σ.vars] in
/-- The free model: terms modulo derivable equality. -/
abbrev RotationModel : Type u := Quotient (RotationProof.setoid K E)

omit [DecidableEq σ.vars] in
@[instance_reducible] def RotationProof.structure : (language σ).Structure (RotationModel K E) :=
  @FirstOrder.Language.quotientStructure (language σ) (Term σ) (RotationProof.setoid K E)
    (RotationProof.prestructure K E)

attribute [local instance] RotationProof.structure

omit [DecidableEq σ.vars] in
theorem realizeTerm_rotationModel (θ : Subst σ) (t : Term σ) :
    realizeTerm (fun x => (⟦θ x⟧ : RotationModel K E)) t = ⟦θ.applyTerm t⟧ := by
  let := RotationProof.prestructure K E
  rw [← encodeTerm_realize]
  refine (FirstOrder.Language.Term.realize_quotient_mk' (RotationProof.setoid K E)
    (encodeTerm t) θ).trans ?_
  exact congrArg (Quotient.mk (RotationProof.setoid K E))
    ((@encodeTerm_realize σ (Term σ) termStructure θ t).trans (realizeTerm_termStructure θ t))

omit [DecidableEq σ.vars] in
theorem valid_rotationModel : ∀ e ∈ E, e.Valid (RotationModel K E) := by
  intro e member ρ
  obtain ⟨θ, rfl⟩ : ∃ θ : Subst σ, (fun x => (⟦θ x⟧ : RotationModel K E)) = ρ :=
    ⟨fun x => (ρ x).out, funext fun x => Quotient.out_eq _⟩
  rw [realizeTerm_rotationModel, realizeTerm_rotationModel]
  exact Quotient.sound (.subst θ (.ofAxiom member))

private theorem applyTerm_replace_of_notMem {k : ℕ} {x : Fin k ↪ σ.vars} (a : Fin k → Term σ) :
    ∀ {t : Term σ}, (∀ i, x i ∉ termVarSet t) → (replace x a).applyTerm t = t
  | .var y, h => replace_other x a fun i same => h i (by simp [termVarSet, same])
  | .const _, _ => rfl
  | .app f ts, h => by
    simp only [Subst.applyTerm]
    congr 1; funext j
    refine applyTerm_replace_of_notMem a fun i hi => h i ?_
    simp only [termVarSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j, hi⟩

omit [DecidableEq σ.vars] in
private theorem applyTerm_replace_replace {k : ℕ} (x : Fin k ↪ σ.vars) (a F : Fin k → Term σ)
    (t : Term σ) :
    (replace x a).applyTerm ((replace x F).applyTerm t) =
      (replace x fun i => (replace x a).applyTerm (F i)).applyTerm t := by
  rw [← Subst.applyTerm_comp]
  congr 1
  refine ext_replaced x (fun i => ?_) fun y h => ?_
  · rw [Subst.comp, replace_apply, replace_apply]
  · rw [Subst.comp, replace_other x _ h, replace_other x _ h]
    exact replace_other x a h

omit [DecidableEq σ.vars] in
private theorem applyTerm_replace_self {k : ℕ} (x : Fin k ↪ σ.vars) (t : Term σ) :
    (replace x fun i => .var (x i)).applyTerm t = t := by
  have : (replace x fun i => .var (x i)) = Subst.id σ :=
    ext_replaced x (fun i => replace_apply x _ i) fun y h => replace_other x _ h
  rw [this, Subst.applyTerm_id]

/-- A polynomial function of the free model is given by a term, in any variables
outside a finite set. -/
private theorem IsPolynomial.exists_term {k : ℕ} {f : (Fin k → RotationModel K E) → RotationModel K E}
    (hf : IsPolynomial (σ := σ) f) :
    ∃ S : Finset σ.vars, ∀ x : Fin k ↪ σ.vars, (∀ i, x i ∉ S) → ∃ F : Term σ,
      ∀ a : Fin k → Term σ, f (fun i => ⟦a i⟧) = ⟦(replace x a).applyTerm F⟧ := by
  induction hf with
  | argument i =>
    exact ⟨∅, fun x _ => ⟨.var (x i), fun a => by rw [Subst.applyTerm, replace_apply]⟩⟩
  | const d =>
    refine ⟨termVarSet d.out, fun x fresh => ⟨d.out, fun a => ?_⟩⟩
    rw [applyTerm_replace_of_notMem a fresh, Quotient.out_eq]
  | app f gs _ ih =>
    choose S hS using ih
    refine ⟨Finset.univ.biUnion S, fun x fresh => ?_⟩
    have fresh' : ∀ j i, x i ∉ S j := fun j i hi =>
      fresh i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)
    choose F hF using fun j => hS j x (fresh' j)
    refine ⟨.app f F, fun a => ?_⟩
    simp only [hF]
    let := RotationProof.prestructure K E
    exact FirstOrder.Language.funMap_quotient_mk' (L := language σ) (RotationProof.setoid K E)
      (FunctionSymbol.function f) fun j => (replace x a).applyTerm (F j)

/-- The free model has only two-sided inverses: read off terms for `f` and `g` in
variables that none of their parameters contains, rotate, and substitute. -/
theorem isDedekindFiniteMonoid_rotationModel [Infinite σ.vars] :
    ∀ k ∈ K, IsDedekindFiniteMonoid (polynomialMaps σ (RotationModel K E) k) := fun k member =>
  { mul_eq_one_symm := fun {f g} there => Subtype.ext <| funext fun d => funext fun i => by
      choose S hS using fun i => (f.2 i).exists_term
      choose T hT using fun i => (g.2 i).exists_term
      have : Infinite {y // y ∉ Finset.univ.biUnion fun i => S i ∪ T i} :=
        (Finset.finite_toSet (Finset.univ.biUnion fun i => S i ∪ T i)).infinite_compl.to_subtype
      let new : Fin k ↪ {y // y ∉ Finset.univ.biUnion fun i => S i ∪ T i} :=
        Fin.valEmbedding.trans (Infinite.natEmbedding _)
      let x : Fin k ↪ σ.vars := new.trans (.subtype _)
      have fresh : ∀ i j, x j ∉ S i ∪ T i := fun i j member =>
        (new j).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, member⟩)
      choose F hF using fun i => hS i x fun j h => fresh i j (Finset.mem_union_left _ h)
      choose G hG using fun i => hT i x fun j h => fresh i j (Finset.mem_union_right _ h)
      have derived : ∀ i, RotationProof K E ((replace x G).applyTerm (F i)) (.var (x i)) := by
        intro i
        apply Quotient.exact (s := RotationProof.setoid K E)
        rw [← hF]
        have value : (fun j => (⟦G j⟧ : RotationModel K E)) =
            g.1 fun j => ⟦.var (x j)⟧ := funext fun j => by
          rw [hG j, applyTerm_replace_self]
        rw [value]
        exact congrFun (congrFun (congrArg Subtype.val there) _) i
      obtain ⟨a, rfl⟩ : ∃ a : Fin k → Term σ, (fun i => (⟦a i⟧ : RotationModel K E)) = d :=
        ⟨fun i => (d i).out, funext fun i => Quotient.out_eq _⟩
      have turned := RotationProof.subst (replace x a) (RotationProof.rotate member x F G derived i)
      rw [applyTerm_replace_replace] at turned
      have value : f.1 (fun j => ⟦a j⟧) =
          fun j => (⟦(replace x a).applyTerm (F j)⟧ : RotationModel K E) :=
        funext fun j => hF j a
      change g.1 (f.1 fun j => ⟦a j⟧) i = ⟦a i⟧
      rw [value, hG]
      refine Quotient.sound (turned.trans ?_)
      rw [Subst.applyTerm, replace_apply]
      exact .refl _ }

variable {K E}

/-- **Completeness of `rotate`.**  Equational deduction with `rotate` for `k ∈ K`
variables derives exactly the equations that hold in every model whose polynomial
maps of `k ∈ K` arguments have only two-sided inverses. -/
theorem rotationProof_iff [Infinite σ.vars] {s t : Term σ} :
    RotationProof K E s t ↔
      ∀ (D : Type u) [(language σ).Structure D],
        (∀ k ∈ K, IsDedekindFiniteMonoid (polynomialMaps σ D k)) →
        (∀ e ∈ E, e.Valid D) → ∀ ρ : σ.vars → D, realizeTerm ρ s = realizeTerm ρ t := by
  refine ⟨fun h D _ twoSided valid ρ => h.sound twoSided valid ρ, fun h => ?_⟩
  have same := h (RotationModel K E) (isDedekindFiniteMonoid_rotationModel K E)
    (valid_rotationModel K E) fun x => ⟦Subst.id σ x⟧
  rw [realizeTerm_rotationModel, realizeTerm_rotationModel, Subst.applyTerm_id,
    Subst.applyTerm_id] at same
  exact Quotient.exact same

/-- An equation of all finite models that `rotate` does not derive fails in an
infinite model whose one-sided inverses are nevertheless two-sided. -/
theorem exists_infinite_model_of_not_rotationProof [Infinite σ.vars] {s t : Term σ}
    (finite : ∀ (D : Type u) [Finite D] [(language σ).Structure D],
      (∀ e ∈ E, e.Valid D) → ∀ ρ : σ.vars → D, realizeTerm ρ s = realizeTerm ρ t)
    (underivable : ¬ RotationProof K E s t) :
    ∃ (D : Type u) (_ : (language σ).Structure D),
      Infinite D ∧ (∀ k ∈ K, IsDedekindFiniteMonoid (polynomialMaps σ D k)) ∧
        (∀ e ∈ E, e.Valid D) ∧ ∃ ρ : σ.vars → D, realizeTerm ρ s ≠ realizeTerm ρ t := by
  rw [rotationProof_iff] at underivable
  push Not at underivable
  obtain ⟨D, structure', twoSided, valid, ρ, ne⟩ := underivable
  refine ⟨D, structure', ?_, twoSided, valid, ρ, ne⟩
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
    ¬ IsDedekindFiniteMonoid (polynomialMaps counterSignature ℕ 1) := by
  intro structure' dedekind
  let up : polynomialMaps counterSignature ℕ 1 :=
    ⟨fun a i => Nat.succ (a i), fun i =>
      .app (σ := counterSignature) true (fun _ a => a i) fun _ => .argument i⟩
  let down : polynomialMaps counterSignature ℕ 1 :=
    ⟨fun a i => Nat.pred (a i), fun i =>
      .app (σ := counterSignature) false (fun _ a => a i) fun _ => .argument i⟩
  have there : down * up = 1 := Subtype.ext (funext fun a => funext fun i => Nat.pred_succ (a i))
  have back : up * down = 1 := mul_eq_one_symm there
  exact Nat.succ_ne_zero _ (congrFun (congrFun (congrArg Subtype.val back) fun _ => 0) 0)

theorem isDedekindFiniteMonoid_int :
    let _ := counterStructure (fun n : ℤ => n + 1) (fun n => n - 1)
    IsDedekindFiniteMonoid (polynomialMaps counterSignature ℤ 1) := by
  intro structure'
  have shape : ∀ {f : (Fin 1 → ℤ) → ℤ}, IsPolynomial (σ := counterSignature) f →
      (∃ k, ∀ a, f a = a 0 + k) ∨ ∃ c, ∀ a, f a = c := by
    intro f hf
    induction hf with
    | argument i => exact .inl ⟨0, fun a => by rw [Subsingleton.elim i 0, add_zero]⟩
    | const c => exact .inr ⟨c, fun _ => rfl⟩
    | app up gs _ ih =>
      cases up
      · rcases ih (0 : Fin 1) with ⟨k, hk⟩ | ⟨c, hc⟩
        · exact .inl ⟨k - 1, fun a => (congrArg (· - 1) (hk a)).trans (by ring)⟩
        · exact .inr ⟨c - 1, fun a => congrArg (· - 1) (hc a)⟩
      · rcases ih (0 : Fin 1) with ⟨k, hk⟩ | ⟨c, hc⟩
        · exact .inl ⟨k + 1, fun a => (congrArg (· + 1) (hk a)).trans (by ring)⟩
        · exact .inr ⟨c + 1, fun a => congrArg (· + 1) (hc a)⟩
  refine ⟨fun {f g} there => Subtype.ext <| funext fun a => funext fun i => ?_⟩
  have left : ∀ a, f.1 (g.1 a) 0 = a 0 := fun a =>
    congrFun (congrFun (congrArg Subtype.val there) a) 0
  rw [Subsingleton.elim i 0]
  change g.1 (f.1 a) 0 = a 0
  have zero := left fun _ => 0
  have one := left fun _ => 1
  rcases shape (f.2 0) with ⟨k, hk⟩ | ⟨c, hc⟩
  · rcases shape (g.2 0) with ⟨l, hl⟩ | ⟨c, hc⟩
    · rw [hk, hl] at zero; rw [hl, hk]; omega
    · rw [hk, hc] at zero one; omega
  · rw [hc] at zero one; omega

/-! ### How many values at a time

Take operations `r 0, …, r n` and `p 0, …, p n` of `n + 1` arguments with the laws
`p i (r 0 x⃗, …, r n x⃗) = x i`.  Turning the laws around jointly gives
`r i (p 0 x⃗, …, p n x⃗) = x i`, so that holds in every finite model.  Turning
around at most `n` equations at a time does not give it.  The countermodel has
`n + 1` elements for each natural number `k`, all together in one tuple `t k`.
The operations return their own argument, except that `r` moves `t k` to
`t (k + 1)` and `p` moves it back.  A polynomial function of `n` arguments can
fill only `n` of the `n + 1` places of `t k` with its arguments and needs a
parameter for the last one.  Its parameters occur in finitely many `t k`, so it
returns an argument or one of finitely many elements. -/

/-- The operations `p i` (`true`) and `r i` (`false`) of `n + 1` arguments. -/
def tupleSignature (n : ℕ) : LPSignature.{0, 0, 0, 0} where
  constants := Empty
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Bool × Fin (n + 1)
  functionArity _ := n + 1

/-- The operation `(there, i)` applied to all the operations `(!there, j)` of the
same arguments. -/
def tupleTerm (n : ℕ) (there : Bool) (i : Fin (n + 1)) : Term (tupleSignature n) :=
  .app (there, i) fun j : Fin (n + 1) => .app (!there, j) fun l : Fin (n + 1) => .var l.val

/-- `p i (r 0 x⃗, …, r n x⃗) = x i`. -/
def tupleLaws (n : ℕ) : Set (Equation (tupleSignature n)) :=
  Set.range fun i => ⟨tupleTerm n true i, .var i.val⟩

/-- One use of the rule for `n + 1` variables turns the laws around. -/
theorem rotationProof_tuple (n : ℕ) (i : Fin (n + 1)) :
    RotationProof {n + 1} (tupleLaws n) (tupleTerm n false i) (.var i.val) := by
  let x : Fin (n + 1) ↪ (tupleSignature n).vars := Fin.valEmbedding
  let operation (there : Bool) (i : Fin (n + 1)) : Term (tupleSignature n) :=
    .app (there, i) fun l : Fin (n + 1) => .var l.val
  have value (there : Bool) (i : Fin (n + 1)) :
      (replace x (operation !there)).applyTerm (operation there i) = tupleTerm n there i :=
    congrArg (Term.app (σ := tupleSignature n) (there, i)) (funext fun j => replace_apply x _ j)
  have back := RotationProof.rotate (E := tupleLaws n) (Set.mem_singleton (n + 1)) x
    (operation true) (operation false) (fun i => by
      rw [show operation false = operation !true from rfl, value]
      exact .ofAxiom (Set.mem_range_self i)) i
  rwa [show operation true = operation !false from rfl, value] at back

/-- Moves the tuple number `k` as a whole to the tuple number `step k`, and leaves
all other tuples alone. -/
def moveTuple {n : ℕ} (step : ℕ → ℕ) (a : Fin (n + 1) → ℕ × Fin (n + 1)) :
    Fin (n + 1) → ℕ × Fin (n + 1) :=
  if a = (fun i => ((a 0).1, i)) then fun i => (step (a 0).1, i) else a

theorem moveTuple_tuple {n : ℕ} (step : ℕ → ℕ) (k : ℕ) :
    moveTuple step (fun i : Fin (n + 1) => (k, i)) = fun i => (step k, i) :=
  ite_eq_left rfl

theorem moveTuple_other {n : ℕ} (step : ℕ → ℕ) {a : Fin (n + 1) → ℕ × Fin (n + 1)}
    (h : ∀ k, a ≠ fun i => (k, i)) : moveTuple step a = a :=
  ite_eq_right (h _)

@[instance_reducible] def tupleStructure (n : ℕ) :
    (language (tupleSignature n)).Structure (ℕ × Fin (n + 1)) where
  funMap
    | .constant c, _ => c.elim
    | .function (there, i), args => moveTuple (cond there Nat.pred Nat.succ) args i
  RelMap := fun r => by cases r; contradiction

/-- With fewer arguments than the tuples have places, a polynomial function returns
one of its arguments or one of finitely many elements. -/
theorem IsPolynomial.argument_or_mem {n k : ℕ} (few : k ≤ n)
    {f : (Fin k → ℕ × Fin (n + 1)) → ℕ × Fin (n + 1)} :
    let _ := tupleStructure n
    IsPolynomial (σ := tupleSignature n) f →
      ∃ C : Finset (ℕ × Fin (n + 1)), ∀ a, f a ∈ C ∨ ∃ i, f a = a i := by
  intro structure' hf
  induction hf with
  | argument i => exact ⟨∅, fun a => .inr ⟨i, rfl⟩⟩
  | const d => exact ⟨{d}, fun _ => .inl (Finset.mem_singleton_self d)⟩
  | app symbol gs _ ih =>
    obtain ⟨there, i⟩ := symbol
    choose C hC using ih
    let step := cond there Nat.pred Nat.succ
    let all : Finset (ℕ × Fin (n + 1)) := Finset.univ.biUnion C
    refine ⟨all ∪ all.image fun d => (step d.1, i), fun a => ?_⟩
    change moveTuple step (fun j => gs j a) i ∈ _ ∨ ∃ j, moveTuple step (fun j => gs j a) i = a j
    unfold moveTuple
    split
    case isFalse =>
      refine (hC i a).imp (fun h => ?_) id
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
    case isTrue whole =>
      refine .inl (Finset.mem_union_right _ ?_)
      by_contra outside
      have places : ∀ j : Fin (n + 1), ∃ l, gs j a = a l := fun j =>
        (hC j a).resolve_left fun h => outside <| Finset.mem_image.mpr
          ⟨gs j a, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩, by
            rw [show gs j a = _ from congrFun whole j]⟩
      choose l hl using places
      have injective : Function.Injective l := fun j j' same => by
        have : gs j a = gs j' a := by rw [hl, hl, same]
        rw [show gs j a = _ from congrFun whole j, show gs j' a = _ from congrFun whole j'] at this
        exact (Prod.mk.inj this).2
      have := Fintype.card_le_of_injective l injective
      simp only [Fintype.card_fin] at this
      omega

/-- **The number of values matters.**  The laws `p i (r 0 x⃗, …, r n x⃗) = x i` can
be turned around for `n + 1` values jointly, and not for `n` or fewer at a time. -/
theorem not_rotationProof_tuple (n : ℕ) (i : Fin (n + 1)) :
    ¬ RotationProof {k | k ≤ n} (tupleLaws n) (tupleTerm n false i) (.var i.val) := by
  intro derived
  let := tupleStructure n
  have twoSided : ∀ k ∈ {k | k ≤ n},
      IsDedekindFiniteMonoid (polynomialMaps (tupleSignature n) (ℕ × Fin (n + 1)) k) := by
    intro k few
    refine isDedekindFiniteMonoid_of_finite_parts fun f g a => ?_
    choose C hC using fun i => IsPolynomial.argument_or_mem few (f.2 i)
    choose C' hC' using fun i => IsPolynomial.argument_or_mem few (g.2 i)
    let all : Finset (ℕ × Fin (n + 1)) :=
      (Finset.univ.biUnion fun i => C i ∪ C' i) ∪ Finset.univ.image a
    have known {i d} (h : d ∈ C i ∪ C' i) : d ∈ all :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
    refine ⟨{b | ∀ i, b i ∈ all}, ?_, fun i => ?_, fun b hb i => ?_, fun b hb i => ?_⟩
    · exact Set.Finite.pi' fun _ => all.finite_toSet
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    · rcases hC i b with h | ⟨j, h⟩
      · exact known (Finset.mem_union_left _ h)
      · exact h ▸ hb j
    · rcases hC' i b with h | ⟨j, h⟩
      · exact known (Finset.mem_union_right _ h)
      · exact h ▸ hb j
  have valid : ∀ e ∈ tupleLaws n, e.Valid (ℕ × Fin (n + 1)) := by
    rintro _ ⟨i, rfl⟩ ρ
    change moveTuple Nat.pred (moveTuple Nat.succ fun l : Fin (n + 1) => ρ l.val) i = ρ i.val
    by_cases h : ∃ k, (fun l : Fin (n + 1) => ρ l.val) = fun i => (k, i)
    · obtain ⟨k, h⟩ := h
      rw [h, moveTuple_tuple, moveTuple_tuple]
      exact (congrFun h i).symm
    · rw [moveTuple_other _ (not_exists.1 h), moveTuple_other _ (not_exists.1 h)]
  have same := derived.sound twoSided valid fun y => (0, Fin.ofNat (n + 1) y)
  change moveTuple Nat.succ (moveTuple Nat.pred
    fun l : Fin (n + 1) => (0, Fin.ofNat (n + 1) l.val)) i = (0, _) at same
  rw [show (fun l : Fin (n + 1) => (0, Fin.ofNat (n + 1) l.val)) = fun l => (0, l) from
    funext fun l => congrArg (Prod.mk 0) (Fin.ext (Nat.mod_eq_of_lt l.2)),
    moveTuple_tuple, moveTuple_tuple] at same
  exact Nat.succ_ne_zero _ (Prod.mk.inj same).1

end Rotation

end Mettapedia.Logic.SaturatedModels.FiniteBijectivity
