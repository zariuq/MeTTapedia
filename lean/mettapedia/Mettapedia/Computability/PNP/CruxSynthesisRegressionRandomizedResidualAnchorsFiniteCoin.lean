module

public import Mettapedia.Computability.PNP.CruxRandomizedResidualAnchorsFiniteCoin

/-!
# Regression checks for randomized-residual finite-coin anchors

Regression wrappers for finite-coin randomized-residual unresolvedness and deterministic coin-slice witnesses.
-/

@[expose] public section

namespace Mettapedia.Computability.PNP.CruxSynthesisRegression

open Mettapedia.Computability.PNP
universe u v w z

theorem randomized_residual_anchor_supportwise_unresolved_no_positive_advantage_regression
    {α Coin U V : Type*} [Fintype α] [Fintype Coin]
    (τ : α → α) (u : α → U) (v : α → Coin → V)
    (y : α → Bool) (w : α → ℕ) (coinWeight : Coin → ℕ)
    (h : U × V → Bool)
    (hτ : Function.Involutive τ)
    (hu : ∀ x, u (τ x) = u x)
    (hy : ∀ x, y (τ x) = !(y x))
    (hw : ∀ x, w (τ x) = w x)
    (hunresolved :
      ∀ x c, 0 < w x * coinWeight c → v (τ x) c = v x c) :
    ¬ 0 < doubledAdvantage
        (fun xr : α × Coin => (u xr.1, v xr.1 xr.2))
        (fun xr : α × Coin => y xr.1)
        (productWeight w coinWeight) h := by
  exact
    randomizedResidualCoverage_anchor_supportwise_unresolved_no_positive_advantage
      τ u v y w coinWeight h hτ hu hy hw hunresolved

theorem randomized_residual_anchor_positive_advantage_witnesses_resolving_coin_regression
    {α Coin U V : Type*} [Fintype α] [Fintype Coin]
    (τ : α → α) (u : α → U) (v : α → Coin → V)
    (y : α → Bool) (w : α → ℕ) (coinWeight : Coin → ℕ)
    (h : U × V → Bool)
    (hτ : Function.Involutive τ)
    (hu : ∀ x, u (τ x) = u x)
    (hy : ∀ x, y (τ x) = !(y x))
    (hw : ∀ x, w (τ x) = w x)
    (hadv :
      0 < doubledAdvantage
        (fun xr : α × Coin => (u xr.1, v xr.1 xr.2))
        (fun xr : α × Coin => y xr.1)
        (productWeight w coinWeight) h) :
    ∃ x c, 0 < w x * coinWeight c ∧ v (τ x) c ≠ v x c := by
  exact
    randomizedResidualCoverage_anchor_positive_advantage_witnesses_resolving_coin
      τ u v y w coinWeight h hτ hu hy hw hadv

theorem randomized_residual_anchor_positive_advantage_witnesses_deterministic_coin_slice_regression
    {α Coin U V : Type*} [Fintype α] [Fintype Coin]
    (τ : α → α) (u : α → U) (v : α → Coin → V)
    (y : α → Bool) (w : α → ℕ) (coinWeight : Coin → ℕ)
    (h : U × V → Bool)
    (hτ : Function.Involutive τ)
    (hu : ∀ x, u (τ x) = u x)
    (hy : ∀ x, y (τ x) = !(y x))
    (hw : ∀ x, w (τ x) = w x)
    (hadv :
      0 < doubledAdvantage
        (fun xr : α × Coin => (u xr.1, v xr.1 xr.2))
        (fun xr : α × Coin => y xr.1)
        (productWeight w coinWeight) h) :
    ∃ c, 0 < coinWeight c ∧ 0 < resolvedMass τ (fun x => v x c) w := by
  exact
    randomizedResidualCoverage_anchor_positive_advantage_witnesses_deterministic_coin_slice
      τ u v y w coinWeight h hτ hu hy hw hadv

end Mettapedia.Computability.PNP.CruxSynthesisRegression
