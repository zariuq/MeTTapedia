module

public import Mettapedia.UniversalAI.UniversalHyperprior.DyadicPosterior

/-!
# Posterior-mean bounds at the supplied input grids

The precision-free routine uses the coarser of the two supplied mean
grids. The requested-grid routine has a separate convergence theorem and
does not depend on the unfinished arithmetic module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.UniversalHyperprior.Dyadic

open Mettapedia.UniversalAI.UniversalHyperprior
open Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceNormalGamma

theorem dyadicPosteriorMean_approx (ctx : DyadicContext) (ev : DyadicEvidence)
    (ctx_real : NormalNormalContext) (ev_real : NormalGammaEvidence)
    (h_ctx : ctx.toReal = ctx_real)
    (h_ev : ev.toReal = ev_real)
    (h_n : ev.n ≠ 0) :
    |(dyadicPosteriorMean ctx ev).toReal -
     posteriorMean ctx_real ev_real| ≤
    2 ^ (-(min ctx.μ₀_denom_pow ev.mean_denom_pow : ℤ)) := by
  have error := dyadicPosteriorMeanAt_error ctx ev (min ctx.μ₀_denom_pow ev.mean_denom_pow)
  rw [← h_ctx, ← h_ev, dyadicPosteriorMean, ite_eq_right h_n, abs_sub_comm, abs_of_nonneg error.1]
  rw [← Nat.cast_min]
  simpa only [zpow_neg, zpow_natCast, one_div] using error.2.le

end Mettapedia.UniversalAI.UniversalHyperprior.Dyadic
