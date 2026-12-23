import Mettapedia.GSLT.Compilation.Correctness.CertifiedSpelling
import Mettapedia.GSLT.Compilation.Correctness.ClaimsProvider

/-!
# Checked authored stages and judgment queries

The general reader is in `CertifiedLibrary`. The partition examples use
`CertifiedStages.Partitions.first` on a shared certificate. The six
installations are available as `bagEntry`, `setEntry`, `vectorEntry`,
`conditional`, `flat` and `wrapped` in that namespace. The source theorems
include `bag_fires`, `flat_both`, `claims_proof` and the refusal checks.

`FlatRuleImage.Provider.lookup` connects the executable provider to
judgment derivations at fully supplied arguments. Its `flat_incidence`
and `wrapped_incidence` compare the actual UsingBoth firings.
`ClaimsProvider.lookup` ranges over offered step witnesses, with
`derived_give` as a concrete instance. Import and ordinary-stage
execution checks run separately in `CertifiedControls`.
-/
