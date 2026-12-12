module

public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.Basic
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.SatisfyingSet
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierSemantics
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.ThirdOrderQuantifierSemantics
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.WeaknessConnection
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FoundationBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.Soundness
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.Infinite
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.InfiniteSoundness
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.InfiniteCanary
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.InfiniteRegression
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyMeasureCore
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.SugenoIntegral
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyQuantifierSemanticsInf
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyQuantifierSoundnessInf
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyQuantifierCanaryInf
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyQuantifierRegressionInf
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.ChoquetQuantifierSemantics
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.ChoquetQuantifierCanary
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.ChoquetQuantifierRegression
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.GradedQuantifierSpecialization
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.GradedQuantifierCanary
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.GradedQuantifierRegression
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyDomainQuantifiers
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyDomainQuantifierCanary
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyDomainQuantifierRegression
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyQuantifierSemanticsFin
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierAlgorithmTheorems
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzyITVBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierCanary
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierWorkedExamples
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.QuantifierRegression
public import Mettapedia.PLN.RuleFamilies.FirstOrder.Quantifiers.FuzzySyllogismCanary

/-!
# PLN First-Order Quantifiers

Complete formalization of PLN first-order quantifiers via:
- **Subobject classifier pattern**: SatisfyingSet as χ : U → Ω where Ω = BinaryEvidence (Frame)
- **Goertzel's weakness theory**: ∀x:P(x) = weakness({(u,v) | P(u) ∧ P(v)})
- **Integration with Foundation**: Architecture for full FOL bridge
- **Arbitrary-domain infinitary semantics**: exported through `PLNFirstOrder.Infinite`
- **Arbitrary-domain fuzzy semantics**: exported through `FuzzyMeasureCore`,
  `SugenoIntegral`, `ChoquetQuantifierSemantics`,
  `GradedQuantifierSpecialization`,
  `FuzzyQuantifierSemanticsInf`, and `FuzzyDomainQuantifiers`
- **Finite/counting fuzzy semantics**: `FuzzyQuantifierSemantics`, with
  `FuzzyQuantifierSemanticsFin` proving it is the counting instance of the
  arbitrary-domain semantics

## Main Exports

- `SatisfyingSet` - Frame-valued predicates (characteristic morphisms)
- `forAllEval` - Universal quantifier evaluation via weakness
- `thereExistsEval` - Existential quantifier evaluation via De Morgan dual
- `SatisfyingSetInf` / `forAllEvalInf` / `thereExistsEvalInf` - arbitrary-domain
  weakness-based quantifier semantics
- `forAllEvalExtInf` / `thereExistsEvalExtInf` - arbitrary-domain extensional
  quantifier views
- `FuzzyQuantifierParamsInf` / `FuzzyProfile` / `FuzzyCapacity` - arbitrary-domain
  fuzzy quantifier core
- `nearOneMassInf` / `nearZeroMassInf` / `fuzzyExistsScoreInf` /
  `fuzzyForAllHoldsInf` / `fuzzyThereExistsHoldsInf` - arbitrary-domain fuzzy
  quantifier semantics
  - `choquetScoreInf` / `choquetForAllHoldsInf` / `choquetThereExistsHoldsInf` -
  Choquet-style arbitrary-domain fuzzy semantics
- `GradedQuantifierSemantics` / `sugenoGradedQuantifierSemantics` /
  `choquetGradedQuantifierSemantics` - shared graded quantifier specialization
  layer with explicit Sugeno and Choquet instances
- `GradedQuantifierCanary` / `GradedQuantifierRegression` - direct canary and
  regression interfaces for the shared graded layer itself
- `domainRestrict` / `eqOnDomain` / `fuzzyAllOnDomainHoldsInf` /
  `choquetAllOnDomainHoldsInf` - fuzzy-domain restriction and relativization layer
- `FuzzyQuantifierParams` / `nearOneFraction` / `nearZeroFraction` /
  `fuzzyExistsScore` - finite/counting fuzzy quantifier instance
- Key theorems:
  - `forAll_is_weakness_of_diagonal` - Goertzel's insight (✅ proven)
  - `forAllEval_mono_weights` - Monotonicity (✅ proven)
  - `main_theorem_3_de_morgan` - Existential/universal duality (✅ proven)
  - `main_theorem_5_functoriality` - Functoriality (✅ proven)
  - `main_theorem_1_forAll_is_weakness_inf` / `main_theorem_2_monotonicity_inf` /
    `main_theorem_3_de_morgan_inf` / `main_theorem_5_functoriality_inf` -
    arbitrary-domain theorem family
  - `main_theorem_1_fuzzy_exists_is_nearOneMass_inf` /
    `main_theorem_2_fuzzy_monotonicity_inf` /
    `main_theorem_3_fuzzy_complement_transport_inf` -
    arbitrary-domain fuzzy theorem family
  - `choquetScoreInf_mono` / `choquetScoreInf_constantOne_eq_one` -
    Choquet-style theorem family
  - `scoreOnDomain_eq_of_eqOnDomain` /
    `forAllOnDomainHolds_mono_of_pointwise` -
    shared graded specialization theorems
  - `canary_graded_nat_sugeno_lives_on` /
    `canary_graded_nat_choquet_singleton_not_strict` -
    direct graded canaries for the shared Sugeno/Choquet spine
  - `fuzzyExistsOnDomainScoreInf_eq_of_eqOnDomain` /
    `choquetOnDomainScoreInf_eq_of_eqOnDomain` -
    fuzzy-domain "living on the domain" theorem family
  - `nearOneMassInf_counting_eq_nearOneFraction` /
    `fuzzyIntervalHoldsInf_counting_iff_fuzzyIntervalHolds` -
    exact finite-to-infinitary reduction theorems for the counting instance
  - `canary_exists_deMorgan` / `canary_existential_generalization_ext` /
    `canary_universal_specification_ext` - literature-aligned quantifier canaries
  - `canary_inf_nat_exists_deMorgan` / `canary_inf_nat_weight_monotonicity` /
    `canary_inf_nat_parity_non_equivalence_extensional` - genuine infinite-domain canaries
  - `canary_inf_fuzzy_nat_deMorgan` / `canary_inf_fuzzy_nat_monotonicity` /
    `canary_inf_fuzzy_nat_support_contrast` - genuine infinite-domain fuzzy canaries
  - `canary_choquet_nat_parity` / `canary_choquet_nat_singleton` -
    Choquet infinitary canaries
  - `canary_fuzzy_domain_nat_proxy_lives_on` /
    `canary_fuzzy_domain_nat_choquet_lives_on` -
    fuzzy-domain infinitary canaries

## Status

**Proven (no sorries)**:
- Core connection to weakness theory ✅
- Monotonicity properties ✅
- De Morgan existential duality ✅
- Functoriality ✅
- Basic properties (constantTrue, constantFalse) ✅
- Empty-domain vacuity for extensional quantifiers ✅
- Arbitrary-domain theorem/canary/regression interface ✅
- Arbitrary-domain fuzzy theorem/canary/regression interface ✅
- Choquet infinitary fuzzy branch ✅
- Shared graded specialization branch ✅
- Fuzzy-domain restriction / relativization branch ✅
- Finite/counting fuzzy layer explicitly rebased as an instance ✅

**Open direction**:
- Frame-distributivity formulation for the `isTrue`-filtered weakness quantifier semantics
- Higher-order / WM / Henkin promotion is still future work after this arbitrary-domain
  FOL and fuzzy-FOL cleanup

## References

- Goertzel, *Weakness and Its Quantale*
- `QuantaleWeakness` (the weakness quantale) and `BinaryEvidence` (the evidence frame)
-/
