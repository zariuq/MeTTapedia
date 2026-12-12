module

public import InformationTheory.ShannonEntropy.Properties
public import Mettapedia.InformationTheory.Basic

/-! The canonical probability and valuation infrastructure is provided by the
standalone inference foundation. This namespace exposes the same declarations
to MeTTapedia consumers, without defining a second carrier or proof suite. -/

@[expose] public section

namespace Mettapedia.InformationTheory
export _root_.InformationTheory
  (continuous_shannonEntropy exists_eq_one_of_shannonEntropy_eq_zero shannonEntropyNormalized shannonEntropyNormalized_binaryUniform shannonEntropy_binaryUniform
   shannonEntropy_eq_zero_iff shannonEntropy_eq_zero_of_exists_eq_one shannonEntropy_expandZero shannonEntropy_le_log_card shannonEntropy_nonneg
   shannonEntropy_permute shannonEntropy_pointMass shannonEntropy_recursivity shannonEntropy_uniform uniformDist.congr_simp
   weighted_binary_entropy_identity)
end Mettapedia.InformationTheory
