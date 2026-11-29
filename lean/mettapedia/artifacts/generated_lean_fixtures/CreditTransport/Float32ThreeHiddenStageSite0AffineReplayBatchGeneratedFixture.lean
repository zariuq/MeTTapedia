import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32FixtureWords
import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32AffineReplayCertificate

namespace Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
namespace GeneratedThreeHiddenStageSite0AffineReplayBatchFixture

open Float32CheckpointMatrix
open Float32AffineReplayCertificate

-- Source probe SHA-256: 68a5a3a1aa70540ec9b2f9f2cbe892b52c7c8e579eb2b8a0adb1aba9db262167
-- Hidden affine site: 0 (base_hidden_transition)

finite_float32_word word0 := 1065353216
finite_float32_word word1 := 0
finite_float32_word word2 := 1058157655
finite_float32_word word3 := 3205641303
def sharedWeight : Fin (1 * 1) → FiniteFloat32Word :=
  ![word0]

def sharedBias : Fin 1 → FiniteFloat32Word :=
  ![word1]

def replay0 : Float32AffineReplay 1 1 where
  input := ![word2]
  weight := sharedWeight
  bias := sharedBias
  output := ![word2]
  localError := (0 : ℚ)

theorem replay0_is_accepted : replay0.check = true := by
  norm_num [Float32AffineReplay.check, Float32AffineReplay.Valid,
    Float32AffineReplay.totalAbsoluteErrorRat,
    Float32AffineReplay.idealOutputRat,
    replay0, word0, word1, word2, word3, sharedWeight, sharedBias,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa,
    rowMajorIndex]

def replay1 : Float32AffineReplay 1 1 where
  input := ![word3]
  weight := sharedWeight
  bias := sharedBias
  output := ![word3]
  localError := (0 : ℚ)

theorem replay1_is_accepted : replay1.check = true := by
  norm_num [Float32AffineReplay.check, Float32AffineReplay.Valid,
    Float32AffineReplay.totalAbsoluteErrorRat,
    Float32AffineReplay.idealOutputRat,
    replay1, word0, word1, word2, word3, sharedWeight, sharedBias,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa,
    rowMajorIndex]

def certificateBatch : Float32AffineReplayBatch 1 1 where
  expectedCount := 2
  entries := [replay0, replay1]

theorem certificateBatch_is_accepted : certificateBatch.check = true := by
  simp [certificateBatch, Float32AffineReplayBatch.check,
    replay0_is_accepted, replay1_is_accepted]

theorem certificateBatch_total_error_is_bounded :
    certificateBatch.totalObservedError ≤
      certificateBatch.totalCertifiedError :=
  certificateBatch.totalObservedError_le certificateBatch_is_accepted

#print axioms certificateBatch_is_accepted
#print axioms certificateBatch_total_error_is_bounded

end GeneratedThreeHiddenStageSite0AffineReplayBatchFixture
end Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
