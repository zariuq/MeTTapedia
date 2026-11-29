import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32FixtureWords
import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32HiddenStageReplayCertificate
import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32ThreeHiddenStageSite0AffineSiLUReplayBatchGeneratedFixture
import Mathlib.Tactic

/-! This file is generated from authenticated source-side replay records.
The kernel checks only the exact word arithmetic and interior connections;
the recorded SHA-256 values bind those words to external source artifacts. -/

namespace Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
namespace GeneratedThreeHiddenStageSite0HiddenStageReplayBatchFixture

open Float32CheckpointMatrix
open Float32AffineSiLUReplayCertificate
open Float32AddMaskReplayCertificate
open Float32HiddenStageReplayCertificate

noncomputable section

-- source probe SHA-256: 68a5a3a1aa70540ec9b2f9f2cbe892b52c7c8e579eb2b8a0adb1aba9db262167
-- affine-SiLU batch SHA-256: c43543d3deb21f5392b909055b3a980abe8183ae4adcabcca565f400388be1b2

finite_float32_word invocation0Row0Activation := 1052433121
finite_float32_word invocation0Row0Error := 1036831949
finite_float32_word invocation0Row0Sum := 1055788564
finite_float32_word invocation0Row0Center := 1055788564
def invocation0Row0Add : Float32AddReplay where
  left := invocation0Row0Activation
  right := invocation0Row0Error
  output := invocation0Row0Sum
  localError := ((1 : ℚ) / 134217728)

def invocation0Row0Mask : Float32MaskReplay where
  active := true
  input := invocation0Row0Sum
  output := invocation0Row0Center
  localError := (0 : ℚ)

def invocation0Row0AddMask : Float32AddMaskReplay where
  add := invocation0Row0Add
  mask := invocation0Row0Mask

theorem invocation0Row0AddMask_is_accepted : invocation0Row0AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row0AddMask, invocation0Row0Add, invocation0Row0Mask,
    boolRat, invocation0Row0Activation, invocation0Row0Error, invocation0Row0Sum, invocation0Row0Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

def hiddenReplay0 : Float32HiddenStageReplay 1 1 where
  affineSiLU := GeneratedThreeHiddenStageSite0AffineSiLUReplayBatchFixture.replay0
  errorSite := ![invocation0Row0Error]
  addMask := ![invocation0Row0AddMask]

theorem hiddenReplay0_is_accepted : hiddenReplay0.check = true := by
  apply (Float32HiddenStageReplay.check_eq_true_iff hiddenReplay0).mpr
  refine ⟨(Float32AffineSiLUReplay.check_eq_true_iff
      GeneratedThreeHiddenStageSite0AffineSiLUReplayBatchFixture.replay0).mp
      GeneratedThreeHiddenStageSite0AffineSiLUReplayBatchFixture.replay0_is_accepted, ?_⟩
  intro row
  fin_cases row
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row0AddMask).mp
        invocation0Row0AddMask_is_accepted, rfl, rfl⟩

finite_float32_word invocation1Row0Activation := 3193117594
finite_float32_word invocation1Row0Error := 1036831949
finite_float32_word invocation1Row0Sum := 3185142375
finite_float32_word invocation1Row0Center := 2147483648
def invocation1Row0Add : Float32AddReplay where
  left := invocation1Row0Activation
  right := invocation1Row0Error
  output := invocation1Row0Sum
  localError := (0 : ℚ)

def invocation1Row0Mask : Float32MaskReplay where
  active := false
  input := invocation1Row0Sum
  output := invocation1Row0Center
  localError := (0 : ℚ)

def invocation1Row0AddMask : Float32AddMaskReplay where
  add := invocation1Row0Add
  mask := invocation1Row0Mask

theorem invocation1Row0AddMask_is_accepted : invocation1Row0AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation1Row0AddMask, invocation1Row0Add, invocation1Row0Mask,
    boolRat, invocation1Row0Activation, invocation1Row0Error, invocation1Row0Sum, invocation1Row0Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

def hiddenReplay1 : Float32HiddenStageReplay 1 1 where
  affineSiLU := GeneratedThreeHiddenStageSite0AffineSiLUReplayBatchFixture.replay1
  errorSite := ![invocation1Row0Error]
  addMask := ![invocation1Row0AddMask]

theorem hiddenReplay1_is_accepted : hiddenReplay1.check = true := by
  apply (Float32HiddenStageReplay.check_eq_true_iff hiddenReplay1).mpr
  refine ⟨(Float32AffineSiLUReplay.check_eq_true_iff
      GeneratedThreeHiddenStageSite0AffineSiLUReplayBatchFixture.replay1).mp
      GeneratedThreeHiddenStageSite0AffineSiLUReplayBatchFixture.replay1_is_accepted, ?_⟩
  intro row
  fin_cases row
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation1Row0AddMask).mp
        invocation1Row0AddMask_is_accepted, rfl, rfl⟩

def certificateBatch : Float32HiddenStageReplayBatch 1 1 where
  expectedCount := 2
  entries := [hiddenReplay0, hiddenReplay1]

theorem certificateBatch_is_accepted : certificateBatch.check = true := by
  simp [Float32HiddenStageReplayBatch.check, certificateBatch,
    hiddenReplay0_is_accepted, hiddenReplay1_is_accepted]

theorem certificateBatch_total_error_is_bounded :
    certificateBatch.totalObservedError ≤
      certificateBatch.totalCertifiedError :=
  certificateBatch.totalObservedError_le certificateBatch_is_accepted

#print axioms certificateBatch_is_accepted
#print axioms certificateBatch_total_error_is_bounded

end
end GeneratedThreeHiddenStageSite0HiddenStageReplayBatchFixture
end Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
