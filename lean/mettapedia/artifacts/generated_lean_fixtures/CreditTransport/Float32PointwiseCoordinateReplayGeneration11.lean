import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32FixtureWords
import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32WorkNormalizedPointwiseReplay

namespace Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
namespace Generation11PointwiseReplay

open Float32CheckpointMatrix
open Float32PointwiseCoordinateReplay
open Float32WorkNormalizedPointwiseReplay
open ImportanceSampledCoordinateDescent
open PointwiseCoordinateReplay
open WorkNormalizedPointwiseReplay

noncomputable section

-- Source probe SHA-256: c33008f04e26033d8b26367118057c5b77baeaa5a2539820b3b6e2b6ea68e9c4
-- Enumerated coordinates: 16.

finite_float32_word beforeWord := 1065829613
finite_float32_word declaredDrawWorkWord := 1073741824
finite_float32_word afterWord0 := 1065829598
finite_float32_word afterWord1 := 1065829604
finite_float32_word afterWord2 := 1065829607
finite_float32_word afterWord3 := 1065829607
finite_float32_word afterWord4 := 1065829607
finite_float32_word afterWord5 := 1065829607
finite_float32_word afterWord6 := 1065829607
finite_float32_word afterWord7 := 1065829607
finite_float32_word afterWord8 := 1065829607
finite_float32_word afterWord9 := 1065829608
finite_float32_word afterWord10 := 1065829608
finite_float32_word afterWord11 := 1065829608
finite_float32_word afterWord12 := 1065829608
finite_float32_word afterWord13 := 1065829609
finite_float32_word afterWord14 := 1065829609
finite_float32_word afterWord15 := 1065829609
def afterWords : Fin 16 → FiniteFloat32Word :=
  ![afterWord0, afterWord1, afterWord2, afterWord3, afterWord4, afterWord5, afterWord6, afterWord7, afterWord8, afterWord9, afterWord10, afterWord11, afterWord12, afterWord13, afterWord14, afterWord15]

finite_float32_word squaredGradientWeightWord0 := 949284580
finite_float32_word squaredGradientWeightWord1 := 942111197
finite_float32_word squaredGradientWeightWord2 := 940306765
finite_float32_word squaredGradientWeightWord3 := 938796625
finite_float32_word squaredGradientWeightWord4 := 938452060
finite_float32_word squaredGradientWeightWord5 := 938052301
finite_float32_word squaredGradientWeightWord6 := 937130946
finite_float32_word squaredGradientWeightWord7 := 936987927
finite_float32_word squaredGradientWeightWord8 := 936633173
finite_float32_word squaredGradientWeightWord9 := 936248975
finite_float32_word squaredGradientWeightWord10 := 936100079
finite_float32_word squaredGradientWeightWord11 := 935943339
finite_float32_word squaredGradientWeightWord12 := 935854595
finite_float32_word squaredGradientWeightWord13 := 933930607
finite_float32_word squaredGradientWeightWord14 := 933604791
finite_float32_word squaredGradientWeightWord15 := 933434042
def squaredGradientWeights : Fin 16 → FiniteFloat32Word :=
  ![squaredGradientWeightWord0, squaredGradientWeightWord1, squaredGradientWeightWord2, squaredGradientWeightWord3, squaredGradientWeightWord4, squaredGradientWeightWord5, squaredGradientWeightWord6, squaredGradientWeightWord7, squaredGradientWeightWord8, squaredGradientWeightWord9, squaredGradientWeightWord10, squaredGradientWeightWord11, squaredGradientWeightWord12, squaredGradientWeightWord13, squaredGradientWeightWord14, squaredGradientWeightWord15]

theorem squaredGradientWeights_toRat_pos (coordinate : Fin 16) :
    0 < (squaredGradientWeights coordinate).toRat := by
  fin_cases coordinate <;>
    norm_num [
      squaredGradientWeights,
      squaredGradientWeightWord0,
      squaredGradientWeightWord1,
      squaredGradientWeightWord2,
      squaredGradientWeightWord3,
      squaredGradientWeightWord4,
      squaredGradientWeightWord5,
      squaredGradientWeightWord6,
      squaredGradientWeightWord7,
      squaredGradientWeightWord8,
      squaredGradientWeightWord9,
      squaredGradientWeightWord10,
      squaredGradientWeightWord11,
      squaredGradientWeightWord12,
      squaredGradientWeightWord13,
      squaredGradientWeightWord14,
      squaredGradientWeightWord15,
      FiniteFloat32Word.toRat,
      float32Exponent,
      float32Mantissa]

def squaredGradientReplay : Float32ReplayTable (Fin 16) where
  before := beforeWord
  after := afterWords
  weight := squaredGradientWeights

theorem squaredGradientReplay_is_accepted :
    squaredGradientReplay.check = true := by
  have positiveWeights :
      squaredGradientReplay.positiveWeightCheck = true :=
    (Float32ReplayTable.positiveWeightCheck_eq_true_iff
      squaredGradientReplay).mpr fun coordinate => by
      simpa [
        Float32ReplayTable.weightRat,
        squaredGradientReplay] using
        squaredGradientWeights_toRat_pos coordinate
  rw [Float32ReplayTable.check, positiveWeights]
  norm_num [
    Float32ReplayTable.expectedBenefitRat,
    Float32ReplayTable.benefitRat,
    Float32ReplayTable.beforeRat,
    Float32ReplayTable.afterRat,
    Float32ReplayTable.weightRat,
    squaredGradientReplay,
    afterWords,
    squaredGradientWeights,
    beforeWord,
    declaredDrawWorkWord,
    afterWord0,
    afterWord1,
    afterWord2,
    afterWord3,
    afterWord4,
    afterWord5,
    afterWord6,
    afterWord7,
    afterWord8,
    afterWord9,
    afterWord10,
    afterWord11,
    afterWord12,
    afterWord13,
    afterWord14,
    afterWord15,
    squaredGradientWeightWord0,
    squaredGradientWeightWord1,
    squaredGradientWeightWord2,
    squaredGradientWeightWord3,
    squaredGradientWeightWord4,
    squaredGradientWeightWord5,
    squaredGradientWeightWord6,
    squaredGradientWeightWord7,
    squaredGradientWeightWord8,
    squaredGradientWeightWord9,
    squaredGradientWeightWord10,
    squaredGradientWeightWord11,
    squaredGradientWeightWord12,
    squaredGradientWeightWord13,
    squaredGradientWeightWord14,
    squaredGradientWeightWord15,
    FiniteFloat32Word.toRat,
    float32Exponent,
    float32Mantissa,
    Fin.sum_univ_succ]

theorem squaredGradientReplay_descends :
    weightedAverage squaredGradientReplay.weightReal
        squaredGradientReplay.afterReal <
      squaredGradientReplay.beforeReal :=
  squaredGradientReplay.check_sound squaredGradientReplay_is_accepted

finite_float32_word uniformWeightWord0 := 1065353216
finite_float32_word uniformWeightWord1 := 1065353216
finite_float32_word uniformWeightWord2 := 1065353216
finite_float32_word uniformWeightWord3 := 1065353216
finite_float32_word uniformWeightWord4 := 1065353216
finite_float32_word uniformWeightWord5 := 1065353216
finite_float32_word uniformWeightWord6 := 1065353216
finite_float32_word uniformWeightWord7 := 1065353216
finite_float32_word uniformWeightWord8 := 1065353216
finite_float32_word uniformWeightWord9 := 1065353216
finite_float32_word uniformWeightWord10 := 1065353216
finite_float32_word uniformWeightWord11 := 1065353216
finite_float32_word uniformWeightWord12 := 1065353216
finite_float32_word uniformWeightWord13 := 1065353216
finite_float32_word uniformWeightWord14 := 1065353216
finite_float32_word uniformWeightWord15 := 1065353216
def uniformWeights : Fin 16 → FiniteFloat32Word :=
  ![uniformWeightWord0, uniformWeightWord1, uniformWeightWord2, uniformWeightWord3, uniformWeightWord4, uniformWeightWord5, uniformWeightWord6, uniformWeightWord7, uniformWeightWord8, uniformWeightWord9, uniformWeightWord10, uniformWeightWord11, uniformWeightWord12, uniformWeightWord13, uniformWeightWord14, uniformWeightWord15]

theorem uniformWeights_toRat_pos (coordinate : Fin 16) :
    0 < (uniformWeights coordinate).toRat := by
  fin_cases coordinate <;>
    norm_num [
      uniformWeights,
      uniformWeightWord0,
      uniformWeightWord1,
      uniformWeightWord2,
      uniformWeightWord3,
      uniformWeightWord4,
      uniformWeightWord5,
      uniformWeightWord6,
      uniformWeightWord7,
      uniformWeightWord8,
      uniformWeightWord9,
      uniformWeightWord10,
      uniformWeightWord11,
      uniformWeightWord12,
      uniformWeightWord13,
      uniformWeightWord14,
      uniformWeightWord15,
      FiniteFloat32Word.toRat,
      float32Exponent,
      float32Mantissa]

def uniformReplay : Float32ReplayTable (Fin 16) where
  before := beforeWord
  after := afterWords
  weight := uniformWeights

theorem uniformReplay_is_accepted :
    uniformReplay.check = true := by
  have positiveWeights :
      uniformReplay.positiveWeightCheck = true :=
    (Float32ReplayTable.positiveWeightCheck_eq_true_iff
      uniformReplay).mpr fun coordinate => by
      simpa [
        Float32ReplayTable.weightRat,
        uniformReplay] using
        uniformWeights_toRat_pos coordinate
  rw [Float32ReplayTable.check, positiveWeights]
  norm_num [
    Float32ReplayTable.expectedBenefitRat,
    Float32ReplayTable.benefitRat,
    Float32ReplayTable.beforeRat,
    Float32ReplayTable.afterRat,
    Float32ReplayTable.weightRat,
    uniformReplay,
    afterWords,
    uniformWeights,
    beforeWord,
    declaredDrawWorkWord,
    afterWord0,
    afterWord1,
    afterWord2,
    afterWord3,
    afterWord4,
    afterWord5,
    afterWord6,
    afterWord7,
    afterWord8,
    afterWord9,
    afterWord10,
    afterWord11,
    afterWord12,
    afterWord13,
    afterWord14,
    afterWord15,
    squaredGradientWeightWord0,
    squaredGradientWeightWord1,
    squaredGradientWeightWord2,
    squaredGradientWeightWord3,
    squaredGradientWeightWord4,
    squaredGradientWeightWord5,
    squaredGradientWeightWord6,
    squaredGradientWeightWord7,
    squaredGradientWeightWord8,
    squaredGradientWeightWord9,
    squaredGradientWeightWord10,
    squaredGradientWeightWord11,
    squaredGradientWeightWord12,
    squaredGradientWeightWord13,
    squaredGradientWeightWord14,
    squaredGradientWeightWord15,
    uniformWeightWord0,
    uniformWeightWord1,
    uniformWeightWord2,
    uniformWeightWord3,
    uniformWeightWord4,
    uniformWeightWord5,
    uniformWeightWord6,
    uniformWeightWord7,
    uniformWeightWord8,
    uniformWeightWord9,
    uniformWeightWord10,
    uniformWeightWord11,
    uniformWeightWord12,
    uniformWeightWord13,
    uniformWeightWord14,
    uniformWeightWord15,
    FiniteFloat32Word.toRat,
    float32Exponent,
    float32Mantissa,
    Fin.sum_univ_succ]

theorem uniformReplay_descends :
    weightedAverage uniformReplay.weightReal
        uniformReplay.afterReal <
      uniformReplay.beforeReal :=
  uniformReplay.check_sound uniformReplay_is_accepted

def squaredGradientVersusUniformComparison :
    Float32SamplingComparison (Fin 16) where
  before := beforeWord
  after := afterWords
  leftWeight := squaredGradientWeights
  rightWeight := uniformWeights

theorem squaredGradientVersusUniformComparison_is_accepted :
    squaredGradientVersusUniformComparison.check = true := by
  have leftPositive :
      squaredGradientVersusUniformComparison.leftTable.positiveWeightCheck =
        true :=
    (Float32ReplayTable.positiveWeightCheck_eq_true_iff
      squaredGradientVersusUniformComparison.leftTable).mpr fun coordinate => by
      simpa [
        Float32SamplingComparison.leftTable,
        Float32ReplayTable.weightRat,
        squaredGradientVersusUniformComparison] using
        squaredGradientWeights_toRat_pos coordinate
  have rightPositive :
      squaredGradientVersusUniformComparison.rightTable.positiveWeightCheck =
        true :=
    (Float32ReplayTable.positiveWeightCheck_eq_true_iff
      squaredGradientVersusUniformComparison.rightTable).mpr fun coordinate => by
      simpa [
        Float32SamplingComparison.rightTable,
        Float32ReplayTable.weightRat,
        squaredGradientVersusUniformComparison] using
        uniformWeights_toRat_pos coordinate
  rw [
    Float32SamplingComparison.check,
    leftPositive,
    rightPositive]
  norm_num [
    Float32SamplingComparison.leftTable,
    Float32SamplingComparison.rightTable,
    Float32ReplayTable.expectedBenefitRat,
    Float32ReplayTable.benefitRat,
    Float32ReplayTable.beforeRat,
    Float32ReplayTable.afterRat,
    Float32ReplayTable.weightRat,
    squaredGradientVersusUniformComparison,
    afterWords,
    squaredGradientWeights,
    uniformWeights,
    beforeWord,
    declaredDrawWorkWord,
    afterWord0,
    afterWord1,
    afterWord2,
    afterWord3,
    afterWord4,
    afterWord5,
    afterWord6,
    afterWord7,
    afterWord8,
    afterWord9,
    afterWord10,
    afterWord11,
    afterWord12,
    afterWord13,
    afterWord14,
    afterWord15,
    squaredGradientWeightWord0,
    squaredGradientWeightWord1,
    squaredGradientWeightWord2,
    squaredGradientWeightWord3,
    squaredGradientWeightWord4,
    squaredGradientWeightWord5,
    squaredGradientWeightWord6,
    squaredGradientWeightWord7,
    squaredGradientWeightWord8,
    squaredGradientWeightWord9,
    squaredGradientWeightWord10,
    squaredGradientWeightWord11,
    squaredGradientWeightWord12,
    squaredGradientWeightWord13,
    squaredGradientWeightWord14,
    squaredGradientWeightWord15,
    uniformWeightWord0,
    uniformWeightWord1,
    uniformWeightWord2,
    uniformWeightWord3,
    uniformWeightWord4,
    uniformWeightWord5,
    uniformWeightWord6,
    uniformWeightWord7,
    uniformWeightWord8,
    uniformWeightWord9,
    uniformWeightWord10,
    uniformWeightWord11,
    uniformWeightWord12,
    uniformWeightWord13,
    uniformWeightWord14,
    uniformWeightWord15,
    FiniteFloat32Word.toRat,
    float32Exponent,
    float32Mantissa,
    Fin.sum_univ_succ]

def squaredGradientVersusUniformComparisonWork :
    Float32WorkComparison (Fin 16) where
  sampling := squaredGradientVersusUniformComparison
  leftWork := declaredDrawWorkWord
  rightWork := declaredDrawWorkWord

theorem squaredGradientVersusUniformComparisonWork_is_accepted :
    squaredGradientVersusUniformComparisonWork.check = true := by
  have leftPositive :
      squaredGradientVersusUniformComparisonWork.sampling.leftTable.positiveWeightCheck =
        true :=
    (Float32ReplayTable.positiveWeightCheck_eq_true_iff
      squaredGradientVersusUniformComparisonWork.sampling.leftTable).mpr
      fun coordinate => by
      simpa [
        squaredGradientVersusUniformComparisonWork,
        Float32SamplingComparison.leftTable,
        Float32ReplayTable.weightRat,
        squaredGradientVersusUniformComparison] using
        squaredGradientWeights_toRat_pos coordinate
  have rightPositive :
      squaredGradientVersusUniformComparisonWork.sampling.rightTable.positiveWeightCheck =
        true :=
    (Float32ReplayTable.positiveWeightCheck_eq_true_iff
      squaredGradientVersusUniformComparisonWork.sampling.rightTable).mpr
      fun coordinate => by
      simpa [
        squaredGradientVersusUniformComparisonWork,
        Float32SamplingComparison.rightTable,
        Float32ReplayTable.weightRat,
        squaredGradientVersusUniformComparison] using
        uniformWeights_toRat_pos coordinate
  rw [
    Float32WorkComparison.check,
    leftPositive,
    rightPositive]
  norm_num [
    Float32WorkComparison.positiveWorkCheck,
    Float32WorkComparison.leftWorkRat,
    Float32WorkComparison.rightWorkRat,
    squaredGradientVersusUniformComparisonWork,
    Float32SamplingComparison.leftTable,
    Float32SamplingComparison.rightTable,
    Float32ReplayTable.expectedBenefitRat,
    Float32ReplayTable.benefitRat,
    Float32ReplayTable.beforeRat,
    Float32ReplayTable.afterRat,
    Float32ReplayTable.weightRat,
    squaredGradientVersusUniformComparison,
    afterWords,
    squaredGradientWeights,
    uniformWeights,
    beforeWord,
    declaredDrawWorkWord,
    afterWord0,
    afterWord1,
    afterWord2,
    afterWord3,
    afterWord4,
    afterWord5,
    afterWord6,
    afterWord7,
    afterWord8,
    afterWord9,
    afterWord10,
    afterWord11,
    afterWord12,
    afterWord13,
    afterWord14,
    afterWord15,
    squaredGradientWeightWord0,
    squaredGradientWeightWord1,
    squaredGradientWeightWord2,
    squaredGradientWeightWord3,
    squaredGradientWeightWord4,
    squaredGradientWeightWord5,
    squaredGradientWeightWord6,
    squaredGradientWeightWord7,
    squaredGradientWeightWord8,
    squaredGradientWeightWord9,
    squaredGradientWeightWord10,
    squaredGradientWeightWord11,
    squaredGradientWeightWord12,
    squaredGradientWeightWord13,
    squaredGradientWeightWord14,
    squaredGradientWeightWord15,
    uniformWeightWord0,
    uniformWeightWord1,
    uniformWeightWord2,
    uniformWeightWord3,
    uniformWeightWord4,
    uniformWeightWord5,
    uniformWeightWord6,
    uniformWeightWord7,
    uniformWeightWord8,
    uniformWeightWord9,
    uniformWeightWord10,
    uniformWeightWord11,
    uniformWeightWord12,
    uniformWeightWord13,
    uniformWeightWord14,
    uniformWeightWord15,
    FiniteFloat32Word.toRat,
    float32Exponent,
    float32Mantissa,
    Fin.sum_univ_succ]

theorem squaredGradientVersusUniformComparisonWork_left_is_better :
    expectedBenefitPerWork
        squaredGradientVersusUniformComparisonWork.sampling.rightTable.weightReal
        (replayBenefit
          squaredGradientVersusUniformComparisonWork.sampling.rightTable.beforeReal
          squaredGradientVersusUniformComparisonWork.sampling.rightTable.afterReal)
        squaredGradientVersusUniformComparisonWork.rightWorkReal <
      expectedBenefitPerWork
        squaredGradientVersusUniformComparisonWork.sampling.leftTable.weightReal
        (replayBenefit
          squaredGradientVersusUniformComparisonWork.sampling.leftTable.beforeReal
          squaredGradientVersusUniformComparisonWork.sampling.leftTable.afterReal)
        squaredGradientVersusUniformComparisonWork.leftWorkReal :=
  squaredGradientVersusUniformComparisonWork.check_sound
    squaredGradientVersusUniformComparisonWork_is_accepted

theorem squaredGradientVersusUniformComparison_left_is_better :
    weightedAverage
        squaredGradientVersusUniformComparison.leftTable.weightReal
        squaredGradientVersusUniformComparison.leftTable.afterReal <
      weightedAverage
        squaredGradientVersusUniformComparison.rightTable.weightReal
        squaredGradientVersusUniformComparison.rightTable.afterReal :=
  squaredGradientVersusUniformComparison.check_sound squaredGradientVersusUniformComparison_is_accepted

end

end Generation11PointwiseReplay
end Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
