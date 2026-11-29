import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32FixtureWords
import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32HiddenStageReplayCertificate
import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32AuthenticatedAffineSiLUReplaySite2Invocation0GeneratedFixture
import Mathlib.Tactic

/-! This file is generated from authenticated source-side replay records.
The kernel checks only the exact word arithmetic and interior connections;
the recorded SHA-256 values bind those words to external source artifacts. -/

namespace Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
namespace GeneratedAuthenticatedHiddenStageReplaySite2Invocation0Fixture

open Float32CheckpointMatrix
open Float32AffineSiLUReplayCertificate
open Float32AddMaskReplayCertificate
open Float32HiddenStageReplayCertificate

noncomputable section

-- source probe SHA-256: beb12bfe26f0d944d8a2c55afb8bbb3b1937978f40a171bdae2875ae190c117b
-- affine-SiLU batch SHA-256: 94243a35da111b44c8e7791a9a73e64809fe4e131cf6f01cf18ebd1af3139083

finite_float32_word invocation0Row0Activation := 3182893700
finite_float32_word invocation0Row0Error := 2992625316
finite_float32_word invocation0Row0Sum := 3182893702
finite_float32_word invocation0Row0Center := 3182893702
def invocation0Row0Add : Float32AddReplay where
  left := invocation0Row0Activation
  right := invocation0Row0Error
  output := invocation0Row0Sum
  localError := ((526935 : ℚ) / 281474976710656)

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

finite_float32_word invocation0Row1Activation := 3187935774
finite_float32_word invocation0Row1Error := 3006642604
finite_float32_word invocation0Row1Sum := 3187935777
finite_float32_word invocation0Row1Center := 3187935777
def invocation0Row1Add : Float32AddReplay where
  left := invocation0Row1Activation
  right := invocation0Row1Error
  output := invocation0Row1Sum
  localError := ((168341 : ℚ) / 70368744177664)

def invocation0Row1Mask : Float32MaskReplay where
  active := true
  input := invocation0Row1Sum
  output := invocation0Row1Center
  localError := (0 : ℚ)

def invocation0Row1AddMask : Float32AddMaskReplay where
  add := invocation0Row1Add
  mask := invocation0Row1Mask

theorem invocation0Row1AddMask_is_accepted : invocation0Row1AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row1AddMask, invocation0Row1Add, invocation0Row1Mask,
    boolRat, invocation0Row1Activation, invocation0Row1Error, invocation0Row1Sum, invocation0Row1Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row2Activation := 3178480649
finite_float32_word invocation0Row2Error := 866065945
finite_float32_word invocation0Row2Sum := 3178480629
finite_float32_word invocation0Row2Center := 3178480629
def invocation0Row2Add : Float32AddReplay where
  left := invocation0Row2Activation
  right := invocation0Row2Error
  output := invocation0Row2Sum
  localError := ((57831 : ℚ) / 140737488355328)

def invocation0Row2Mask : Float32MaskReplay where
  active := true
  input := invocation0Row2Sum
  output := invocation0Row2Center
  localError := (0 : ℚ)

def invocation0Row2AddMask : Float32AddMaskReplay where
  add := invocation0Row2Add
  mask := invocation0Row2Mask

theorem invocation0Row2AddMask_is_accepted : invocation0Row2AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row2AddMask, invocation0Row2Add, invocation0Row2Mask,
    boolRat, invocation0Row2Activation, invocation0Row2Error, invocation0Row2Sum, invocation0Row2Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row3Activation := 1032268667
finite_float32_word invocation0Row3Error := 869311204
finite_float32_word invocation0Row3Sum := 1032268680
finite_float32_word invocation0Row3Center := 1032268680
def invocation0Row3Add : Float32AddReplay where
  left := invocation0Row3Activation
  right := invocation0Row3Error
  output := invocation0Row3Sum
  localError := ((10425 : ℚ) / 35184372088832)

def invocation0Row3Mask : Float32MaskReplay where
  active := true
  input := invocation0Row3Sum
  output := invocation0Row3Center
  localError := (0 : ℚ)

def invocation0Row3AddMask : Float32AddMaskReplay where
  add := invocation0Row3Add
  mask := invocation0Row3Mask

theorem invocation0Row3AddMask_is_accepted : invocation0Row3AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row3AddMask, invocation0Row3Add, invocation0Row3Mask,
    boolRat, invocation0Row3Activation, invocation0Row3Error, invocation0Row3Sum, invocation0Row3Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row4Activation := 3180772934
finite_float32_word invocation0Row4Error := 2996804748
finite_float32_word invocation0Row4Sum := 3180772936
finite_float32_word invocation0Row4Center := 3180772936
def invocation0Row4Add : Float32AddReplay where
  left := invocation0Row4Activation
  right := invocation0Row4Error
  output := invocation0Row4Sum
  localError := ((517923 : ℚ) / 140737488355328)

def invocation0Row4Mask : Float32MaskReplay where
  active := true
  input := invocation0Row4Sum
  output := invocation0Row4Center
  localError := (0 : ℚ)

def invocation0Row4AddMask : Float32AddMaskReplay where
  add := invocation0Row4Add
  mask := invocation0Row4Mask

theorem invocation0Row4AddMask_is_accepted : invocation0Row4AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row4AddMask, invocation0Row4Add, invocation0Row4Mask,
    boolRat, invocation0Row4Activation, invocation0Row4Error, invocation0Row4Sum, invocation0Row4Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row5Activation := 3192704503
finite_float32_word invocation0Row5Error := 3005095863
finite_float32_word invocation0Row5Sum := 3192704505
finite_float32_word invocation0Row5Center := 3192704505
def invocation0Row5Add : Float32AddReplay where
  left := invocation0Row5Activation
  right := invocation0Row5Error
  output := invocation0Row5Sum
  localError := ((1974199 : ℚ) / 281474976710656)

def invocation0Row5Mask : Float32MaskReplay where
  active := true
  input := invocation0Row5Sum
  output := invocation0Row5Center
  localError := (0 : ℚ)

def invocation0Row5AddMask : Float32AddMaskReplay where
  add := invocation0Row5Add
  mask := invocation0Row5Mask

theorem invocation0Row5AddMask_is_accepted : invocation0Row5AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row5AddMask, invocation0Row5Add, invocation0Row5Mask,
    boolRat, invocation0Row5Activation, invocation0Row5Error, invocation0Row5Sum, invocation0Row5Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row6Activation := 1047980543
finite_float32_word invocation0Row6Error := 3014509684
finite_float32_word invocation0Row6Sum := 1047980538
finite_float32_word invocation0Row6Center := 1047980538
def invocation0Row6Add : Float32AddReplay where
  left := invocation0Row6Activation
  right := invocation0Row6Error
  output := invocation0Row6Sum
  localError := ((225565 : ℚ) / 35184372088832)

def invocation0Row6Mask : Float32MaskReplay where
  active := true
  input := invocation0Row6Sum
  output := invocation0Row6Center
  localError := (0 : ℚ)

def invocation0Row6AddMask : Float32AddMaskReplay where
  add := invocation0Row6Add
  mask := invocation0Row6Mask

theorem invocation0Row6AddMask_is_accepted : invocation0Row6AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row6AddMask, invocation0Row6Add, invocation0Row6Mask,
    boolRat, invocation0Row6Activation, invocation0Row6Error, invocation0Row6Sum, invocation0Row6Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row7Activation := 1038346663
finite_float32_word invocation0Row7Error := 2997457282
finite_float32_word invocation0Row7Sum := 1038346660
finite_float32_word invocation0Row7Center := 1038346660
def invocation0Row7Add : Float32AddReplay where
  left := invocation0Row7Activation
  right := invocation0Row7Error
  output := invocation0Row7Sum
  localError := ((735039 : ℚ) / 281474976710656)

def invocation0Row7Mask : Float32MaskReplay where
  active := true
  input := invocation0Row7Sum
  output := invocation0Row7Center
  localError := (0 : ℚ)

def invocation0Row7AddMask : Float32AddMaskReplay where
  add := invocation0Row7Add
  mask := invocation0Row7Mask

theorem invocation0Row7AddMask_is_accepted : invocation0Row7AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row7AddMask, invocation0Row7Add, invocation0Row7Mask,
    boolRat, invocation0Row7Activation, invocation0Row7Error, invocation0Row7Sum, invocation0Row7Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row8Activation := 3196880825
finite_float32_word invocation0Row8Error := 852491554
finite_float32_word invocation0Row8Sum := 3196880824
finite_float32_word invocation0Row8Center := 3196880824
def invocation0Row8Add : Float32AddReplay where
  left := invocation0Row8Activation
  right := invocation0Row8Error
  output := invocation0Row8Sum
  localError := ((1573231 : ℚ) / 281474976710656)

def invocation0Row8Mask : Float32MaskReplay where
  active := true
  input := invocation0Row8Sum
  output := invocation0Row8Center
  localError := (0 : ℚ)

def invocation0Row8AddMask : Float32AddMaskReplay where
  add := invocation0Row8Add
  mask := invocation0Row8Mask

theorem invocation0Row8AddMask_is_accepted : invocation0Row8AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row8AddMask, invocation0Row8Add, invocation0Row8Mask,
    boolRat, invocation0Row8Activation, invocation0Row8Error, invocation0Row8Sum, invocation0Row8Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row9Activation := 3192205470
finite_float32_word invocation0Row9Error := 866144881
finite_float32_word invocation0Row9Sum := 3192205465
finite_float32_word invocation0Row9Center := 3192205465
def invocation0Row9Add : Float32AddReplay where
  left := invocation0Row9Activation
  right := invocation0Row9Error
  output := invocation0Row9Sum
  localError := ((21105 : ℚ) / 140737488355328)

def invocation0Row9Mask : Float32MaskReplay where
  active := true
  input := invocation0Row9Sum
  output := invocation0Row9Center
  localError := (0 : ℚ)

def invocation0Row9AddMask : Float32AddMaskReplay where
  add := invocation0Row9Add
  mask := invocation0Row9Mask

theorem invocation0Row9AddMask_is_accepted : invocation0Row9AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row9AddMask, invocation0Row9Add, invocation0Row9Mask,
    boolRat, invocation0Row9Activation, invocation0Row9Error, invocation0Row9Sum, invocation0Row9Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row10Activation := 3194454078
finite_float32_word invocation0Row10Error := 3003045635
finite_float32_word invocation0Row10Sum := 3194454080
finite_float32_word invocation0Row10Center := 3194454080
def invocation0Row10Add : Float32AddReplay where
  left := invocation0Row10Activation
  right := invocation0Row10Error
  output := invocation0Row10Sum
  localError := ((76029 : ℚ) / 562949953421312)

def invocation0Row10Mask : Float32MaskReplay where
  active := true
  input := invocation0Row10Sum
  output := invocation0Row10Center
  localError := (0 : ℚ)

def invocation0Row10AddMask : Float32AddMaskReplay where
  add := invocation0Row10Add
  mask := invocation0Row10Mask

theorem invocation0Row10AddMask_is_accepted : invocation0Row10AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row10AddMask, invocation0Row10Add, invocation0Row10Mask,
    boolRat, invocation0Row10Activation, invocation0Row10Error, invocation0Row10Sum, invocation0Row10Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row11Activation := 3196266929
finite_float32_word invocation0Row11Error := 3005357687
finite_float32_word invocation0Row11Sum := 3196266930
finite_float32_word invocation0Row11Center := 3196266930
def invocation0Row11Add : Float32AddReplay where
  left := invocation0Row11Activation
  right := invocation0Row11Error
  output := invocation0Row11Sum
  localError := ((2236023 : ℚ) / 281474976710656)

def invocation0Row11Mask : Float32MaskReplay where
  active := true
  input := invocation0Row11Sum
  output := invocation0Row11Center
  localError := (0 : ℚ)

def invocation0Row11AddMask : Float32AddMaskReplay where
  add := invocation0Row11Add
  mask := invocation0Row11Mask

theorem invocation0Row11AddMask_is_accepted : invocation0Row11AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row11AddMask, invocation0Row11Add, invocation0Row11Mask,
    boolRat, invocation0Row11Activation, invocation0Row11Error, invocation0Row11Sum, invocation0Row11Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row12Activation := 1035104475
finite_float32_word invocation0Row12Error := 862020595
finite_float32_word invocation0Row12Sum := 1035104482
finite_float32_word invocation0Row12Center := 1035104482
def invocation0Row12Add : Float32AddReplay where
  left := invocation0Row12Activation
  right := invocation0Row12Error
  output := invocation0Row12Sum
  localError := ((91123 : ℚ) / 281474976710656)

def invocation0Row12Mask : Float32MaskReplay where
  active := true
  input := invocation0Row12Sum
  output := invocation0Row12Center
  localError := (0 : ℚ)

def invocation0Row12AddMask : Float32AddMaskReplay where
  add := invocation0Row12Add
  mask := invocation0Row12Mask

theorem invocation0Row12AddMask_is_accepted : invocation0Row12AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row12AddMask, invocation0Row12Add, invocation0Row12Mask,
    boolRat, invocation0Row12Activation, invocation0Row12Error, invocation0Row12Sum, invocation0Row12Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row13Activation := 3186385306
finite_float32_word invocation0Row13Error := 871869946
finite_float32_word invocation0Row13Sum := 3186385291
finite_float32_word invocation0Row13Center := 3186385291
def invocation0Row13Add : Float32AddReplay where
  left := invocation0Row13Activation
  right := invocation0Row13Error
  output := invocation0Row13Sum
  localError := ((251645 : ℚ) / 70368744177664)

def invocation0Row13Mask : Float32MaskReplay where
  active := true
  input := invocation0Row13Sum
  output := invocation0Row13Center
  localError := (0 : ℚ)

def invocation0Row13AddMask : Float32AddMaskReplay where
  add := invocation0Row13Add
  mask := invocation0Row13Mask

theorem invocation0Row13AddMask_is_accepted : invocation0Row13AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row13AddMask, invocation0Row13Add, invocation0Row13Mask,
    boolRat, invocation0Row13Activation, invocation0Row13Error, invocation0Row13Sum, invocation0Row13Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row14Activation := 1058580658
finite_float32_word invocation0Row14Error := 3004259050
finite_float32_word invocation0Row14Sum := 1058580657
finite_float32_word invocation0Row14Center := 1058580657
def invocation0Row14Add : Float32AddReplay where
  left := invocation0Row14Activation
  right := invocation0Row14Error
  output := invocation0Row14Sum
  localError := ((3625611 : ℚ) / 140737488355328)

def invocation0Row14Mask : Float32MaskReplay where
  active := true
  input := invocation0Row14Sum
  output := invocation0Row14Center
  localError := (0 : ℚ)

def invocation0Row14AddMask : Float32AddMaskReplay where
  add := invocation0Row14Add
  mask := invocation0Row14Mask

theorem invocation0Row14AddMask_is_accepted : invocation0Row14AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row14AddMask, invocation0Row14Add, invocation0Row14Mask,
    boolRat, invocation0Row14Activation, invocation0Row14Error, invocation0Row14Sum, invocation0Row14Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row15Activation := 3188247833
finite_float32_word invocation0Row15Error := 864025842
finite_float32_word invocation0Row15Sum := 3188247829
finite_float32_word invocation0Row15Center := 3188247829
def invocation0Row15Add : Float32AddReplay where
  left := invocation0Row15Activation
  right := invocation0Row15Error
  output := invocation0Row15Sum
  localError := ((391 : ℚ) / 140737488355328)

def invocation0Row15Mask : Float32MaskReplay where
  active := true
  input := invocation0Row15Sum
  output := invocation0Row15Center
  localError := (0 : ℚ)

def invocation0Row15AddMask : Float32AddMaskReplay where
  add := invocation0Row15Add
  mask := invocation0Row15Mask

theorem invocation0Row15AddMask_is_accepted : invocation0Row15AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row15AddMask, invocation0Row15Add, invocation0Row15Mask,
    boolRat, invocation0Row15Activation, invocation0Row15Error, invocation0Row15Sum, invocation0Row15Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row16Activation := 1052713832
finite_float32_word invocation0Row16Error := 2989493741
finite_float32_word invocation0Row16Sum := 1052713832
finite_float32_word invocation0Row16Center := 1052713832
def invocation0Row16Add : Float32AddReplay where
  left := invocation0Row16Activation
  right := invocation0Row16Error
  output := invocation0Row16Sum
  localError := ((11537901 : ℚ) / 1125899906842624)

def invocation0Row16Mask : Float32MaskReplay where
  active := true
  input := invocation0Row16Sum
  output := invocation0Row16Center
  localError := (0 : ℚ)

def invocation0Row16AddMask : Float32AddMaskReplay where
  add := invocation0Row16Add
  mask := invocation0Row16Mask

theorem invocation0Row16AddMask_is_accepted : invocation0Row16AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row16AddMask, invocation0Row16Add, invocation0Row16Mask,
    boolRat, invocation0Row16Activation, invocation0Row16Error, invocation0Row16Sum, invocation0Row16Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row17Activation := 3190417485
finite_float32_word invocation0Row17Error := 847989448
finite_float32_word invocation0Row17Sum := 3190417484
finite_float32_word invocation0Row17Center := 3190417484
def invocation0Row17Add : Float32AddReplay where
  left := invocation0Row17Activation
  right := invocation0Row17Error
  output := invocation0Row17Sum
  localError := ((92505 : ℚ) / 70368744177664)

def invocation0Row17Mask : Float32MaskReplay where
  active := true
  input := invocation0Row17Sum
  output := invocation0Row17Center
  localError := (0 : ℚ)

def invocation0Row17AddMask : Float32AddMaskReplay where
  add := invocation0Row17Add
  mask := invocation0Row17Mask

theorem invocation0Row17AddMask_is_accepted : invocation0Row17AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row17AddMask, invocation0Row17Add, invocation0Row17Mask,
    boolRat, invocation0Row17Activation, invocation0Row17Error, invocation0Row17Sum, invocation0Row17Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row18Activation := 3196862643
finite_float32_word invocation0Row18Error := 853144465
finite_float32_word invocation0Row18Sum := 3196862642
finite_float32_word invocation0Row18Center := 3196862642
def invocation0Row18Add : Float32AddReplay where
  left := invocation0Row18Activation
  right := invocation0Row18Error
  output := invocation0Row18Sum
  localError := ((2493551 : ℚ) / 562949953421312)

def invocation0Row18Mask : Float32MaskReplay where
  active := true
  input := invocation0Row18Sum
  output := invocation0Row18Center
  localError := (0 : ℚ)

def invocation0Row18AddMask : Float32AddMaskReplay where
  add := invocation0Row18Add
  mask := invocation0Row18Mask

theorem invocation0Row18AddMask_is_accepted : invocation0Row18AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row18AddMask, invocation0Row18Add, invocation0Row18Mask,
    boolRat, invocation0Row18Activation, invocation0Row18Error, invocation0Row18Sum, invocation0Row18Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row19Activation := 3189200826
finite_float32_word invocation0Row19Error := 857562885
finite_float32_word invocation0Row19Sum := 3189200824
finite_float32_word invocation0Row19Center := 3189200824
def invocation0Row19Add : Float32AddReplay where
  left := invocation0Row19Activation
  right := invocation0Row19Error
  output := invocation0Row19Sum
  localError := ((1924869 : ℚ) / 281474976710656)

def invocation0Row19Mask : Float32MaskReplay where
  active := true
  input := invocation0Row19Sum
  output := invocation0Row19Center
  localError := (0 : ℚ)

def invocation0Row19AddMask : Float32AddMaskReplay where
  add := invocation0Row19Add
  mask := invocation0Row19Mask

theorem invocation0Row19AddMask_is_accepted : invocation0Row19AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row19AddMask, invocation0Row19Add, invocation0Row19Mask,
    boolRat, invocation0Row19Activation, invocation0Row19Error, invocation0Row19Sum, invocation0Row19Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row20Activation := 3197014527
finite_float32_word invocation0Row20Error := 853783306
finite_float32_word invocation0Row20Sum := 3197014526
finite_float32_word invocation0Row20Center := 3197014526
def invocation0Row20Add : Float32AddReplay where
  left := invocation0Row20Activation
  right := invocation0Row20Error
  output := invocation0Row20Sum
  localError := ((927355 : ℚ) / 281474976710656)

def invocation0Row20Mask : Float32MaskReplay where
  active := true
  input := invocation0Row20Sum
  output := invocation0Row20Center
  localError := (0 : ℚ)

def invocation0Row20AddMask : Float32AddMaskReplay where
  add := invocation0Row20Add
  mask := invocation0Row20Mask

theorem invocation0Row20AddMask_is_accepted : invocation0Row20AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row20AddMask, invocation0Row20Add, invocation0Row20Mask,
    boolRat, invocation0Row20Activation, invocation0Row20Error, invocation0Row20Sum, invocation0Row20Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row21Activation := 1036248552
finite_float32_word invocation0Row21Error := 3009207815
finite_float32_word invocation0Row21Sum := 1036248545
finite_float32_word invocation0Row21Center := 1036248545
def invocation0Row21Add : Float32AddReplay where
  left := invocation0Row21Activation
  right := invocation0Row21Error
  output := invocation0Row21Sum
  localError := ((205305 : ℚ) / 281474976710656)

def invocation0Row21Mask : Float32MaskReplay where
  active := true
  input := invocation0Row21Sum
  output := invocation0Row21Center
  localError := (0 : ℚ)

def invocation0Row21AddMask : Float32AddMaskReplay where
  add := invocation0Row21Add
  mask := invocation0Row21Mask

theorem invocation0Row21AddMask_is_accepted : invocation0Row21AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row21AddMask, invocation0Row21Add, invocation0Row21Mask,
    boolRat, invocation0Row21Activation, invocation0Row21Error, invocation0Row21Sum, invocation0Row21Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row22Activation := 3190009103
finite_float32_word invocation0Row22Error := 3004406637
finite_float32_word invocation0Row22Sum := 3190009105
finite_float32_word invocation0Row22Center := 3190009105
def invocation0Row22Add : Float32AddReplay where
  left := invocation0Row22Activation
  right := invocation0Row22Error
  output := invocation0Row22Sum
  localError := ((1284973 : ℚ) / 281474976710656)

def invocation0Row22Mask : Float32MaskReplay where
  active := true
  input := invocation0Row22Sum
  output := invocation0Row22Center
  localError := (0 : ℚ)

def invocation0Row22AddMask : Float32AddMaskReplay where
  add := invocation0Row22Add
  mask := invocation0Row22Mask

theorem invocation0Row22AddMask_is_accepted : invocation0Row22AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row22AddMask, invocation0Row22Add, invocation0Row22Mask,
    boolRat, invocation0Row22Activation, invocation0Row22Error, invocation0Row22Sum, invocation0Row22Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row23Activation := 1033909466
finite_float32_word invocation0Row23Error := 2979658719
finite_float32_word invocation0Row23Sum := 1033909465
finite_float32_word invocation0Row23Center := 1033909465
def invocation0Row23Add : Float32AddReplay where
  left := invocation0Row23Activation
  right := invocation0Row23Error
  output := invocation0Row23Sum
  localError := ((6685729 : ℚ) / 2251799813685248)

def invocation0Row23Mask : Float32MaskReplay where
  active := true
  input := invocation0Row23Sum
  output := invocation0Row23Center
  localError := (0 : ℚ)

def invocation0Row23AddMask : Float32AddMaskReplay where
  add := invocation0Row23Add
  mask := invocation0Row23Mask

theorem invocation0Row23AddMask_is_accepted : invocation0Row23AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row23AddMask, invocation0Row23Add, invocation0Row23Mask,
    boolRat, invocation0Row23Activation, invocation0Row23Error, invocation0Row23Sum, invocation0Row23Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row24Activation := 1054145617
finite_float32_word invocation0Row24Error := 3015755373
finite_float32_word invocation0Row24Sum := 1054145614
finite_float32_word invocation0Row24Center := 1054145614
def invocation0Row24Add : Float32AddReplay where
  left := invocation0Row24Activation
  right := invocation0Row24Error
  output := invocation0Row24Sum
  localError := ((50797 : ℚ) / 140737488355328)

def invocation0Row24Mask : Float32MaskReplay where
  active := true
  input := invocation0Row24Sum
  output := invocation0Row24Center
  localError := (0 : ℚ)

def invocation0Row24AddMask : Float32AddMaskReplay where
  add := invocation0Row24Add
  mask := invocation0Row24Mask

theorem invocation0Row24AddMask_is_accepted : invocation0Row24AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row24AddMask, invocation0Row24Add, invocation0Row24Mask,
    boolRat, invocation0Row24Activation, invocation0Row24Error, invocation0Row24Sum, invocation0Row24Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row25Activation := 3192732428
finite_float32_word invocation0Row25Error := 850235964
finite_float32_word invocation0Row25Sum := 3192732427
finite_float32_word invocation0Row25Center := 3192732427
def invocation0Row25Add : Float32AddReplay where
  left := invocation0Row25Activation
  right := invocation0Row25Error
  output := invocation0Row25Sum
  localError := ((746639 : ℚ) / 140737488355328)

def invocation0Row25Mask : Float32MaskReplay where
  active := true
  input := invocation0Row25Sum
  output := invocation0Row25Center
  localError := (0 : ℚ)

def invocation0Row25AddMask : Float32AddMaskReplay where
  add := invocation0Row25Add
  mask := invocation0Row25Mask

theorem invocation0Row25AddMask_is_accepted : invocation0Row25AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row25AddMask, invocation0Row25Add, invocation0Row25Mask,
    boolRat, invocation0Row25Activation, invocation0Row25Error, invocation0Row25Sum, invocation0Row25Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row26Activation := 3191098740
finite_float32_word invocation0Row26Error := 851290662
finite_float32_word invocation0Row26Sum := 3191098739
finite_float32_word invocation0Row26Center := 3191098739
def invocation0Row26Add : Float32AddReplay where
  left := invocation0Row26Activation
  right := invocation0Row26Error
  output := invocation0Row26Sum
  localError := ((2020627 : ℚ) / 281474976710656)

def invocation0Row26Mask : Float32MaskReplay where
  active := true
  input := invocation0Row26Sum
  output := invocation0Row26Center
  localError := (0 : ℚ)

def invocation0Row26AddMask : Float32AddMaskReplay where
  add := invocation0Row26Add
  mask := invocation0Row26Mask

theorem invocation0Row26AddMask_is_accepted : invocation0Row26AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row26AddMask, invocation0Row26Add, invocation0Row26Mask,
    boolRat, invocation0Row26Activation, invocation0Row26Error, invocation0Row26Sum, invocation0Row26Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row27Activation := 3184989746
finite_float32_word invocation0Row27Error := 3002426990
finite_float32_word invocation0Row27Sum := 3184989750
finite_float32_word invocation0Row27Center := 3184989750
def invocation0Row27Add : Float32AddReplay where
  left := invocation0Row27Activation
  right := invocation0Row27Error
  output := invocation0Row27Sum
  localError := ((347337 : ℚ) / 281474976710656)

def invocation0Row27Mask : Float32MaskReplay where
  active := true
  input := invocation0Row27Sum
  output := invocation0Row27Center
  localError := (0 : ℚ)

def invocation0Row27AddMask : Float32AddMaskReplay where
  add := invocation0Row27Add
  mask := invocation0Row27Mask

theorem invocation0Row27AddMask_is_accepted : invocation0Row27AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row27AddMask, invocation0Row27Add, invocation0Row27Mask,
    boolRat, invocation0Row27Activation, invocation0Row27Error, invocation0Row27Sum, invocation0Row27Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row28Activation := 1020669738
finite_float32_word invocation0Row28Error := 2998513197
finite_float32_word invocation0Row28Sum := 1020669726
finite_float32_word invocation0Row28Center := 1020669726
def invocation0Row28Add : Float32AddReplay where
  left := invocation0Row28Activation
  right := invocation0Row28Error
  output := invocation0Row28Sum
  localError := ((414163 : ℚ) / 562949953421312)

def invocation0Row28Mask : Float32MaskReplay where
  active := true
  input := invocation0Row28Sum
  output := invocation0Row28Center
  localError := (0 : ℚ)

def invocation0Row28AddMask : Float32AddMaskReplay where
  add := invocation0Row28Add
  mask := invocation0Row28Mask

theorem invocation0Row28AddMask_is_accepted : invocation0Row28AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row28AddMask, invocation0Row28Add, invocation0Row28Mask,
    boolRat, invocation0Row28Activation, invocation0Row28Error, invocation0Row28Sum, invocation0Row28Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row29Activation := 1054175455
finite_float32_word invocation0Row29Error := 3012510371
finite_float32_word invocation0Row29Sum := 1054175453
finite_float32_word invocation0Row29Center := 1054175453
def invocation0Row29Add : Float32AddReplay where
  left := invocation0Row29Activation
  right := invocation0Row29Error
  output := invocation0Row29Sum
  localError := ((1000099 : ℚ) / 140737488355328)

def invocation0Row29Mask : Float32MaskReplay where
  active := true
  input := invocation0Row29Sum
  output := invocation0Row29Center
  localError := (0 : ℚ)

def invocation0Row29AddMask : Float32AddMaskReplay where
  add := invocation0Row29Add
  mask := invocation0Row29Mask

theorem invocation0Row29AddMask_is_accepted : invocation0Row29AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row29AddMask, invocation0Row29Add, invocation0Row29Mask,
    boolRat, invocation0Row29Activation, invocation0Row29Error, invocation0Row29Sum, invocation0Row29Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row30Activation := 3195499867
finite_float32_word invocation0Row30Error := 3002952195
finite_float32_word invocation0Row30Sum := 3195499869
finite_float32_word invocation0Row30Center := 3195499869
def invocation0Row30Add : Float32AddReplay where
  left := invocation0Row30Activation
  right := invocation0Row30Error
  output := invocation0Row30Sum
  localError := ((169469 : ℚ) / 562949953421312)

def invocation0Row30Mask : Float32MaskReplay where
  active := true
  input := invocation0Row30Sum
  output := invocation0Row30Center
  localError := (0 : ℚ)

def invocation0Row30AddMask : Float32AddMaskReplay where
  add := invocation0Row30Add
  mask := invocation0Row30Mask

theorem invocation0Row30AddMask_is_accepted : invocation0Row30AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row30AddMask, invocation0Row30Add, invocation0Row30Mask,
    boolRat, invocation0Row30Activation, invocation0Row30Error, invocation0Row30Sum, invocation0Row30Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row31Activation := 3181081876
finite_float32_word invocation0Row31Error := 3011284066
finite_float32_word invocation0Row31Sum := 3181081884
finite_float32_word invocation0Row31Center := 3181081884
def invocation0Row31Add : Float32AddReplay where
  left := invocation0Row31Activation
  right := invocation0Row31Error
  output := invocation0Row31Sum
  localError := ((113103 : ℚ) / 140737488355328)

def invocation0Row31Mask : Float32MaskReplay where
  active := true
  input := invocation0Row31Sum
  output := invocation0Row31Center
  localError := (0 : ℚ)

def invocation0Row31AddMask : Float32AddMaskReplay where
  add := invocation0Row31Add
  mask := invocation0Row31Mask

theorem invocation0Row31AddMask_is_accepted : invocation0Row31AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row31AddMask, invocation0Row31Add, invocation0Row31Mask,
    boolRat, invocation0Row31Activation, invocation0Row31Error, invocation0Row31Sum, invocation0Row31Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row32Activation := 3179689920
finite_float32_word invocation0Row32Error := 3007997858
finite_float32_word invocation0Row32Sum := 3179689926
finite_float32_word invocation0Row32Center := 3179689926
def invocation0Row32Add : Float32AddReplay where
  left := invocation0Row32Activation
  right := invocation0Row32Error
  output := invocation0Row32Sum
  localError := ((340945 : ℚ) / 140737488355328)

def invocation0Row32Mask : Float32MaskReplay where
  active := true
  input := invocation0Row32Sum
  output := invocation0Row32Center
  localError := (0 : ℚ)

def invocation0Row32AddMask : Float32AddMaskReplay where
  add := invocation0Row32Add
  mask := invocation0Row32Mask

theorem invocation0Row32AddMask_is_accepted : invocation0Row32AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row32AddMask, invocation0Row32Add, invocation0Row32Mask,
    boolRat, invocation0Row32Activation, invocation0Row32Error, invocation0Row32Sum, invocation0Row32Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row33Activation := 1007270741
finite_float32_word invocation0Row33Error := 3011620941
finite_float32_word invocation0Row33Sum := 1007270676
finite_float32_word invocation0Row33Center := 1007270676
def invocation0Row33Add : Float32AddReplay where
  left := invocation0Row33Activation
  right := invocation0Row33Error
  output := invocation0Row33Sum
  localError := ((20403 : ℚ) / 140737488355328)

def invocation0Row33Mask : Float32MaskReplay where
  active := true
  input := invocation0Row33Sum
  output := invocation0Row33Center
  localError := (0 : ℚ)

def invocation0Row33AddMask : Float32AddMaskReplay where
  add := invocation0Row33Add
  mask := invocation0Row33Mask

theorem invocation0Row33AddMask_is_accepted : invocation0Row33AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row33AddMask, invocation0Row33Add, invocation0Row33Mask,
    boolRat, invocation0Row33Activation, invocation0Row33Error, invocation0Row33Sum, invocation0Row33Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row34Activation := 1067483421
finite_float32_word invocation0Row34Error := 3013968875
finite_float32_word invocation0Row34Sum := 1067483420
finite_float32_word invocation0Row34Center := 1067483420
def invocation0Row34Add : Float32AddReplay where
  left := invocation0Row34Activation
  right := invocation0Row34Error
  output := invocation0Row34Sum
  localError := ((5930005 : ℚ) / 140737488355328)

def invocation0Row34Mask : Float32MaskReplay where
  active := true
  input := invocation0Row34Sum
  output := invocation0Row34Center
  localError := (0 : ℚ)

def invocation0Row34AddMask : Float32AddMaskReplay where
  add := invocation0Row34Add
  mask := invocation0Row34Mask

theorem invocation0Row34AddMask_is_accepted : invocation0Row34AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row34AddMask, invocation0Row34Add, invocation0Row34Mask,
    boolRat, invocation0Row34Activation, invocation0Row34Error, invocation0Row34Sum, invocation0Row34Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row35Activation := 3190879364
finite_float32_word invocation0Row35Error := 866027765
finite_float32_word invocation0Row35Sum := 3190879359
finite_float32_word invocation0Row35Center := 3190879359
def invocation0Row35Add : Float32AddReplay where
  left := invocation0Row35Activation
  right := invocation0Row35Error
  output := invocation0Row35Sum
  localError := ((96011 : ℚ) / 140737488355328)

def invocation0Row35Mask : Float32MaskReplay where
  active := true
  input := invocation0Row35Sum
  output := invocation0Row35Center
  localError := (0 : ℚ)

def invocation0Row35AddMask : Float32AddMaskReplay where
  add := invocation0Row35Add
  mask := invocation0Row35Mask

theorem invocation0Row35AddMask_is_accepted : invocation0Row35AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row35AddMask, invocation0Row35Add, invocation0Row35Mask,
    boolRat, invocation0Row35Activation, invocation0Row35Error, invocation0Row35Sum, invocation0Row35Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row36Activation := 1027433579
finite_float32_word invocation0Row36Error := 860538702
finite_float32_word invocation0Row36Sum := 1027433592
finite_float32_word invocation0Row36Center := 1027433592
def invocation0Row36Add : Float32AddReplay where
  left := invocation0Row36Activation
  right := invocation0Row36Error
  output := invocation0Row36Sum
  localError := ((171097 : ℚ) / 140737488355328)

def invocation0Row36Mask : Float32MaskReplay where
  active := true
  input := invocation0Row36Sum
  output := invocation0Row36Center
  localError := (0 : ℚ)

def invocation0Row36AddMask : Float32AddMaskReplay where
  add := invocation0Row36Add
  mask := invocation0Row36Mask

theorem invocation0Row36AddMask_is_accepted : invocation0Row36AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row36AddMask, invocation0Row36Add, invocation0Row36Mask,
    boolRat, invocation0Row36Activation, invocation0Row36Error, invocation0Row36Sum, invocation0Row36Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row37Activation := 3189224417
finite_float32_word invocation0Row37Error := 855720490
finite_float32_word invocation0Row37Sum := 3189224415
finite_float32_word invocation0Row37Center := 3189224415
def invocation0Row37Add : Float32AddReplay where
  left := invocation0Row37Activation
  right := invocation0Row37Error
  output := invocation0Row37Sum
  localError := ((41237 : ℚ) / 140737488355328)

def invocation0Row37Mask : Float32MaskReplay where
  active := true
  input := invocation0Row37Sum
  output := invocation0Row37Center
  localError := (0 : ℚ)

def invocation0Row37AddMask : Float32AddMaskReplay where
  add := invocation0Row37Add
  mask := invocation0Row37Mask

theorem invocation0Row37AddMask_is_accepted : invocation0Row37AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row37AddMask, invocation0Row37Add, invocation0Row37Mask,
    boolRat, invocation0Row37Activation, invocation0Row37Error, invocation0Row37Sum, invocation0Row37Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row38Activation := 1062511819
finite_float32_word invocation0Row38Error := 3009745024
finite_float32_word invocation0Row38Sum := 1062511818
finite_float32_word invocation0Row38Center := 1062511818
def invocation0Row38Add : Float32AddReplay where
  left := invocation0Row38Activation
  right := invocation0Row38Error
  output := invocation0Row38Sum
  localError := ((13791 : ℚ) / 2199023255552)

def invocation0Row38Mask : Float32MaskReplay where
  active := true
  input := invocation0Row38Sum
  output := invocation0Row38Center
  localError := (0 : ℚ)

def invocation0Row38AddMask : Float32AddMaskReplay where
  add := invocation0Row38Add
  mask := invocation0Row38Mask

theorem invocation0Row38AddMask_is_accepted : invocation0Row38AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row38AddMask, invocation0Row38Add, invocation0Row38Mask,
    boolRat, invocation0Row38Activation, invocation0Row38Error, invocation0Row38Sum, invocation0Row38Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row39Activation := 1050060047
finite_float32_word invocation0Row39Error := 855843320
finite_float32_word invocation0Row39Sum := 1050060048
finite_float32_word invocation0Row39Center := 1050060048
def invocation0Row39Add : Float32AddReplay where
  left := invocation0Row39Activation
  right := invocation0Row39Error
  output := invocation0Row39Sum
  localError := ((25663 : ℚ) / 35184372088832)

def invocation0Row39Mask : Float32MaskReplay where
  active := true
  input := invocation0Row39Sum
  output := invocation0Row39Center
  localError := (0 : ℚ)

def invocation0Row39AddMask : Float32AddMaskReplay where
  add := invocation0Row39Add
  mask := invocation0Row39Mask

theorem invocation0Row39AddMask_is_accepted : invocation0Row39AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row39AddMask, invocation0Row39Add, invocation0Row39Mask,
    boolRat, invocation0Row39Activation, invocation0Row39Error, invocation0Row39Sum, invocation0Row39Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row40Activation := 1023885132
finite_float32_word invocation0Row40Error := 853986491
finite_float32_word invocation0Row40Sum := 1023885139
finite_float32_word invocation0Row40Center := 1023885139
def invocation0Row40Add : Float32AddReplay where
  left := invocation0Row40Activation
  right := invocation0Row40Error
  output := invocation0Row40Sum
  localError := ((445627 : ℚ) / 562949953421312)

def invocation0Row40Mask : Float32MaskReplay where
  active := true
  input := invocation0Row40Sum
  output := invocation0Row40Center
  localError := (0 : ℚ)

def invocation0Row40AddMask : Float32AddMaskReplay where
  add := invocation0Row40Add
  mask := invocation0Row40Mask

theorem invocation0Row40AddMask_is_accepted : invocation0Row40AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row40AddMask, invocation0Row40Add, invocation0Row40Mask,
    boolRat, invocation0Row40Activation, invocation0Row40Error, invocation0Row40Sum, invocation0Row40Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row41Activation := 3194817998
finite_float32_word invocation0Row41Error := 855367206
finite_float32_word invocation0Row41Sum := 3194817996
finite_float32_word invocation0Row41Center := 3194817996
def invocation0Row41Add : Float32AddReplay where
  left := invocation0Row41Activation
  right := invocation0Row41Error
  output := invocation0Row41Sum
  localError := ((135405 : ℚ) / 281474976710656)

def invocation0Row41Mask : Float32MaskReplay where
  active := true
  input := invocation0Row41Sum
  output := invocation0Row41Center
  localError := (0 : ℚ)

def invocation0Row41AddMask : Float32AddMaskReplay where
  add := invocation0Row41Add
  mask := invocation0Row41Mask

theorem invocation0Row41AddMask_is_accepted : invocation0Row41AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row41AddMask, invocation0Row41Add, invocation0Row41Mask,
    boolRat, invocation0Row41Activation, invocation0Row41Error, invocation0Row41Sum, invocation0Row41Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row42Activation := 1049119014
finite_float32_word invocation0Row42Error := 849943959
finite_float32_word invocation0Row42Sum := 1049119015
finite_float32_word invocation0Row42Center := 1049119015
def invocation0Row42Add : Float32AddReplay where
  left := invocation0Row42Activation
  right := invocation0Row42Error
  output := invocation0Row42Sum
  localError := ((5694057 : ℚ) / 562949953421312)

def invocation0Row42Mask : Float32MaskReplay where
  active := true
  input := invocation0Row42Sum
  output := invocation0Row42Center
  localError := (0 : ℚ)

def invocation0Row42AddMask : Float32AddMaskReplay where
  add := invocation0Row42Add
  mask := invocation0Row42Mask

theorem invocation0Row42AddMask_is_accepted : invocation0Row42AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row42AddMask, invocation0Row42Add, invocation0Row42Mask,
    boolRat, invocation0Row42Activation, invocation0Row42Error, invocation0Row42Sum, invocation0Row42Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row43Activation := 1063599048
finite_float32_word invocation0Row43Error := 3013740825
finite_float32_word invocation0Row43Sum := 1063599047
finite_float32_word invocation0Row43Center := 1063599047
def invocation0Row43Add : Float32AddReplay where
  left := invocation0Row43Activation
  right := invocation0Row43Error
  output := invocation0Row43Sum
  localError := ((2230553 : ℚ) / 140737488355328)

def invocation0Row43Mask : Float32MaskReplay where
  active := true
  input := invocation0Row43Sum
  output := invocation0Row43Center
  localError := (0 : ℚ)

def invocation0Row43AddMask : Float32AddMaskReplay where
  add := invocation0Row43Add
  mask := invocation0Row43Mask

theorem invocation0Row43AddMask_is_accepted : invocation0Row43AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row43AddMask, invocation0Row43Add, invocation0Row43Mask,
    boolRat, invocation0Row43Activation, invocation0Row43Error, invocation0Row43Sum, invocation0Row43Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row44Activation := 1046412201
finite_float32_word invocation0Row44Error := 2997711555
finite_float32_word invocation0Row44Sum := 1046412200
finite_float32_word invocation0Row44Center := 1046412200
def invocation0Row44Add : Float32AddReplay where
  left := invocation0Row44Activation
  right := invocation0Row44Error
  output := invocation0Row44Sum
  localError := ((2978499 : ℚ) / 562949953421312)

def invocation0Row44Mask : Float32MaskReplay where
  active := true
  input := invocation0Row44Sum
  output := invocation0Row44Center
  localError := (0 : ℚ)

def invocation0Row44AddMask : Float32AddMaskReplay where
  add := invocation0Row44Add
  mask := invocation0Row44Mask

theorem invocation0Row44AddMask_is_accepted : invocation0Row44AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row44AddMask, invocation0Row44Add, invocation0Row44Mask,
    boolRat, invocation0Row44Activation, invocation0Row44Error, invocation0Row44Sum, invocation0Row44Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row45Activation := 3183473435
finite_float32_word invocation0Row45Error := 2989179391
finite_float32_word invocation0Row45Sum := 3183473436
finite_float32_word invocation0Row45Center := 3183473436
def invocation0Row45Add : Float32AddReplay where
  left := invocation0Row45Activation
  right := invocation0Row45Error
  output := invocation0Row45Sum
  localError := ((2834943 : ℚ) / 1125899906842624)

def invocation0Row45Mask : Float32MaskReplay where
  active := true
  input := invocation0Row45Sum
  output := invocation0Row45Center
  localError := (0 : ℚ)

def invocation0Row45AddMask : Float32AddMaskReplay where
  add := invocation0Row45Add
  mask := invocation0Row45Mask

theorem invocation0Row45AddMask_is_accepted : invocation0Row45AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row45AddMask, invocation0Row45Add, invocation0Row45Mask,
    boolRat, invocation0Row45Activation, invocation0Row45Error, invocation0Row45Sum, invocation0Row45Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row46Activation := 3175733020
finite_float32_word invocation0Row46Error := 863076804
finite_float32_word invocation0Row46Sum := 3175733005
finite_float32_word invocation0Row46Center := 3175733005
def invocation0Row46Add : Float32AddReplay where
  left := invocation0Row46Activation
  right := invocation0Row46Error
  output := invocation0Row46Sum
  localError := ((24689 : ℚ) / 70368744177664)

def invocation0Row46Mask : Float32MaskReplay where
  active := true
  input := invocation0Row46Sum
  output := invocation0Row46Center
  localError := (0 : ℚ)

def invocation0Row46AddMask : Float32AddMaskReplay where
  add := invocation0Row46Add
  mask := invocation0Row46Mask

theorem invocation0Row46AddMask_is_accepted : invocation0Row46AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row46AddMask, invocation0Row46Add, invocation0Row46Mask,
    boolRat, invocation0Row46Activation, invocation0Row46Error, invocation0Row46Sum, invocation0Row46Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row47Activation := 3182826897
finite_float32_word invocation0Row47Error := 2999730146
finite_float32_word invocation0Row47Sum := 3182826900
finite_float32_word invocation0Row47Center := 3182826900
def invocation0Row47Add : Float32AddReplay where
  left := invocation0Row47Activation
  right := invocation0Row47Error
  output := invocation0Row47Sum
  localError := ((401393 : ℚ) / 281474976710656)

def invocation0Row47Mask : Float32MaskReplay where
  active := true
  input := invocation0Row47Sum
  output := invocation0Row47Center
  localError := (0 : ℚ)

def invocation0Row47AddMask : Float32AddMaskReplay where
  add := invocation0Row47Add
  mask := invocation0Row47Mask

theorem invocation0Row47AddMask_is_accepted : invocation0Row47AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row47AddMask, invocation0Row47Add, invocation0Row47Mask,
    boolRat, invocation0Row47Activation, invocation0Row47Error, invocation0Row47Sum, invocation0Row47Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row48Activation := 1013692945
finite_float32_word invocation0Row48Error := 843622121
finite_float32_word invocation0Row48Sum := 1013692958
finite_float32_word invocation0Row48Center := 1013692958
def invocation0Row48Add : Float32AddReplay where
  left := invocation0Row48Activation
  right := invocation0Row48Error
  output := invocation0Row48Sum
  localError := ((481559 : ℚ) / 1125899906842624)

def invocation0Row48Mask : Float32MaskReplay where
  active := true
  input := invocation0Row48Sum
  output := invocation0Row48Center
  localError := (0 : ℚ)

def invocation0Row48AddMask : Float32AddMaskReplay where
  add := invocation0Row48Add
  mask := invocation0Row48Mask

theorem invocation0Row48AddMask_is_accepted : invocation0Row48AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row48AddMask, invocation0Row48Add, invocation0Row48Mask,
    boolRat, invocation0Row48Activation, invocation0Row48Error, invocation0Row48Sum, invocation0Row48Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row49Activation := 3181227624
finite_float32_word invocation0Row49Error := 853493967
finite_float32_word invocation0Row49Sum := 3181227621
finite_float32_word invocation0Row49Center := 3181227621
def invocation0Row49Add : Float32AddReplay where
  left := invocation0Row49Activation
  right := invocation0Row49Error
  output := invocation0Row49Sum
  localError := ((2050255 : ℚ) / 562949953421312)

def invocation0Row49Mask : Float32MaskReplay where
  active := true
  input := invocation0Row49Sum
  output := invocation0Row49Center
  localError := (0 : ℚ)

def invocation0Row49AddMask : Float32AddMaskReplay where
  add := invocation0Row49Add
  mask := invocation0Row49Mask

theorem invocation0Row49AddMask_is_accepted : invocation0Row49AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row49AddMask, invocation0Row49Add, invocation0Row49Mask,
    boolRat, invocation0Row49Activation, invocation0Row49Error, invocation0Row49Sum, invocation0Row49Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row50Activation := 1061894909
finite_float32_word invocation0Row50Error := 2986221222
finite_float32_word invocation0Row50Sum := 1061894909
finite_float32_word invocation0Row50Center := 1061894909
def invocation0Row50Add : Float32AddReplay where
  left := invocation0Row50Activation
  right := invocation0Row50Error
  output := invocation0Row50Sum
  localError := ((8326995 : ℚ) / 1125899906842624)

def invocation0Row50Mask : Float32MaskReplay where
  active := true
  input := invocation0Row50Sum
  output := invocation0Row50Center
  localError := (0 : ℚ)

def invocation0Row50AddMask : Float32AddMaskReplay where
  add := invocation0Row50Add
  mask := invocation0Row50Mask

theorem invocation0Row50AddMask_is_accepted : invocation0Row50AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row50AddMask, invocation0Row50Add, invocation0Row50Mask,
    boolRat, invocation0Row50Activation, invocation0Row50Error, invocation0Row50Sum, invocation0Row50Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row51Activation := 994148471
finite_float32_word invocation0Row51Error := 3004641058
finite_float32_word invocation0Row51Sum := 994148320
finite_float32_word invocation0Row51Center := 994148320
def invocation0Row51Add : Float32AddReplay where
  left := invocation0Row51Activation
  right := invocation0Row51Error
  output := invocation0Row51Sum
  localError := ((6033 : ℚ) / 140737488355328)

def invocation0Row51Mask : Float32MaskReplay where
  active := true
  input := invocation0Row51Sum
  output := invocation0Row51Center
  localError := (0 : ℚ)

def invocation0Row51AddMask : Float32AddMaskReplay where
  add := invocation0Row51Add
  mask := invocation0Row51Mask

theorem invocation0Row51AddMask_is_accepted : invocation0Row51AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row51AddMask, invocation0Row51Add, invocation0Row51Mask,
    boolRat, invocation0Row51Activation, invocation0Row51Error, invocation0Row51Sum, invocation0Row51Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row52Activation := 3188736635
finite_float32_word invocation0Row52Error := 2994375579
finite_float32_word invocation0Row52Sum := 3188736636
finite_float32_word invocation0Row52Center := 3188736636
def invocation0Row52Add : Float32AddReplay where
  left := invocation0Row52Activation
  right := invocation0Row52Error
  output := invocation0Row52Sum
  localError := ((357477 : ℚ) / 1125899906842624)

def invocation0Row52Mask : Float32MaskReplay where
  active := true
  input := invocation0Row52Sum
  output := invocation0Row52Center
  localError := (0 : ℚ)

def invocation0Row52AddMask : Float32AddMaskReplay where
  add := invocation0Row52Add
  mask := invocation0Row52Mask

theorem invocation0Row52AddMask_is_accepted : invocation0Row52AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row52AddMask, invocation0Row52Add, invocation0Row52Mask,
    boolRat, invocation0Row52Activation, invocation0Row52Error, invocation0Row52Sum, invocation0Row52Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row53Activation := 3194553997
finite_float32_word invocation0Row53Error := 855905809
finite_float32_word invocation0Row53Sum := 3194553995
finite_float32_word invocation0Row53Center := 3194553995
def invocation0Row53Add : Float32AddReplay where
  left := invocation0Row53Activation
  right := invocation0Row53Error
  output := invocation0Row53Sum
  localError := ((267793 : ℚ) / 281474976710656)

def invocation0Row53Mask : Float32MaskReplay where
  active := true
  input := invocation0Row53Sum
  output := invocation0Row53Center
  localError := (0 : ℚ)

def invocation0Row53AddMask : Float32AddMaskReplay where
  add := invocation0Row53Add
  mask := invocation0Row53Mask

theorem invocation0Row53AddMask_is_accepted : invocation0Row53AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row53AddMask, invocation0Row53Add, invocation0Row53Mask,
    boolRat, invocation0Row53Activation, invocation0Row53Error, invocation0Row53Sum, invocation0Row53Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row54Activation := 3190284845
finite_float32_word invocation0Row54Error := 865443021
finite_float32_word invocation0Row54Sum := 3190284840
finite_float32_word invocation0Row54Center := 3190284840
def invocation0Row54Add : Float32AddReplay where
  left := invocation0Row54Activation
  right := invocation0Row54Error
  output := invocation0Row54Sum
  localError := ((680755 : ℚ) / 140737488355328)

def invocation0Row54Mask : Float32MaskReplay where
  active := true
  input := invocation0Row54Sum
  output := invocation0Row54Center
  localError := (0 : ℚ)

def invocation0Row54AddMask : Float32AddMaskReplay where
  add := invocation0Row54Add
  mask := invocation0Row54Mask

theorem invocation0Row54AddMask_is_accepted : invocation0Row54AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row54AddMask, invocation0Row54Add, invocation0Row54Mask,
    boolRat, invocation0Row54Activation, invocation0Row54Error, invocation0Row54Sum, invocation0Row54Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row55Activation := 1053259285
finite_float32_word invocation0Row55Error := 3013934698
finite_float32_word invocation0Row55Sum := 1053259282
finite_float32_word invocation0Row55Center := 1053259282
def invocation0Row55Add : Float32AddReplay where
  left := invocation0Row55Activation
  right := invocation0Row55Error
  output := invocation0Row55Sum
  localError := ((884939 : ℚ) / 70368744177664)

def invocation0Row55Mask : Float32MaskReplay where
  active := true
  input := invocation0Row55Sum
  output := invocation0Row55Center
  localError := (0 : ℚ)

def invocation0Row55AddMask : Float32AddMaskReplay where
  add := invocation0Row55Add
  mask := invocation0Row55Mask

theorem invocation0Row55AddMask_is_accepted : invocation0Row55AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row55AddMask, invocation0Row55Add, invocation0Row55Mask,
    boolRat, invocation0Row55Activation, invocation0Row55Error, invocation0Row55Sum, invocation0Row55Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row56Activation := 3185899873
finite_float32_word invocation0Row56Error := 2981599292
finite_float32_word invocation0Row56Sum := 3185899874
finite_float32_word invocation0Row56Center := 3185899874
def invocation0Row56Add : Float32AddReplay where
  left := invocation0Row56Activation
  right := invocation0Row56Error
  output := invocation0Row56Sum
  localError := ((1186289 : ℚ) / 562949953421312)

def invocation0Row56Mask : Float32MaskReplay where
  active := true
  input := invocation0Row56Sum
  output := invocation0Row56Center
  localError := (0 : ℚ)

def invocation0Row56AddMask : Float32AddMaskReplay where
  add := invocation0Row56Add
  mask := invocation0Row56Mask

theorem invocation0Row56AddMask_is_accepted : invocation0Row56AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row56AddMask, invocation0Row56Add, invocation0Row56Mask,
    boolRat, invocation0Row56Activation, invocation0Row56Error, invocation0Row56Sum, invocation0Row56Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row57Activation := 3185764081
finite_float32_word invocation0Row57Error := 856712096
finite_float32_word invocation0Row57Sum := 3185764076
finite_float32_word invocation0Row57Center := 3185764076
def invocation0Row57Add : Float32AddReplay where
  left := invocation0Row57Activation
  right := invocation0Row57Error
  output := invocation0Row57Sum
  localError := ((31971 : ℚ) / 8796093022208)

def invocation0Row57Mask : Float32MaskReplay where
  active := true
  input := invocation0Row57Sum
  output := invocation0Row57Center
  localError := (0 : ℚ)

def invocation0Row57AddMask : Float32AddMaskReplay where
  add := invocation0Row57Add
  mask := invocation0Row57Mask

theorem invocation0Row57AddMask_is_accepted : invocation0Row57AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row57AddMask, invocation0Row57Add, invocation0Row57Mask,
    boolRat, invocation0Row57Activation, invocation0Row57Error, invocation0Row57Sum, invocation0Row57Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row58Activation := 3193001581
finite_float32_word invocation0Row58Error := 2988656566
finite_float32_word invocation0Row58Sum := 3193001582
finite_float32_word invocation0Row58Center := 3193001582
def invocation0Row58Add : Float32AddReplay where
  left := invocation0Row58Activation
  right := invocation0Row58Error
  output := invocation0Row58Sum
  localError := ((3038245 : ℚ) / 562949953421312)

def invocation0Row58Mask : Float32MaskReplay where
  active := true
  input := invocation0Row58Sum
  output := invocation0Row58Center
  localError := (0 : ℚ)

def invocation0Row58AddMask : Float32AddMaskReplay where
  add := invocation0Row58Add
  mask := invocation0Row58Mask

theorem invocation0Row58AddMask_is_accepted : invocation0Row58AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row58AddMask, invocation0Row58Add, invocation0Row58Mask,
    boolRat, invocation0Row58Activation, invocation0Row58Error, invocation0Row58Sum, invocation0Row58Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row59Activation := 1036649703
finite_float32_word invocation0Row59Error := 858843315
finite_float32_word invocation0Row59Sum := 1036649709
finite_float32_word invocation0Row59Center := 1036649709
def invocation0Row59Add : Float32AddReplay where
  left := invocation0Row59Activation
  right := invocation0Row59Error
  output := invocation0Row59Sum
  localError := ((989005 : ℚ) / 281474976710656)

def invocation0Row59Mask : Float32MaskReplay where
  active := true
  input := invocation0Row59Sum
  output := invocation0Row59Center
  localError := (0 : ℚ)

def invocation0Row59AddMask : Float32AddMaskReplay where
  add := invocation0Row59Add
  mask := invocation0Row59Mask

theorem invocation0Row59AddMask_is_accepted : invocation0Row59AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row59AddMask, invocation0Row59Add, invocation0Row59Mask,
    boolRat, invocation0Row59Activation, invocation0Row59Error, invocation0Row59Sum, invocation0Row59Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row60Activation := 3196767920
finite_float32_word invocation0Row60Error := 839717943
finite_float32_word invocation0Row60Sum := 3196767920
finite_float32_word invocation0Row60Center := 3196767920
def invocation0Row60Add : Float32AddReplay where
  left := invocation0Row60Activation
  right := invocation0Row60Error
  output := invocation0Row60Sum
  localError := ((9245751 : ℚ) / 1125899906842624)

def invocation0Row60Mask : Float32MaskReplay where
  active := true
  input := invocation0Row60Sum
  output := invocation0Row60Center
  localError := (0 : ℚ)

def invocation0Row60AddMask : Float32AddMaskReplay where
  add := invocation0Row60Add
  mask := invocation0Row60Mask

theorem invocation0Row60AddMask_is_accepted : invocation0Row60AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row60AddMask, invocation0Row60Add, invocation0Row60Mask,
    boolRat, invocation0Row60Activation, invocation0Row60Error, invocation0Row60Sum, invocation0Row60Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row61Activation := 1058304206
finite_float32_word invocation0Row61Error := 846358496
finite_float32_word invocation0Row61Sum := 1058304206
finite_float32_word invocation0Row61Center := 1058304206
def invocation0Row61Add : Float32AddReplay where
  left := invocation0Row61Activation
  right := invocation0Row61Error
  output := invocation0Row61Sum
  localError := ((496447 : ℚ) / 35184372088832)

def invocation0Row61Mask : Float32MaskReplay where
  active := true
  input := invocation0Row61Sum
  output := invocation0Row61Center
  localError := (0 : ℚ)

def invocation0Row61AddMask : Float32AddMaskReplay where
  add := invocation0Row61Add
  mask := invocation0Row61Mask

theorem invocation0Row61AddMask_is_accepted : invocation0Row61AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row61AddMask, invocation0Row61Add, invocation0Row61Mask,
    boolRat, invocation0Row61Activation, invocation0Row61Error, invocation0Row61Sum, invocation0Row61Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row62Activation := 1015707038
finite_float32_word invocation0Row62Error := 823026098
finite_float32_word invocation0Row62Sum := 1015707039
finite_float32_word invocation0Row62Center := 1015707039
def invocation0Row62Add : Float32AddReplay where
  left := invocation0Row62Activation
  right := invocation0Row62Error
  output := invocation0Row62Sum
  localError := ((471257 : ℚ) / 2251799813685248)

def invocation0Row62Mask : Float32MaskReplay where
  active := true
  input := invocation0Row62Sum
  output := invocation0Row62Center
  localError := (0 : ℚ)

def invocation0Row62AddMask : Float32AddMaskReplay where
  add := invocation0Row62Add
  mask := invocation0Row62Mask

theorem invocation0Row62AddMask_is_accepted : invocation0Row62AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row62AddMask, invocation0Row62Add, invocation0Row62Mask,
    boolRat, invocation0Row62Activation, invocation0Row62Error, invocation0Row62Sum, invocation0Row62Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

finite_float32_word invocation0Row63Activation := 1051566826
finite_float32_word invocation0Row63Error := 3016518872
finite_float32_word invocation0Row63Sum := 1051566823
finite_float32_word invocation0Row63Center := 1051566823
def invocation0Row63Add : Float32AddReplay where
  left := invocation0Row63Activation
  right := invocation0Row63Error
  output := invocation0Row63Sum
  localError := ((101787 : ℚ) / 17592186044416)

def invocation0Row63Mask : Float32MaskReplay where
  active := true
  input := invocation0Row63Sum
  output := invocation0Row63Center
  localError := (0 : ℚ)

def invocation0Row63AddMask : Float32AddMaskReplay where
  add := invocation0Row63Add
  mask := invocation0Row63Mask

theorem invocation0Row63AddMask_is_accepted : invocation0Row63AddMask.check = true := by
  norm_num [Float32AddMaskReplay.check, Float32AddReplay.check,
    Float32MaskReplay.check, invocation0Row63AddMask, invocation0Row63Add, invocation0Row63Mask,
    boolRat, invocation0Row63Activation, invocation0Row63Error, invocation0Row63Sum, invocation0Row63Center,
    FiniteFloat32Word.toRat, float32Exponent, float32Mantissa]

def hiddenReplay0 : Float32HiddenStageReplay 64 64 where
  affineSiLU := GeneratedAuthenticatedAffineSiLUReplaySite2Invocation0Fixture.replay0
  errorSite := ![invocation0Row0Error, invocation0Row1Error, invocation0Row2Error, invocation0Row3Error, invocation0Row4Error, invocation0Row5Error, invocation0Row6Error, invocation0Row7Error, invocation0Row8Error, invocation0Row9Error, invocation0Row10Error, invocation0Row11Error, invocation0Row12Error, invocation0Row13Error, invocation0Row14Error, invocation0Row15Error, invocation0Row16Error, invocation0Row17Error, invocation0Row18Error, invocation0Row19Error, invocation0Row20Error, invocation0Row21Error, invocation0Row22Error, invocation0Row23Error, invocation0Row24Error, invocation0Row25Error, invocation0Row26Error, invocation0Row27Error, invocation0Row28Error, invocation0Row29Error, invocation0Row30Error, invocation0Row31Error, invocation0Row32Error, invocation0Row33Error, invocation0Row34Error, invocation0Row35Error, invocation0Row36Error, invocation0Row37Error, invocation0Row38Error, invocation0Row39Error, invocation0Row40Error, invocation0Row41Error, invocation0Row42Error, invocation0Row43Error, invocation0Row44Error, invocation0Row45Error, invocation0Row46Error, invocation0Row47Error, invocation0Row48Error, invocation0Row49Error, invocation0Row50Error, invocation0Row51Error, invocation0Row52Error, invocation0Row53Error, invocation0Row54Error, invocation0Row55Error, invocation0Row56Error, invocation0Row57Error, invocation0Row58Error, invocation0Row59Error, invocation0Row60Error, invocation0Row61Error, invocation0Row62Error, invocation0Row63Error]
  addMask := ![invocation0Row0AddMask, invocation0Row1AddMask, invocation0Row2AddMask, invocation0Row3AddMask, invocation0Row4AddMask, invocation0Row5AddMask, invocation0Row6AddMask, invocation0Row7AddMask, invocation0Row8AddMask, invocation0Row9AddMask, invocation0Row10AddMask, invocation0Row11AddMask, invocation0Row12AddMask, invocation0Row13AddMask, invocation0Row14AddMask, invocation0Row15AddMask, invocation0Row16AddMask, invocation0Row17AddMask, invocation0Row18AddMask, invocation0Row19AddMask, invocation0Row20AddMask, invocation0Row21AddMask, invocation0Row22AddMask, invocation0Row23AddMask, invocation0Row24AddMask, invocation0Row25AddMask, invocation0Row26AddMask, invocation0Row27AddMask, invocation0Row28AddMask, invocation0Row29AddMask, invocation0Row30AddMask, invocation0Row31AddMask, invocation0Row32AddMask, invocation0Row33AddMask, invocation0Row34AddMask, invocation0Row35AddMask, invocation0Row36AddMask, invocation0Row37AddMask, invocation0Row38AddMask, invocation0Row39AddMask, invocation0Row40AddMask, invocation0Row41AddMask, invocation0Row42AddMask, invocation0Row43AddMask, invocation0Row44AddMask, invocation0Row45AddMask, invocation0Row46AddMask, invocation0Row47AddMask, invocation0Row48AddMask, invocation0Row49AddMask, invocation0Row50AddMask, invocation0Row51AddMask, invocation0Row52AddMask, invocation0Row53AddMask, invocation0Row54AddMask, invocation0Row55AddMask, invocation0Row56AddMask, invocation0Row57AddMask, invocation0Row58AddMask, invocation0Row59AddMask, invocation0Row60AddMask, invocation0Row61AddMask, invocation0Row62AddMask, invocation0Row63AddMask]

theorem hiddenReplay0_is_accepted : hiddenReplay0.check = true := by
  apply (Float32HiddenStageReplay.check_eq_true_iff hiddenReplay0).mpr
  refine ⟨(Float32AffineSiLUReplay.check_eq_true_iff
      GeneratedAuthenticatedAffineSiLUReplaySite2Invocation0Fixture.replay0).mp
      GeneratedAuthenticatedAffineSiLUReplaySite2Invocation0Fixture.replay0_is_accepted, ?_⟩
  intro row
  fin_cases row
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row0AddMask).mp
        invocation0Row0AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row1AddMask).mp
        invocation0Row1AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row2AddMask).mp
        invocation0Row2AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row3AddMask).mp
        invocation0Row3AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row4AddMask).mp
        invocation0Row4AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row5AddMask).mp
        invocation0Row5AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row6AddMask).mp
        invocation0Row6AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row7AddMask).mp
        invocation0Row7AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row8AddMask).mp
        invocation0Row8AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row9AddMask).mp
        invocation0Row9AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row10AddMask).mp
        invocation0Row10AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row11AddMask).mp
        invocation0Row11AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row12AddMask).mp
        invocation0Row12AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row13AddMask).mp
        invocation0Row13AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row14AddMask).mp
        invocation0Row14AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row15AddMask).mp
        invocation0Row15AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row16AddMask).mp
        invocation0Row16AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row17AddMask).mp
        invocation0Row17AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row18AddMask).mp
        invocation0Row18AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row19AddMask).mp
        invocation0Row19AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row20AddMask).mp
        invocation0Row20AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row21AddMask).mp
        invocation0Row21AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row22AddMask).mp
        invocation0Row22AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row23AddMask).mp
        invocation0Row23AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row24AddMask).mp
        invocation0Row24AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row25AddMask).mp
        invocation0Row25AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row26AddMask).mp
        invocation0Row26AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row27AddMask).mp
        invocation0Row27AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row28AddMask).mp
        invocation0Row28AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row29AddMask).mp
        invocation0Row29AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row30AddMask).mp
        invocation0Row30AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row31AddMask).mp
        invocation0Row31AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row32AddMask).mp
        invocation0Row32AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row33AddMask).mp
        invocation0Row33AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row34AddMask).mp
        invocation0Row34AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row35AddMask).mp
        invocation0Row35AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row36AddMask).mp
        invocation0Row36AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row37AddMask).mp
        invocation0Row37AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row38AddMask).mp
        invocation0Row38AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row39AddMask).mp
        invocation0Row39AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row40AddMask).mp
        invocation0Row40AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row41AddMask).mp
        invocation0Row41AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row42AddMask).mp
        invocation0Row42AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row43AddMask).mp
        invocation0Row43AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row44AddMask).mp
        invocation0Row44AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row45AddMask).mp
        invocation0Row45AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row46AddMask).mp
        invocation0Row46AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row47AddMask).mp
        invocation0Row47AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row48AddMask).mp
        invocation0Row48AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row49AddMask).mp
        invocation0Row49AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row50AddMask).mp
        invocation0Row50AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row51AddMask).mp
        invocation0Row51AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row52AddMask).mp
        invocation0Row52AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row53AddMask).mp
        invocation0Row53AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row54AddMask).mp
        invocation0Row54AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row55AddMask).mp
        invocation0Row55AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row56AddMask).mp
        invocation0Row56AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row57AddMask).mp
        invocation0Row57AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row58AddMask).mp
        invocation0Row58AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row59AddMask).mp
        invocation0Row59AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row60AddMask).mp
        invocation0Row60AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row61AddMask).mp
        invocation0Row61AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row62AddMask).mp
        invocation0Row62AddMask_is_accepted, rfl, rfl⟩
  · exact ⟨(Float32AddMaskReplay.check_eq_true_iff invocation0Row63AddMask).mp
        invocation0Row63AddMask_is_accepted, rfl, rfl⟩

def certificateBatch : Float32HiddenStageReplayBatch 64 64 where
  expectedCount := 1
  entries := [hiddenReplay0]

theorem certificateBatch_is_accepted : certificateBatch.check = true := by
  simp [Float32HiddenStageReplayBatch.check, certificateBatch,
    hiddenReplay0_is_accepted]

theorem certificateBatch_total_error_is_bounded :
    certificateBatch.totalObservedError ≤
      certificateBatch.totalCertifiedError :=
  certificateBatch.totalObservedError_le certificateBatch_is_accepted

#print axioms certificateBatch_is_accepted
#print axioms certificateBatch_total_error_is_bounded

end
end GeneratedAuthenticatedHiddenStageReplaySite2Invocation0Fixture
end Mettapedia.MachineLearning.NeuralNetworks.CreditTransport
