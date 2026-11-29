import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllUniverseMapPrograms
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts

/-!
# Finite evidence for native Vector All universe maps

Shared constructor data for independent replay of the forward and backward
programs. The source printer is untrusted; the UniverseMaps companion checks
these certificates against the original contexts, programs and types.
-/

set_option autoImplicit false
namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.Universes.CumulativeElimination.EvidenceMaps.Certificate
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Presentation Declaration RussellTarski
open NativeNaturalVectorFamilies

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head decoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head decoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_private_scoped_replay [
  e0 : X 0 := .nil,
  e2 : T 0 := .headType,
  e3 : X 1 := .snoc (e0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e2),
  e7 : T 1 := .var,
  e8 : T 2 := .headType,
  e9 : T 1 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd68df30b6526d2aba98) (e7) (e8),
  e10 : X 2 := .snoc (e3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_80d7abfcb57830595ef4) (e9),
  e13 : T 2 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e14 : X 3 := .snoc (e10) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e13),
  e21 : T 1 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e22 : T 1 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e21) (e8),
  e23 : T 0 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_24003e1ddc25825cf2b3) (e2) (e22),
  e24 : T 3 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e25 : T 3 := .var,
  e26 : T 3 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04aeab44f3773c0fe12b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f9d3007e7f9f1651c30) (e24) (e25),
  e27 : T 3 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91ed245f3db3b637097a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (e26) (e25),
  e28 : X 4 := .snoc (e14) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e27),
  e51 : T 2 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e52 : T 2 := .var,
  e53 : T 2 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_393305a5fb0280dd5557) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7772273e98bbeb426e5) (e51) (e52),
  e54 : T 2 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7afc61b162c474cee28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04aeab44f3773c0fe12b) (e53) (e52),
  e55 : T 3 := .headType,
  e56 : T 2 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e54) (e55),
  e57 : T 1 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e21) (e56),
  e63 : T 0 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e64 : T 2 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e65 : T 2 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7afc61b162c474cee28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cfee8d17bab5681647c9) (e52) (e64),
  e71 : T 1 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e72 : T 1 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51057c62b6697d24bc8b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7877835337389544bbc) (e71) (e7),
  e73 : T 1 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e74 : T 1 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_335242b771a931d18c5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_393305a5fb0280dd5557) (e72) (e73),
  e75 : T 0 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e2) (e74),
  e76 : T 2 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cbf15d421a0ecd2260a1) (e75),
  e77 : T 2 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_393305a5fb0280dd5557) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_919cc98a3d9e483f7cc8) (e76) (e52),
  e78 : T 2 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e12ca69c4e9e56abe06b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_049c3048619ed92ea60f) (e65) (e77),
  e82 : T 3 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e84 : T 4 := .var,
  e90 : T 5 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e91 : T 5 := .var,
  e92 : T 5 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_29a7d6b9bc23429813f3) (e90) (e91),
  e93 : T 5 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (e92) (e91),
  e98 : T 6 := .var,
  e99 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d52e112b90aae6363135) (e98) (e98),
  e100 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5b5fbd485bc823ecfe93) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2413e443eb8cbb0e0cf4) (e99) (e98),
  e105 : T 7 := .var,
  e108 : T 0 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63) (e21),
  e109 : T 7 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e108),
  e110 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (e109) (e105),
  e111 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_615e12f3b2dab587e485) (e105) (e110),
  e124 : T 4 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e125 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9980f8597757656a7bcd) (e124) (e84),
  e126 : T 4 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e108),
  e127 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (e126) (e84),
  e128 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (e125) (e127),
  e129 : T 3 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e27) (e128),
  e130 : T 2 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e52) (e129),
  e131 : T 1 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e21) (e130),
  e132 : T 0 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e2) (e131),
  e133 : T 7 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_533cc6ec801233d934bf) (e132),
  e134 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4cbe43a0a127e9394a51) (e133) (e105),
  e135 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c44731ad96e2746277d2) (e134) (e105),
  e136 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3531df46ccfd426e0cca) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3e55b1ff9532df185a5e) (e135) (e105),
  e137 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8e19a09c3d5fbe75654) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7fa212ebc80f7fe757a) (e136) (e105),
  e138 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02622304141c4f3f2ef4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_999033eaccee7d33ca37) (e111) (e137),
  e139 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e100) (e138),
  e140 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e93) (e139),
  e141 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e84) (e140),
  e142 : T 3 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e82) (e141),
  e144 : T 4 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e146 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea1e125d0ec89812d6af) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2413e443eb8cbb0e0cf4) (e99) (e98),
  e147 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e93) (e146),
  e148 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e144) (e147),
  e149 : T 3 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e142) (e148),
  e150 : T 2 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e78) (e149),
  e151 : T 1 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e57) (e150),
  e152 : T 0 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a2fc4648bff7ae2e521d) (e2) (e151),
  e153 : T 4 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e154 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d01e910fbfbb3830a99) (e153) (e84),
  e155 : T 6 := .headType,
  e156 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e93) (e155),
  e157 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e144) (e156),
  e172 : T 6 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e173 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7016e26b82e148b9a138) (e172) (e98),
  e174 : T 6 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e177 : T 7 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e178 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a0ab55d78e9a771cb801) (e177) (e105),
  e179 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (e178) (e105),
  e180 : T 8 := .headType,
  e181 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e179) (e180),
  e182 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e174) (e181),
  e184 : T 8 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e180),
  e185 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e181) (e184),
  e186 : T 6 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e182) (e185),
  e187 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e11e484bc56d77ac660e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa43449128fc9673bc03) (e173) (e186),
  e192 : T 7 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e194 : T 8 := .var,
  e200 : T 9 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e201 : T 9 := .var,
  e202 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9acdc2547d221cd0d3fb) (e200) (e201),
  e203 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (e202) (e201),
  e204 : T 10 := .headType,
  e205 : T 11 := .headType,
  e206 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e204) (e205),
  e207 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e203) (e206),
  e208 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e194) (e207),
  e209 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e192) (e208),
  e211 : T 8 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e212 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e203) (e204),
  e213 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5fcd81028f8a0038e5e4) (e211) (e212),
  e214 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b237fdc24d2997bfa210) (e209) (e213),
  e215 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1a28e9d42d7f3e26777) (e155) (e214),
  e216 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d44a3b8e82eed410af2f),
  e217 : C 6 := .trans (e216) (e216),
  e220 : S 6 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d146da0d1a9ab720cb6e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_07a1d7b4a030d2d416f2)
]

private def e224 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_adc23c960d3d27a6390e e220

declare_private_scoped_replay [
  e225 : C 6 := .single (e224),
  e227 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af3d43a7e754f8874e67),
  e228 : C 6 := .trans (e225) (e227),
  e229 : C 6 := .trans (e217) (e228),
  e230 : C 6 := .trans (e227) (e227),
  e231 : C 6 := .trans (e229) (e230),
  e232 : S 6 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7055a000b335b678e2ab) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c29849df4a7f3412755d),
  e233 : S 6 := .congPiDom (e232) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_92df12845a93a3adda6b),
  e234 : C 6 := .single (e233),
  e236 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3806b9509ccb0f03f985),
  e237 : C 6 := .trans (e234) (e236),
  e238 : C 6 := .trans (e231) (e237),
  e239 : C 6 := .trans (e236) (e236),
  e240 : C 6 := .trans (e239) (e236),
  e245 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3d14aa0ee1750cdf2678) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05b075e7750afd998d8f)
]

private def e249 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a7335c181b4aa3d37d98 e245

private def e252 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e249

private def e255 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3382cf61fdc62327638b e252

declare_private_scoped_replay [
  e256 : C 6 := .single (e255),
  e258 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4b301fee20d48430e4e1),
  e259 : C 6 := .trans (e256) (e258),
  e260 : C 6 := .trans (e239) (e259),
  e261 : C 6 := .trans (e260) (e258),
  e263 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b6263f8b29eb9d152bde),
  e264 : S 10 := .congPiDom (e263) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2e3450cdd2fc60e5bba)
]

private def e267 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e264

private def e269 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3382cf61fdc62327638b e267

declare_private_scoped_replay [
  e270 : C 6 := .single (e269),
  e272 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65a3bf5f661897ba5d39),
  e273 : C 6 := .trans (e270) (e272),
  e274 : C 6 := .trans (e261) (e273),
  e275 : C 6 := .trans (e272) (e272),
  e276 : C 6 := .trans (e272) (e275),
  e280 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8c8fc618452e2baa732) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c1bdd3d0533bd5ac753)
]

private def e283 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ebfe12387dcda81662da e280

private def e286 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e283

private def e288 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3382cf61fdc62327638b e286

declare_private_scoped_replay [
  e289 : C 6 := .single (e288),
  e291 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c8284247228ed8cc579),
  e292 : C 6 := .trans (e289) (e291),
  e293 : C 6 := .trans (e276) (e292),
  e294 : C 6 := .trans (e291) (e291),
  e295 : C 6 := .trans (e294) (e291),
  e296 : C 6 := .trans (e295) (e291),
  e297 : C 6 := .trans (e296) (e291),
  e298 : C 6 := .trans (e293) (e297),
  e300 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_43b596ae32b4a7f59f6a),
  e301 : S 10 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e300)
]

private def e304 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e301

private def e306 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3382cf61fdc62327638b e304

declare_private_scoped_replay [
  e307 : C 6 := .single (e306),
  e309 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c1e84873387dfd463aa7),
  e310 : C 6 := .trans (e307) (e309),
  e311 : C 6 := .trans (e298) (e310),
  e312 : C 6 := .trans (e274) (e311),
  e313 : C 6 := .trans (e240) (e312),
  e314 : C 6 := .trans (e236) (e313),
  e315 : C 6 := .trans (e236) (e314),
  e316 : C 6 := .trans (e309) (e309),
  e317 : C 6 := .trans (e316) (e309),
  e321 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3d14aa0ee1750cdf2678) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2c3a73b45b381f28af93),
  e322 : S 10 := .congAppFun (e321) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b6263f8b29eb9d152bde)
]

private def e326 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e322

declare_private_scoped_replay [
  e327 : C 6 := .single (e326),
  e329 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_15a34ea6fc1bef5d0eec),
  e330 : C 6 := .trans (e327) (e329),
  e331 : C 6 := .trans (e316) (e330),
  e332 : C 6 := .trans (e331) (e329)
]

private def e336 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e263

declare_private_scoped_replay [
  e337 : C 6 := .single (e336),
  e339 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f5238981d0f24cf2f79e),
  e340 : C 6 := .trans (e337) (e339),
  e341 : C 6 := .trans (e332) (e340),
  e342 : C 6 := .trans (e317) (e341),
  e343 : C 6 := .trans (e309) (e342),
  e344 : C 6 := .trans (e315) (e343),
  e345 : C 6 := .trans (e238) (e344),
  e346 : S 6 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e347 : S 6 := .congPiDom (e346) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2b57fae7b4fab92b5ea7),
  e348 : C 6 := .single (e347),
  e349 : C 6 := .trans (e339) (e339),
  e350 : C 6 := .trans (e349) (e339),
  e351 : S 10 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e352 : S 10 := .congPiDom (e351) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc)
]

private def e355 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e352

private def e358 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_361817bcae3b88092420 e355

declare_private_scoped_replay [
  e359 : C 6 := .single (e358),
  e360 : S 11 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e361 : S 10 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e360)
]

private def e364 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e361

private def e366 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_361817bcae3b88092420 e364

declare_private_scoped_replay [
  e367 : C 6 := .single (e366),
  e368 : C 6 := .trans (e359) (e367),
  e369 : C 6 := .trans (e350) (e368),
  e370 : C 6 := .trans (e339) (e369),
  e371 : C 6 := .trans (e339) (e370)
]

private def e375 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e351

declare_private_scoped_replay [
  e376 : C 6 := .single (e375),
  e377 : C 6 := .trans (e350) (e376),
  e378 : C 6 := .trans (e339) (e377),
  e379 : C 6 := .trans (e371) (e378),
  e380 : C 6 := .trans (e348) (e379),
  e381 : C 6 := .trans (e350) (e349),
  e382 : C 6 := .trans (e339) (e381),
  e383 : C 6 := .trans (e339) (e382),
  e384 : C 6 := .trans (e350) (e339),
  e385 : C 6 := .trans (e339) (e384),
  e386 : C 6 := .trans (e383) (e385),
  e387 : C 6 := .trans (e339) (e386),
  e388 : C 6 := .symm (e387),
  e389 : C 6 := .trans (e380) (e388),
  e390 : C 6 := .trans (e345) (e389),
  e391 : T 6 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d44a3b8e82eed410af2f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (e187) (e215) (e390),
  e392 : T 6 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e393 : T 6 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e174) (e392) (e392),
  e394 : T 6 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e393),
  e395 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3e4f6621568ccac500dc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2b57fae7b4fab92b5ea7) (e391) (e394),
  e397 : T 8 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e398 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_080b3e8054ab88f6d427) (e397) (e194),
  e399 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (e398) (e194),
  e400 : T 9 := .headType,
  e401 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e400) (e204),
  e402 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e399) (e401),
  e403 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e105) (e402),
  e404 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e174) (e403),
  e409 : T 10 := .var,
  e410 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_43d55c8961861bb41778) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8e4b831c3ede895f4ee) (e409) (e409),
  e411 : T 11 := .var,
  e412 : T 10 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e410) (e411),
  e413 : T 10 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e412),
  e414 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e401) (e413),
  e415 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e402) (e414),
  e416 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e403) (e415),
  e417 : T 6 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (e404) (e416),
  e418 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_75331d7791745b76e4ef) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ae4f42e3a7f47cd6d362) (e395) (e417),
  e419 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ac9d2a7e8083e27f05a) (e418) (e98),
  e420 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea1e125d0ec89812d6af) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7055a000b335b678e2ab) (e419) (e98),
  e432 : T 7 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e433 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_70a0e32f9bc0f7f9f28a) (e432) (e105),
  e434 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e399) (e400),
  e435 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e192) (e434),
  e436 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e434) (e400),
  e437 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e435) (e436),
  e438 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ab2751b537a63f167fc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6063f25f00d066965c89) (e433) (e437),
  e439 : T 7 := .headType,
  e443 : T 10 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e444 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_569df5ffff6700b41c37) (e443) (e409),
  e445 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (e444) (e409),
  e446 : T 12 := .headType,
  e447 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e205) (e446),
  e448 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e445) (e447),
  e449 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e201) (e448),
  e450 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e211) (e449),
  e451 : T 9 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e452 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e445) (e205),
  e453 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e451) (e452),
  e454 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e450) (e453),
  e455 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e439) (e454),
  e456 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b4750ea4865a31225d0),
  e457 : C 7 := .trans (e456) (e456),
  e460 : S 7 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ece69904957a5d4316be) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ce2edb4b4eedb8ccc70),
  e462 : S 7 := .congAppFun (e460) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7515690901ac6dd75192),
  e464 : S 7 := .congPiDom (e462) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af91dd5423c979e5e948),
  e465 : C 7 := .single (e464),
  e467 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46c1197778352b025fb6),
  e468 : C 7 := .trans (e465) (e467),
  e469 : C 7 := .trans (e457) (e468),
  e470 : C 7 := .trans (e467) (e467),
  e471 : C 7 := .trans (e469) (e470),
  e472 : S 7 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8d9cb5ddbad2ec36aaf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7515690901ac6dd75192),
  e473 : S 7 := .congPiDom (e472) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af91dd5423c979e5e948),
  e474 : C 7 := .single (e473),
  e476 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f3ecb8dd3a6d7f4a52f1),
  e477 : C 7 := .trans (e474) (e476),
  e478 : C 7 := .trans (e471) (e477),
  e479 : C 7 := .trans (e476) (e476),
  e480 : C 7 := .trans (e479) (e476),
  e485 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65561d1b7fcbb3a625a4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45d62506e29fc638d0e0),
  e487 : S 11 := .congAppFun (e485) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f),
  e489 : S 11 := .congPiDom (e487) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0219665f1ada5b434855)
]

private def e492 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e489

private def e495 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2171bf0c7a445be451f7 e492

declare_private_scoped_replay [
  e496 : C 7 := .single (e495),
  e498 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c5dd255581da9871e0ab),
  e499 : C 7 := .trans (e496) (e498),
  e500 : C 7 := .trans (e479) (e499),
  e501 : C 7 := .trans (e500) (e498),
  e503 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f),
  e504 : S 11 := .congPiDom (e503) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0219665f1ada5b434855)
]

private def e507 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e504

private def e509 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2171bf0c7a445be451f7 e507

declare_private_scoped_replay [
  e510 : C 7 := .single (e509),
  e512 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e148daa12264b8ed5547),
  e513 : C 7 := .trans (e510) (e512),
  e514 : C 7 := .trans (e501) (e513),
  e515 : C 7 := .trans (e512) (e512),
  e516 : C 7 := .trans (e512) (e515),
  e520 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_53c1d43eac36ac100e78) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_529046b42afab1ece74c),
  e522 : S 12 := .congAppFun (e520) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5ed7a14626a13a8e2d8f),
  e523 : S 11 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (e522)
]

private def e526 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e523

private def e528 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2171bf0c7a445be451f7 e526

declare_private_scoped_replay [
  e529 : C 7 := .single (e528),
  e531 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d72e89d17100e85fafad),
  e532 : C 7 := .trans (e529) (e531),
  e533 : C 7 := .trans (e516) (e532),
  e534 : C 7 := .trans (e531) (e531),
  e535 : C 7 := .trans (e534) (e531),
  e536 : C 7 := .trans (e535) (e531),
  e537 : C 7 := .trans (e536) (e531),
  e538 : C 7 := .trans (e533) (e537),
  e540 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5ed7a14626a13a8e2d8f),
  e541 : S 11 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (e540)
]

private def e544 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e541

private def e546 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2171bf0c7a445be451f7 e544

declare_private_scoped_replay [
  e547 : C 7 := .single (e546),
  e549 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05f5e907bf9a0fa52805),
  e550 : C 7 := .trans (e547) (e549),
  e551 : C 7 := .trans (e538) (e550),
  e552 : C 7 := .trans (e514) (e551),
  e553 : C 7 := .trans (e480) (e552),
  e554 : C 7 := .trans (e476) (e553),
  e555 : C 7 := .trans (e476) (e554),
  e556 : C 7 := .trans (e549) (e549),
  e557 : C 7 := .trans (e556) (e549),
  e561 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65561d1b7fcbb3a625a4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_abb7c7809fdccfdb450a),
  e562 : S 11 := .congAppFun (e561) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f)
]

private def e566 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e562

declare_private_scoped_replay [
  e567 : C 7 := .single (e566),
  e569 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39147cc1c5719fc04987),
  e570 : C 7 := .trans (e567) (e569),
  e571 : C 7 := .trans (e556) (e570),
  e572 : C 7 := .trans (e571) (e569)
]

private def e576 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e503

declare_private_scoped_replay [
  e577 : C 7 := .single (e576),
  e579 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_115260d418a1b325cf49),
  e580 : C 7 := .trans (e577) (e579),
  e581 : C 7 := .trans (e572) (e580),
  e582 : C 7 := .trans (e557) (e581),
  e583 : C 7 := .trans (e549) (e582),
  e584 : C 7 := .trans (e555) (e583),
  e585 : C 7 := .trans (e478) (e584),
  e586 : S 7 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e587 : S 7 := .congPiDom (e586) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e43db659e3238c828d2a),
  e588 : C 7 := .single (e587),
  e589 : C 7 := .trans (e579) (e579),
  e590 : C 7 := .trans (e589) (e579),
  e591 : S 11 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e592 : S 11 := .congPiDom (e591) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff)
]

private def e595 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e592

private def e598 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bc08b21e6986633f543 e595

declare_private_scoped_replay [
  e599 : C 7 := .single (e598),
  e600 : S 12 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e601 : S 11 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (e600)
]

private def e604 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e601

private def e606 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bc08b21e6986633f543 e604

declare_private_scoped_replay [
  e607 : C 7 := .single (e606),
  e608 : C 7 := .trans (e599) (e607),
  e609 : C 7 := .trans (e590) (e608),
  e610 : C 7 := .trans (e579) (e609),
  e611 : C 7 := .trans (e579) (e610)
]

private def e615 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e591

declare_private_scoped_replay [
  e616 : C 7 := .single (e615),
  e617 : C 7 := .trans (e590) (e616),
  e618 : C 7 := .trans (e579) (e617),
  e619 : C 7 := .trans (e611) (e618),
  e620 : C 7 := .trans (e588) (e619),
  e621 : C 7 := .trans (e590) (e589),
  e622 : C 7 := .trans (e579) (e621),
  e623 : C 7 := .trans (e579) (e622),
  e624 : C 7 := .trans (e590) (e579),
  e625 : C 7 := .trans (e579) (e624),
  e626 : C 7 := .trans (e623) (e625),
  e627 : C 7 := .trans (e579) (e626),
  e628 : C 7 := .symm (e627),
  e629 : C 7 := .trans (e620) (e628),
  e630 : C 7 := .trans (e585) (e629),
  e631 : T 7 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b4750ea4865a31225d0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e438) (e455) (e630),
  e632 : T 7 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e633 : T 7 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e192) (e632) (e632),
  e634 : T 7 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e633),
  e635 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0f4a08c893ea38d53fb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e43db659e3238c828d2a) (e631) (e634),
  e636 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e204) (e205),
  e637 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e203) (e636),
  e638 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e194) (e637),
  e639 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e192) (e638),
  e643 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8943244e8541c6bb939) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f0e9a76be79e0b80849) (e411) (e411),
  e644 : T 12 := .var,
  e645 : T 11 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e643) (e644),
  e646 : T 11 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e645),
  e647 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e636) (e646),
  e648 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e637) (e647),
  e649 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e638) (e648),
  e650 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (e639) (e649),
  e651 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3c0bc581b5c76103a008) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_25754ce3a95bf2ac1065) (e635) (e650),
  e652 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ac24a0a340e807ff46d1) (e651) (e105),
  e653 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61babc0a06ef8aba8578) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8d9cb5ddbad2ec36aaf) (e652) (e105),
  e654 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e420) (e653),
  e655 : T 6 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_740ec890a37b2842695e) (e654),
  e656 : T 5 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e156) (e655),
  e657 : T 4 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e157) (e656),
  e658 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_89527f5dfaa1127aa13d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76dc3e2382c3319235d6) (e154) (e657),
  e660 : T 4 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e661 : T 4 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e144) (e660) (e660),
  e662 : T 5 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e663 : T 5 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e664 : T 5 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e662) (e663) (e663),
  e665 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e661) (e664),
  e683 : T 8 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e684 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_137a942b1dc8259c04cb) (e683) (e194),
  e685 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e203) (e204),
  e686 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e211) (e685),
  e687 : T 10 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e204),
  e688 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e685) (e687),
  e689 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e686) (e688),
  e690 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_974c57d820d6c588f1a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bbb562d49f45bcf2e8b9) (e684) (e689),
  e694 : T 11 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e695 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2d3fa913461328c6fb13) (e694) (e411),
  e696 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (e695) (e411),
  e697 : T 13 := .headType,
  e698 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e446) (e697),
  e699 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e696) (e698),
  e700 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e409) (e699),
  e701 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e451) (e700),
  e702 : T 10 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e703 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e696) (e446),
  e704 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5fcd81028f8a0038e5e4) (e702) (e703),
  e705 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b237fdc24d2997bfa210) (e701) (e704),
  e706 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1a28e9d42d7f3e26777) (e180) (e705),
  e707 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3811d59455ab4b6a664f),
  e708 : C 8 := .trans (e707) (e707),
  e711 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eab04c13a8026d3e2949) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebb2efb119c00b5515c4),
  e713 : S 8 := .congAppFun (e711) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8d46f627f24dac493a4),
  e715 : S 8 := .congPiDom (e713) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5efbf5f92d564e74fe34),
  e716 : C 8 := .single (e715),
  e718 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a027f03d077bf20bb30e),
  e719 : C 8 := .trans (e716) (e718),
  e720 : C 8 := .trans (e708) (e719),
  e721 : C 8 := .trans (e718) (e718),
  e722 : C 8 := .trans (e720) (e721),
  e723 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8d46f627f24dac493a4),
  e724 : S 8 := .congPiDom (e723) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5efbf5f92d564e74fe34),
  e725 : C 8 := .single (e724),
  e727 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_badfc0b26b170a0d56ae),
  e728 : C 8 := .trans (e725) (e727),
  e729 : C 8 := .trans (e722) (e728),
  e730 : C 8 := .trans (e727) (e727),
  e731 : C 8 := .trans (e730) (e727),
  e735 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ba34911f0b27be04662c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a36b44bb92e10ccaf8b4),
  e737 : S 12 := .congAppFun (e735) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6),
  e739 : S 12 := .congPiDom (e737) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1d2d90f99e15f39d7eda)
]

private def e742 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e739

private def e745 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1d3c393857ea7bd4e9a6 e742

declare_private_scoped_replay [
  e746 : C 8 := .single (e745),
  e748 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38c156bd5fed3fc4babf),
  e749 : C 8 := .trans (e746) (e748),
  e750 : C 8 := .trans (e730) (e749),
  e751 : C 8 := .trans (e750) (e748),
  e753 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6),
  e754 : S 12 := .congPiDom (e753) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1d2d90f99e15f39d7eda)
]

private def e757 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e754

private def e759 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1d3c393857ea7bd4e9a6 e757

declare_private_scoped_replay [
  e760 : C 8 := .single (e759),
  e762 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e112e7bd3ad90198895b),
  e763 : C 8 := .trans (e760) (e762),
  e764 : C 8 := .trans (e751) (e763),
  e765 : C 8 := .trans (e762) (e762),
  e766 : C 8 := .trans (e762) (e765),
  e769 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78f21d22a17346004efe) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_da372274329b48c552e1),
  e771 : S 13 := .congAppFun (e769) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_adda655474ce61997111),
  e772 : S 12 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (e771)
]

private def e775 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e772

private def e777 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1d3c393857ea7bd4e9a6 e775

declare_private_scoped_replay [
  e778 : C 8 := .single (e777),
  e780 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_db21385fc356254d3a13),
  e781 : C 8 := .trans (e778) (e780),
  e782 : C 8 := .trans (e766) (e781),
  e783 : C 8 := .trans (e780) (e780),
  e784 : C 8 := .trans (e783) (e780),
  e785 : C 8 := .trans (e784) (e780),
  e786 : C 8 := .trans (e785) (e780),
  e787 : C 8 := .trans (e782) (e786),
  e789 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_adda655474ce61997111),
  e790 : S 12 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (e789)
]

private def e793 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e790

private def e795 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1d3c393857ea7bd4e9a6 e793

declare_private_scoped_replay [
  e796 : C 8 := .single (e795),
  e798 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b300e3860c9fbdda3c8e),
  e799 : C 8 := .trans (e796) (e798),
  e800 : C 8 := .trans (e787) (e799),
  e801 : C 8 := .trans (e764) (e800),
  e802 : C 8 := .trans (e731) (e801),
  e803 : C 8 := .trans (e727) (e802),
  e804 : C 8 := .trans (e727) (e803),
  e805 : C 8 := .trans (e798) (e798),
  e806 : C 8 := .trans (e805) (e798),
  e810 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ba34911f0b27be04662c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2f252033ccef6a6a834a),
  e811 : S 12 := .congAppFun (e810) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6)
]

private def e813 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edff14f0151f529d1961 e811

private def e815 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_78f38eb1ed2e548d6c7a e813

declare_private_scoped_replay [
  e816 : C 8 := .single (e815),
  e818 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a46c738020a84617629e),
  e819 : C 8 := .trans (e816) (e818),
  e820 : C 8 := .trans (e805) (e819),
  e821 : C 8 := .trans (e820) (e818)
]

private def e823 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edff14f0151f529d1961 e753

private def e825 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_78f38eb1ed2e548d6c7a e823

declare_private_scoped_replay [
  e826 : C 8 := .single (e825),
  e828 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_95e5c8d0c8bafa2da912),
  e829 : C 8 := .trans (e826) (e828),
  e830 : C 8 := .trans (e821) (e829),
  e831 : C 8 := .trans (e806) (e830),
  e832 : C 8 := .trans (e798) (e831),
  e833 : C 8 := .trans (e804) (e832),
  e834 : C 8 := .trans (e729) (e833),
  e835 : S 8 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e836 : S 8 := .congPiDom (e835) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be389dbc5eda1c6d5196),
  e837 : C 8 := .single (e836),
  e838 : C 8 := .trans (e828) (e828),
  e839 : C 8 := .trans (e838) (e828),
  e840 : S 12 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e841 : S 12 := .congPiDom (e840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec)
]

private def e844 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e841

private def e847 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a47d2cf173680ab89580 e844

declare_private_scoped_replay [
  e848 : C 8 := .single (e847),
  e849 : S 13 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e850 : S 12 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (e849)
]

private def e853 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e850

private def e855 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a47d2cf173680ab89580 e853

declare_private_scoped_replay [
  e856 : C 8 := .single (e855),
  e857 : C 8 := .trans (e848) (e856),
  e858 : C 8 := .trans (e839) (e857),
  e859 : C 8 := .trans (e828) (e858),
  e860 : C 8 := .trans (e828) (e859)
]

private def e862 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edff14f0151f529d1961 e840

private def e864 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_78f38eb1ed2e548d6c7a e862

declare_private_scoped_replay [
  e865 : C 8 := .single (e864),
  e866 : C 8 := .trans (e839) (e865),
  e867 : C 8 := .trans (e828) (e866),
  e868 : C 8 := .trans (e860) (e867),
  e869 : C 8 := .trans (e837) (e868),
  e870 : C 8 := .trans (e839) (e838),
  e871 : C 8 := .trans (e828) (e870),
  e872 : C 8 := .trans (e828) (e871),
  e873 : C 8 := .trans (e839) (e828),
  e874 : C 8 := .trans (e828) (e873),
  e875 : C 8 := .trans (e872) (e874),
  e876 : C 8 := .trans (e828) (e875),
  e877 : C 8 := .symm (e876),
  e878 : C 8 := .trans (e869) (e877),
  e879 : C 8 := .trans (e834) (e878),
  e880 : T 8 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3811d59455ab4b6a664f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (e690) (e706) (e879),
  e881 : T 8 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e882 : T 8 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e211) (e881) (e881),
  e883 : T 8 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e882),
  e884 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463cd5d893fe98804d67) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be389dbc5eda1c6d5196) (e880) (e883),
  e885 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e205) (e446),
  e886 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e445) (e885),
  e887 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e201) (e886),
  e888 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e211) (e887),
  e891 : T 12 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4ec2bf2a0236f1f4057c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cdafef158a2f0d8341a9) (e644) (e644),
  e892 : T 13 := .var,
  e893 : T 12 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e891) (e892),
  e894 : T 12 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e893),
  e895 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e885) (e894),
  e896 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e886) (e895),
  e897 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e887) (e896),
  e898 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (e888) (e897),
  e899 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2bee62be30b000b35585) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_88f3e18569e9aec00e82) (e884) (e898),
  e900 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b6a95e83b1cd167429c) (e899) (e194),
  e901 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d605eaa8fe553c607b85) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (e900) (e194),
  e913 : T 9 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e914 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_beffc38aedc9bfad4493) (e913) (e201),
  e915 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e445) (e205),
  e916 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e451) (e915),
  e917 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e915) (e205),
  e918 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e916) (e917),
  e919 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eaca7f50007f3218225c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7502c56985a83fa8f0a0) (e914) (e918),
  e923 : T 12 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e924 : T 12 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61fc3a8b3c78d09a4d74) (e923) (e644),
  e925 : T 12 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76bf2a76d66e1cc66026) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (e924) (e644),
  e926 : T 14 := .headType,
  e927 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e697) (e926),
  e928 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e925) (e927),
  e929 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e411) (e928),
  e930 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e702) (e929),
  e931 : T 11 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e932 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e925) (e697),
  e933 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e931) (e932),
  e934 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e930) (e933),
  e935 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e400) (e934),
  e936 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91feb772ae723aed1602),
  e937 : C 9 := .trans (e936) (e936),
  e940 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cd5320a4a07f9b6b73ff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9087af0e9d12aeec4897),
  e942 : S 9 := .congAppFun (e940) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fe27776f1e5088aaa4fe),
  e944 : S 9 := .congPiDom (e942) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b0216f0df638258381a),
  e945 : C 9 := .single (e944),
  e947 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e122afd029d5458876d),
  e948 : C 9 := .trans (e945) (e947),
  e949 : C 9 := .trans (e937) (e948),
  e950 : C 9 := .trans (e947) (e947),
  e951 : C 9 := .trans (e949) (e950),
  e952 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fe27776f1e5088aaa4fe),
  e953 : S 9 := .congPiDom (e952) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b0216f0df638258381a),
  e954 : C 9 := .single (e953),
  e956 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a51e23ba5e3dc8e1e8f9),
  e957 : C 9 := .trans (e954) (e956),
  e958 : C 9 := .trans (e951) (e957),
  e959 : C 9 := .trans (e956) (e956),
  e960 : C 9 := .trans (e959) (e956),
  e964 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7da9e387767e5c47303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1aa410e8bf1de9533c9),
  e966 : S 13 := .congAppFun (e964) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7),
  e968 : S 13 := .congPiDom (e966) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_380bf8b5132a1b1f5183)
]

private def e971 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e968

private def e974 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a16f94d973561fd35990 e971

declare_private_scoped_replay [
  e975 : C 9 := .single (e974),
  e977 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45cfb3eec7df8a2ece9b),
  e978 : C 9 := .trans (e975) (e977),
  e979 : C 9 := .trans (e959) (e978),
  e980 : C 9 := .trans (e979) (e977),
  e982 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7),
  e983 : S 13 := .congPiDom (e982) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_380bf8b5132a1b1f5183)
]

private def e986 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e983

private def e988 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a16f94d973561fd35990 e986

declare_private_scoped_replay [
  e989 : C 9 := .single (e988),
  e991 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8c4a60433148abab4214),
  e992 : C 9 := .trans (e989) (e991),
  e993 : C 9 := .trans (e980) (e992),
  e994 : C 9 := .trans (e991) (e991),
  e995 : C 9 := .trans (e991) (e994),
  e998 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_938297c0822b9302b9c4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_64fc559da80cee27871e),
  e1000 : S 14 := .congAppFun (e998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc0f619b93beb35ce0a4),
  e1001 : S 13 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052) (e1000)
]

private def e1004 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e1001

private def e1006 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a16f94d973561fd35990 e1004

declare_private_scoped_replay [
  e1007 : C 9 := .single (e1006),
  e1009 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02f375c59009f9905179),
  e1010 : C 9 := .trans (e1007) (e1009),
  e1011 : C 9 := .trans (e995) (e1010),
  e1012 : C 9 := .trans (e1009) (e1009),
  e1013 : C 9 := .trans (e1012) (e1009),
  e1014 : C 9 := .trans (e1013) (e1009),
  e1015 : C 9 := .trans (e1014) (e1009),
  e1016 : C 9 := .trans (e1011) (e1015),
  e1018 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc0f619b93beb35ce0a4),
  e1019 : S 13 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052) (e1018)
]

private def e1022 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e1019

private def e1024 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a16f94d973561fd35990 e1022

declare_private_scoped_replay [
  e1025 : C 9 := .single (e1024),
  e1027 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0f9ac45f7d314b18a73),
  e1028 : C 9 := .trans (e1025) (e1027),
  e1029 : C 9 := .trans (e1016) (e1028),
  e1030 : C 9 := .trans (e993) (e1029),
  e1031 : C 9 := .trans (e960) (e1030),
  e1032 : C 9 := .trans (e956) (e1031),
  e1033 : C 9 := .trans (e956) (e1032),
  e1034 : C 9 := .trans (e1027) (e1027),
  e1035 : C 9 := .trans (e1034) (e1027),
  e1039 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7da9e387767e5c47303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d70922f920fc16383e18),
  e1040 : S 13 := .congAppFun (e1039) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7)
]

private def e1044 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f641afabd99a7f0460e e1040

declare_private_scoped_replay [
  e1045 : C 9 := .single (e1044),
  e1047 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_968c46dd5326570756a7),
  e1048 : C 9 := .trans (e1045) (e1047),
  e1049 : C 9 := .trans (e1034) (e1048),
  e1050 : C 9 := .trans (e1049) (e1047)
]

private def e1054 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f641afabd99a7f0460e e982

declare_private_scoped_replay [
  e1055 : C 9 := .single (e1054),
  e1057 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2fafe85d3cd32a36cf69),
  e1058 : C 9 := .trans (e1055) (e1057),
  e1059 : C 9 := .trans (e1050) (e1058),
  e1060 : C 9 := .trans (e1035) (e1059),
  e1061 : C 9 := .trans (e1027) (e1060),
  e1062 : C 9 := .trans (e1033) (e1061),
  e1063 : C 9 := .trans (e958) (e1062),
  e1064 : S 9 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e1065 : S 9 := .congPiDom (e1064) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_662c3dd4cd3b98ff3a2f),
  e1066 : C 9 := .single (e1065),
  e1067 : C 9 := .trans (e1057) (e1057),
  e1068 : C 9 := .trans (e1067) (e1057),
  e1069 : S 13 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e1070 : S 13 := .congPiDom (e1069) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d)
]

private def e1073 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e1070

private def e1076 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da0eddd3fba96fe2e693 e1073

declare_private_scoped_replay [
  e1077 : C 9 := .single (e1076),
  e1078 : S 14 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e1079 : S 13 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052) (e1078)
]

private def e1082 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e1079

private def e1084 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da0eddd3fba96fe2e693 e1082

declare_private_scoped_replay [
  e1085 : C 9 := .single (e1084),
  e1086 : C 9 := .trans (e1077) (e1085),
  e1087 : C 9 := .trans (e1068) (e1086),
  e1088 : C 9 := .trans (e1057) (e1087),
  e1089 : C 9 := .trans (e1057) (e1088),
  e1090 : S 12 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_816cb872a33609e1650e) (e1069)
]

private def e1093 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ecb5423d47ad61f4ad61 e1090

declare_private_scoped_replay [
  e1094 : C 9 := .single (e1093),
  e1095 : C 9 := .trans (e1068) (e1094),
  e1096 : C 9 := .trans (e1057) (e1095),
  e1097 : C 9 := .trans (e1089) (e1096),
  e1098 : C 9 := .trans (e1066) (e1097),
  e1099 : C 9 := .trans (e1068) (e1067),
  e1100 : C 9 := .trans (e1057) (e1099),
  e1101 : C 9 := .trans (e1057) (e1100),
  e1102 : C 9 := .trans (e1068) (e1057),
  e1103 : C 9 := .trans (e1057) (e1102),
  e1104 : C 9 := .trans (e1101) (e1103),
  e1105 : C 9 := .trans (e1057) (e1104),
  e1106 : C 9 := .symm (e1105),
  e1107 : C 9 := .trans (e1098) (e1106),
  e1108 : C 9 := .trans (e1063) (e1107),
  e1109 : T 9 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91feb772ae723aed1602) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e919) (e935) (e1108),
  e1110 : T 9 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e1111 : T 9 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e451) (e1110) (e1110),
  e1112 : T 9 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1111),
  e1113 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_662c3dd4cd3b98ff3a2f) (e1109) (e1112),
  e1114 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e446) (e697),
  e1115 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e696) (e1114),
  e1116 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e409) (e1115),
  e1117 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e451) (e1116),
  e1120 : T 13 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b56a1922a5a71afc4661) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fdadc9bc8fe3a4b0aa) (e892) (e892),
  e1121 : T 14 := .var,
  e1122 : T 13 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e1120) (e1121),
  e1123 : T 13 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e1122),
  e1124 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e1114) (e1123),
  e1125 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e1115) (e1124),
  e1126 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e1116) (e1125),
  e1127 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (e1117) (e1126),
  e1128 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_20047ddd1d4fe86023f6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2031aba0209be2a5cb64) (e1113) (e1127),
  e1129 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_74f9490a4cec0739cd11) (e1128) (e201),
  e1130 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e27d476541af3f543f0a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e1129) (e201),
  e1131 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e901) (e1130),
  e1133 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62e2c1e2e15bb0cda87a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f1eda03ec62354b37392) (e201) (e201),
  e1143 : T 10 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e1144 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1fc82e7d3ff36eec4861) (e1143) (e409),
  e1145 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e696) (e446),
  e1146 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e702) (e1145),
  e1147 : T 12 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e446),
  e1148 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e1145) (e1147),
  e1149 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e1146) (e1148),
  e1150 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7ec7edf80467edc44ac) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1e77cb36f42c9100d1e) (e1144) (e1149),
  e1154 : T 13 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e1155 : T 13 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3908f8f49c168ed1366f) (e1154) (e892),
  e1156 : T 13 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2c7c8a4e5915c01ed88) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (e1155) (e892),
  e1157 : T 15 := .headType,
  e1158 : T 14 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e926) (e1157),
  e1159 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e1156) (e1158),
  e1160 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e644) (e1159),
  e1161 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e931) (e1160),
  e1162 : T 12 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e1163 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e1156) (e926),
  e1164 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5fcd81028f8a0038e5e4) (e1162) (e1163),
  e1165 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b237fdc24d2997bfa210) (e1161) (e1164),
  e1166 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1a28e9d42d7f3e26777) (e204) (e1165),
  e1167 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5284155d7283304dd04e),
  e1168 : C 10 := .trans (e1167) (e1167),
  e1170 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3d14aa0ee1750cdf2678) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_475c000db9bd199af6df),
  e1172 : S 10 := .congAppFun (e1170) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32af9ebf291ed8ef17cf),
  e1174 : S 10 := .congPiDom (e1172) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a9d6cac979658c2ee77),
  e1175 : C 10 := .single (e1174),
  e1177 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e0f75b661bd794d7f097),
  e1178 : C 10 := .trans (e1175) (e1177),
  e1179 : C 10 := .trans (e1168) (e1178),
  e1180 : C 10 := .trans (e1177) (e1177),
  e1181 : C 10 := .trans (e1179) (e1180),
  e1182 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32af9ebf291ed8ef17cf),
  e1183 : S 10 := .congPiDom (e1182) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a9d6cac979658c2ee77),
  e1184 : C 10 := .single (e1183),
  e1186 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1391eb3f46ddb6183cba),
  e1187 : C 10 := .trans (e1184) (e1186),
  e1188 : C 10 := .trans (e1181) (e1187),
  e1189 : C 10 := .trans (e1186) (e1186),
  e1190 : C 10 := .trans (e1189) (e1186),
  e1194 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_73b8f934487872eca53e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9da7ed4482c448caf80e),
  e1196 : S 14 := .congAppFun (e1194) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe),
  e1198 : S 14 := .congPiDom (e1196) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8590df20a6d1e4fceb1)
]

private def e1201 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1198

private def e1204 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_282460829b67a47e35be e1201

declare_private_scoped_replay [
  e1205 : C 10 := .single (e1204),
  e1207 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_822c9597d69612bab855),
  e1208 : C 10 := .trans (e1205) (e1207),
  e1209 : C 10 := .trans (e1189) (e1208),
  e1210 : C 10 := .trans (e1209) (e1207),
  e1212 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe),
  e1213 : S 14 := .congPiDom (e1212) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8590df20a6d1e4fceb1)
]

private def e1216 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1213

private def e1218 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_282460829b67a47e35be e1216

declare_private_scoped_replay [
  e1219 : C 10 := .single (e1218),
  e1221 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c1e3fdbb968c2c7ad229),
  e1222 : C 10 := .trans (e1219) (e1221),
  e1223 : C 10 := .trans (e1210) (e1222),
  e1224 : C 10 := .trans (e1221) (e1221),
  e1225 : C 10 := .trans (e1221) (e1224),
  e1228 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56a9fec14cedcff48cd7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5276658f04e13382bd2a),
  e1230 : S 15 := .congAppFun (e1228) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37149dfc25e428fd546c),
  e1231 : S 14 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02) (e1230)
]

private def e1234 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1231

private def e1236 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_282460829b67a47e35be e1234

declare_private_scoped_replay [
  e1237 : C 10 := .single (e1236),
  e1239 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_22238801dfaf447379bd),
  e1240 : C 10 := .trans (e1237) (e1239),
  e1241 : C 10 := .trans (e1225) (e1240),
  e1242 : C 10 := .trans (e1239) (e1239),
  e1243 : C 10 := .trans (e1242) (e1239),
  e1244 : C 10 := .trans (e1243) (e1239),
  e1245 : C 10 := .trans (e1244) (e1239),
  e1246 : C 10 := .trans (e1241) (e1245),
  e1248 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c29adbab43852c2623f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37149dfc25e428fd546c),
  e1249 : S 14 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02) (e1248)
]

private def e1252 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1249

private def e1254 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_282460829b67a47e35be e1252

declare_private_scoped_replay [
  e1255 : C 10 := .single (e1254),
  e1257 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4371d671240b0a992c19),
  e1258 : C 10 := .trans (e1255) (e1257),
  e1259 : C 10 := .trans (e1246) (e1258),
  e1260 : C 10 := .trans (e1223) (e1259),
  e1261 : C 10 := .trans (e1190) (e1260),
  e1262 : C 10 := .trans (e1186) (e1261),
  e1263 : C 10 := .trans (e1186) (e1262),
  e1264 : C 10 := .trans (e1257) (e1257),
  e1265 : C 10 := .trans (e1264) (e1257),
  e1269 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_73b8f934487872eca53e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61f6c306fcb0ca95d8bd),
  e1270 : S 14 := .congAppFun (e1269) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe)
]

private def e1272 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e6c94940a308c37bc398 e1270

private def e1274 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_be733916314ed6c487ca e1272

declare_private_scoped_replay [
  e1275 : C 10 := .single (e1274),
  e1277 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2aa08c3b2ecba8aea7d0),
  e1278 : C 10 := .trans (e1275) (e1277),
  e1279 : C 10 := .trans (e1264) (e1278),
  e1280 : C 10 := .trans (e1279) (e1277)
]

private def e1282 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e6c94940a308c37bc398 e1212

private def e1284 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_be733916314ed6c487ca e1282

declare_private_scoped_replay [
  e1285 : C 10 := .single (e1284),
  e1287 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2fbd14b3fdbfb42ae0c0),
  e1288 : C 10 := .trans (e1285) (e1287),
  e1289 : C 10 := .trans (e1280) (e1288),
  e1290 : C 10 := .trans (e1265) (e1289),
  e1291 : C 10 := .trans (e1257) (e1290),
  e1292 : C 10 := .trans (e1263) (e1291),
  e1293 : C 10 := .trans (e1188) (e1292),
  e1294 : S 10 := .congPiDom (e351) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0f453802f734e64d2ba4),
  e1295 : C 10 := .single (e1294),
  e1296 : C 10 := .trans (e1287) (e1287),
  e1297 : C 10 := .trans (e1296) (e1287),
  e1298 : S 14 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e1299 : S 14 := .congPiDom (e1298) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82)
]

private def e1302 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1299

private def e1305 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_36309c282c3885813ab4 e1302

declare_private_scoped_replay [
  e1306 : C 10 := .single (e1305),
  e1307 : S 15 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e1308 : S 14 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02) (e1307)
]

private def e1311 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1308

private def e1313 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_36309c282c3885813ab4 e1311

declare_private_scoped_replay [
  e1314 : C 10 := .single (e1313),
  e1315 : C 10 := .trans (e1306) (e1314),
  e1316 : C 10 := .trans (e1297) (e1315),
  e1317 : C 10 := .trans (e1287) (e1316),
  e1318 : C 10 := .trans (e1287) (e1317)
]

private def e1320 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e6c94940a308c37bc398 e1298

private def e1322 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_be733916314ed6c487ca e1320

declare_private_scoped_replay [
  e1323 : C 10 := .single (e1322),
  e1324 : C 10 := .trans (e1297) (e1323),
  e1325 : C 10 := .trans (e1287) (e1324),
  e1326 : C 10 := .trans (e1318) (e1325),
  e1327 : C 10 := .trans (e1295) (e1326),
  e1328 : C 10 := .trans (e1297) (e1296),
  e1329 : C 10 := .trans (e1287) (e1328),
  e1330 : C 10 := .trans (e1287) (e1329),
  e1331 : C 10 := .trans (e1297) (e1287),
  e1332 : C 10 := .trans (e1287) (e1331),
  e1333 : C 10 := .trans (e1330) (e1332),
  e1334 : C 10 := .trans (e1287) (e1333),
  e1335 : C 10 := .symm (e1334),
  e1336 : C 10 := .trans (e1327) (e1335),
  e1337 : C 10 := .trans (e1293) (e1336),
  e1338 : T 10 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5284155d7283304dd04e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (e1150) (e1166) (e1337),
  e1339 : T 10 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e1340 : T 10 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e702) (e1339) (e1339),
  e1341 : T 10 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1340),
  e1342 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0f453802f734e64d2ba4) (e1338) (e1341),
  e1343 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e697) (e926),
  e1344 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e925) (e1343),
  e1345 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e411) (e1344),
  e1346 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e702) (e1345),
  e1349 : T 14 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ce2c4836dd8e02f7720c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d23443c318fa6d28ee8f) (e1121) (e1121),
  e1350 : T 15 := .var,
  e1351 : T 14 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e1349) (e1350),
  e1352 : T 14 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e1351),
  e1353 : T 13 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e1343) (e1352),
  e1354 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e1344) (e1353),
  e1355 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e1345) (e1354),
  e1356 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (e1346) (e1355),
  e1357 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dc66c4550ea05fa8a82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a165307c13c5e80f57a2) (e1342) (e1356),
  e1358 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fce151a8c88fcceb10d2) (e1357) (e409),
  e1359 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c3236b8af09bfef25606) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (e1358) (e409),
  e1360 : T 9 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e1133) (e1359),
  e1370 : T 11 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (e152),
  e1371 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8692e8c6293a88f3fd06) (e1370) (e411),
  e1372 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4be6c23d1c5d52d32e2) (e925) (e697),
  e1373 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e931) (e1372),
  e1374 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e1372) (e697),
  e1375 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e1373) (e1374),
  e1376 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a242157d2a1bd1ea4303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4b5356b75b8b8a00e7b3) (e1371) (e1375),
  e1380 : T 14 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e1381 : T 14 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c25088a06a13e54f031) (e1380) (e1121),
  e1382 : T 14 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7f6d5bd6ff0bc695995) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4161bc0bf24be3a461cb) (e1381) (e1121),
  e1383 : T 16 := .headType,
  e1384 : T 15 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e1157) (e1383),
  e1385 : T 14 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e1382) (e1384),
  e1386 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e892) (e1385),
  e1387 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e1162) (e1386),
  e1388 : T 13 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_604561302f0133e1fa78) (e2),
  e1389 : T 14 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e1382) (e1157),
  e1390 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e1388) (e1389),
  e1391 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e1387) (e1390),
  e1392 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e205) (e1391),
  e1393 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79bf2d9bd7c77e1823c3),
  e1394 : C 11 := .trans (e1393) (e1393),
  e1396 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65561d1b7fcbb3a625a4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2eaee24c6d721e8df837),
  e1398 : S 11 := .congAppFun (e1396) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6e12c6825f2cf9ea459),
  e1400 : S 11 := .congPiDom (e1398) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0e66d27dae30f6f91edf),
  e1401 : C 11 := .single (e1400),
  e1403 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5311376b7f10fc9097c4),
  e1404 : C 11 := .trans (e1401) (e1403),
  e1405 : C 11 := .trans (e1394) (e1404),
  e1406 : C 11 := .trans (e1403) (e1403),
  e1407 : C 11 := .trans (e1405) (e1406),
  e1408 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6e12c6825f2cf9ea459),
  e1409 : S 11 := .congPiDom (e1408) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0e66d27dae30f6f91edf),
  e1410 : C 11 := .single (e1409),
  e1412 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8648d533d24f639ec34a),
  e1413 : C 11 := .trans (e1410) (e1412),
  e1414 : C 11 := .trans (e1407) (e1413),
  e1415 : C 11 := .trans (e1412) (e1412),
  e1416 : C 11 := .trans (e1415) (e1412),
  e1420 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f98227b264cbb5dc3d9d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04a708e769f1cada2490),
  e1422 : S 15 := .congAppFun (e1420) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb),
  e1424 : S 15 := .congPiDom (e1422) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd26dc58aebcb868ca9d)
]

private def e1427 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e1424

private def e1430 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8d599917707cbbdc65d6 e1427

declare_private_scoped_replay [
  e1431 : C 11 := .single (e1430),
  e1433 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_702857fe0f90c9aa4860),
  e1434 : C 11 := .trans (e1431) (e1433),
  e1435 : C 11 := .trans (e1415) (e1434),
  e1436 : C 11 := .trans (e1435) (e1433),
  e1438 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eb4228d3dadaeed7e12) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb),
  e1439 : S 15 := .congPiDom (e1438) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd26dc58aebcb868ca9d)
]

private def e1442 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e1439

private def e1444 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8d599917707cbbdc65d6 e1442

declare_private_scoped_replay [
  e1445 : C 11 := .single (e1444),
  e1447 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3121096ddc01f954a897),
  e1448 : C 11 := .trans (e1445) (e1447),
  e1449 : C 11 := .trans (e1436) (e1448),
  e1450 : C 11 := .trans (e1447) (e1447),
  e1451 : C 11 := .trans (e1447) (e1450),
  e1454 : S 16 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_abea3b1af356dcfa16d7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dba10e79403fd13bc086),
  e1456 : S 16 := .congAppFun (e1454) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582e857bd844c7a930da),
  e1457 : S 15 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (e1456)
]

private def e1460 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e1457

private def e1462 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8d599917707cbbdc65d6 e1460

declare_private_scoped_replay [
  e1463 : C 11 := .single (e1462),
  e1465 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1397d5f36dac8798be0),
  e1466 : C 11 := .trans (e1463) (e1465),
  e1467 : C 11 := .trans (e1451) (e1466),
  e1468 : C 11 := .trans (e1465) (e1465),
  e1469 : C 11 := .trans (e1468) (e1465),
  e1470 : C 11 := .trans (e1469) (e1465),
  e1471 : C 11 := .trans (e1470) (e1465),
  e1472 : C 11 := .trans (e1467) (e1471),
  e1474 : S 16 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a475c86d5052f8e56b6e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582e857bd844c7a930da),
  e1475 : S 15 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (e1474)
]

private def e1478 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e1475

private def e1480 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8d599917707cbbdc65d6 e1478

declare_private_scoped_replay [
  e1481 : C 11 := .single (e1480),
  e1483 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_006880882c93ccc9d591),
  e1484 : C 11 := .trans (e1481) (e1483),
  e1485 : C 11 := .trans (e1472) (e1484),
  e1486 : C 11 := .trans (e1449) (e1485),
  e1487 : C 11 := .trans (e1416) (e1486),
  e1488 : C 11 := .trans (e1412) (e1487),
  e1489 : C 11 := .trans (e1412) (e1488),
  e1490 : C 11 := .trans (e1483) (e1483),
  e1491 : C 11 := .trans (e1490) (e1483),
  e1495 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f98227b264cbb5dc3d9d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf6e488ca34133c21eec),
  e1496 : S 15 := .congAppFun (e1495) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb)
]

private def e1500 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e1496

declare_private_scoped_replay [
  e1501 : C 11 := .single (e1500),
  e1503 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c40be1c7d7111843f2be),
  e1504 : C 11 := .trans (e1501) (e1503),
  e1505 : C 11 := .trans (e1490) (e1504),
  e1506 : C 11 := .trans (e1505) (e1503)
]

private def e1510 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e1438

declare_private_scoped_replay [
  e1511 : C 11 := .single (e1510),
  e1513 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bfed6ad4285db30ae23a),
  e1514 : C 11 := .trans (e1511) (e1513),
  e1515 : C 11 := .trans (e1506) (e1514),
  e1516 : C 11 := .trans (e1491) (e1515),
  e1517 : C 11 := .trans (e1483) (e1516),
  e1518 : C 11 := .trans (e1489) (e1517),
  e1519 : C 11 := .trans (e1414) (e1518),
  e1520 : S 11 := .congPiDom (e591) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_96b9158510328928b39b),
  e1521 : C 11 := .single (e1520),
  e1522 : C 11 := .trans (e1513) (e1513),
  e1523 : C 11 := .trans (e1522) (e1513),
  e1524 : S 15 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e1525 : S 15 := .congPiDom (e1524) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eb4228d3dadaeed7e12)
]

private def e1528 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e1525

private def e1531 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3198a4413518b9016171 e1528

declare_private_scoped_replay [
  e1532 : C 11 := .single (e1531),
  e1533 : S 16 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e1534 : S 15 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (e1533)
]

private def e1537 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e1534

private def e1539 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3198a4413518b9016171 e1537

declare_private_scoped_replay [
  e1540 : C 11 := .single (e1539),
  e1541 : C 11 := .trans (e1532) (e1540),
  e1542 : C 11 := .trans (e1523) (e1541),
  e1543 : C 11 := .trans (e1513) (e1542),
  e1544 : C 11 := .trans (e1513) (e1543)
]

private def e1548 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e1524

declare_private_scoped_replay [
  e1549 : C 11 := .single (e1548),
  e1550 : C 11 := .trans (e1523) (e1549),
  e1551 : C 11 := .trans (e1513) (e1550),
  e1552 : C 11 := .trans (e1544) (e1551),
  e1553 : C 11 := .trans (e1521) (e1552),
  e1554 : C 11 := .trans (e1523) (e1522),
  e1555 : C 11 := .trans (e1513) (e1554),
  e1556 : C 11 := .trans (e1513) (e1555),
  e1557 : C 11 := .trans (e1523) (e1513),
  e1558 : C 11 := .trans (e1513) (e1557),
  e1559 : C 11 := .trans (e1556) (e1558),
  e1560 : C 11 := .trans (e1513) (e1559),
  e1561 : C 11 := .symm (e1560),
  e1562 : C 11 := .trans (e1553) (e1561),
  e1563 : C 11 := .trans (e1519) (e1562),
  e1564 : T 11 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79bf2d9bd7c77e1823c3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e1376) (e1392) (e1563),
  e1565 : T 11 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e63),
  e1566 : T 11 := .idForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e931) (e1565) (e1565),
  e1567 : T 11 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1566),
  e1568 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_96b9158510328928b39b) (e1564) (e1567),
  e1569 : T 14 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e926) (e1157),
  e1570 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e1156) (e1569),
  e1571 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e644) (e1570),
  e1572 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e931) (e1571),
  e1575 : T 15 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1dcab4068fe977ee55c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62290bcf78302eb1e870) (e1350) (e1350),
  e1576 : T 16 := .var,
  e1577 : T 15 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e1575) (e1576),
  e1578 : T 15 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e1577),
  e1579 : T 14 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e1569) (e1578),
  e1580 : T 13 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e1570) (e1579),
  e1581 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e1571) (e1580),
  e1582 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (e1572) (e1581),
  e1583 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bbbfb819dfb20b145875) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ddf13902f33d10b9278) (e1568) (e1582),
  e1584 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_815ef5d05c8514ec459c) (e1583) (e411),
  e1585 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17d93a2bc00a94892c2c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (e1584) (e411),
  e1586 : T 10 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e410) (e1585),
  e1587 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e1360) (e1586),
  e1588 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_740ec890a37b2842695e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_14a0af32c0145b2cf8b7) (e1131) (e1587),
  e1589 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d453b693521a270c561c) (e179) (e1588),
  e1590 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_217f07fc0d8c07594d0c) (e98) (e1589),
  e1591 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed30faf711b4277b9b7f) (e662) (e1590),
  e1594 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_369043ee55c31306fc04) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (e900) (e194),
  e1596 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_41dd040c100b76251cb9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e1129) (e201),
  e1597 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e1594) (e1596),
  e1598 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_740ec890a37b2842695e) (e179) (e1597),
  e1599 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_958eb1fcf8807382497d) (e174) (e1598),
  e1600 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3985418a8997277ad8ea) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d290590ef4670695bc25) (e1591) (e1599),
  e1601 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bfb1ecd60d3787b4c9e5) (e665) (e1600),
  e1602 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ecffff1483668ef1afea),
  e1603 : C 4 := .trans (e1602) (e1602),
  e1604 : C 4 := .trans (e1603) (e1602),
  e1605 : C 4 := .trans (e1602) (e1603),
  e1606 : C 4 := .trans (e1604) (e1605),
  e1607 : C 4 := .trans (e1606) (e1604),
  e1608 : C 4 := .trans (e1607) (e1602),
  e1609 : C 4 := .trans (e1608) (e1602),
  e1610 : C 4 := .trans (e1609) (e1609),
  e1611 : C 4 := .trans (e1610) (e1602),
  e1614 : S 4 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e50a68a3318e66730899) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_82a2893d012540d0191a),
  e1616 : S 4 := .congAppFun (e1614) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c85be851750b97e18c4),
  e1618 : S 4 := .congPiDom (e1616) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02bd85dd2d033e30541),
  e1619 : C 4 := .single (e1618),
  e1621 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a695722969dc37b759f4),
  e1622 : C 4 := .trans (e1621) (e1621),
  e1623 : C 4 := .trans (e1622) (e1621),
  e1624 : C 4 := .trans (e1621) (e1622),
  e1625 : C 4 := .trans (e1623) (e1624),
  e1626 : C 4 := .trans (e1625) (e1623),
  e1627 : C 4 := .trans (e1626) (e1621),
  e1628 : C 4 := .trans (e1627) (e1621),
  e1629 : C 4 := .trans (e1628) (e1628),
  e1630 : C 4 := .trans (e1619) (e1629),
  e1631 : C 4 := .trans (e1611) (e1630),
  e1632 : C 4 := .trans (e1631) (e1622),
  e1634 : S 4 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77378f5e432be5514807) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c85be851750b97e18c4),
  e1635 : S 4 := .congPiDom (e1634) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02bd85dd2d033e30541),
  e1636 : C 4 := .single (e1635),
  e1638 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c4dff6d97e835bb4fbc),
  e1639 : C 4 := .trans (e1638) (e1638),
  e1640 : C 4 := .trans (e1639) (e1638),
  e1641 : C 4 := .trans (e1638) (e1639),
  e1642 : C 4 := .trans (e1640) (e1641),
  e1643 : C 4 := .trans (e1642) (e1640),
  e1644 : C 4 := .trans (e1643) (e1638),
  e1645 : C 4 := .trans (e1644) (e1639)
]

private def e1646 : decoder.Code 4 :=
.declared ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 6)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3]⟩

declare_private_scoped_replay [
  e1647 : S 4 := .root (e1646),
  e1649 : S 4 := .congPiDom (e1647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c96b90a5491f748358e),
  e1650 : S 4 := .congPiDom (e1649) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02bd85dd2d033e30541),
  e1651 : C 4 := .single (e1650),
  e1653 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8e2e8b8fe7c1ea7f423e),
  e1654 : C 4 := .trans (e1653) (e1653),
  e1655 : C 4 := .trans (e1653) (e1654),
  e1656 : C 4 := .trans (e1651) (e1655),
  e1657 : C 4 := .trans (e1645) (e1656),
  e1658 : C 4 := .trans (e1654) (e1653),
  e1659 : C 4 := .trans (e1658) (e1655),
  e1660 : C 4 := .trans (e1659) (e1658),
  e1661 : C 4 := .trans (e1660) (e1653),
  e1662 : C 4 := .trans (e1661) (e1654)
]

private def e1664 : decoder.Code 5 :=
.declared ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 7)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩

declare_private_scoped_replay [
  e1665 : S 5 := .root (e1664),
  e1666 : S 4 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4ef2ce4b89eded36da33) (e1665),
  e1667 : S 4 := .congPiDom (e1666) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02bd85dd2d033e30541),
  e1668 : C 4 := .single (e1667),
  e1670 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2275d2dd0468d3135ede),
  e1671 : C 4 := .trans (e1670) (e1670),
  e1672 : C 4 := .trans (e1670) (e1671),
  e1673 : C 4 := .trans (e1668) (e1672),
  e1674 : C 4 := .trans (e1662) (e1673),
  e1675 : C 4 := .trans (e1657) (e1674),
  e1676 : C 4 := .trans (e1636) (e1675),
  e1677 : C 4 := .trans (e1632) (e1676),
  e1678 : C 4 := .trans (e1671) (e1670),
  e1679 : C 4 := .trans (e1678) (e1672),
  e1680 : C 4 := .trans (e1679) (e1678),
  e1681 : C 4 := .trans (e1680) (e1670),
  e1682 : C 4 := .trans (e1681) (e1670),
  e1683 : C 4 := .trans (e1682) (e1682),
  e1684 : C 4 := .trans (e1683) (e1670),
  e1689 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be886d5e2d7c68d209a6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e93106dbc2bfff46a368),
  e1691 : S 8 := .congAppFun (e1689) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44),
  e1693 : S 8 := .congPiDom (e1691) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_010b9a63096908c30bdc)
]

private def e1696 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1693

private def e1699 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1696

declare_private_scoped_replay [
  e1700 : C 4 := .single (e1699),
  e1702 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1095bec4d89e407aeea5),
  e1703 : C 4 := .trans (e1702) (e1702),
  e1704 : C 4 := .trans (e1703) (e1702),
  e1705 : C 4 := .trans (e1702) (e1703),
  e1706 : C 4 := .trans (e1704) (e1705),
  e1707 : C 4 := .trans (e1706) (e1704),
  e1708 : C 4 := .trans (e1707) (e1702),
  e1709 : C 4 := .trans (e1708) (e1702),
  e1710 : C 4 := .trans (e1709) (e1709),
  e1711 : C 4 := .trans (e1700) (e1710),
  e1712 : C 4 := .trans (e1684) (e1711),
  e1713 : C 4 := .trans (e1712) (e1702),
  e1715 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5b6ebaf808635c2813a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44),
  e1716 : S 8 := .congPiDom (e1715) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_010b9a63096908c30bdc)
]

private def e1719 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1716

private def e1721 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1719

declare_private_scoped_replay [
  e1722 : C 4 := .single (e1721),
  e1724 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5070f70903f84b25c7b),
  e1725 : C 4 := .trans (e1724) (e1724),
  e1726 : C 4 := .trans (e1725) (e1724),
  e1727 : C 4 := .trans (e1724) (e1725),
  e1728 : C 4 := .trans (e1726) (e1727),
  e1729 : C 4 := .trans (e1728) (e1726),
  e1730 : C 4 := .trans (e1729) (e1724),
  e1731 : C 4 := .trans (e1730) (e1724),
  e1732 : C 4 := .trans (e1731) (e1731),
  e1733 : C 4 := .trans (e1722) (e1732),
  e1734 : C 4 := .trans (e1713) (e1733),
  e1735 : C 4 := .trans (e1732) (e1725),
  e1739 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df6d0ff6ce0c56f898ad) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_44030ca211a2a92d0431),
  e1741 : S 9 := .congAppFun (e1739) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_93ab7058ba75994f43b7),
  e1742 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37c3ae40fed3669e6e26) (e1741)
]

private def e1745 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1742

private def e1747 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1745

declare_private_scoped_replay [
  e1748 : C 4 := .single (e1747),
  e1750 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a24d4d69033d9200e0d9),
  e1751 : C 4 := .trans (e1750) (e1750),
  e1752 : C 4 := .trans (e1751) (e1750),
  e1753 : C 4 := .trans (e1750) (e1751),
  e1754 : C 4 := .trans (e1752) (e1753),
  e1755 : C 4 := .trans (e1754) (e1752),
  e1756 : C 4 := .trans (e1755) (e1751),
  e1757 : C 4 := .trans (e1756) (e1750),
  e1758 : C 4 := .trans (e1757) (e1757),
  e1759 : C 4 := .trans (e1748) (e1758),
  e1760 : C 4 := .trans (e1735) (e1759),
  e1761 : C 4 := .trans (e1752) (e1750),
  e1762 : C 4 := .trans (e1761) (e1750),
  e1763 : C 4 := .trans (e1760) (e1762),
  e1765 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_29bf58336bfec23045cc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_93ab7058ba75994f43b7),
  e1766 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37c3ae40fed3669e6e26) (e1765)
]

private def e1769 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1766

private def e1771 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1769

declare_private_scoped_replay [
  e1772 : C 4 := .single (e1771),
  e1774 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_28c543aff61b144ed1d5),
  e1775 : C 4 := .trans (e1774) (e1774),
  e1776 : C 4 := .trans (e1775) (e1774),
  e1777 : C 4 := .trans (e1774) (e1775),
  e1778 : C 4 := .trans (e1776) (e1777),
  e1779 : C 4 := .trans (e1778) (e1776),
  e1780 : C 4 := .trans (e1779) (e1775),
  e1781 : C 4 := .trans (e1776) (e1774),
  e1782 : C 4 := .trans (e1781) (e1774),
  e1783 : C 4 := .trans (e1780) (e1782)
]

private def e1784 : decoder.Code 9 :=
.declared ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 11)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩

private def e1785 : S 9 :=
.root (e1784)

private def e1788 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4714d72b2b31d7bf95cd e1785

private def e1791 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1788

private def e1793 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1791

declare_private_scoped_replay [
  e1794 : C 4 := .single (e1793),
  e1796 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83cf6016f427e2086adb),
  e1797 : C 4 := .trans (e1796) (e1796),
  e1798 : C 4 := .trans (e1797) (e1796),
  e1799 : C 4 := .trans (e1798) (e1796),
  e1802 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a463f3cd5d65a3ab5714) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea50578066f1875556e5)
]

private def e1806 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31c91d5458e6d3b63ec0 e1802

private def e1809 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1805b3d995e7dbc2076b e1806

private def e1810 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37c3ae40fed3669e6e26) (e1809)

private def e1813 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1810

private def e1815 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1813

declare_private_scoped_replay [
  e1816 : C 4 := .single (e1815),
  e1818 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f706383a119e644c93fe),
  e1819 : C 4 := .trans (e1818) (e1818),
  e1820 : C 4 := .trans (e1819) (e1818),
  e1821 : C 4 := .trans (e1816) (e1820),
  e1822 : C 4 := .trans (e1799) (e1821),
  e1823 : C 4 := .trans (e1822) (e1818),
  e1825 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_35a586bd480e36ecb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ec5fb851516271acc72),
  e1826 : S 9 := .congAppFun (e1825) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcc403caa19d1550c37)
]

private def e1828 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1805b3d995e7dbc2076b e1826

private def e1829 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37c3ae40fed3669e6e26) (e1828)

private def e1832 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1829

private def e1834 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1832

declare_private_scoped_replay [
  e1835 : C 4 := .single (e1834),
  e1837 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ca5b784fdea8536f8bbb),
  e1838 : C 4 := .trans (e1837) (e1837),
  e1839 : C 4 := .trans (e1838) (e1837),
  e1840 : C 4 := .trans (e1835) (e1839),
  e1841 : C 4 := .trans (e1823) (e1840),
  e1842 : C 4 := .trans (e1841) (e1837),
  e1844 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b3b0f0ca578f045e75c4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcc403caa19d1550c37)
]

private def e1846 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1805b3d995e7dbc2076b e1844

private def e1847 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37c3ae40fed3669e6e26) (e1846)

private def e1850 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1847

private def e1852 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1850

declare_private_scoped_replay [
  e1853 : C 4 := .single (e1852),
  e1855 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7bde97abf26122c72329),
  e1856 : C 4 := .trans (e1855) (e1855),
  e1857 : C 4 := .trans (e1856) (e1855),
  e1858 : C 4 := .trans (e1853) (e1857),
  e1859 : C 4 := .trans (e1842) (e1858),
  e1860 : C 4 := .trans (e1855) (e1856),
  e1861 : C 4 := .trans (e1857) (e1860),
  e1862 : C 4 := .trans (e1861) (e1857),
  e1863 : C 4 := .trans (e1862) (e1855),
  e1864 : C 4 := .trans (e1863) (e1855),
  e1865 : C 4 := .trans (e1859) (e1864),
  e1867 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_089d27026a3bb50d9612) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4061c059fb13ad753bf9)
]

private def e1869 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4714d72b2b31d7bf95cd e1867

private def e1872 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1869

private def e1874 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1872

declare_private_scoped_replay [
  e1875 : C 4 := .single (e1874),
  e1877 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_084a912e53dba9d9269d),
  e1878 : C 4 := .trans (e1877) (e1877),
  e1879 : C 4 := .trans (e1878) (e1877),
  e1880 : C 4 := .trans (e1877) (e1878),
  e1881 : C 4 := .trans (e1879) (e1880),
  e1882 : C 4 := .trans (e1881) (e1879),
  e1883 : C 4 := .trans (e1882) (e1877),
  e1884 : C 4 := .trans (e1883) (e1877),
  e1885 : C 4 := .trans (e1878) (e1884),
  e1886 : C 4 := .trans (e1875) (e1885),
  e1887 : C 4 := .trans (e1865) (e1886),
  e1888 : C 4 := .trans (e1794) (e1887),
  e1889 : C 4 := .trans (e1783) (e1888),
  e1890 : C 4 := .trans (e1882) (e1878),
  e1891 : C 4 := .trans (e1879) (e1877),
  e1892 : C 4 := .trans (e1891) (e1877),
  e1893 : C 4 := .trans (e1890) (e1892)
]

private def e1895 : decoder.Code 10 :=
.declared ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9]⟩

private def e1896 : S 10 :=
.root (e1895)

private def e1898 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e59d2c28ba64862e1e8c e1896

private def e1901 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1898

private def e1903 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1901

declare_private_scoped_replay [
  e1904 : C 4 := .single (e1903),
  e1906 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7af05189a930df458ee),
  e1907 : C 4 := .trans (e1906) (e1906),
  e1908 : C 4 := .trans (e1907) (e1906),
  e1909 : C 4 := .trans (e1908) (e1906),
  e1912 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_161c7060e7c56fc8d59f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f1b5206711b41dd8873),
  e1914 : S 10 := .congAppFun (e1912) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a335c7ece839d5c562e),
  e1915 : S 10 := .congAppFun (e1914) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05b075e7750afd998d8f)
]

private def e1919 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_253cb5b143dd47e1e84c e1915

private def e1922 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1919

private def e1924 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1922

declare_private_scoped_replay [
  e1925 : C 4 := .single (e1924),
  e1927 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ca290d5a2e9968f291e5),
  e1928 : C 4 := .trans (e1927) (e1927),
  e1929 : C 4 := .trans (e1928) (e1927),
  e1930 : C 4 := .trans (e1925) (e1929),
  e1931 : C 4 := .trans (e1909) (e1930),
  e1932 : C 4 := .trans (e1931) (e1927),
  e1934 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0065e9f04d676e2036d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a335c7ece839d5c562e),
  e1935 : S 10 := .congAppFun (e1934) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05b075e7750afd998d8f)
]

private def e1938 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_253cb5b143dd47e1e84c e1935

private def e1941 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1938

private def e1943 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1941

declare_private_scoped_replay [
  e1944 : C 4 := .single (e1943),
  e1946 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3187c320567097640bc0),
  e1947 : C 4 := .trans (e1946) (e1946),
  e1948 : C 4 := .trans (e1947) (e1946),
  e1949 : C 4 := .trans (e1944) (e1948),
  e1950 : C 4 := .trans (e1932) (e1949),
  e1951 : C 4 := .trans (e1950) (e1946),
  e1953 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed08824bb1875acbfae3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05b075e7750afd998d8f)
]

private def e1956 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_253cb5b143dd47e1e84c e1953

private def e1959 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1956

private def e1961 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1959

declare_private_scoped_replay [
  e1962 : C 4 := .single (e1961),
  e1964 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_87e164084052e5d023f7),
  e1965 : C 4 := .trans (e1964) (e1964),
  e1966 : C 4 := .trans (e1965) (e1964),
  e1967 : C 4 := .trans (e1962) (e1966),
  e1968 : C 4 := .trans (e1951) (e1967),
  e1969 : C 4 := .trans (e1964) (e1965),
  e1970 : C 4 := .trans (e1966) (e1969),
  e1971 : C 4 := .trans (e1970) (e1966),
  e1972 : C 4 := .trans (e1971) (e1964),
  e1973 : C 4 := .trans (e1972) (e1964),
  e1974 : C 4 := .trans (e1968) (e1973),
  e1976 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcb21dd51d62b76623ef) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4062c54e46673f619ce8)
]

private def e1978 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e59d2c28ba64862e1e8c e1976

private def e1981 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e1978

private def e1983 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ba304f76487a1eba298f e1981

declare_private_scoped_replay [
  e1984 : C 4 := .single (e1983),
  e1986 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_914bbad1261c4de10439),
  e1987 : C 4 := .trans (e1986) (e1986),
  e1988 : C 4 := .trans (e1987) (e1986),
  e1989 : C 4 := .trans (e1986) (e1987),
  e1990 : C 4 := .trans (e1988) (e1989),
  e1991 : C 4 := .trans (e1990) (e1988),
  e1992 : C 4 := .trans (e1991) (e1986),
  e1993 : C 4 := .trans (e1992) (e1986),
  e1994 : C 4 := .trans (e1987) (e1993),
  e1995 : C 4 := .trans (e1984) (e1994),
  e1996 : C 4 := .trans (e1974) (e1995),
  e1997 : C 4 := .trans (e1904) (e1996),
  e1998 : C 4 := .trans (e1893) (e1997),
  e1999 : C 4 := .trans (e1889) (e1998),
  e2000 : C 4 := .trans (e1772) (e1999),
  e2001 : C 4 := .trans (e1763) (e2000),
  e2002 : C 4 := .trans (e1734) (e2001),
  e2003 : C 4 := .trans (e1678) (e2002),
  e2004 : C 4 := .trans (e1670) (e2003),
  e2005 : C 4 := .trans (e1670) (e2004),
  e2006 : C 4 := .trans (e1993) (e1993),
  e2007 : C 4 := .trans (e2006) (e1986),
  e2011 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be886d5e2d7c68d209a6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f53fa47f7bbcf2b1a226),
  e2012 : S 8 := .congAppFun (e2011) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44)
]

private def e2014 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e2012

private def e2016 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_368fd52adeb3fe75e18f e2014

declare_private_scoped_replay [
  e2017 : C 4 := .single (e2016),
  e2019 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_daf1c473d39aad6586c9),
  e2020 : C 4 := .trans (e2019) (e2019),
  e2021 : C 4 := .trans (e2020) (e2019),
  e2022 : C 4 := .trans (e2019) (e2020),
  e2023 : C 4 := .trans (e2021) (e2022),
  e2024 : C 4 := .trans (e2023) (e2021),
  e2025 : C 4 := .trans (e2024) (e2019),
  e2026 : C 4 := .trans (e2025) (e2019),
  e2027 : C 4 := .trans (e2026) (e2026),
  e2028 : C 4 := .trans (e2017) (e2027),
  e2029 : C 4 := .trans (e2007) (e2028),
  e2030 : C 4 := .trans (e2029) (e2019),
  e2032 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea2b62d574d84caefb41) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44)
]

private def e2034 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e2032

private def e2036 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_368fd52adeb3fe75e18f e2034

declare_private_scoped_replay [
  e2037 : C 4 := .single (e2036),
  e2039 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f40555ef9f00cce1e9a1),
  e2040 : C 4 := .trans (e2039) (e2039),
  e2041 : C 4 := .trans (e2040) (e2039),
  e2042 : C 4 := .trans (e2039) (e2040),
  e2043 : C 4 := .trans (e2041) (e2042),
  e2044 : C 4 := .trans (e2043) (e2041),
  e2045 : C 4 := .trans (e2044) (e2039),
  e2046 : C 4 := .trans (e2045) (e2039),
  e2047 : C 4 := .trans (e2046) (e2046),
  e2048 : C 4 := .trans (e2037) (e2047),
  e2049 : C 4 := .trans (e2030) (e2048),
  e2050 : C 4 := .trans (e1988) (e2049),
  e2051 : C 4 := .trans (e1986) (e2050),
  e2052 : C 4 := .trans (e2005) (e2051),
  e2053 : C 4 := .trans (e1677) (e2052),
  e2054 : C 4 := .trans (e2042) (e2042),
  e2056 : S 9 := .congLam (e351)
]

private def e2062 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_82d78296a04d5f6732a1 e2056

private def e2064 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_877102d809db58b3befb e2062

declare_private_scoped_replay [
  e2066 : S 8 := .congPiDom (e2064) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e44fc4ff9a062b8f1283),
  e2068 : S 8 := .congPiDom (e2066) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad0729d83343d5705ee5)
]

private def e2071 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e2068

private def e2074 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ca61f81704c38b6a5204 e2071

declare_private_scoped_replay [
  e2075 : C 4 := .single (e2074),
  e2076 : C 4 := .trans (e2040) (e2075),
  e2077 : C 4 := .trans (e2076) (e2042),
  e2078 : C 4 := .trans (e2077) (e2041),
  e2079 : C 4 := .trans (e2078) (e2039),
  e2080 : C 4 := .trans (e2079) (e2039),
  e2083 : S 10 := .congLam (e591)
]

private def e2087 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29d515306d2f9f715497 e2083

private def e2089 : S 9 :=
.congAppFun (e2087) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dab88b644e930d9b2d45)

private def e2091 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e756f4c995276ef991c e2089

declare_private_scoped_replay [
  e2092 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0d2bb16449e159b95697) (e2091),
  e2093 : S 8 := .congPiDom (e2092) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad0729d83343d5705ee5)
]

private def e2096 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e2093

private def e2098 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ca61f81704c38b6a5204 e2096

declare_private_scoped_replay [
  e2099 : C 4 := .single (e2098),
  e2100 : C 4 := .trans (e2040) (e2099),
  e2101 : C 4 := .trans (e2100) (e2042),
  e2102 : C 4 := .trans (e2101) (e2041),
  e2103 : C 4 := .trans (e2102) (e2039),
  e2104 : C 4 := .trans (e2103) (e2039),
  e2105 : C 4 := .trans (e2080) (e2104),
  e2108 : S 11 := .congLam (e840)
]

private def e2117 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8b01caf0d6f98d9042b9 e2108

declare_private_scoped_replay [
  e2119 : S 9 := .congPiDom (e2117) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4218de64d5dda5d789c0),
  e2120 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37c3ae40fed3669e6e26) (e2119)
]

private def e2123 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e2120

private def e2125 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ca61f81704c38b6a5204 e2123

declare_private_scoped_replay [
  e2126 : C 4 := .single (e2125),
  e2127 : C 4 := .trans (e2040) (e2126),
  e2128 : C 4 := .trans (e2127) (e2042),
  e2129 : C 4 := .trans (e2128) (e2041),
  e2130 : C 4 := .trans (e2129) (e2039),
  e2131 : C 4 := .trans (e2130) (e2039),
  e2132 : C 4 := .trans (e2040) (e2131)
]

private def e2146 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da4819e167523482cce7 e1069

private def e2148 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e59d2c28ba64862e1e8c e2146

private def e2151 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e2148

private def e2153 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ca61f81704c38b6a5204 e2151

declare_private_scoped_replay [
  e2154 : C 4 := .single (e2153),
  e2155 : C 4 := .trans (e2040) (e2154),
  e2156 : C 4 := .trans (e2155) (e2042),
  e2157 : C 4 := .trans (e2156) (e2041),
  e2158 : C 4 := .trans (e2157) (e2039),
  e2159 : C 4 := .trans (e2158) (e2039),
  e2160 : C 4 := .trans (e2040) (e2159),
  e2161 : C 4 := .trans (e2132) (e2160),
  e2162 : C 4 := .trans (e2105) (e2161),
  e2163 : C 4 := .trans (e2041) (e2162),
  e2164 : C 4 := .trans (e2039) (e2163),
  e2165 : C 4 := .trans (e2039) (e2164)
]

private def e2167 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31310589a92327399900 e2062

private def e2169 : S 8 :=
.congPiDom (e2167) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e97217376c0a9cd16383)

private def e2171 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e2169

private def e2173 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_368fd52adeb3fe75e18f e2171

declare_private_scoped_replay [
  e2174 : C 4 := .single (e2173),
  e2175 : C 4 := .trans (e2040) (e2174),
  e2176 : C 4 := .trans (e2175) (e2042),
  e2177 : C 4 := .trans (e2176) (e2041),
  e2178 : C 4 := .trans (e2177) (e2039),
  e2179 : C 4 := .trans (e2178) (e2039)
]

private def e2182 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31c91d5458e6d3b63ec0 e2089

private def e2183 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e4eeb0fbcc35c6e2895b) (e2182)

private def e2185 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e2183

private def e2187 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_368fd52adeb3fe75e18f e2185

declare_private_scoped_replay [
  e2188 : C 4 := .single (e2187),
  e2189 : C 4 := .trans (e2040) (e2188),
  e2190 : C 4 := .trans (e2189) (e2042),
  e2191 : C 4 := .trans (e2190) (e2041),
  e2192 : C 4 := .trans (e2191) (e2039),
  e2193 : C 4 := .trans (e2192) (e2039),
  e2194 : C 4 := .trans (e2179) (e2193),
  e2195 : C 4 := .trans (e2041) (e2194),
  e2196 : C 4 := .trans (e2039) (e2195),
  e2197 : C 4 := .trans (e2165) (e2196),
  e2198 : C 4 := .trans (e2054) (e2197),
  e2199 : C 4 := .trans (e2040) (e2046),
  e2200 : C 4 := .trans (e2199) (e2199),
  e2201 : C 4 := .trans (e2047) (e2200),
  e2202 : C 4 := .trans (e2041) (e2201),
  e2203 : C 4 := .trans (e2039) (e2202),
  e2204 : C 4 := .trans (e2039) (e2203),
  e2205 : C 4 := .trans (e2041) (e2047),
  e2206 : C 4 := .trans (e2039) (e2205),
  e2207 : C 4 := .trans (e2204) (e2206),
  e2208 : C 4 := .trans (e2054) (e2207),
  e2209 : C 4 := .symm (e2208),
  e2210 : C 4 := .trans (e2198) (e2209),
  e2211 : C 4 := .trans (e2053) (e2210),
  e2212 : T 4 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ecffff1483668ef1afea) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cc7dea01b0f9f70f488d) (e658) (e1601) (e2211),
  e2213 : T 4 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e665) (e91),
  e2214 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_74fb1b39a5b51559f622) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_794beb2385ba29a2a88b) (e2212) (e2213),
  e2216 : T 6 := .const (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_efcf5258f7ac1893910c) (e23),
  e2217 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a106cca66cedc9381f50) (e2216) (e98),
  e2218 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (e2217) (e98),
  e2222 : T 9 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e400),
  e2223 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e434) (e2222),
  e2224 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e435) (e2223),
  e2225 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ab2751b537a63f167fc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6063f25f00d066965c89) (e433) (e2224),
  e2226 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e445) (e205),
  e2227 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5fcd81028f8a0038e5e4) (e451) (e2226),
  e2228 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b237fdc24d2997bfa210) (e888) (e2227),
  e2229 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1a28e9d42d7f3e26777) (e439) (e2228),
  e2230 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c0aaf31bbcc06bb12148),
  e2231 : C 7 := .trans (e2230) (e2230),
  e2233 : S 7 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7e2e7dd5e7d68c6b4110) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ce2edb4b4eedb8ccc70),
  e2234 : S 7 := .congAppFun (e2233) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7515690901ac6dd75192),
  e2236 : S 7 := .congPiDom (e2234) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8fee3d4145aa26ac2d10),
  e2237 : C 7 := .single (e2236),
  e2239 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dfaf6525dfa86f52c5d9),
  e2240 : C 7 := .trans (e2237) (e2239),
  e2241 : C 7 := .trans (e2231) (e2240),
  e2242 : C 7 := .trans (e2239) (e2239),
  e2243 : C 7 := .trans (e2241) (e2242),
  e2244 : S 7 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463cd5d893fe98804d67) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7515690901ac6dd75192),
  e2245 : S 7 := .congPiDom (e2244) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8fee3d4145aa26ac2d10),
  e2246 : C 7 := .single (e2245),
  e2248 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_01e01bbf48667fe38dad),
  e2249 : C 7 := .trans (e2246) (e2248),
  e2250 : C 7 := .trans (e2243) (e2249),
  e2251 : C 7 := .trans (e2248) (e2248),
  e2252 : C 7 := .trans (e2251) (e2248),
  e2253 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8c8fc618452e2baa732) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45d62506e29fc638d0e0),
  e2254 : S 11 := .congAppFun (e2253) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f),
  e2256 : S 11 := .congPiDom (e2254) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_24167926f3bb228a7254)
]

private def e2259 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2256

private def e2262 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_74d528e1b4fadbd7c894 e2259

declare_private_scoped_replay [
  e2263 : C 7 := .single (e2262),
  e2265 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_84c8444e65c9c171852f),
  e2266 : C 7 := .trans (e2263) (e2265),
  e2267 : C 7 := .trans (e2251) (e2266),
  e2268 : C 7 := .trans (e2267) (e2265),
  e2269 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f),
  e2270 : S 11 := .congPiDom (e2269) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_24167926f3bb228a7254)
]

private def e2273 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2270

private def e2275 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_74d528e1b4fadbd7c894 e2273

declare_private_scoped_replay [
  e2276 : C 7 := .single (e2275),
  e2278 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f037ff81961229cda19e),
  e2279 : C 7 := .trans (e2276) (e2278),
  e2280 : C 7 := .trans (e2268) (e2279),
  e2281 : C 7 := .trans (e2278) (e2278),
  e2282 : C 7 := .trans (e2278) (e2281),
  e2283 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ba34911f0b27be04662c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_529046b42afab1ece74c),
  e2284 : S 12 := .congAppFun (e2283) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5ed7a14626a13a8e2d8f),
  e2285 : S 11 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (e2284)
]

private def e2288 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2285

private def e2290 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_74d528e1b4fadbd7c894 e2288

declare_private_scoped_replay [
  e2291 : C 7 := .single (e2290),
  e2293 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_34e5484d9b6be9329748),
  e2294 : C 7 := .trans (e2291) (e2293),
  e2295 : C 7 := .trans (e2282) (e2294),
  e2296 : C 7 := .trans (e2293) (e2293),
  e2297 : C 7 := .trans (e2296) (e2293),
  e2298 : C 7 := .trans (e2297) (e2293),
  e2299 : C 7 := .trans (e2298) (e2293),
  e2300 : C 7 := .trans (e2295) (e2299),
  e2301 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5ed7a14626a13a8e2d8f),
  e2302 : S 11 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (e2301)
]

private def e2305 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2302

private def e2307 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_74d528e1b4fadbd7c894 e2305

declare_private_scoped_replay [
  e2308 : C 7 := .single (e2307),
  e2310 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3f569567d54db949d2be),
  e2311 : C 7 := .trans (e2308) (e2310),
  e2312 : C 7 := .trans (e2300) (e2311),
  e2313 : C 7 := .trans (e2280) (e2312),
  e2314 : C 7 := .trans (e2252) (e2313),
  e2315 : C 7 := .trans (e2248) (e2314),
  e2316 : C 7 := .trans (e2248) (e2315),
  e2317 : C 7 := .trans (e2310) (e2310),
  e2318 : C 7 := .trans (e2317) (e2310),
  e2319 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8c8fc618452e2baa732) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_abb7c7809fdccfdb450a),
  e2320 : S 11 := .congAppFun (e2319) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f)
]

private def e2322 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_faf2e54f86aee1334471 e2320

private def e2324 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_eae9dd08d03037e01dfa e2322

declare_private_scoped_replay [
  e2325 : C 7 := .single (e2324),
  e2327 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f2214f9d3dfab2057be),
  e2328 : C 7 := .trans (e2325) (e2327),
  e2329 : C 7 := .trans (e2317) (e2328),
  e2330 : C 7 := .trans (e2329) (e2327)
]

private def e2332 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_faf2e54f86aee1334471 e2269

private def e2334 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_eae9dd08d03037e01dfa e2332

declare_private_scoped_replay [
  e2335 : C 7 := .single (e2334),
  e2337 : C 7 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45b963182f28d99eef8a),
  e2338 : C 7 := .trans (e2335) (e2337),
  e2339 : C 7 := .trans (e2330) (e2338),
  e2340 : C 7 := .trans (e2318) (e2339),
  e2341 : C 7 := .trans (e2310) (e2340),
  e2342 : C 7 := .trans (e2316) (e2341),
  e2343 : C 7 := .trans (e2250) (e2342),
  e2344 : S 7 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e2345 : S 7 := .congPiDom (e2344) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a29128a05eed32aa34c6),
  e2346 : C 7 := .single (e2345),
  e2347 : C 7 := .trans (e2337) (e2337),
  e2348 : C 7 := .trans (e2347) (e2337),
  e2349 : S 11 := .congPiDom (e360) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8)
]

private def e2352 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2349

private def e2354 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2626bab8fbc53121cdcc e2352

declare_private_scoped_replay [
  e2355 : C 7 := .single (e2354),
  e2356 : S 11 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (e840)
]

private def e2359 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2356

private def e2361 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2626bab8fbc53121cdcc e2359

declare_private_scoped_replay [
  e2362 : C 7 := .single (e2361),
  e2363 : C 7 := .trans (e2355) (e2362),
  e2364 : C 7 := .trans (e2348) (e2363),
  e2365 : C 7 := .trans (e2337) (e2364),
  e2366 : C 7 := .trans (e2337) (e2365)
]

private def e2368 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_faf2e54f86aee1334471 e360

private def e2370 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_eae9dd08d03037e01dfa e2368

declare_private_scoped_replay [
  e2371 : C 7 := .single (e2370),
  e2372 : C 7 := .trans (e2348) (e2371),
  e2373 : C 7 := .trans (e2337) (e2372),
  e2374 : C 7 := .trans (e2366) (e2373),
  e2375 : C 7 := .trans (e2346) (e2374),
  e2376 : C 7 := .trans (e2348) (e2347),
  e2377 : C 7 := .trans (e2337) (e2376),
  e2378 : C 7 := .trans (e2337) (e2377),
  e2379 : C 7 := .trans (e2348) (e2337),
  e2380 : C 7 := .trans (e2337) (e2379),
  e2381 : C 7 := .trans (e2378) (e2380),
  e2382 : C 7 := .trans (e2337) (e2381),
  e2383 : C 7 := .symm (e2382),
  e2384 : C 7 := .trans (e2375) (e2383),
  e2385 : C 7 := .trans (e2343) (e2384),
  e2386 : T 7 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c0aaf31bbcc06bb12148) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (e2225) (e2229) (e2385),
  e2387 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7055a000b335b678e2ab) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a29128a05eed32aa34c6) (e2386) (e634),
  e2388 : T 11 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e643) (e644),
  e2389 : T 11 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e2388),
  e2390 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e206) (e2389),
  e2391 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e207) (e2390),
  e2392 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e208) (e2391),
  e2393 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (e209) (e2392),
  e2394 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_60ec318a62e44b6c9d5f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_355dea50cdf532962853) (e2387) (e2393),
  e2395 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b54ab3d080b4805429a) (e2394) (e105),
  e2396 : T 7 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61babc0a06ef8aba8578) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463cd5d893fe98804d67) (e2395) (e105),
  e2401 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e685) (e204),
  e2402 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e686) (e2401),
  e2403 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_974c57d820d6c588f1a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bbb562d49f45bcf2e8b9) (e684) (e2402),
  e2404 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e696) (e446),
  e2405 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e702) (e2404),
  e2406 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e1117) (e2405),
  e2407 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e180) (e2406),
  e2408 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9bd29f86e1463753a9b8),
  e2409 : C 8 := .trans (e2408) (e2408),
  e2411 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ae5f11a052ebd24548e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebb2efb119c00b5515c4)
]

private def e2414 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cc3be089fc8af3adfa4d e2411

declare_private_scoped_replay [
  e2415 : C 8 := .single (e2414),
  e2417 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7aa4834f7ac072b7c998),
  e2418 : C 8 := .trans (e2415) (e2417),
  e2419 : C 8 := .trans (e2409) (e2418),
  e2420 : C 8 := .trans (e2417) (e2417),
  e2421 : C 8 := .trans (e2419) (e2420),
  e2422 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8d46f627f24dac493a4),
  e2423 : S 8 := .congPiDom (e2422) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e3b2551c732f9e0a5e08),
  e2424 : C 8 := .single (e2423),
  e2426 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad8aad78414f25d3768d),
  e2427 : C 8 := .trans (e2424) (e2426),
  e2428 : C 8 := .trans (e2421) (e2427),
  e2429 : C 8 := .trans (e2426) (e2426),
  e2430 : C 8 := .trans (e2429) (e2426),
  e2431 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_53c1d43eac36ac100e78) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a36b44bb92e10ccaf8b4)
]

private def e2434 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ce26bd544b5ee64d811f e2431

private def e2437 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e2434

private def e2440 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dfbb220245820792c5af e2437

declare_private_scoped_replay [
  e2441 : C 8 := .single (e2440),
  e2443 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_99626ced2b8967c6618d),
  e2444 : C 8 := .trans (e2441) (e2443),
  e2445 : C 8 := .trans (e2429) (e2444),
  e2446 : C 8 := .trans (e2445) (e2443),
  e2447 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6),
  e2448 : S 12 := .congPiDom (e2447) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_73f995e3d5728ec5fa67)
]

private def e2451 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e2448

private def e2453 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dfbb220245820792c5af e2451

declare_private_scoped_replay [
  e2454 : C 8 := .single (e2453),
  e2456 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b10d2810a08f147a021c),
  e2457 : C 8 := .trans (e2454) (e2456),
  e2458 : C 8 := .trans (e2446) (e2457),
  e2459 : C 8 := .trans (e2456) (e2456),
  e2460 : C 8 := .trans (e2456) (e2459),
  e2461 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7da9e387767e5c47303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_da372274329b48c552e1)
]

private def e2463 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_aefbf283d068eae9da33 e2461

private def e2466 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e2463

private def e2468 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dfbb220245820792c5af e2466

declare_private_scoped_replay [
  e2469 : C 8 := .single (e2468),
  e2471 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af471bc3146205b9cf9d),
  e2472 : C 8 := .trans (e2469) (e2471),
  e2473 : C 8 := .trans (e2460) (e2472),
  e2474 : C 8 := .trans (e2471) (e2471),
  e2475 : C 8 := .trans (e2474) (e2471),
  e2476 : C 8 := .trans (e2475) (e2471),
  e2477 : C 8 := .trans (e2476) (e2471),
  e2478 : C 8 := .trans (e2473) (e2477),
  e2479 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_adda655474ce61997111),
  e2480 : S 12 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (e2479)
]

private def e2483 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e2480

private def e2485 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dfbb220245820792c5af e2483

declare_private_scoped_replay [
  e2486 : C 8 := .single (e2485),
  e2488 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a4d9c9a52f2d4b0df2c0),
  e2489 : C 8 := .trans (e2486) (e2488),
  e2490 : C 8 := .trans (e2478) (e2489),
  e2491 : C 8 := .trans (e2458) (e2490),
  e2492 : C 8 := .trans (e2430) (e2491),
  e2493 : C 8 := .trans (e2426) (e2492),
  e2494 : C 8 := .trans (e2426) (e2493),
  e2495 : C 8 := .trans (e2488) (e2488),
  e2496 : C 8 := .trans (e2495) (e2488),
  e2497 : S 12 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_53c1d43eac36ac100e78) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2f252033ccef6a6a834a),
  e2498 : S 12 := .congAppFun (e2497) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6)
]

private def e2502 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e2498

declare_private_scoped_replay [
  e2503 : C 8 := .single (e2502),
  e2505 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463c4b12c25c7ef810f1),
  e2506 : C 8 := .trans (e2503) (e2505),
  e2507 : C 8 := .trans (e2495) (e2506),
  e2508 : C 8 := .trans (e2507) (e2505)
]

private def e2512 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e2447

declare_private_scoped_replay [
  e2513 : C 8 := .single (e2512),
  e2515 : C 8 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ccf3865b4a3a183587e7),
  e2516 : C 8 := .trans (e2513) (e2515),
  e2517 : C 8 := .trans (e2508) (e2516),
  e2518 : C 8 := .trans (e2496) (e2517),
  e2519 : C 8 := .trans (e2488) (e2518),
  e2520 : C 8 := .trans (e2494) (e2519),
  e2521 : C 8 := .trans (e2428) (e2520),
  e2522 : S 8 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e2523 : S 8 := .congPiDom (e2522) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66c79b412540cefedf76),
  e2524 : C 8 := .single (e2523),
  e2525 : C 8 := .trans (e2515) (e2515),
  e2526 : C 8 := .trans (e2525) (e2515),
  e2527 : S 12 := .congPiDom (e600) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052)
]

private def e2530 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e2527

private def e2532 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0240a748dbf98cecd55d e2530

declare_private_scoped_replay [
  e2533 : C 8 := .single (e2532),
  e2534 : S 12 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (e1069)
]

private def e2537 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e2534

private def e2539 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0240a748dbf98cecd55d e2537

declare_private_scoped_replay [
  e2540 : C 8 := .single (e2539),
  e2541 : C 8 := .trans (e2533) (e2540),
  e2542 : C 8 := .trans (e2526) (e2541),
  e2543 : C 8 := .trans (e2515) (e2542),
  e2544 : C 8 := .trans (e2515) (e2543)
]

private def e2548 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e600

declare_private_scoped_replay [
  e2549 : C 8 := .single (e2548),
  e2550 : C 8 := .trans (e2526) (e2549),
  e2551 : C 8 := .trans (e2515) (e2550),
  e2552 : C 8 := .trans (e2544) (e2551),
  e2553 : C 8 := .trans (e2524) (e2552),
  e2554 : C 8 := .trans (e2526) (e2525),
  e2555 : C 8 := .trans (e2515) (e2554),
  e2556 : C 8 := .trans (e2515) (e2555),
  e2557 : C 8 := .trans (e2526) (e2515),
  e2558 : C 8 := .trans (e2515) (e2557),
  e2559 : C 8 := .trans (e2556) (e2558),
  e2560 : C 8 := .trans (e2515) (e2559),
  e2561 : C 8 := .symm (e2560),
  e2562 : C 8 := .trans (e2553) (e2561),
  e2563 : C 8 := .trans (e2521) (e2562),
  e2564 : T 8 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9bd29f86e1463753a9b8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e2403) (e2407) (e2563),
  e2565 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8d9cb5ddbad2ec36aaf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66c79b412540cefedf76) (e2564) (e883),
  e2566 : T 12 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e891) (e892),
  e2567 : T 12 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e2566),
  e2568 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e447) (e2567),
  e2569 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e448) (e2568),
  e2570 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e449) (e2569),
  e2571 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (e450) (e2570),
  e2572 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f754c0a8c2983401ae9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_955610250762c76cd28b) (e2565) (e2571),
  e2573 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d66039ffdcdc7807553a) (e2572) (e194),
  e2574 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6164f46507e2b2c8afe0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (e2573) (e194),
  e2575 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e2396) (e2574),
  e2577 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed88dce83fa3ae5d4c4a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5185e3c12dc65a8f34dd) (e194) (e194),
  e2582 : T 11 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e205),
  e2583 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e915) (e2582),
  e2584 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e916) (e2583),
  e2585 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eaca7f50007f3218225c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7502c56985a83fa8f0a0) (e914) (e2584),
  e2586 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e925) (e697),
  e2587 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5fcd81028f8a0038e5e4) (e931) (e2586),
  e2588 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b237fdc24d2997bfa210) (e1346) (e2587),
  e2589 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1a28e9d42d7f3e26777) (e400) (e2588),
  e2590 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e154fbed77bbef3e0f01),
  e2591 : C 9 := .trans (e2590) (e2590),
  e2593 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5e1523785aff7d931ca) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9087af0e9d12aeec4897),
  e2594 : S 9 := .congAppFun (e2593) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fe27776f1e5088aaa4fe),
  e2596 : S 9 := .congPiDom (e2594) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c98c69298b2d89d625d),
  e2597 : C 9 := .single (e2596),
  e2599 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f58e9e75585a5879503),
  e2600 : C 9 := .trans (e2597) (e2599),
  e2601 : C 9 := .trans (e2591) (e2600),
  e2602 : C 9 := .trans (e2599) (e2599),
  e2603 : C 9 := .trans (e2601) (e2602),
  e2604 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fe27776f1e5088aaa4fe),
  e2605 : S 9 := .congPiDom (e2604) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c98c69298b2d89d625d),
  e2606 : C 9 := .single (e2605),
  e2608 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8663d38da677c0351422),
  e2609 : C 9 := .trans (e2606) (e2608),
  e2610 : C 9 := .trans (e2603) (e2609),
  e2611 : C 9 := .trans (e2608) (e2608),
  e2612 : C 9 := .trans (e2611) (e2608),
  e2613 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78f21d22a17346004efe) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1aa410e8bf1de9533c9),
  e2614 : S 13 := .congAppFun (e2613) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7),
  e2616 : S 13 := .congPiDom (e2614) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7f370f71cfeea0344b1b)
]

private def e2619 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2616

private def e2622 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6436f59b6c6575b00e1b e2619

declare_private_scoped_replay [
  e2623 : C 9 := .single (e2622),
  e2625 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_69e01dd9add2c78dd470),
  e2626 : C 9 := .trans (e2623) (e2625),
  e2627 : C 9 := .trans (e2611) (e2626),
  e2628 : C 9 := .trans (e2627) (e2625),
  e2629 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7),
  e2630 : S 13 := .congPiDom (e2629) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7f370f71cfeea0344b1b)
]

private def e2633 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2630

private def e2635 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6436f59b6c6575b00e1b e2633

declare_private_scoped_replay [
  e2636 : C 9 := .single (e2635),
  e2638 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8e6cc3855de604803378),
  e2639 : C 9 := .trans (e2636) (e2638),
  e2640 : C 9 := .trans (e2628) (e2639),
  e2641 : C 9 := .trans (e2638) (e2638),
  e2642 : C 9 := .trans (e2638) (e2641),
  e2643 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_73b8f934487872eca53e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_64fc559da80cee27871e),
  e2644 : S 14 := .congAppFun (e2643) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc0f619b93beb35ce0a4),
  e2645 : S 13 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (e2644)
]

private def e2648 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2645

private def e2650 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6436f59b6c6575b00e1b e2648

declare_private_scoped_replay [
  e2651 : C 9 := .single (e2650),
  e2653 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3df9fc7db8282ac6c9aa),
  e2654 : C 9 := .trans (e2651) (e2653),
  e2655 : C 9 := .trans (e2642) (e2654),
  e2656 : C 9 := .trans (e2653) (e2653),
  e2657 : C 9 := .trans (e2656) (e2653),
  e2658 : C 9 := .trans (e2657) (e2653),
  e2659 : C 9 := .trans (e2658) (e2653),
  e2660 : C 9 := .trans (e2655) (e2659),
  e2661 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc0f619b93beb35ce0a4),
  e2662 : S 13 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (e2661)
]

private def e2665 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2662

private def e2667 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6436f59b6c6575b00e1b e2665

declare_private_scoped_replay [
  e2668 : C 9 := .single (e2667),
  e2670 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_aef2ca2a6b936ea8ae8d),
  e2671 : C 9 := .trans (e2668) (e2670),
  e2672 : C 9 := .trans (e2660) (e2671),
  e2673 : C 9 := .trans (e2640) (e2672),
  e2674 : C 9 := .trans (e2612) (e2673),
  e2675 : C 9 := .trans (e2608) (e2674),
  e2676 : C 9 := .trans (e2608) (e2675),
  e2677 : C 9 := .trans (e2670) (e2670),
  e2678 : C 9 := .trans (e2677) (e2670),
  e2679 : S 13 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78f21d22a17346004efe) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d70922f920fc16383e18),
  e2680 : S 13 := .congAppFun (e2679) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7)
]

private def e2682 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a2453454e40e1cc04c6c e2680

private def e2684 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a78d70c9090399479aa0 e2682

declare_private_scoped_replay [
  e2685 : C 9 := .single (e2684),
  e2687 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad4c2d2b4c36e211e5b2),
  e2688 : C 9 := .trans (e2685) (e2687),
  e2689 : C 9 := .trans (e2677) (e2688),
  e2690 : C 9 := .trans (e2689) (e2687)
]

private def e2692 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a2453454e40e1cc04c6c e2629

private def e2694 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a78d70c9090399479aa0 e2692

declare_private_scoped_replay [
  e2695 : C 9 := .single (e2694),
  e2697 : C 9 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e3b30f449fe8d6f8c470),
  e2698 : C 9 := .trans (e2695) (e2697),
  e2699 : C 9 := .trans (e2690) (e2698),
  e2700 : C 9 := .trans (e2678) (e2699),
  e2701 : C 9 := .trans (e2670) (e2700),
  e2702 : C 9 := .trans (e2676) (e2701),
  e2703 : C 9 := .trans (e2610) (e2702),
  e2704 : S 9 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e2705 : S 9 := .congPiDom (e2704) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d1c89b3700d87ae188dc),
  e2706 : C 9 := .single (e2705),
  e2707 : C 9 := .trans (e2697) (e2697),
  e2708 : C 9 := .trans (e2707) (e2697),
  e2709 : S 13 := .congPiDom (e849) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02)
]

private def e2712 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2709

private def e2714 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2f7593aa93f413acf863 e2712

declare_private_scoped_replay [
  e2715 : C 9 := .single (e2714),
  e2716 : S 13 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (e1298)
]

private def e2719 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2716

private def e2721 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2f7593aa93f413acf863 e2719

declare_private_scoped_replay [
  e2722 : C 9 := .single (e2721),
  e2723 : C 9 := .trans (e2715) (e2722),
  e2724 : C 9 := .trans (e2708) (e2723),
  e2725 : C 9 := .trans (e2697) (e2724),
  e2726 : C 9 := .trans (e2697) (e2725)
]

private def e2728 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a2453454e40e1cc04c6c e849

private def e2730 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a78d70c9090399479aa0 e2728

declare_private_scoped_replay [
  e2731 : C 9 := .single (e2730),
  e2732 : C 9 := .trans (e2708) (e2731),
  e2733 : C 9 := .trans (e2697) (e2732),
  e2734 : C 9 := .trans (e2726) (e2733),
  e2735 : C 9 := .trans (e2706) (e2734),
  e2736 : C 9 := .trans (e2708) (e2707),
  e2737 : C 9 := .trans (e2697) (e2736),
  e2738 : C 9 := .trans (e2697) (e2737),
  e2739 : C 9 := .trans (e2708) (e2697),
  e2740 : C 9 := .trans (e2697) (e2739),
  e2741 : C 9 := .trans (e2738) (e2740),
  e2742 : C 9 := .trans (e2697) (e2741),
  e2743 : C 9 := .symm (e2742),
  e2744 : C 9 := .trans (e2735) (e2743),
  e2745 : C 9 := .trans (e2703) (e2744),
  e2746 : T 9 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e154fbed77bbef3e0f01) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (e2585) (e2589) (e2745),
  e2747 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d1c89b3700d87ae188dc) (e2746) (e1112),
  e2748 : T 13 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e1120) (e1121),
  e2749 : T 13 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e2748),
  e2750 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e698) (e2749),
  e2751 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e699) (e2750),
  e2752 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e700) (e2751),
  e2753 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (e701) (e2752),
  e2754 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_457e7c1aa2679ed701ee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b4e97c573d939f7572) (e2747) (e2753),
  e2755 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_942e3b1b8ce4b70c0845) (e2754) (e201),
  e2756 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_58bdea1e3c28d008f853) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e2755) (e201),
  e2757 : T 8 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e2577) (e2756),
  e2762 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e1145) (e446),
  e2763 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e1146) (e2762),
  e2764 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7ec7edf80467edc44ac) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1e77cb36f42c9100d1e) (e1144) (e2763),
  e2765 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e1156) (e926),
  e2766 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e1162) (e2765),
  e2767 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e1572) (e2766),
  e2768 : T 10 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e204) (e2767),
  e2769 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c0ad6a36182aa22d8a29),
  e2770 : C 10 := .trans (e2769) (e2769),
  e2772 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cc7edc238326af0e3cee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_475c000db9bd199af6df),
  e2773 : S 10 := .congAppFun (e2772) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32af9ebf291ed8ef17cf),
  e2775 : S 10 := .congPiDom (e2773) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_da4a375aec2e00b54f57),
  e2776 : C 10 := .single (e2775),
  e2778 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a381c72d13f5b205df38),
  e2779 : C 10 := .trans (e2776) (e2778),
  e2780 : C 10 := .trans (e2770) (e2779),
  e2781 : C 10 := .trans (e2778) (e2778),
  e2782 : C 10 := .trans (e2780) (e2781),
  e2783 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32af9ebf291ed8ef17cf),
  e2784 : S 10 := .congPiDom (e2783) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_da4a375aec2e00b54f57),
  e2785 : C 10 := .single (e2784),
  e2787 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b91374b0f644ded6df16),
  e2788 : C 10 := .trans (e2785) (e2787),
  e2789 : C 10 := .trans (e2782) (e2788),
  e2790 : C 10 := .trans (e2787) (e2787),
  e2791 : C 10 := .trans (e2790) (e2787),
  e2792 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_938297c0822b9302b9c4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9da7ed4482c448caf80e),
  e2793 : S 14 := .congAppFun (e2792) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe),
  e2795 : S 14 := .congPiDom (e2793) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7b276dcec0dc6a8dbedc)
]

private def e2798 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e2795

private def e2801 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6373a9abacb048f4762 e2798

declare_private_scoped_replay [
  e2802 : C 10 := .single (e2801),
  e2804 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91bbab19e9b81795c64a),
  e2805 : C 10 := .trans (e2802) (e2804),
  e2806 : C 10 := .trans (e2790) (e2805),
  e2807 : C 10 := .trans (e2806) (e2804),
  e2808 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe),
  e2809 : S 14 := .congPiDom (e2808) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7b276dcec0dc6a8dbedc)
]

private def e2812 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e2809

private def e2814 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6373a9abacb048f4762 e2812

declare_private_scoped_replay [
  e2815 : C 10 := .single (e2814),
  e2817 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_57d9f36cb385feed4f34),
  e2818 : C 10 := .trans (e2815) (e2817),
  e2819 : C 10 := .trans (e2807) (e2818),
  e2820 : C 10 := .trans (e2817) (e2817),
  e2821 : C 10 := .trans (e2817) (e2820),
  e2822 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f98227b264cbb5dc3d9d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5276658f04e13382bd2a),
  e2823 : S 15 := .congAppFun (e2822) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37149dfc25e428fd546c),
  e2824 : S 14 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d) (e2823)
]

private def e2827 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e2824

private def e2829 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6373a9abacb048f4762 e2827

declare_private_scoped_replay [
  e2830 : C 10 := .single (e2829),
  e2832 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb6174fec739df3504a6),
  e2833 : C 10 := .trans (e2830) (e2832),
  e2834 : C 10 := .trans (e2821) (e2833),
  e2835 : C 10 := .trans (e2832) (e2832),
  e2836 : C 10 := .trans (e2835) (e2832),
  e2837 : C 10 := .trans (e2836) (e2832),
  e2838 : C 10 := .trans (e2837) (e2832),
  e2839 : C 10 := .trans (e2834) (e2838),
  e2840 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eb4228d3dadaeed7e12) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37149dfc25e428fd546c),
  e2841 : S 14 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d) (e2840)
]

private def e2844 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e2841

private def e2846 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6373a9abacb048f4762 e2844

declare_private_scoped_replay [
  e2847 : C 10 := .single (e2846),
  e2849 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c791111009ad70c9270c),
  e2850 : C 10 := .trans (e2847) (e2849),
  e2851 : C 10 := .trans (e2839) (e2850),
  e2852 : C 10 := .trans (e2819) (e2851),
  e2853 : C 10 := .trans (e2791) (e2852),
  e2854 : C 10 := .trans (e2787) (e2853),
  e2855 : C 10 := .trans (e2787) (e2854),
  e2856 : C 10 := .trans (e2849) (e2849),
  e2857 : C 10 := .trans (e2856) (e2849),
  e2858 : S 14 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_938297c0822b9302b9c4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61f6c306fcb0ca95d8bd),
  e2859 : S 14 := .congAppFun (e2858) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe)
]

private def e2863 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e2859

declare_private_scoped_replay [
  e2864 : C 10 := .single (e2863),
  e2866 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_db41209bff5dde7aa954),
  e2867 : C 10 := .trans (e2864) (e2866),
  e2868 : C 10 := .trans (e2856) (e2867),
  e2869 : C 10 := .trans (e2868) (e2866)
]

private def e2873 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e2808

declare_private_scoped_replay [
  e2874 : C 10 := .single (e2873),
  e2876 : C 10 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9bf75fdb2ac613ba6845),
  e2877 : C 10 := .trans (e2874) (e2876),
  e2878 : C 10 := .trans (e2869) (e2877),
  e2879 : C 10 := .trans (e2857) (e2878),
  e2880 : C 10 := .trans (e2849) (e2879),
  e2881 : C 10 := .trans (e2855) (e2880),
  e2882 : C 10 := .trans (e2789) (e2881),
  e2883 : S 10 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e2884 : S 10 := .congPiDom (e2883) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3bf7bc4937b4a8d675),
  e2885 : C 10 := .single (e2884),
  e2886 : C 10 := .trans (e2876) (e2876),
  e2887 : C 10 := .trans (e2886) (e2876),
  e2888 : S 14 := .congPiDom (e1078) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f)
]

private def e2891 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e2888

private def e2893 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_09d4d5b801e53c8f878c e2891

declare_private_scoped_replay [
  e2894 : C 10 := .single (e2893),
  e2895 : S 14 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d) (e1524)
]

private def e2898 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e2895

private def e2900 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_09d4d5b801e53c8f878c e2898

declare_private_scoped_replay [
  e2901 : C 10 := .single (e2900),
  e2902 : C 10 := .trans (e2894) (e2901),
  e2903 : C 10 := .trans (e2887) (e2902),
  e2904 : C 10 := .trans (e2876) (e2903),
  e2905 : C 10 := .trans (e2876) (e2904)
]

private def e2909 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e1078

declare_private_scoped_replay [
  e2910 : C 10 := .single (e2909),
  e2911 : C 10 := .trans (e2887) (e2910),
  e2912 : C 10 := .trans (e2876) (e2911),
  e2913 : C 10 := .trans (e2905) (e2912),
  e2914 : C 10 := .trans (e2885) (e2913),
  e2915 : C 10 := .trans (e2887) (e2886),
  e2916 : C 10 := .trans (e2876) (e2915),
  e2917 : C 10 := .trans (e2876) (e2916),
  e2918 : C 10 := .trans (e2887) (e2876),
  e2919 : C 10 := .trans (e2876) (e2918),
  e2920 : C 10 := .trans (e2917) (e2919),
  e2921 : C 10 := .trans (e2876) (e2920),
  e2922 : C 10 := .symm (e2921),
  e2923 : C 10 := .trans (e2914) (e2922),
  e2924 : C 10 := .trans (e2882) (e2923),
  e2925 : T 10 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c0ad6a36182aa22d8a29) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e2764) (e2768) (e2924),
  e2926 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3bf7bc4937b4a8d675) (e2925) (e1341),
  e2927 : T 14 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e1349) (e1350),
  e2928 : T 14 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e2927),
  e2929 : T 13 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e927) (e2928),
  e2930 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e928) (e2929),
  e2931 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e929) (e2930),
  e2932 : T 10 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (e930) (e2931),
  e2933 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b294f6f5b0947f91e7dc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2edfeff78e8f848ef00f) (e2926) (e2932),
  e2934 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_14a8f79d091054a49f83) (e2933) (e409),
  e2935 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_de0d936cd54f5c2b0737) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (e2934) (e409),
  e2936 : T 9 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e1133) (e2935),
  e2937 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e2757) (e2936),
  e2938 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_740ec890a37b2842695e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_14a0af32c0145b2cf8b7) (e2575) (e2937),
  e2939 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d453b693521a270c561c) (e2218) (e2938),
  e2940 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_217f07fc0d8c07594d0c) (e91) (e2939),
  e2941 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed30faf711b4277b9b7f) (e144) (e2940),
  e2943 : T 9 := .fstElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a26c5e6b4110585c535a) (e201),
  e2947 : T 9 := .sndElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3cf8cf39bd8dcb022fc6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a26c5e6b4110585c535a) (e201),
  e2948 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8a9d15332adb35642721) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_07926061efb71da5e015) (e201) (e2947),
  e2949 : T 9 := .pairIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e2936) (e2943) (e2948),
  e2950 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_14a0af32c0145b2cf8b7) (e2937) (e2949),
  e2951 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d453b693521a270c561c) (e2938) (e2950),
  e2952 : T 6 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_217f07fc0d8c07594d0c) (e2939) (e2951),
  e2953 : T 5 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed30faf711b4277b9b7f) (e2940) (e2952),
  e2954 : T 4 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3985418a8997277ad8ea) (e2941) (e2953),
  e2955 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76efe700037b7cbc1ed5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a0132e7e589211e2d5e) (e2214) (e2954),
  e2956 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b87224409c0fa808c08e) (e2955) (e84),
  e2957 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_09dfea1df22446be66a0) (e2956) (e84),
  e2972 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e181) (e180),
  e2973 : T 6 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e182) (e2972),
  e2974 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e11e484bc56d77ac660e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa43449128fc9673bc03) (e173) (e2973),
  e2975 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e203) (e204),
  e2976 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (e211) (e2975),
  e2977 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (e639) (e2976),
  e2978 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (e155) (e2977),
  e2979 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b87849a278a7e06e7dff),
  e2980 : C 6 := .trans (e2979) (e2979),
  e2982 : S 6 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_def06f6a6eeca489f536) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_07a1d7b4a030d2d416f2)
]

private def e2985 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_143cd933a49d483c5026 e2982

declare_private_scoped_replay [
  e2986 : C 6 := .single (e2985),
  e2988 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c9261219a74d2f05ac24),
  e2989 : C 6 := .trans (e2986) (e2988),
  e2990 : C 6 := .trans (e2980) (e2989),
  e2991 : C 6 := .trans (e2988) (e2988),
  e2992 : C 6 := .trans (e2990) (e2991),
  e2993 : S 6 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0f4a08c893ea38d53fb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c29849df4a7f3412755d),
  e2994 : S 6 := .congPiDom (e2993) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d432664f151582c0a17),
  e2995 : C 6 := .single (e2994),
  e2997 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4d989d7b1f261f1c9228),
  e2998 : C 6 := .trans (e2995) (e2997),
  e2999 : C 6 := .trans (e2992) (e2998),
  e3000 : C 6 := .trans (e2997) (e2997),
  e3001 : C 6 := .trans (e3000) (e2997),
  e3002 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cc7edc238326af0e3cee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05b075e7750afd998d8f)
]

private def e3005 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_354fa0a89f364b180823 e3002

private def e3008 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3005

private def e3011 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_429271a10d01927833ef e3008

declare_private_scoped_replay [
  e3012 : C 6 := .single (e3011),
  e3014 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1aa458b24d012a127bf),
  e3015 : C 6 := .trans (e3012) (e3014),
  e3016 : C 6 := .trans (e3000) (e3015),
  e3017 : C 6 := .trans (e3016) (e3014),
  e3018 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b6263f8b29eb9d152bde),
  e3019 : S 10 := .congPiDom (e3018) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_87efbeb07db02d4cda38)
]

private def e3022 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3019

private def e3024 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_429271a10d01927833ef e3022

declare_private_scoped_replay [
  e3025 : C 6 := .single (e3024),
  e3027 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83596203408b77822497),
  e3028 : C 6 := .trans (e3025) (e3027),
  e3029 : C 6 := .trans (e3017) (e3028),
  e3030 : C 6 := .trans (e3027) (e3027),
  e3031 : C 6 := .trans (e3027) (e3030),
  e3032 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65561d1b7fcbb3a625a4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c1bdd3d0533bd5ac753)
]

private def e3034 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1f3b369a944ea221ea35 e3032

private def e3037 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3034

private def e3039 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_429271a10d01927833ef e3037

declare_private_scoped_replay [
  e3040 : C 6 := .single (e3039),
  e3042 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98c43adc545cfc6e76ba),
  e3043 : C 6 := .trans (e3040) (e3042),
  e3044 : C 6 := .trans (e3031) (e3043),
  e3045 : C 6 := .trans (e3042) (e3042),
  e3046 : C 6 := .trans (e3045) (e3042),
  e3047 : C 6 := .trans (e3046) (e3042),
  e3048 : C 6 := .trans (e3047) (e3042),
  e3049 : C 6 := .trans (e3044) (e3048),
  e3050 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_43b596ae32b4a7f59f6a),
  e3051 : S 10 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e3050)
]

private def e3054 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3051

private def e3056 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_429271a10d01927833ef e3054

declare_private_scoped_replay [
  e3057 : C 6 := .single (e3056),
  e3059 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79a5fd8c3403e91e18eb),
  e3060 : C 6 := .trans (e3057) (e3059),
  e3061 : C 6 := .trans (e3049) (e3060),
  e3062 : C 6 := .trans (e3029) (e3061),
  e3063 : C 6 := .trans (e3001) (e3062),
  e3064 : C 6 := .trans (e2997) (e3063),
  e3065 : C 6 := .trans (e2997) (e3064),
  e3066 : C 6 := .trans (e3059) (e3059),
  e3067 : C 6 := .trans (e3066) (e3059),
  e3068 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cc7edc238326af0e3cee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2c3a73b45b381f28af93),
  e3069 : S 10 := .congAppFun (e3068) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b6263f8b29eb9d152bde)
]

private def e3073 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e3069

declare_private_scoped_replay [
  e3074 : C 6 := .single (e3073),
  e3076 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_942885619084b14fdee4),
  e3077 : C 6 := .trans (e3074) (e3076),
  e3078 : C 6 := .trans (e3066) (e3077),
  e3079 : C 6 := .trans (e3078) (e3076)
]

private def e3083 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e3018

declare_private_scoped_replay [
  e3084 : C 6 := .single (e3083),
  e3086 : C 6 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9db5085ffad2e4b0856a),
  e3087 : C 6 := .trans (e3084) (e3086),
  e3088 : C 6 := .trans (e3079) (e3087),
  e3089 : C 6 := .trans (e3067) (e3088),
  e3090 : C 6 := .trans (e3059) (e3089),
  e3091 : C 6 := .trans (e3065) (e3090),
  e3092 : C 6 := .trans (e2999) (e3091),
  e3093 : S 6 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840),
  e3094 : S 6 := .congPiDom (e3093) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6e872420dce694944953),
  e3095 : C 6 := .single (e3094),
  e3096 : C 6 := .trans (e3086) (e3086),
  e3097 : C 6 := .trans (e3096) (e3086),
  e3098 : S 10 := .congPiDom (e2883) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9)
]

private def e3101 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3098

private def e3103 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_63b40ff295ebaaf963f8 e3101

declare_private_scoped_replay [
  e3104 : C 6 := .single (e3103),
  e3105 : S 10 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e591)
]

private def e3108 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3105

private def e3110 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_63b40ff295ebaaf963f8 e3108

declare_private_scoped_replay [
  e3111 : C 6 := .single (e3110),
  e3112 : C 6 := .trans (e3104) (e3111),
  e3113 : C 6 := .trans (e3097) (e3112),
  e3114 : C 6 := .trans (e3086) (e3113),
  e3115 : C 6 := .trans (e3086) (e3114)
]

private def e3119 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e2883

declare_private_scoped_replay [
  e3120 : C 6 := .single (e3119),
  e3121 : C 6 := .trans (e3097) (e3120),
  e3122 : C 6 := .trans (e3086) (e3121),
  e3123 : C 6 := .trans (e3115) (e3122),
  e3124 : C 6 := .trans (e3095) (e3123),
  e3125 : C 6 := .trans (e3097) (e3096),
  e3126 : C 6 := .trans (e3086) (e3125),
  e3127 : C 6 := .trans (e3086) (e3126),
  e3128 : C 6 := .trans (e3097) (e3086),
  e3129 : C 6 := .trans (e3086) (e3128),
  e3130 : C 6 := .trans (e3127) (e3129),
  e3131 : C 6 := .trans (e3086) (e3130),
  e3132 : C 6 := .symm (e3131),
  e3133 : C 6 := .trans (e3124) (e3132),
  e3134 : C 6 := .trans (e3092) (e3133),
  e3135 : T 6 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b87849a278a7e06e7dff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (e2974) (e2978) (e3134),
  e3136 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e90387a90b9c8c3c4369) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6e872420dce694944953) (e3135) (e394),
  e3137 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (e400) (e204),
  e3138 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e399) (e3137),
  e3139 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e105) (e3138),
  e3140 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e174) (e3139),
  e3141 : T 10 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e410) (e411),
  e3142 : T 10 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (e3141),
  e3143 : T 9 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (e3137) (e3142),
  e3144 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (e3138) (e3143),
  e3145 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (e3139) (e3144),
  e3146 : T 6 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (e3140) (e3145),
  e3147 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_569d8f7902f0377d05f7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1edfeaf482acab581d3e) (e3136) (e3146),
  e3148 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6d27501b0eb014630e09) (e3147) (e98),
  e3149 : T 6 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea1e125d0ec89812d6af) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0f4a08c893ea38d53fb) (e3148) (e98),
  e3150 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e3149) (e2396),
  e3151 : T 6 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (e3150),
  e3152 : T 5 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e156) (e3151),
  e3153 : T 4 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e157) (e3152),
  e3154 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_89527f5dfaa1127aa13d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76dc3e2382c3319235d6) (e154) (e3153),
  e3162 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d605eaa8fe553c607b85) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (e2573) (e194),
  e3163 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e27d476541af3f543f0a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e2755) (e201),
  e3164 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e3162) (e3163),
  e3165 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c3236b8af09bfef25606) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (e2934) (e409),
  e3166 : T 9 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e1133) (e3165),
  e3170 : T 13 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e697),
  e3171 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e1372) (e3170),
  e3172 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e1373) (e3171),
  e3173 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a242157d2a1bd1ea4303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4b5356b75b8b8a00e7b3) (e1371) (e3172),
  e3174 : T 15 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e1157) (e1383),
  e3175 : T 14 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e1382) (e3174),
  e3176 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e892) (e3175),
  e3177 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e1162) (e3176),
  e3178 : T 14 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (e1382) (e1157),
  e3179 : T 13 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5fcd81028f8a0038e5e4) (e1388) (e3178),
  e3180 : T 12 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b237fdc24d2997bfa210) (e3177) (e3179),
  e3181 : T 11 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eca3dc2b6caf4867e1d4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1a28e9d42d7f3e26777) (e205) (e3180),
  e3182 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3bab1b502735210f7920),
  e3183 : C 11 := .trans (e3182) (e3182),
  e3184 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8c8fc618452e2baa732) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2eaee24c6d721e8df837),
  e3185 : S 11 := .congAppFun (e3184) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6e12c6825f2cf9ea459),
  e3187 : S 11 := .congPiDom (e3185) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d69d07814c51170bd89f),
  e3188 : C 11 := .single (e3187),
  e3190 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cea14689bfd72867a7b0),
  e3191 : C 11 := .trans (e3188) (e3190),
  e3192 : C 11 := .trans (e3183) (e3191),
  e3193 : C 11 := .trans (e3190) (e3190),
  e3194 : C 11 := .trans (e3192) (e3193),
  e3195 : S 11 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6e12c6825f2cf9ea459),
  e3196 : S 11 := .congPiDom (e3195) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d69d07814c51170bd89f),
  e3197 : C 11 := .single (e3196),
  e3199 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_899cb3083a50114d01a8),
  e3200 : C 11 := .trans (e3197) (e3199),
  e3201 : C 11 := .trans (e3194) (e3200),
  e3202 : C 11 := .trans (e3199) (e3199),
  e3203 : C 11 := .trans (e3202) (e3199),
  e3204 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56a9fec14cedcff48cd7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04a708e769f1cada2490),
  e3205 : S 15 := .congAppFun (e3204) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb),
  e3207 : S 15 := .congPiDom (e3205) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_077f429b0f34175c291f)
]

private def e3210 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3207

private def e3213 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_70855006561a23ec1317 e3210

declare_private_scoped_replay [
  e3214 : C 11 := .single (e3213),
  e3216 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c301c4397f810c69445c),
  e3217 : C 11 := .trans (e3214) (e3216),
  e3218 : C 11 := .trans (e3202) (e3217),
  e3219 : C 11 := .trans (e3218) (e3216),
  e3220 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c29adbab43852c2623f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb),
  e3221 : S 15 := .congPiDom (e3220) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_077f429b0f34175c291f)
]

private def e3224 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3221

private def e3226 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_70855006561a23ec1317 e3224

declare_private_scoped_replay [
  e3227 : C 11 := .single (e3226),
  e3229 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f527c5282a0f6a594e2e),
  e3230 : C 11 := .trans (e3227) (e3229),
  e3231 : C 11 := .trans (e3219) (e3230),
  e3232 : C 11 := .trans (e3229) (e3229),
  e3233 : C 11 := .trans (e3229) (e3232),
  e3235 : S 16 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_42861d73735014093419) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dba10e79403fd13bc086),
  e3236 : S 16 := .congAppFun (e3235) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582e857bd844c7a930da),
  e3237 : S 15 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82) (e3236)
]

private def e3240 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3237

private def e3242 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_70855006561a23ec1317 e3240

declare_private_scoped_replay [
  e3243 : C 11 := .single (e3242),
  e3245 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f59fedd5031a82cbbf2b),
  e3246 : C 11 := .trans (e3243) (e3245),
  e3247 : C 11 := .trans (e3233) (e3246),
  e3248 : C 11 := .trans (e3245) (e3245),
  e3249 : C 11 := .trans (e3248) (e3245),
  e3250 : C 11 := .trans (e3249) (e3245),
  e3251 : C 11 := .trans (e3250) (e3245),
  e3252 : C 11 := .trans (e3247) (e3251),
  e3254 : S 16 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a1520984194c4efd805) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582e857bd844c7a930da),
  e3255 : S 15 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82) (e3254)
]

private def e3258 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3255

private def e3260 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_70855006561a23ec1317 e3258

declare_private_scoped_replay [
  e3261 : C 11 := .single (e3260),
  e3263 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e5d08cffb6c1fbd721d),
  e3264 : C 11 := .trans (e3261) (e3263),
  e3265 : C 11 := .trans (e3252) (e3264),
  e3266 : C 11 := .trans (e3231) (e3265),
  e3267 : C 11 := .trans (e3203) (e3266),
  e3268 : C 11 := .trans (e3199) (e3267),
  e3269 : C 11 := .trans (e3199) (e3268),
  e3270 : C 11 := .trans (e3263) (e3263),
  e3271 : C 11 := .trans (e3270) (e3263),
  e3273 : S 15 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56a9fec14cedcff48cd7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf6e488ca34133c21eec),
  e3274 : S 15 := .congAppFun (e3273) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb)
]

private def e3276 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da7a244e4a461ca8f2f5 e3274

private def e3278 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ab05a5bd88730d93d96f e3276

declare_private_scoped_replay [
  e3279 : C 11 := .single (e3278),
  e3281 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_30e6a04d6bdaa2c6b64d),
  e3282 : C 11 := .trans (e3279) (e3281),
  e3283 : C 11 := .trans (e3270) (e3282),
  e3284 : C 11 := .trans (e3283) (e3281)
]

private def e3286 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da7a244e4a461ca8f2f5 e3220

private def e3288 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ab05a5bd88730d93d96f e3286

declare_private_scoped_replay [
  e3289 : C 11 := .single (e3288),
  e3291 : C 11 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c5dbfe09094c42cefd7d),
  e3292 : C 11 := .trans (e3289) (e3291),
  e3293 : C 11 := .trans (e3284) (e3292),
  e3294 : C 11 := .trans (e3271) (e3293),
  e3295 : C 11 := .trans (e3263) (e3294),
  e3296 : C 11 := .trans (e3269) (e3295),
  e3297 : C 11 := .trans (e3201) (e3296),
  e3298 : S 11 := .congPiDom (e360) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6806caf1582d938d9203),
  e3299 : C 11 := .single (e3298),
  e3300 : C 11 := .trans (e3291) (e3291),
  e3301 : C 11 := .trans (e3300) (e3291),
  e3302 : S 15 := .congPiDom (e1307) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c29adbab43852c2623f)
]

private def e3305 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3302

private def e3308 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_642707055fd1a2e4283b e3305

declare_private_scoped_replay [
  e3309 : C 11 := .single (e3308),
  e3310 : S 16 := .head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd),
  e3311 : S 15 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82) (e3310)
]

private def e3314 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3311

private def e3316 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_642707055fd1a2e4283b e3314

declare_private_scoped_replay [
  e3317 : C 11 := .single (e3316),
  e3318 : C 11 := .trans (e3309) (e3317),
  e3319 : C 11 := .trans (e3301) (e3318),
  e3320 : C 11 := .trans (e3291) (e3319),
  e3321 : C 11 := .trans (e3291) (e3320)
]

private def e3323 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da7a244e4a461ca8f2f5 e1307

private def e3325 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ab05a5bd88730d93d96f e3323

declare_private_scoped_replay [
  e3326 : C 11 := .single (e3325),
  e3327 : C 11 := .trans (e3301) (e3326),
  e3328 : C 11 := .trans (e3291) (e3327),
  e3329 : C 11 := .trans (e3321) (e3328),
  e3330 : C 11 := .trans (e3299) (e3329),
  e3331 : C 11 := .trans (e3301) (e3300),
  e3332 : C 11 := .trans (e3291) (e3331),
  e3333 : C 11 := .trans (e3291) (e3332),
  e3334 : C 11 := .trans (e3301) (e3291),
  e3335 : C 11 := .trans (e3291) (e3334),
  e3336 : C 11 := .trans (e3333) (e3335),
  e3337 : C 11 := .trans (e3291) (e3336),
  e3338 : C 11 := .symm (e3337),
  e3339 : C 11 := .trans (e3330) (e3338),
  e3340 : C 11 := .trans (e3297) (e3339),
  e3341 : T 11 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3bab1b502735210f7920) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (e3173) (e3181) (e3340),
  e3342 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6806caf1582d938d9203) (e3341) (e1567),
  e3343 : T 15 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e1575) (e1576),
  e3344 : T 15 := .cumul (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e3343),
  e3345 : T 14 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7646540dd7e659fc407) (e1158) (e3344),
  e3346 : T 13 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1d07338c040d26dff49) (e1159) (e3345),
  e3347 : T 12 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7e6cb354a8df3738086) (e1160) (e3346),
  e3348 : T 11 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_088ec0f4742a888f4d7e) (e1161) (e3347),
  e3349 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eb92b847aba15e06319) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7c34b2caceb9e7e9be7) (e3342) (e3348),
  e3350 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3aae42e08117325f8f16) (e3349) (e411),
  e3351 : T 11 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17d93a2bc00a94892c2c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (e3350) (e411),
  e3352 : T 10 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e410) (e3351),
  e3353 : T 9 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e3166) (e3352),
  e3354 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f1549bf852781838d6c5) (e3164) (e3353),
  e3355 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c772fe621a1375eb824) (e179) (e3354),
  e3356 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5642d04a54cecaaea919) (e98) (e3355),
  e3357 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_751110256ad19670d29c) (e662) (e3356),
  e3359 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_369043ee55c31306fc04) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (e2573) (e194),
  e3360 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_41dd040c100b76251cb9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e2755) (e201),
  e3361 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e3359) (e3360),
  e3362 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (e179) (e3361),
  e3363 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8ff6182553f1ec326b3b) (e174) (e3362),
  e3364 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_443ac7106a81a478d351) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51eec7f52bc4a38ae682) (e3357) (e3363),
  e3365 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4dac8117c17dc24f091f) (e665) (e3364),
  e3366 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_71a23abde25460919e7a),
  e3367 : C 4 := .trans (e3366) (e3366),
  e3368 : C 4 := .trans (e3367) (e3366),
  e3369 : C 4 := .trans (e3366) (e3367),
  e3370 : C 4 := .trans (e3368) (e3369),
  e3371 : C 4 := .trans (e3370) (e3368),
  e3372 : C 4 := .trans (e3371) (e3366),
  e3373 : C 4 := .trans (e3372) (e3366),
  e3374 : C 4 := .trans (e3373) (e3373),
  e3375 : C 4 := .trans (e3374) (e3366),
  e3377 : S 4 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_84120a1e0a0ba545efc5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_82a2893d012540d0191a),
  e3378 : S 4 := .congAppFun (e3377) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c85be851750b97e18c4),
  e3380 : S 4 := .congPiDom (e3378) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66f544684c4d55cbd81c),
  e3381 : C 4 := .single (e3380),
  e3383 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_22e6f84bd1ce14e1b37c),
  e3384 : C 4 := .trans (e3383) (e3383),
  e3385 : C 4 := .trans (e3384) (e3383),
  e3386 : C 4 := .trans (e3383) (e3384),
  e3387 : C 4 := .trans (e3385) (e3386),
  e3388 : C 4 := .trans (e3387) (e3385),
  e3389 : C 4 := .trans (e3388) (e3383),
  e3390 : C 4 := .trans (e3389) (e3383),
  e3391 : C 4 := .trans (e3390) (e3390),
  e3392 : C 4 := .trans (e3381) (e3391),
  e3393 : C 4 := .trans (e3375) (e3392),
  e3394 : C 4 := .trans (e3393) (e3384),
  e3396 : S 4 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8bc7664173f3461ddfb2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c85be851750b97e18c4),
  e3397 : S 4 := .congPiDom (e3396) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66f544684c4d55cbd81c),
  e3398 : C 4 := .single (e3397),
  e3400 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ef6b9d46e58c26b809f),
  e3401 : C 4 := .trans (e3400) (e3400),
  e3402 : C 4 := .trans (e3401) (e3400),
  e3403 : C 4 := .trans (e3400) (e3401),
  e3404 : C 4 := .trans (e3402) (e3403),
  e3405 : C 4 := .trans (e3404) (e3402),
  e3406 : C 4 := .trans (e3405) (e3400),
  e3407 : C 4 := .trans (e3406) (e3401)
]

private def e3408 : decoder.Code 4 :=
.declared ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 6)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3]⟩

declare_private_scoped_replay [
  e3409 : S 4 := .root (e3408),
  e3411 : S 4 := .congPiDom (e3409) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_93ae023dc5aceab96416),
  e3412 : S 4 := .congPiDom (e3411) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66f544684c4d55cbd81c),
  e3413 : C 4 := .single (e3412),
  e3415 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_35cbf2b3f52fbe9fb93a),
  e3416 : C 4 := .trans (e3415) (e3415),
  e3417 : C 4 := .trans (e3415) (e3416),
  e3418 : C 4 := .trans (e3413) (e3417),
  e3419 : C 4 := .trans (e3407) (e3418),
  e3420 : C 4 := .trans (e3416) (e3415),
  e3421 : C 4 := .trans (e3420) (e3417),
  e3422 : C 4 := .trans (e3421) (e3420),
  e3423 : C 4 := .trans (e3422) (e3415),
  e3424 : C 4 := .trans (e3423) (e3416)
]

private def e3425 : decoder.Code 5 :=
.declared ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 7)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩

declare_private_scoped_replay [
  e3426 : S 5 := .root (e3425),
  e3427 : S 4 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4ef2ce4b89eded36da33) (e3426),
  e3428 : S 4 := .congPiDom (e3427) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66f544684c4d55cbd81c),
  e3429 : C 4 := .single (e3428),
  e3431 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_590850bed74d2b43868d),
  e3432 : C 4 := .trans (e3431) (e3431),
  e3433 : C 4 := .trans (e3431) (e3432),
  e3434 : C 4 := .trans (e3429) (e3433),
  e3435 : C 4 := .trans (e3424) (e3434),
  e3436 : C 4 := .trans (e3419) (e3435),
  e3437 : C 4 := .trans (e3398) (e3436),
  e3438 : C 4 := .trans (e3394) (e3437),
  e3439 : C 4 := .trans (e3432) (e3431),
  e3440 : C 4 := .trans (e3439) (e3433),
  e3441 : C 4 := .trans (e3440) (e3439),
  e3442 : C 4 := .trans (e3441) (e3431),
  e3443 : C 4 := .trans (e3442) (e3431),
  e3444 : C 4 := .trans (e3443) (e3443),
  e3445 : C 4 := .trans (e3444) (e3431),
  e3447 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0eff06765e6a4c22fa1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e93106dbc2bfff46a368),
  e3448 : S 8 := .congAppFun (e3447) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44),
  e3450 : S 8 := .congPiDom (e3448) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c4a63f9fd7d7e76202b)
]

private def e3453 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3450

private def e3456 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3453

declare_private_scoped_replay [
  e3457 : C 4 := .single (e3456),
  e3459 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0078b98598dd8acf25ae),
  e3460 : C 4 := .trans (e3459) (e3459),
  e3461 : C 4 := .trans (e3460) (e3459),
  e3462 : C 4 := .trans (e3459) (e3460),
  e3463 : C 4 := .trans (e3461) (e3462),
  e3464 : C 4 := .trans (e3463) (e3461),
  e3465 : C 4 := .trans (e3464) (e3459),
  e3466 : C 4 := .trans (e3465) (e3459),
  e3467 : C 4 := .trans (e3466) (e3466),
  e3468 : C 4 := .trans (e3457) (e3467),
  e3469 : C 4 := .trans (e3445) (e3468),
  e3470 : C 4 := .trans (e3469) (e3459),
  e3472 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f344cfca29b5b23dcead) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44),
  e3473 : S 8 := .congPiDom (e3472) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c4a63f9fd7d7e76202b)
]

private def e3476 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3473

private def e3478 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3476

declare_private_scoped_replay [
  e3479 : C 4 := .single (e3478),
  e3481 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39ce7731a1f60e65ab49),
  e3482 : C 4 := .trans (e3481) (e3481),
  e3483 : C 4 := .trans (e3482) (e3481),
  e3484 : C 4 := .trans (e3481) (e3482),
  e3485 : C 4 := .trans (e3483) (e3484),
  e3486 : C 4 := .trans (e3485) (e3483),
  e3487 : C 4 := .trans (e3486) (e3481),
  e3488 : C 4 := .trans (e3487) (e3481),
  e3489 : C 4 := .trans (e3488) (e3488),
  e3490 : C 4 := .trans (e3479) (e3489),
  e3491 : C 4 := .trans (e3470) (e3490),
  e3492 : C 4 := .trans (e3489) (e3482),
  e3495 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4188421e1a7d6c66042d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_44030ca211a2a92d0431),
  e3496 : S 9 := .congAppFun (e3495) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_93ab7058ba75994f43b7),
  e3497 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b2150a2d60fb9f5302) (e3496)
]

private def e3500 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3497

private def e3502 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3500

declare_private_scoped_replay [
  e3503 : C 4 := .single (e3502),
  e3505 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ac010d6c486459156d59),
  e3506 : C 4 := .trans (e3505) (e3505),
  e3507 : C 4 := .trans (e3506) (e3505),
  e3508 : C 4 := .trans (e3505) (e3506),
  e3509 : C 4 := .trans (e3507) (e3508),
  e3510 : C 4 := .trans (e3509) (e3507),
  e3511 : C 4 := .trans (e3510) (e3506),
  e3512 : C 4 := .trans (e3511) (e3505),
  e3513 : C 4 := .trans (e3512) (e3512),
  e3514 : C 4 := .trans (e3503) (e3513),
  e3515 : C 4 := .trans (e3492) (e3514),
  e3516 : C 4 := .trans (e3507) (e3505),
  e3517 : C 4 := .trans (e3516) (e3505),
  e3518 : C 4 := .trans (e3515) (e3517),
  e3520 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8dfd890288d3fcce5293) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_93ab7058ba75994f43b7),
  e3521 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b2150a2d60fb9f5302) (e3520)
]

private def e3524 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3521

private def e3526 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3524

declare_private_scoped_replay [
  e3527 : C 4 := .single (e3526),
  e3529 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ec86057d08b22890ddd1),
  e3530 : C 4 := .trans (e3529) (e3529),
  e3531 : C 4 := .trans (e3530) (e3529),
  e3532 : C 4 := .trans (e3529) (e3530),
  e3533 : C 4 := .trans (e3531) (e3532),
  e3534 : C 4 := .trans (e3533) (e3531),
  e3535 : C 4 := .trans (e3534) (e3530),
  e3536 : C 4 := .trans (e3531) (e3529),
  e3537 : C 4 := .trans (e3536) (e3529),
  e3538 : C 4 := .trans (e3535) (e3537)
]

private def e3539 : decoder.Code 9 :=
.declared ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 11)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩

private def e3540 : S 9 :=
.root (e3539)

private def e3543 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_49d8dc4eb5582c38886c e3540

private def e3546 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3543

private def e3548 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3546

declare_private_scoped_replay [
  e3549 : C 4 := .single (e3548),
  e3551 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5b93780d024503a926d),
  e3552 : C 4 := .trans (e3551) (e3551),
  e3553 : C 4 := .trans (e3552) (e3551),
  e3554 : C 4 := .trans (e3553) (e3551)
]

private def e3557 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e802e4e3f00a94194b89 e1806

private def e3560 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3557

private def e3562 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3560

declare_private_scoped_replay [
  e3563 : C 4 := .single (e3562),
  e3565 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7c5bc0b332fe5ef1d3ce),
  e3566 : C 4 := .trans (e3565) (e3565),
  e3567 : C 4 := .trans (e3566) (e3565),
  e3568 : C 4 := .trans (e3563) (e3567),
  e3569 : C 4 := .trans (e3554) (e3568),
  e3570 : C 4 := .trans (e3569) (e3565)
]

private def e3573 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e802e4e3f00a94194b89 e1826

private def e3576 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3573

private def e3578 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3576

declare_private_scoped_replay [
  e3579 : C 4 := .single (e3578),
  e3581 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1ce87a7fda4308fd7b01),
  e3582 : C 4 := .trans (e3581) (e3581),
  e3583 : C 4 := .trans (e3582) (e3581),
  e3584 : C 4 := .trans (e3579) (e3583),
  e3585 : C 4 := .trans (e3570) (e3584),
  e3586 : C 4 := .trans (e3585) (e3581)
]

private def e3589 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e802e4e3f00a94194b89 e1844

private def e3592 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3589

private def e3594 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3592

declare_private_scoped_replay [
  e3595 : C 4 := .single (e3594),
  e3597 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f21eb40853d8825a62c5),
  e3598 : C 4 := .trans (e3597) (e3597),
  e3599 : C 4 := .trans (e3598) (e3597),
  e3600 : C 4 := .trans (e3595) (e3599),
  e3601 : C 4 := .trans (e3586) (e3600),
  e3602 : C 4 := .trans (e3597) (e3598),
  e3603 : C 4 := .trans (e3599) (e3602),
  e3604 : C 4 := .trans (e3603) (e3599),
  e3605 : C 4 := .trans (e3604) (e3597),
  e3606 : C 4 := .trans (e3605) (e3597),
  e3607 : C 4 := .trans (e3601) (e3606),
  e3608 : S 9 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_089d27026a3bb50d9612) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e44fc4ff9a062b8f1283)
]

private def e3610 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_49d8dc4eb5582c38886c e3608

private def e3613 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3610

private def e3615 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3613

declare_private_scoped_replay [
  e3616 : C 4 := .single (e3615),
  e3618 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f978bdf223e7641389c),
  e3619 : C 4 := .trans (e3618) (e3618),
  e3620 : C 4 := .trans (e3619) (e3618),
  e3621 : C 4 := .trans (e3618) (e3619),
  e3622 : C 4 := .trans (e3620) (e3621),
  e3623 : C 4 := .trans (e3622) (e3620),
  e3624 : C 4 := .trans (e3623) (e3618),
  e3625 : C 4 := .trans (e3624) (e3618),
  e3626 : C 4 := .trans (e3619) (e3625),
  e3627 : C 4 := .trans (e3616) (e3626),
  e3628 : C 4 := .trans (e3607) (e3627),
  e3629 : C 4 := .trans (e3549) (e3628),
  e3630 : C 4 := .trans (e3538) (e3629),
  e3631 : C 4 := .trans (e3623) (e3619),
  e3632 : C 4 := .trans (e3620) (e3618),
  e3633 : C 4 := .trans (e3632) (e3618),
  e3634 : C 4 := .trans (e3631) (e3633)
]

private def e3636 : decoder.Code 10 :=
.declared ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12)
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9]⟩

private def e3637 : S 10 :=
.root (e3636)

private def e3639 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae7e50291a6821476929 e3637

private def e3642 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3639

private def e3644 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3642

declare_private_scoped_replay [
  e3645 : C 4 := .single (e3644),
  e3647 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37da983cc9efcfc71348),
  e3648 : C 4 := .trans (e3647) (e3647),
  e3649 : C 4 := .trans (e3648) (e3647),
  e3650 : C 4 := .trans (e3649) (e3647)
]

private def e3653 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b0ec6cb7608c1bfcab0f e1915

private def e3654 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b2150a2d60fb9f5302) (e3653)

private def e3657 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3654

private def e3659 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3657

declare_private_scoped_replay [
  e3660 : C 4 := .single (e3659),
  e3662 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f8bf19577d63b33accc3),
  e3663 : C 4 := .trans (e3662) (e3662),
  e3664 : C 4 := .trans (e3663) (e3662),
  e3665 : C 4 := .trans (e3660) (e3664),
  e3666 : C 4 := .trans (e3650) (e3665),
  e3667 : C 4 := .trans (e3666) (e3662)
]

private def e3669 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b0ec6cb7608c1bfcab0f e1935

private def e3670 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b2150a2d60fb9f5302) (e3669)

private def e3673 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3670

private def e3675 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3673

declare_private_scoped_replay [
  e3676 : C 4 := .single (e3675),
  e3678 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ae41271a3b532118fc2),
  e3679 : C 4 := .trans (e3678) (e3678),
  e3680 : C 4 := .trans (e3679) (e3678),
  e3681 : C 4 := .trans (e3676) (e3680),
  e3682 : C 4 := .trans (e3667) (e3681),
  e3683 : C 4 := .trans (e3682) (e3678)
]

private def e3685 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b0ec6cb7608c1bfcab0f e1953

private def e3686 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b2150a2d60fb9f5302) (e3685)

private def e3689 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3686

private def e3691 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3689

declare_private_scoped_replay [
  e3692 : C 4 := .single (e3691),
  e3694 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8cb0511d84d36635f5da),
  e3695 : C 4 := .trans (e3694) (e3694),
  e3696 : C 4 := .trans (e3695) (e3694),
  e3697 : C 4 := .trans (e3692) (e3696),
  e3698 : C 4 := .trans (e3683) (e3697),
  e3699 : C 4 := .trans (e3694) (e3695),
  e3700 : C 4 := .trans (e3696) (e3699),
  e3701 : C 4 := .trans (e3700) (e3696),
  e3702 : C 4 := .trans (e3701) (e3694),
  e3703 : C 4 := .trans (e3702) (e3694),
  e3704 : C 4 := .trans (e3698) (e3703),
  e3705 : S 10 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcb21dd51d62b76623ef) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_de9ad929c7efa7db1993)
]

private def e3707 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae7e50291a6821476929 e3705

private def e3710 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3707

private def e3712 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149a821ce04ca3cc8904 e3710

declare_private_scoped_replay [
  e3713 : C 4 := .single (e3712),
  e3715 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_09f815b3b935dcc1aeef),
  e3716 : C 4 := .trans (e3715) (e3715),
  e3717 : C 4 := .trans (e3716) (e3715),
  e3718 : C 4 := .trans (e3715) (e3716),
  e3719 : C 4 := .trans (e3717) (e3718),
  e3720 : C 4 := .trans (e3719) (e3717),
  e3721 : C 4 := .trans (e3720) (e3715),
  e3722 : C 4 := .trans (e3721) (e3715),
  e3723 : C 4 := .trans (e3716) (e3722),
  e3724 : C 4 := .trans (e3713) (e3723),
  e3725 : C 4 := .trans (e3704) (e3724),
  e3726 : C 4 := .trans (e3645) (e3725),
  e3727 : C 4 := .trans (e3634) (e3726),
  e3728 : C 4 := .trans (e3630) (e3727),
  e3729 : C 4 := .trans (e3527) (e3728),
  e3730 : C 4 := .trans (e3518) (e3729),
  e3731 : C 4 := .trans (e3491) (e3730),
  e3732 : C 4 := .trans (e3439) (e3731),
  e3733 : C 4 := .trans (e3431) (e3732),
  e3734 : C 4 := .trans (e3431) (e3733),
  e3735 : C 4 := .trans (e3722) (e3722),
  e3736 : C 4 := .trans (e3735) (e3715),
  e3738 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0eff06765e6a4c22fa1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f53fa47f7bbcf2b1a226),
  e3739 : S 8 := .congAppFun (e3738) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44)
]

private def e3741 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e3739

private def e3743 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a8014ee4d3595b6acb7f e3741

declare_private_scoped_replay [
  e3744 : C 4 := .single (e3743),
  e3746 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c01a4984e1c84d7d19d),
  e3747 : C 4 := .trans (e3746) (e3746),
  e3748 : C 4 := .trans (e3747) (e3746),
  e3749 : C 4 := .trans (e3746) (e3747),
  e3750 : C 4 := .trans (e3748) (e3749),
  e3751 : C 4 := .trans (e3750) (e3748),
  e3752 : C 4 := .trans (e3751) (e3746),
  e3753 : C 4 := .trans (e3752) (e3746),
  e3754 : C 4 := .trans (e3753) (e3753),
  e3755 : C 4 := .trans (e3744) (e3754),
  e3756 : C 4 := .trans (e3736) (e3755),
  e3757 : C 4 := .trans (e3756) (e3746),
  e3759 : S 8 := .betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4445239a7d496712b75c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44)
]

private def e3761 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e3759

private def e3763 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a8014ee4d3595b6acb7f e3761

declare_private_scoped_replay [
  e3764 : C 4 := .single (e3763),
  e3766 : C 4 := .refl (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb66a7cc1866740ebbeb),
  e3767 : C 4 := .trans (e3766) (e3766),
  e3768 : C 4 := .trans (e3767) (e3766),
  e3769 : C 4 := .trans (e3766) (e3767),
  e3770 : C 4 := .trans (e3768) (e3769),
  e3771 : C 4 := .trans (e3770) (e3768),
  e3772 : C 4 := .trans (e3771) (e3766),
  e3773 : C 4 := .trans (e3772) (e3766),
  e3774 : C 4 := .trans (e3773) (e3773),
  e3775 : C 4 := .trans (e3764) (e3774),
  e3776 : C 4 := .trans (e3757) (e3775),
  e3777 : C 4 := .trans (e3717) (e3776),
  e3778 : C 4 := .trans (e3715) (e3777),
  e3779 : C 4 := .trans (e3734) (e3778),
  e3780 : C 4 := .trans (e3438) (e3779),
  e3781 : C 4 := .trans (e3769) (e3769),
  e3782 : S 9 := .congLam (e2883)
]

private def e3786 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_82d78296a04d5f6732a1 e3782

private def e3788 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_877102d809db58b3befb e3786

declare_private_scoped_replay [
  e3789 : S 8 := .congPiDom (e3788) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4061c059fb13ad753bf9),
  e3791 : S 8 := .congPiDom (e3789) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_42e9eb810cf9468eec97)
]

private def e3794 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3791

private def e3797 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f21417b5550005bc1ea9 e3794

declare_private_scoped_replay [
  e3798 : C 4 := .single (e3797),
  e3799 : C 4 := .trans (e3767) (e3798),
  e3800 : C 4 := .trans (e3799) (e3769),
  e3801 : C 4 := .trans (e3800) (e3768),
  e3802 : C 4 := .trans (e3801) (e3766),
  e3803 : C 4 := .trans (e3802) (e3766)
]

private def e3808 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae0ff7e49ddc5f8cf450 e360

private def e3809 : S 9 :=
.congAppFun (e3808) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dab88b644e930d9b2d45)

private def e3811 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e756f4c995276ef991c e3809

declare_private_scoped_replay [
  e3812 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_09cea882e4b701f5ec24) (e3811),
  e3813 : S 8 := .congPiDom (e3812) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_42e9eb810cf9468eec97)
]

private def e3816 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3813

private def e3818 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f21417b5550005bc1ea9 e3816

declare_private_scoped_replay [
  e3819 : C 4 := .single (e3818),
  e3820 : C 4 := .trans (e3767) (e3819),
  e3821 : C 4 := .trans (e3820) (e3769),
  e3822 : C 4 := .trans (e3821) (e3768),
  e3823 : C 4 := .trans (e3822) (e3766),
  e3824 : C 4 := .trans (e3823) (e3766),
  e3825 : C 4 := .trans (e3803) (e3824),
  e3826 : S 11 := .congLam (e600)
]

private def e3833 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8b01caf0d6f98d9042b9 e3826

declare_private_scoped_replay [
  e3835 : S 9 := .congPiDom (e3833) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea6f78be6ea87ad7f33b),
  e3836 : S 8 := .congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b2150a2d60fb9f5302) (e3835)
]

private def e3839 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3836

private def e3841 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f21417b5550005bc1ea9 e3839

declare_private_scoped_replay [
  e3842 : C 4 := .single (e3841),
  e3843 : C 4 := .trans (e3767) (e3842),
  e3844 : C 4 := .trans (e3843) (e3769),
  e3845 : C 4 := .trans (e3844) (e3768),
  e3846 : C 4 := .trans (e3845) (e3766),
  e3847 : C 4 := .trans (e3846) (e3766),
  e3848 : C 4 := .trans (e3767) (e3847)
]

private def e3856 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da4819e167523482cce7 e849

private def e3858 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae7e50291a6821476929 e3856

private def e3861 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3858

private def e3863 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f21417b5550005bc1ea9 e3861

declare_private_scoped_replay [
  e3864 : C 4 := .single (e3863),
  e3865 : C 4 := .trans (e3767) (e3864),
  e3866 : C 4 := .trans (e3865) (e3769),
  e3867 : C 4 := .trans (e3866) (e3768),
  e3868 : C 4 := .trans (e3867) (e3766),
  e3869 : C 4 := .trans (e3868) (e3766),
  e3870 : C 4 := .trans (e3767) (e3869),
  e3871 : C 4 := .trans (e3848) (e3870),
  e3872 : C 4 := .trans (e3825) (e3871),
  e3873 : C 4 := .trans (e3768) (e3872),
  e3874 : C 4 := .trans (e3766) (e3873),
  e3875 : C 4 := .trans (e3766) (e3874)
]

private def e3877 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31310589a92327399900 e3786

private def e3879 : S 8 :=
.congPiDom (e3877) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0873cab43833b30f4ac0)

private def e3881 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e3879

private def e3883 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a8014ee4d3595b6acb7f e3881

declare_private_scoped_replay [
  e3884 : C 4 := .single (e3883),
  e3885 : C 4 := .trans (e3767) (e3884),
  e3886 : C 4 := .trans (e3885) (e3769),
  e3887 : C 4 := .trans (e3886) (e3768),
  e3888 : C 4 := .trans (e3887) (e3766),
  e3889 : C 4 := .trans (e3888) (e3766)
]

private def e3892 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31c91d5458e6d3b63ec0 e3809

private def e3893 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50101f484b795e64660f) (e3892)

private def e3895 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e3893

private def e3897 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a8014ee4d3595b6acb7f e3895

declare_private_scoped_replay [
  e3898 : C 4 := .single (e3897),
  e3899 : C 4 := .trans (e3767) (e3898),
  e3900 : C 4 := .trans (e3899) (e3769),
  e3901 : C 4 := .trans (e3900) (e3768),
  e3902 : C 4 := .trans (e3901) (e3766),
  e3903 : C 4 := .trans (e3902) (e3766),
  e3904 : C 4 := .trans (e3889) (e3903),
  e3905 : C 4 := .trans (e3768) (e3904),
  e3906 : C 4 := .trans (e3766) (e3905),
  e3907 : C 4 := .trans (e3875) (e3906),
  e3908 : C 4 := .trans (e3781) (e3907),
  e3909 : C 4 := .trans (e3767) (e3773),
  e3910 : C 4 := .trans (e3909) (e3909),
  e3911 : C 4 := .trans (e3774) (e3910),
  e3912 : C 4 := .trans (e3768) (e3911),
  e3913 : C 4 := .trans (e3766) (e3912),
  e3914 : C 4 := .trans (e3766) (e3913),
  e3915 : C 4 := .trans (e3768) (e3774),
  e3916 : C 4 := .trans (e3766) (e3915),
  e3917 : C 4 := .trans (e3914) (e3916),
  e3918 : C 4 := .trans (e3781) (e3917),
  e3919 : C 4 := .symm (e3918),
  e3920 : C 4 := .trans (e3908) (e3919),
  e3921 : C 4 := .trans (e3780) (e3920),
  e3922 : T 4 := .convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_71a23abde25460919e7a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b6debaba22eb463dd9e) (e3154) (e3365) (e3921),
  e3923 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_74fb1b39a5b51559f622) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_72c34ef8f8535463a158) (e3922) (e2213),
  e3924 : T 8 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6164f46507e2b2c8afe0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (e900) (e194),
  e3925 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e653) (e3924),
  e3926 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_58bdea1e3c28d008f853) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e1129) (e201),
  e3927 : T 8 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (e2577) (e3926),
  e3928 : T 10 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_de0d936cd54f5c2b0737) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (e1358) (e409),
  e3929 : T 9 := .sigmaForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e1133) (e3928),
  e3930 : T 8 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e3927) (e3929),
  e3931 : T 7 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f1549bf852781838d6c5) (e3925) (e3930),
  e3932 : T 6 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c772fe621a1375eb824) (e2218) (e3931),
  e3933 : T 5 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5642d04a54cecaaea919) (e91) (e3932),
  e3934 : T 4 := .piForm (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_751110256ad19670d29c) (e144) (e3933),
  e3935 : T 9 := .fstElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_07926061efb71da5e015) (e201),
  e3937 : T 9 := .sndElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3cf8cf39bd8dcb022fc6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_07926061efb71da5e015) (e201),
  e3938 : T 9 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d75e96a3e044e8a374c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a26c5e6b4110585c535a) (e201) (e3937),
  e3939 : T 9 := .pairIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (e3929) (e3935) (e3938),
  e3940 : T 8 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f1549bf852781838d6c5) (e3930) (e3939),
  e3941 : T 7 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c772fe621a1375eb824) (e3931) (e3940),
  e3942 : T 6 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5642d04a54cecaaea919) (e3932) (e3941),
  e3943 : T 5 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_751110256ad19670d29c) (e3933) (e3942),
  e3944 : T 4 := .lamIntro (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_443ac7106a81a478d351) (e3934) (e3943),
  e3945 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af5970070b0d1019df0a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c88616d2558bb960e3a) (e3923) (e3944),
  e3946 : T 4 := .appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3e0ffc50661ac8187411) (e3945) (e84)
]

private def e3947 : T 4 :=
.appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37088996ff9bd65a2653) (e3946) (e84)
def forwardSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e28, term := e2957 }

def backwardSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e28, term := e3947 }



end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.Universes.CumulativeElimination.EvidenceMaps.Certificate
