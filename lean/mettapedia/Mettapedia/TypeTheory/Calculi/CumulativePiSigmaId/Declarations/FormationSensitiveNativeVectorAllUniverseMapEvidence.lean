module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllUniverseMapPrograms
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts

/-!
# Finite evidence for native Vector All universe maps

Shared constructor data for independent replay of the forward and backward
programs. The source printer is untrusted; the UniverseMaps companion checks
these certificates against the original contexts, programs and types.
-/


public section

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

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e0:X0:nil:;e2:T0:headType:;e3:X1:snoc:i0,xd9099ae41a1c6a1cb998,i1;e7:T1:var:;e8:T2:headType:;e9:T1:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,i3,i4;e10:X2:snoc:i2,x80d7abfcb57830595ef4,i5;e13:T2:const:x604561302f0133e1fa78,i1;e14:X3:snoc:i6,x2006796238039c1078f5,i7;e21:T1:const:x604561302f0133e1fa78,i1",
  "e22:T1:piForm:x2006796238039c1078f5,xd9099ae41a1c6a1cb998,i9,i4;e23:T0:piForm:xd9099ae41a1c6a1cb998,x24003e1ddc25825cf2b3,i1,i10;e24:T3:const:xefcf5258f7ac1893910c,i11;e25:T3:var:;e26:T3:appElim:x04aeab44f3773c0fe12b,x5f9d3007e7f9f1651c30,i12,i13;e27:T3:appElim:x91ed245f3db3b637097a,x0c7cb76ff373981f8647,i14,i13;e28:X4:snoc:i8,x08ae2de3ec478e9612f9,i15;e51:T2:const:xefcf5258f7ac1893910c,i11;e52:T2:var:;e53:T2:appElim:x393305a5fb0280dd5557,xb7772273e98bbeb426e5,i17,i18",
  "e54:T2:appElim:xe7afc61b162c474cee28,x04aeab44f3773c0fe12b,i19,i18;e55:T3:headType:;e56:T2:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,i20,i21;e57:T1:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,i9,i22;e63:T0:const:x604561302f0133e1fa78,i1;e64:T2:const:x2006796238039c1078f5,i24;e65:T2:appElim:xe7afc61b162c474cee28,xcfee8d17bab5681647c9,i18,i25;e71:T1:const:xefcf5258f7ac1893910c,i11;e72:T1:appElim:x51057c62b6697d24bc8b,xd7877835337389544bbc,i27,i3;e73:T1:const:x2006796238039c1078f5,i24",
  "e74:T1:appElim:x335242b771a931d18c5a,x393305a5fb0280dd5557,i28,i29;e75:T0:piForm:xd9099ae41a1c6a1cb998,x08ae2de3ec478e9612f9,i1,i30;e76:T2:const:xcbf15d421a0ecd2260a1,i31;e77:T2:appElim:x393305a5fb0280dd5557,x919cc98a3d9e483f7cc8,i32,i18;e78:T2:appElim:xe12ca69c4e9e56abe06b,x049c3048619ed92ea60f,i26,i33;e82:T3:const:x604561302f0133e1fa78,i1;e84:T4:var:;e90:T5:const:xefcf5258f7ac1893910c,i11;e91:T5:var:;e92:T5:appElim:x5978e1f6d4b31cb31598,x29a7d6b9bc23429813f3,i37,i38",
  "e93:T5:appElim:x02c898a5fa9dca7e390e,x39e100ccd2d3487475a1,i39,i38;e98:T6:var:;e99:T6:appElim:x545fb4a3c03c82a175c1,xd52e112b90aae6363135,i41,i41;e100:T6:appElim:x5b5fbd485bc823ecfe93,x2413e443eb8cbb0e0cf4,i42,i41;e105:T7:var:;e108:T0:piForm:x2006796238039c1078f5,x2006796238039c1078f5,i24,i9;e109:T7:const:x2ff527e667e033dd20bc,i45;e110:T7:appElim:x9f9a03288a6b4e36d75e,x56760c9c60918cbf3d6f,i46,i44;e111:T7:appElim:x9f9a03288a6b4e36d75e,x615e12f3b2dab587e485,i44,i47;e124:T4:const:xefcf5258f7ac1893910c,i11",
  "e125:T4:appElim:x0c7cb76ff373981f8647,x9980f8597757656a7bcd,i49,i36;e126:T4:const:x2ff527e667e033dd20bc,i45;e127:T4:appElim:x7090374f1485408a1741,x02c898a5fa9dca7e390e,i51,i36;e128:T4:appElim:x7090374f1485408a1741,x5978e1f6d4b31cb31598,i50,i52;e129:T3:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i15,i53;e130:T2:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,i18,i54;e131:T1:piForm:x2006796238039c1078f5,x4c32bd4102c8f968b76a,i9,i55;e132:T0:piForm:xd9099ae41a1c6a1cb998,xf2fe31c8ad7fb9f469ad,i1,i56;e133:T7:const:x533cc6ec801233d934bf,i57;e134:T7:appElim:xd064c25dd26291905510,x4cbe43a0a127e9394a51,i58,i44",
  "e135:T7:appElim:x9f9a03288a6b4e36d75e,xc44731ad96e2746277d2,i59,i44;e136:T7:appElim:x3531df46ccfd426e0cca,x3e55b1ff9532df185a5e,i60,i44;e137:T7:appElim:xc8e19a09c3d5fbe75654,xd7fa212ebc80f7fe757a,i61,i44;e138:T7:appElim:x02622304141c4f3f2ef4,x999033eaccee7d33ca37,i48,i62;e139:T6:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,i43,i63;e140:T5:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,i40,i64;e141:T4:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,i36,i65;e142:T3:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,i35,i66;e144:T4:const:x604561302f0133e1fa78,i1;e146:T6:appElim:xea1e125d0ec89812d6af,x2413e443eb8cbb0e0cf4,i42,i41",
  "e147:T5:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,i40,i69;e148:T4:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,i68,i70;e149:T3:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,i67,i71;e150:T2:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,i34,i72;e151:T1:piForm:xc7c74dd6d73ced3b4686,x404b5de2e790e15a378c,i23,i73;e152:T0:piForm:xd9099ae41a1c6a1cb998,xa2fc4648bff7ae2e521d,i1,i74;e153:T4:const:xebe6539c4b4eb6ba35d4,i75;e154:T4:appElim:x0c7cb76ff373981f8647,x8d01e910fbfbb3830a99,i76,i36;e155:T6:headType:;e156:T5:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,i40,i78",
  "e157:T4:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,i68,i79;e172:T6:const:xebe6539c4b4eb6ba35d4,i75;e173:T6:appElim:x39e100ccd2d3487475a1,x7016e26b82e148b9a138,i81,i41;e174:T6:const:x604561302f0133e1fa78,i1;e177:T7:const:xefcf5258f7ac1893910c,i11;e178:T7:appElim:xd064c25dd26291905510,xa0ab55d78e9a771cb801,i84,i44;e179:T7:appElim:x9f9a03288a6b4e36d75e,x83774d5525e9e22ed9e1,i85,i44;e180:T8:headType:;e181:T7:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,i86,i87;e182:T6:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,i83,i88",
  "e184:T8:cumul:xeca3dc2b6caf4867e1d4,i87;e185:T7:lamIntro:x0b123886a2f1ca52dc20,i88,i90;e186:T6:lamIntro:xc7c74dd6d73ced3b4686,i89,i91;e187:T6:appElim:xe11e484bc56d77ac660e,xfa43449128fc9673bc03,i82,i92;e192:T7:const:x604561302f0133e1fa78,i1;e194:T8:var:;e200:T9:const:xefcf5258f7ac1893910c,i11;e201:T9:var:;e202:T9:appElim:xc537445f28d8d4cca5c8,x9acdc2547d221cd0d3fb,i96,i97;e203:T9:appElim:x9e056103386ad05d9d9f,x1b74e03acbfc24aeb10e,i98,i97",
  "e204:T10:headType:;e205:T11:headType:;e206:T10:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,i100,i101;e207:T9:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,i99,i102;e208:T8:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,i95,i103;e209:T7:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,i94,i104;e211:T8:const:x604561302f0133e1fa78,i1;e212:T9:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,i99,i100;e213:T8:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,i106,i107;e214:T7:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,i105,i108",
  "e215:T6:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,i78,i109;e220:S6:betaPi:xd146da0d1a9ab720cb6e,x07a1d7b4a030d2d416f2"
] [
]

private def e224 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_adc23c960d3d27a6390e e220

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e232:S6:betaPi:x7055a000b335b678e2ab,xc29849df4a7f3412755d;e233:S6:congPiDom:i0,x92df12845a93a3adda6b;e245:S10:betaPi:x3d14aa0ee1750cdf2678,x05b075e7750afd998d8f"
] [
]

private def e249 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a7335c181b4aa3d37d98 e245

private def e255 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e249

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e263:S10:betaPi:xc4973f6eacdd028898bc,xb6263f8b29eb9d152bde;e264:S10:congPiDom:i0,xc2e3450cdd2fc60e5bba"
] [
]

private def e269 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e264

private def e280 : S 11 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8c8fc618452e2baa732) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c1bdd3d0533bd5ac753)

private def e283 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ebfe12387dcda81662da e280

private def e288 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e283

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e300:S11:betaPi:x1f7880e8737675c0efb8,x43b596ae32b4a7f59f6a;e301:S10:congPiCod:x307e4da5e86f9f55da07,i0"
] [
]

private def e306 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e301

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e321:S10:betaPi:x3d14aa0ee1750cdf2678,x2c3a73b45b381f28af93;e322:S10:congAppFun:i0,xb6263f8b29eb9d152bde"
] [
]

private def e326 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e322


private def e336 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e263

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e346:S6:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e347:S6:congPiDom:i0,x2b57fae7b4fab92b5ea7;e351:S10:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e352:S10:congPiDom:i2,xc4973f6eacdd028898bc"
] [
]

private def e355 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e352

private def e358 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_361817bcae3b88092420 e355

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e360:S11:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e361:S10:congPiCod:x307e4da5e86f9f55da07,i0"
] [
]

private def e364 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e361

private def e366 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_361817bcae3b88092420 e364


private def e375 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e351

private def e390 : C 6 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e224),
      (e233),
      (e255),
      (e269),
      (e288),
      (e306),
      (e326),
      (e336),
      (e347),
      (e358),
      (e366),
      (e375)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d44a3b8e82eed410af2f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af3d43a7e754f8874e67),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3806b9509ccb0f03f985),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4b301fee20d48430e4e1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65a3bf5f661897ba5d39),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c8284247228ed8cc579),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c1e84873387dfd463aa7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_15a34ea6fc1bef5d0eec),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f5238981d0f24cf2f79e)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e391:T6:convert:xd44a3b8e82eed410af2f,xfa34719ab4861ce3b645,e187,e215,e390;e392:T6:const:x2006796238039c1078f5,e63;e393:T6:idForm:x2006796238039c1078f5,e174,i1,i1;e394:T6:cumul:x2006796238039c1078f5,i2;e395:T6:appElim:x3e4f6621568ccac500dc,x2b57fae7b4fab92b5ea7,i0,i3;e397:T8:const:xefcf5258f7ac1893910c,e23;e398:T8:appElim:x83774d5525e9e22ed9e1,x080b3e8054ab88f6d427,i5,e194;e399:T8:appElim:x56760c9c60918cbf3d6f,xc537445f28d8d4cca5c8,i6,e194;e400:T9:headType:;e401:T9:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,i8,e204",
  "e402:T8:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,i7,i9;e403:T7:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,e105,i10;e404:T6:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,e174,i11;e409:T10:var:;e410:T10:appElim:x43d55c8961861bb41778,xe8e4b831c3ede895f4ee,i13,i13;e411:T11:var:;e412:T10:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,i14,i15;e413:T10:cumul:x1b8578195b133fac70a1,i16;e414:T9:lamIntro:xc7646540dd7e659fc407,i9,i17;e415:T8:lamIntro:xe1d07338c040d26dff49,i10,i18",
  "e416:T7:lamIntro:xb7e6cb354a8df3738086,i11,i19;e417:T6:lamIntro:x088ec0f4742a888f4d7e,i12,i20;e418:T6:appElim:x75331d7791745b76e4ef,xae4f42e3a7f47cd6d362,i4,i21;e419:T6:appElim:x545fb4a3c03c82a175c1,x2ac9d2a7e8083e27f05a,i22,e98;e420:T6:appElim:xea1e125d0ec89812d6af,x7055a000b335b678e2ab,i23,e98;e432:T7:const:xebe6539c4b4eb6ba35d4,e152;e433:T7:appElim:xd064c25dd26291905510,x70a0e32f9bc0f7f9f28a,i25,e105;e434:T8:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,i7,i8;e435:T7:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,e192,i27;e436:T8:lamIntro:x0b123886a2f1ca52dc20,i27,i8",
  "e437:T7:lamIntro:xc7c74dd6d73ced3b4686,i28,i29;e438:T7:appElim:x3ab2751b537a63f167fc,x6063f25f00d066965c89,i26,i30;e439:T7:headType:;e443:T10:const:xefcf5258f7ac1893910c,e23;e444:T10:appElim:x1b74e03acbfc24aeb10e,x569df5ffff6700b41c37,i33,i13;e445:T10:appElim:xffbcdddae5a4ba50f754,x9528e48ce4f30ad868d8,i34,i13;e446:T12:headType:;e447:T11:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e205,i36;e448:T10:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,i35,i37;e449:T9:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e201,i38",
  "e450:T8:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e211,i39;e451:T9:const:x604561302f0133e1fa78,e2;e452:T10:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,i35,e205;e453:T9:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,i41,i42;e454:T8:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,i40,i43;e455:T7:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,i32,i44;e460:S7:betaPi:xece69904957a5d4316be,x2ce2edb4b4eedb8ccc70;e462:S7:congAppFun:i46,x7515690901ac6dd75192;e464:S7:congPiDom:i47,xaf91dd5423c979e5e948;e472:S7:betaPi:xe8d9cb5ddbad2ec36aaf,x7515690901ac6dd75192",
  "e473:S7:congPiDom:i49,xaf91dd5423c979e5e948;e485:S11:betaPi:x65561d1b7fcbb3a625a4,x45d62506e29fc638d0e0;e487:S11:congAppFun:i51,x59c08ee6f014bf50278f"
] [
]

private def e495 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2de8853f6bc634556181 e487

private def e503 : S 11 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f)

private def e509 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2de8853f6bc634556181 e503

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e520:S12:betaPi:x53c1d43eac36ac100e78,x529046b42afab1ece74c;e522:S12:congAppFun:i0,x5ed7a14626a13a8e2d8f"
] [
]

private def e528 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d3c489246c60ef7011b5 e522

private def e540 : S 12 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7fc116f81de1ab38c052) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5ed7a14626a13a8e2d8f)

private def e546 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d3c489246c60ef7011b5 e540

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e561:S11:betaPi:x65561d1b7fcbb3a625a4,xabb7c7809fdccfdb450a;e562:S11:congAppFun:i0,x59c08ee6f014bf50278f"
] [
]

private def e566 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e562


private def e576 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e503

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e586:S7:head:x182c33fe793f56022840,x182c33fe793f56022840;e587:S7:congPiDom:i0,xe43db659e3238c828d2a;e591:S11:head:x182c33fe793f56022840,x182c33fe793f56022840;e592:S11:congPiDom:i2,xb02738bed1f938162bff"
] [
]

private def e598 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a33d3999bc27d6ad7f6b e592

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e600:S12:head:x182c33fe793f56022840,x182c33fe793f56022840;e601:S11:congPiCod:xdf96c216643bb607dff9,i0"
] [
]

private def e606 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a33d3999bc27d6ad7f6b e601


private def e615 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e591

private def e630 : C 7 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e464),
      (e473),
      (e495),
      (e509),
      (e528),
      (e546),
      (e566),
      (e576),
      (e587),
      (e598),
      (e606),
      (e615)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b4750ea4865a31225d0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46c1197778352b025fb6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f3ecb8dd3a6d7f4a52f1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c5dd255581da9871e0ab),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e148daa12264b8ed5547),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d72e89d17100e85fafad),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05f5e907bf9a0fa52805),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39147cc1c5719fc04987),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_115260d418a1b325cf49)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e631:T7:convert:x8b4750ea4865a31225d0,x404b5de2e790e15a378c,e438,e455,e630;e632:T7:const:x2006796238039c1078f5,e63;e633:T7:idForm:x2006796238039c1078f5,e192,i1,i1;e634:T7:cumul:x2006796238039c1078f5,i2;e635:T7:appElim:xd0f4a08c893ea38d53fb,xe43db659e3238c828d2a,i0,i3;e636:T10:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e204,e205;e637:T9:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,e203,i5;e638:T8:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e194,i6;e639:T7:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e192,i7;e643:T11:appElim:xc8943244e8541c6bb939,x9f0e9a76be79e0b80849,e411,e411",
  "e644:T12:var:;e645:T11:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,i9,i10;e646:T11:cumul:x50d54f6ca4190fd6bc72,i11;e647:T10:lamIntro:xd3bc479f5fb249b99ac2,i5,i12;e648:T9:lamIntro:xc6b51e3ba4892036cdb0,i6,i13;e649:T8:lamIntro:x45e80a32c899dfd6b11b,i7,i14;e650:T7:lamIntro:xfafdfa0063130741b0e7,i8,i15;e651:T7:appElim:x3c0bc581b5c76103a008,x25754ce3a95bf2ac1065,i4,i16;e652:T7:appElim:x9f9a03288a6b4e36d75e,xac24a0a340e807ff46d1,i17,e105;e653:T7:appElim:x61babc0a06ef8aba8578,xe8d9cb5ddbad2ec36aaf,i18,e105",
  "e654:T6:piForm:x9dcfb49953f0cbf1e6dd,x182c33fe793f56022840,e420,i19;e655:T6:cumul:x740ec890a37b2842695e,i20;e656:T5:lamIntro:x0b123886a2f1ca52dc20,e156,i21;e657:T4:lamIntro:xc7c74dd6d73ced3b4686,e157,i22;e658:T4:appElim:x89527f5dfaa1127aa13d,x76dc3e2382c3319235d6,e154,i23;e660:T4:const:x2006796238039c1078f5,e63;e661:T4:idForm:x2006796238039c1078f5,e144,i25,i25;e662:T5:const:x604561302f0133e1fa78,e2;e663:T5:const:x2006796238039c1078f5,e63;e664:T5:idForm:x2006796238039c1078f5,i27,i28,i28",
  "e665:T4:piForm:x2006796238039c1078f5,x2006796238039c1078f5,i26,i29;e683:T8:const:xebe6539c4b4eb6ba35d4,e152;e684:T8:appElim:x83774d5525e9e22ed9e1,x137a942b1dc8259c04cb,i31,e194;e685:T9:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,e203,e204;e686:T8:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,e211,i33;e687:T10:cumul:xeca3dc2b6caf4867e1d4,e204;e688:T9:lamIntro:x0b123886a2f1ca52dc20,i33,i35;e689:T8:lamIntro:xc7c74dd6d73ced3b4686,i34,i36;e690:T8:appElim:x974c57d820d6c588f1a1,xbbb562d49f45bcf2e8b9,i32,i37;e694:T11:const:xefcf5258f7ac1893910c,e23",
  "e695:T11:appElim:x9528e48ce4f30ad868d8,x2d3fa913461328c6fb13,i39,e411;e696:T11:appElim:x1bed53fd97751c172144,xdd4fc597f6a31798810d,i40,e411;e697:T13:headType:;e698:T12:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,e446,i42;e699:T11:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,i41,i43;e700:T10:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,e409,i44;e701:T9:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,e451,i45;e702:T10:const:x604561302f0133e1fa78,e2;e703:T11:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,i41,e446;e704:T10:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,i47,i48",
  "e705:T9:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,i46,i49;e706:T8:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,e180,i50;e711:S8:betaPi:xeab04c13a8026d3e2949,xebb2efb119c00b5515c4;e713:S8:congAppFun:i52,xc8d46f627f24dac493a4;e715:S8:congPiDom:i53,x5efbf5f92d564e74fe34;e723:S8:betaPi:xc7bd2623d7ade2c187ee,xc8d46f627f24dac493a4;e724:S8:congPiDom:i55,x5efbf5f92d564e74fe34;e735:S12:betaPi:xba34911f0b27be04662c,xa36b44bb92e10ccaf8b4;e737:S12:congAppFun:i57,xf6020bec2f79974210d6"
] [
]

private def e745 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_14c19cdecb322e248428 e737

private def e753 : S 12 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6)

private def e759 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_14c19cdecb322e248428 e753

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e769:S13:betaPi:x78f21d22a17346004efe,xda372274329b48c552e1;e771:S13:congAppFun:i0,xadda655474ce61997111"
] [
]

private def e777 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_574396964be36697fd1f e771

private def e789 : S 13 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d73181edcb26dbe55a02) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_adda655474ce61997111)

private def e795 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_574396964be36697fd1f e789

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e810:S12:betaPi:xba34911f0b27be04662c,x2f252033ccef6a6a834a;e811:S12:congAppFun:i0,xf6020bec2f79974210d6"
] [
]

private def e815 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_757c5e37cad6159fe842 e811


private def e825 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_757c5e37cad6159fe842 e753

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e835:S8:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e836:S8:congPiDom:i0,xbe389dbc5eda1c6d5196;e840:S12:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e841:S12:congPiDom:i2,xf7cab4144f5b47bea6ec"
] [
]

private def e844 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e841

private def e847 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a47d2cf173680ab89580 e844

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e849:S13:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e850:S12:congPiCod:x1f7880e8737675c0efb8,i0"
] [
]

private def e853 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_91b17bdd81d69d6027e8 e850

private def e855 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a47d2cf173680ab89580 e853


private def e864 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_757c5e37cad6159fe842 e840

private def e879 : C 8 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e715),
      (e724),
      (e745),
      (e759),
      (e777),
      (e795),
      (e815),
      (e825),
      (e836),
      (e847),
      (e855),
      (e864)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3811d59455ab4b6a664f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a027f03d077bf20bb30e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_badfc0b26b170a0d56ae),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38c156bd5fed3fc4babf),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e112e7bd3ad90198895b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_db21385fc356254d3a13),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b300e3860c9fbdda3c8e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a46c738020a84617629e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_95e5c8d0c8bafa2da912)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e880:T8:convert:x3811d59455ab4b6a664f,xfa34719ab4861ce3b645,e690,e706,e879;e881:T8:const:x2006796238039c1078f5,e63;e882:T8:idForm:x2006796238039c1078f5,e211,i1,i1;e883:T8:cumul:x2006796238039c1078f5,i2;e884:T8:appElim:x463cd5d893fe98804d67,xbe389dbc5eda1c6d5196,i0,i3;e885:T11:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,e205,e446;e886:T10:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,e445,i5;e887:T9:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,e201,i6;e888:T8:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,e211,i7;e891:T12:appElim:x4ec2bf2a0236f1f4057c,xcdafef158a2f0d8341a9,e644,e644",
  "e892:T13:var:;e893:T12:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,i9,i10;e894:T12:cumul:x1b8578195b133fac70a1,i11;e895:T11:lamIntro:xc7646540dd7e659fc407,i5,i12;e896:T10:lamIntro:xe1d07338c040d26dff49,i6,i13;e897:T9:lamIntro:xb7e6cb354a8df3738086,i7,i14;e898:T8:lamIntro:x088ec0f4742a888f4d7e,i8,i15;e899:T8:appElim:x2bee62be30b000b35585,x88f3e18569e9aec00e82,i4,i16;e900:T8:appElim:x56760c9c60918cbf3d6f,x0b6a95e83b1cd167429c,i17,e194;e901:T8:appElim:xd605eaa8fe553c607b85,xc7bd2623d7ade2c187ee,i18,e194",
  "e913:T9:const:xebe6539c4b4eb6ba35d4,e152;e914:T9:appElim:xc537445f28d8d4cca5c8,xbeffc38aedc9bfad4493,i20,e201;e915:T10:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,e445,e205;e916:T9:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,e451,i22;e917:T10:lamIntro:x0b123886a2f1ca52dc20,i22,e205;e918:T9:lamIntro:xc7c74dd6d73ced3b4686,i23,i24;e919:T9:appElim:xeaca7f50007f3218225c,x7502c56985a83fa8f0a0,i21,i25;e923:T12:const:xefcf5258f7ac1893910c,e23;e924:T12:appElim:xdd4fc597f6a31798810d,x61fc3a8b3c78d09a4d74,i27,e644;e925:T12:appElim:x76bf2a76d66e1cc66026,x7231169b8e7902d80314,i28,e644",
  "e926:T14:headType:;e927:T13:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e697,i30;e928:T12:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,i29,i31;e929:T11:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e411,i32;e930:T10:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e702,i33;e931:T11:const:x604561302f0133e1fa78,e2;e932:T12:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,i29,e697;e933:T11:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,i35,i36;e934:T10:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,i34,i37;e935:T9:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,e400,i38",
  "e940:S9:betaPi:xcd5320a4a07f9b6b73ff,x9087af0e9d12aeec4897;e942:S9:congAppFun:i40,xfe27776f1e5088aaa4fe;e944:S9:congPiDom:i41,x8b0216f0df638258381a;e952:S9:betaPi:x683a421a2ec88ad82286,xfe27776f1e5088aaa4fe;e953:S9:congPiDom:i43,x8b0216f0df638258381a;e964:S13:betaPi:xd7da9e387767e5c47303,xb1aa410e8bf1de9533c9;e966:S13:congAppFun:i45,x6a8a7e2188ee7fa75bc7"
] [
]

private def e974 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4b225c81884765fb774d e966

private def e982 : S 13 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1755ffb068082f657e2d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a8a7e2188ee7fa75bc7)

private def e988 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4b225c81884765fb774d e982

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e998:S14:betaPi:x938297c0822b9302b9c4,x64fc559da80cee27871e;e1000:S14:congAppFun:i0,xfc0f619b93beb35ce0a4"
] [
]

private def e1006 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3bfba0e5fdc513d544f9 e1000

private def e1018 : S 14 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc0f619b93beb35ce0a4)

private def e1024 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3bfba0e5fdc513d544f9 e1018

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1039:S13:betaPi:xd7da9e387767e5c47303,xd70922f920fc16383e18;e1040:S13:congAppFun:i0,x6a8a7e2188ee7fa75bc7"
] [
]

private def e1044 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f641afabd99a7f0460e e1040


private def e1054 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f641afabd99a7f0460e e982

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1064:S9:head:x182c33fe793f56022840,x182c33fe793f56022840;e1065:S9:congPiDom:i0,x662c3dd4cd3b98ff3a2f;e1069:S13:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
]

private def e1076 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_63d20f48f7afdf836c6a e1069

private def e1078 : S 14 :=
.head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840)

private def e1084 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e8fd493b1ebe1720c820 e1078


private def e1093 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f641afabd99a7f0460e e1069

private def e1108 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e944),
      (e953),
      (e974),
      (e988),
      (e1006),
      (e1024),
      (e1044),
      (e1054),
      (e1065),
      (e1076),
      (e1084),
      (e1093)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91feb772ae723aed1602),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e122afd029d5458876d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a51e23ba5e3dc8e1e8f9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45cfb3eec7df8a2ece9b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8c4a60433148abab4214),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02f375c59009f9905179),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0f9ac45f7d314b18a73),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_968c46dd5326570756a7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2fafe85d3cd32a36cf69)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1109:T9:convert:x91feb772ae723aed1602,x404b5de2e790e15a378c,e919,e935,e1108;e1110:T9:const:x2006796238039c1078f5,e63;e1111:T9:idForm:x2006796238039c1078f5,e451,i1,i1;e1112:T9:cumul:x2006796238039c1078f5,i2;e1113:T9:appElim:x23593caaab521d12b976,x662c3dd4cd3b98ff3a2f,i0,i3;e1114:T12:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e446,e697;e1115:T11:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,e696,i5;e1116:T10:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e409,i6;e1117:T9:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e451,i7;e1120:T13:appElim:xb56a1922a5a71afc4661,xb5fdadc9bc8fe3a4b0aa,e892,e892",
  "e1121:T14:var:;e1122:T13:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,i9,i10;e1123:T13:cumul:x50d54f6ca4190fd6bc72,i11;e1124:T12:lamIntro:xd3bc479f5fb249b99ac2,i5,i12;e1125:T11:lamIntro:xc6b51e3ba4892036cdb0,i6,i13;e1126:T10:lamIntro:x45e80a32c899dfd6b11b,i7,i14;e1127:T9:lamIntro:xfafdfa0063130741b0e7,i8,i15;e1128:T9:appElim:x20047ddd1d4fe86023f6,x2031aba0209be2a5cb64,i4,i16;e1129:T9:appElim:x9e056103386ad05d9d9f,x74f9490a4cec0739cd11,i17,e201;e1130:T9:appElim:xe27d476541af3f543f0a,x683a421a2ec88ad82286,i18,e201",
  "e1131:T8:piForm:x9dcfb49953f0cbf1e6dd,x182c33fe793f56022840,e901,i19;e1133:T9:appElim:x62e2c1e2e15bb0cda87a,xf1eda03ec62354b37392,e201,e201;e1143:T10:const:xebe6539c4b4eb6ba35d4,e152;e1144:T10:appElim:x1b74e03acbfc24aeb10e,x1fc82e7d3ff36eec4861,i22,e409;e1145:T11:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,e696,e446;e1146:T10:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,e702,i24;e1147:T12:cumul:xeca3dc2b6caf4867e1d4,e446;e1148:T11:lamIntro:x0b123886a2f1ca52dc20,i24,i26;e1149:T10:lamIntro:xc7c74dd6d73ced3b4686,i25,i27;e1150:T10:appElim:xe7ec7edf80467edc44ac,xb1e77cb36f42c9100d1e,i23,i28",
  "e1154:T13:const:xefcf5258f7ac1893910c,e23;e1155:T13:appElim:x7231169b8e7902d80314,x3908f8f49c168ed1366f,i30,e892;e1156:T13:appElim:xc2c7c8a4e5915c01ed88,xdea29f7c5b98576419ec,i31,e892;e1157:T15:headType:;e1158:T14:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,e926,i33;e1159:T13:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,i32,i34;e1160:T12:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,e644,i35;e1161:T11:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,e931,i36;e1162:T12:const:x604561302f0133e1fa78,e2;e1163:T13:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,i32,e926",
  "e1164:T12:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,i38,i39;e1165:T11:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,i37,i40;e1166:T10:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,e204,i41;e1170:S10:betaPi:x3d14aa0ee1750cdf2678,x475c000db9bd199af6df;e1172:S10:congAppFun:i43,x32af9ebf291ed8ef17cf;e1174:S10:congPiDom:i44,x4a9d6cac979658c2ee77;e1182:S10:betaPi:xc4973f6eacdd028898bc,x32af9ebf291ed8ef17cf;e1183:S10:congPiDom:i46,x4a9d6cac979658c2ee77;e1194:S14:betaPi:x73b8f934487872eca53e,x9da7ed4482c448caf80e;e1196:S14:congAppFun:i48,xaf376959c7b0218ec3fe"
] [
]

private def e1204 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_235cceeccb0e1603dc66 e1196

private def e1212 : S 14 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0868d73562a3a4eaa82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe)

private def e1218 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_235cceeccb0e1603dc66 e1212

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1228:S15:betaPi:x56a9fec14cedcff48cd7,x5276658f04e13382bd2a;e1230:S15:congAppFun:i0,x37149dfc25e428fd546c"
] [
]

private def e1236 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bcb5d4932347cde0a8e8 e1230

private def e1248 : S 15 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c29adbab43852c2623f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37149dfc25e428fd546c)

private def e1254 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bcb5d4932347cde0a8e8 e1248

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1269:S14:betaPi:x73b8f934487872eca53e,x61f6c306fcb0ca95d8bd;e1270:S14:congAppFun:i0,xaf376959c7b0218ec3fe"
] [
]

private def e1274 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_486c479bc8ef89e49888 e1270


private def e1284 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_486c479bc8ef89e49888 e1212

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1294:S10:congPiDom:e351,x0f453802f734e64d2ba4;e1298:S14:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e1299:S14:congPiDom:i1,xf0868d73562a3a4eaa82"
] [
]

private def e1302 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1299

private def e1305 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_36309c282c3885813ab4 e1302

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1307:S15:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e1308:S14:congPiCod:xd73181edcb26dbe55a02,i0"
] [
]

private def e1311 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_29478d3e00a87fc3cba1 e1308

private def e1313 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_36309c282c3885813ab4 e1311


private def e1322 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_486c479bc8ef89e49888 e1298

private def e1337 : C 10 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e1174),
      (e1183),
      (e1204),
      (e1218),
      (e1236),
      (e1254),
      (e1274),
      (e1284),
      (e1294),
      (e1305),
      (e1313),
      (e1322)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5284155d7283304dd04e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e0f75b661bd794d7f097),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1391eb3f46ddb6183cba),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_822c9597d69612bab855),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c1e3fdbb968c2c7ad229),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_22238801dfaf447379bd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4371d671240b0a992c19),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2aa08c3b2ecba8aea7d0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2fbd14b3fdbfb42ae0c0)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1338:T10:convert:x5284155d7283304dd04e,xfa34719ab4861ce3b645,e1150,e1166,e1337;e1339:T10:const:x2006796238039c1078f5,e63;e1340:T10:idForm:x2006796238039c1078f5,e702,i1,i1;e1341:T10:cumul:x2006796238039c1078f5,i2;e1342:T10:appElim:x307e4da5e86f9f55da07,x0f453802f734e64d2ba4,i0,i3;e1343:T13:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,e697,e926;e1344:T12:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,e925,i5;e1345:T11:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,e411,i6;e1346:T10:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,e702,i7;e1349:T14:appElim:xce2c4836dd8e02f7720c,xd23443c318fa6d28ee8f,e1121,e1121",
  "e1350:T15:var:;e1351:T14:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,i9,i10;e1352:T14:cumul:x1b8578195b133fac70a1,i11;e1353:T13:lamIntro:xc7646540dd7e659fc407,i5,i12;e1354:T12:lamIntro:xe1d07338c040d26dff49,i6,i13;e1355:T11:lamIntro:xb7e6cb354a8df3738086,i7,i14;e1356:T10:lamIntro:x088ec0f4742a888f4d7e,i8,i15;e1357:T10:appElim:x9dc66c4550ea05fa8a82,xa165307c13c5e80f57a2,i4,i16;e1358:T10:appElim:xffbcdddae5a4ba50f754,xfce151a8c88fcceb10d2,i17,e409;e1359:T10:appElim:xc3236b8af09bfef25606,xc4973f6eacdd028898bc,i18,e409",
  "e1360:T9:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e1133,i19;e1370:T11:const:xebe6539c4b4eb6ba35d4,e152;e1371:T11:appElim:x9528e48ce4f30ad868d8,x8692e8c6293a88f3fd06,i21,e411;e1372:T12:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,e925,e697;e1373:T11:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,e931,i23;e1374:T12:lamIntro:x0b123886a2f1ca52dc20,i23,e697;e1375:T11:lamIntro:xc7c74dd6d73ced3b4686,i24,i25;e1376:T11:appElim:xa242157d2a1bd1ea4303,x4b5356b75b8b8a00e7b3,i22,i26;e1380:T14:const:xefcf5258f7ac1893910c,e23;e1381:T14:appElim:xdea29f7c5b98576419ec,x6c25088a06a13e54f031,i28,e1121",
  "e1382:T14:appElim:xd7f6d5bd6ff0bc695995,x4161bc0bf24be3a461cb,i29,e1121;e1383:T16:headType:;e1384:T15:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e1157,i31;e1385:T14:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,i30,i32;e1386:T13:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e892,i33;e1387:T12:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e1162,i34;e1388:T13:const:x604561302f0133e1fa78,e2;e1389:T14:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,i30,e1157;e1390:T13:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,i36,i37;e1391:T12:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,i35,i38",
  "e1392:T11:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,e205,i39;e1396:S11:betaPi:x65561d1b7fcbb3a625a4,x2eaee24c6d721e8df837;e1398:S11:congAppFun:i41,xf6e12c6825f2cf9ea459;e1400:S11:congPiDom:i42,x0e66d27dae30f6f91edf;e1408:S11:betaPi:xb02738bed1f938162bff,xf6e12c6825f2cf9ea459;e1409:S11:congPiDom:i44,x0e66d27dae30f6f91edf;e1420:S15:betaPi:xf98227b264cbb5dc3d9d,x04a708e769f1cada2490;e1422:S15:congAppFun:i46,x5bd042cad00d92762eeb;e1424:S15:congPiDom:i47,xdd26dc58aebcb868ca9d"
] [
]

private def e1430 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af4563bbe6f5ab05593e e1424

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1438:S15:betaPi:x7eb4228d3dadaeed7e12,x5bd042cad00d92762eeb;e1439:S15:congPiDom:i0,xdd26dc58aebcb868ca9d"
] [
]

private def e1444 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af4563bbe6f5ab05593e e1439

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1454:S16:betaPi:xabea3b1af356dcfa16d7,xdba10e79403fd13bc086;e1456:S16:congAppFun:i0,x582e857bd844c7a930da;e1457:S15:congPiCod:x895bebae4ae10a54af4f,i1"
] [
]

private def e1462 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af4563bbe6f5ab05593e e1457

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1474:S16:betaPi:xa475c86d5052f8e56b6e,x582e857bd844c7a930da;e1475:S15:congPiCod:x895bebae4ae10a54af4f,i0"
] [
]

private def e1480 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af4563bbe6f5ab05593e e1475

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1495:S15:betaPi:xf98227b264cbb5dc3d9d,xcf6e488ca34133c21eec;e1496:S15:congAppFun:i0,x5bd042cad00d92762eeb"
] [
]

private def e1500 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e1496


private def e1510 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e1438

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1520:S11:congPiDom:e591,x96b9158510328928b39b;e1524:S15:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
]

private def e1531 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5463c6bca6b2998825f1 e1524

private def e1533 : S 16 :=
.head (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840)

private def e1539 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_40d974d0bb78f202a3c6 e1533


private def e1548 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e1524

private def e1563 : C 11 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e1400),
      (e1409),
      (e1430),
      (e1444),
      (e1462),
      (e1480),
      (e1500),
      (e1510),
      (e1520),
      (e1531),
      (e1539),
      (e1548)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79bf2d9bd7c77e1823c3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5311376b7f10fc9097c4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8648d533d24f639ec34a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_702857fe0f90c9aa4860),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3121096ddc01f954a897),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1397d5f36dac8798be0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_006880882c93ccc9d591),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c40be1c7d7111843f2be),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bfed6ad4285db30ae23a)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1564:T11:convert:x79bf2d9bd7c77e1823c3,x404b5de2e790e15a378c,e1376,e1392,e1563;e1565:T11:const:x2006796238039c1078f5,e63;e1566:T11:idForm:x2006796238039c1078f5,e931,i1,i1;e1567:T11:cumul:x2006796238039c1078f5,i2;e1568:T11:appElim:xdf96c216643bb607dff9,x96b9158510328928b39b,i0,i3;e1569:T14:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e926,e1157;e1570:T13:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,e1156,i5;e1571:T12:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e644,i6;e1572:T11:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e931,i7;e1575:T15:appElim:x1dcab4068fe977ee55c8,x62290bcf78302eb1e870,e1350,e1350",
  "e1576:T16:var:;e1577:T15:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,i9,i10;e1578:T15:cumul:x50d54f6ca4190fd6bc72,i11;e1579:T14:lamIntro:xd3bc479f5fb249b99ac2,i5,i12;e1580:T13:lamIntro:xc6b51e3ba4892036cdb0,i6,i13;e1581:T12:lamIntro:x45e80a32c899dfd6b11b,i7,i14;e1582:T11:lamIntro:xfafdfa0063130741b0e7,i8,i15;e1583:T11:appElim:xbbbfb819dfb20b145875,x2ddf13902f33d10b9278,i4,i16;e1584:T11:appElim:x1bed53fd97751c172144,x815ef5d05c8514ec459c,i17,e411;e1585:T11:appElim:x17d93a2bc00a94892c2c,xb02738bed1f938162bff,i18,e411",
  "e1586:T10:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e410,i19;e1587:T9:piForm:x1b8578195b133fac70a1,x50d54f6ca4190fd6bc72,e1360,i20;e1588:T8:piForm:x740ec890a37b2842695e,x14a0af32c0145b2cf8b7,e1131,i21;e1589:T7:piForm:x08ae2de3ec478e9612f9,xd453b693521a270c561c,e179,i22;e1590:T6:piForm:x08ae2de3ec478e9612f9,x217f07fc0d8c07594d0c,e98,i23;e1591:T5:piForm:x2006796238039c1078f5,xed30faf711b4277b9b7f,e662,i24;e1594:T8:appElim:x369043ee55c31306fc04,xc7bd2623d7ade2c187ee,e900,e194;e1596:T9:appElim:x41dd040c100b76251cb9,x683a421a2ec88ad82286,e1129,e201;e1597:T8:piForm:x9dcfb49953f0cbf1e6dd,x182c33fe793f56022840,i26,i27;e1598:T7:piForm:x08ae2de3ec478e9612f9,x740ec890a37b2842695e,e179,i28",
  "e1599:T6:piForm:x2006796238039c1078f5,x958eb1fcf8807382497d,e174,i29;e1600:T5:piForm:x3985418a8997277ad8ea,xd290590ef4670695bc25,i25,i30;e1601:T4:piForm:x2ff527e667e033dd20bc,xbfb1ecd60d3787b4c9e5,e665,i31;e1614:S4:betaPi:xe50a68a3318e66730899,x82a2893d012540d0191a;e1616:S4:congAppFun:i33,x9c85be851750b97e18c4;e1618:S4:congPiDom:i34,xb02bd85dd2d033e30541;e1634:S4:betaPi:x77378f5e432be5514807,x9c85be851750b97e18c4;e1635:S4:congPiDom:i36,xb02bd85dd2d033e30541"
] [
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

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1647:S4:root:e1646;e1649:S4:congPiDom:i0,x1c96b90a5491f748358e;e1650:S4:congPiDom:i1,xb02bd85dd2d033e30541"
] [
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

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1665:S5:root:e1664;e1666:S4:congPiCod:x4ef2ce4b89eded36da33,i0;e1667:S4:congPiDom:i1,xb02bd85dd2d033e30541;e1689:S8:betaPi:xbe886d5e2d7c68d209a6,xe93106dbc2bfff46a368;e1691:S8:congAppFun:i3,x9c4e10a7ef594a772e44;e1693:S8:congPiDom:i4,x010b9a63096908c30bdc"
] [
]

private def e1699 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1693

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1715:S8:betaPi:x5b6ebaf808635c2813a1,x9c4e10a7ef594a772e44;e1716:S8:congPiDom:i0,x010b9a63096908c30bdc"
] [
]

private def e1721 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1716

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1739:S9:betaPi:xdf6d0ff6ce0c56f898ad,x44030ca211a2a92d0431;e1741:S9:congAppFun:i0,x93ab7058ba75994f43b7;e1742:S8:congPiCod:x37c3ae40fed3669e6e26,i1"
] [
]

private def e1747 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1742

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1765:S9:betaPi:x29bf58336bfec23045cc,x93ab7058ba75994f43b7;e1766:S8:congPiCod:x37c3ae40fed3669e6e26,i0"
] [
]

private def e1771 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1766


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

private def e1793 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1788

private def e1802 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a463f3cd5d65a3ab5714) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea50578066f1875556e5)

private def e1806 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31c91d5458e6d3b63ec0 e1802

private def e1815 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3148a7201abfae7e5ecc e1806

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1825:S9:betaPi:x35a586bd480e36ecb998,x6ec5fb851516271acc72;e1826:S9:congAppFun:i0,x9dcc403caa19d1550c37"
] [
]

private def e1834 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3148a7201abfae7e5ecc e1826

private def e1844 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b3b0f0ca578f045e75c4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcc403caa19d1550c37)

private def e1852 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3148a7201abfae7e5ecc e1844

private def e1867 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_089d27026a3bb50d9612) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4061c059fb13ad753bf9)

private def e1869 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4714d72b2b31d7bf95cd e1867

private def e1874 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1869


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

private def e1903 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1898

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1912:S10:betaPi:x161c7060e7c56fc8d59f,x5f1b5206711b41dd8873;e1914:S10:congAppFun:i0,x4a335c7ece839d5c562e;e1915:S10:congAppFun:i1,x05b075e7750afd998d8f"
] [
]

private def e1919 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_253cb5b143dd47e1e84c e1915

private def e1924 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1919

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1934:S10:betaPi:x0065e9f04d676e2036d4,x4a335c7ece839d5c562e;e1935:S10:congAppFun:i0,x05b075e7750afd998d8f"
] [
]

private def e1938 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_253cb5b143dd47e1e84c e1935

private def e1943 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1938

private def e1953 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed08824bb1875acbfae3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05b075e7750afd998d8f)

private def e1956 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_253cb5b143dd47e1e84c e1953

private def e1961 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1956

private def e1976 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcb21dd51d62b76623ef) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4062c54e46673f619ce8)

private def e1978 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e59d2c28ba64862e1e8c e1976

private def e1983 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7afa28eac6664a0218a3 e1978

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2011:S8:betaPi:xbe886d5e2d7c68d209a6,xf53fa47f7bbcf2b1a226;e2012:S8:congAppFun:i0,x9c4e10a7ef594a772e44"
] [
]

private def e2016 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7ec0e268ebe737881b84 e2012

private def e2032 : S 8 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea2b62d574d84caefb41) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44)

private def e2036 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7ec0e268ebe737881b84 e2032

private def e2056 : S 9 :=
.congLam (e351)

private def e2062 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_82d78296a04d5f6732a1 e2056

private def e2064 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_877102d809db58b3befb e2062

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2066:S8:congPiDom:e2064,xe44fc4ff9a062b8f1283;e2068:S8:congPiDom:i0,xad0729d83343d5705ee5"
] [
]

private def e2074 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f247a219499d80838f8 e2068


private def e2089 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_23598baa68957ccb5f95 e591

private def e2091 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e756f4c995276ef991c e2089

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2092:S8:congPiCod:x0d2bb16449e159b95697,e2091;e2093:S8:congPiDom:i0,xad0729d83343d5705ee5"
] [
]

private def e2098 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f247a219499d80838f8 e2093

private def e2108 : S 11 :=
.congLam (e840)

private def e2117 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8b01caf0d6f98d9042b9 e2108

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2119:S9:congPiDom:e2117,x4218de64d5dda5d789c0;e2120:S8:congPiCod:x37c3ae40fed3669e6e26,i0"
] [
]

private def e2125 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f247a219499d80838f8 e2120


private def e2146 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da4819e167523482cce7 e1069

private def e2148 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e59d2c28ba64862e1e8c e2146

private def e2153 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f247a219499d80838f8 e2148


private def e2167 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31310589a92327399900 e2062

private def e2169 : S 8 :=
.congPiDom (e2167) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e97217376c0a9cd16383)

private def e2173 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7ec0e268ebe737881b84 e2169


private def e2182 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31c91d5458e6d3b63ec0 e2089

private def e2183 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e4eeb0fbcc35c6e2895b) (e2182)

private def e2187 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7ec0e268ebe737881b84 e2183

private def e2211 : C 4 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_d7a18b5bc7fcb11920b2
    ⟨#[
      (e1618),
      (e1635),
      (e1650),
      (e1667),
      (e1699),
      (e1721),
      (e1747),
      (e1771),
      (e1793),
      (e1815),
      (e1834),
      (e1852),
      (e1874),
      (e1903),
      (e1924),
      (e1943),
      (e1961),
      (e1983),
      (e2016),
      (e2036),
      (e2074),
      (e2098),
      (e2125),
      (e2153),
      (e2173),
      (e2187)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ecffff1483668ef1afea),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a695722969dc37b759f4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c4dff6d97e835bb4fbc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8e2e8b8fe7c1ea7f423e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2275d2dd0468d3135ede),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1095bec4d89e407aeea5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5070f70903f84b25c7b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a24d4d69033d9200e0d9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_28c543aff61b144ed1d5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83cf6016f427e2086adb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f706383a119e644c93fe),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ca5b784fdea8536f8bbb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7bde97abf26122c72329),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_084a912e53dba9d9269d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7af05189a930df458ee),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ca290d5a2e9968f291e5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3187c320567097640bc0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_87e164084052e5d023f7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_914bbad1261c4de10439),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_daf1c473d39aad6586c9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f40555ef9f00cce1e9a1)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2212:T4:convert:xecffff1483668ef1afea,xcc7dea01b0f9f70f488d,e658,e1601,e2211;e2213:T4:lamIntro:x2ff527e667e033dd20bc,e665,e91;e2214:T4:appElim:x74fb1b39a5b51559f622,x794beb2385ba29a2a88b,i0,i1;e2216:T6:const:xefcf5258f7ac1893910c,e23;e2217:T6:appElim:x39e100ccd2d3487475a1,xa106cca66cedc9381f50,i3,e98;e2218:T6:appElim:x545fb4a3c03c82a175c1,xd064c25dd26291905510,i4,e98;e2222:T9:cumul:xeca3dc2b6caf4867e1d4,e400;e2223:T8:lamIntro:x0b123886a2f1ca52dc20,e434,i6;e2224:T7:lamIntro:xc7c74dd6d73ced3b4686,e435,i7;e2225:T7:appElim:x3ab2751b537a63f167fc,x6063f25f00d066965c89,e433,i8",
  "e2226:T10:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,e445,e205;e2227:T9:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,e451,i10;e2228:T8:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,e888,i11;e2229:T7:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,e439,i12;e2233:S7:betaPi:x7e2e7dd5e7d68c6b4110,x2ce2edb4b4eedb8ccc70;e2234:S7:congAppFun:i14,x7515690901ac6dd75192;e2236:S7:congPiDom:i15,x8fee3d4145aa26ac2d10;e2244:S7:betaPi:x463cd5d893fe98804d67,x7515690901ac6dd75192;e2245:S7:congPiDom:i17,x8fee3d4145aa26ac2d10;e2253:S11:betaPi:xa8c8fc618452e2baa732,x45d62506e29fc638d0e0",
  "e2254:S11:congAppFun:i19,x59c08ee6f014bf50278f"
] [
]

private def e2262 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02c777b4feafcc211259 e2254

private def e2269 : S 11 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c08ee6f014bf50278f)

private def e2275 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02c777b4feafcc211259 e2269

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2283:S12:betaPi:xba34911f0b27be04662c,x529046b42afab1ece74c;e2284:S12:congAppFun:i0,x5ed7a14626a13a8e2d8f"
] [
]

private def e2290 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_178e21b475696652e9a0 e2284

private def e2301 : S 12 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5ed7a14626a13a8e2d8f)

private def e2307 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_178e21b475696652e9a0 e2301

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2319:S11:betaPi:xa8c8fc618452e2baa732,xabb7c7809fdccfdb450a;e2320:S11:congAppFun:i0,x59c08ee6f014bf50278f"
] [
]

private def e2324 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_743d7d1e562fb09fe96f e2320


private def e2334 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_743d7d1e562fb09fe96f e2269

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2344:S7:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e2345:S7:congPiDom:i0,xa29128a05eed32aa34c6;e2349:S11:congPiDom:e360,x1f7880e8737675c0efb8"
] [
]

private def e2352 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2349

private def e2354 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2626bab8fbc53121cdcc e2352

private def e2356 : S 11 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (e840)

private def e2359 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cf81173829721d0a9eca e2356

private def e2361 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2626bab8fbc53121cdcc e2359


private def e2370 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_743d7d1e562fb09fe96f e360

private def e2385 : C 7 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2236),
      (e2245),
      (e2262),
      (e2275),
      (e2290),
      (e2307),
      (e2324),
      (e2334),
      (e2345),
      (e2354),
      (e2361),
      (e2370)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c0aaf31bbcc06bb12148),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dfaf6525dfa86f52c5d9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_01e01bbf48667fe38dad),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_84c8444e65c9c171852f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f037ff81961229cda19e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_34e5484d9b6be9329748),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3f569567d54db949d2be),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f2214f9d3dfab2057be),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45b963182f28d99eef8a)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2386:T7:convert:xc0aaf31bbcc06bb12148,xfa34719ab4861ce3b645,e2225,e2229,e2385;e2387:T7:appElim:x7055a000b335b678e2ab,xa29128a05eed32aa34c6,i0,e634;e2388:T11:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e643,e644;e2389:T11:cumul:x1b8578195b133fac70a1,i2;e2390:T10:lamIntro:xc7646540dd7e659fc407,e206,i3;e2391:T9:lamIntro:xe1d07338c040d26dff49,e207,i4;e2392:T8:lamIntro:xb7e6cb354a8df3738086,e208,i5;e2393:T7:lamIntro:x088ec0f4742a888f4d7e,e209,i6;e2394:T7:appElim:x60ec318a62e44b6c9d5f,x355dea50cdf532962853,i1,i7;e2395:T7:appElim:x9f9a03288a6b4e36d75e,x1b54ab3d080b4805429a,i8,e105",
  "e2396:T7:appElim:x61babc0a06ef8aba8578,x463cd5d893fe98804d67,i9,e105;e2401:T9:lamIntro:x0b123886a2f1ca52dc20,e685,e204;e2402:T8:lamIntro:xc7c74dd6d73ced3b4686,e686,i11;e2403:T8:appElim:x974c57d820d6c588f1a1,xbbb562d49f45bcf2e8b9,e684,i12;e2404:T11:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,e696,e446;e2405:T10:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,e702,i14;e2406:T9:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,e1117,i15;e2407:T8:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,e180,i16;e2411:S8:betaPi:xae5f11a052ebd24548e7,xebb2efb119c00b5515c4"
] [
]

private def e2414 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cc3be089fc8af3adfa4d e2411

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2422:S8:betaPi:x23593caaab521d12b976,xc8d46f627f24dac493a4;e2423:S8:congPiDom:i0,xe3b2551c732f9e0a5e08;e2431:S12:betaPi:x53c1d43eac36ac100e78,xa36b44bb92e10ccaf8b4"
] [
]

private def e2434 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ce26bd544b5ee64d811f e2431

private def e2440 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e2434

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2447:S12:betaPi:x7fc116f81de1ab38c052,xf6020bec2f79974210d6;e2448:S12:congPiDom:i0,x73f995e3d5728ec5fa67"
] [
]

private def e2453 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e2448

private def e2461 : S 13 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7da9e387767e5c47303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_da372274329b48c552e1)

private def e2463 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_aefbf283d068eae9da33 e2461

private def e2468 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e2463

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2479:S13:betaPi:x1755ffb068082f657e2d,xadda655474ce61997111;e2480:S12:congPiCod:xb02738bed1f938162bff,i0"
] [
]

private def e2485 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e2480

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2497:S12:betaPi:x53c1d43eac36ac100e78,x2f252033ccef6a6a834a;e2498:S12:congAppFun:i0,xf6020bec2f79974210d6"
] [
]

private def e2502 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e2498


private def e2512 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e2447

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2522:S8:head:x182c33fe793f56022840,x182c33fe793f56022840;e2523:S8:congPiDom:i0,x66c79b412540cefedf76"
] [
]

private def e2532 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_007bf533829560530540 e600


private def e2539 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_782910e8eb1b0fca5af6 e1069


private def e2548 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e600

private def e2563 : C 8 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2414),
      (e2423),
      (e2440),
      (e2453),
      (e2468),
      (e2485),
      (e2502),
      (e2512),
      (e2523),
      (e2532),
      (e2539),
      (e2548)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9bd29f86e1463753a9b8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7aa4834f7ac072b7c998),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad8aad78414f25d3768d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_99626ced2b8967c6618d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b10d2810a08f147a021c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af471bc3146205b9cf9d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a4d9c9a52f2d4b0df2c0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463c4b12c25c7ef810f1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ccf3865b4a3a183587e7)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2564:T8:convert:x9bd29f86e1463753a9b8,x404b5de2e790e15a378c,e2403,e2407,e2563;e2565:T8:appElim:xe8d9cb5ddbad2ec36aaf,x66c79b412540cefedf76,i0,e883;e2566:T12:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e891,e892;e2567:T12:cumul:x50d54f6ca4190fd6bc72,i2;e2568:T11:lamIntro:xd3bc479f5fb249b99ac2,e447,i3;e2569:T10:lamIntro:xc6b51e3ba4892036cdb0,e448,i4;e2570:T9:lamIntro:x45e80a32c899dfd6b11b,e449,i5;e2571:T8:lamIntro:xfafdfa0063130741b0e7,e450,i6;e2572:T8:appElim:x5f754c0a8c2983401ae9,x955610250762c76cd28b,i1,i7;e2573:T8:appElim:x56760c9c60918cbf3d6f,xd66039ffdcdc7807553a,i8,e194",
  "e2574:T8:appElim:x6164f46507e2b2c8afe0,x23593caaab521d12b976,i9,e194;e2575:T7:piForm:x9dcfb49953f0cbf1e6dd,x182c33fe793f56022840,e2396,i10;e2577:T8:appElim:xed88dce83fa3ae5d4c4a,x5185e3c12dc65a8f34dd,e194,e194;e2582:T11:cumul:xeca3dc2b6caf4867e1d4,e205;e2583:T10:lamIntro:x0b123886a2f1ca52dc20,e915,i13;e2584:T9:lamIntro:xc7c74dd6d73ced3b4686,e916,i14;e2585:T9:appElim:xeaca7f50007f3218225c,x7502c56985a83fa8f0a0,e914,i15;e2586:T12:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,e925,e697;e2587:T11:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,e931,i17;e2588:T10:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,e1346,i18",
  "e2589:T9:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,e400,i19;e2593:S9:betaPi:xb5e1523785aff7d931ca,x9087af0e9d12aeec4897;e2594:S9:congAppFun:i21,xfe27776f1e5088aaa4fe;e2596:S9:congPiDom:i22,x0c98c69298b2d89d625d;e2604:S9:betaPi:x307e4da5e86f9f55da07,xfe27776f1e5088aaa4fe;e2605:S9:congPiDom:i24,x0c98c69298b2d89d625d;e2613:S13:betaPi:x78f21d22a17346004efe,xb1aa410e8bf1de9533c9;e2614:S13:congAppFun:i26,x6a8a7e2188ee7fa75bc7;e2616:S13:congPiDom:i27,x7f370f71cfeea0344b1b"
] [
]

private def e2622 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_380ff2c071196bc39b05 e2616

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2629:S13:betaPi:xd73181edcb26dbe55a02,x6a8a7e2188ee7fa75bc7;e2630:S13:congPiDom:i0,x7f370f71cfeea0344b1b"
] [
]

private def e2635 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_380ff2c071196bc39b05 e2630

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2643:S14:betaPi:x73b8f934487872eca53e,x64fc559da80cee27871e;e2644:S14:congAppFun:i0,xfc0f619b93beb35ce0a4;e2645:S13:congPiCod:xf7cab4144f5b47bea6ec,i1"
] [
]

private def e2650 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_380ff2c071196bc39b05 e2645

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2661:S14:betaPi:xf0868d73562a3a4eaa82,xfc0f619b93beb35ce0a4;e2662:S13:congPiCod:xf7cab4144f5b47bea6ec,i0"
] [
]

private def e2667 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_380ff2c071196bc39b05 e2662

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2679:S13:betaPi:x78f21d22a17346004efe,xd70922f920fc16383e18;e2680:S13:congAppFun:i0,x6a8a7e2188ee7fa75bc7"
] [
]

private def e2684 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7e07ca75fcdbc84f71a8 e2680


private def e2694 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7e07ca75fcdbc84f71a8 e2629

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2704:S9:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e2705:S9:congPiDom:i0,xd1c89b3700d87ae188dc;e2709:S13:congPiDom:e849,xd73181edcb26dbe55a02"
] [
]

private def e2712 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2709

private def e2714 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2f7593aa93f413acf863 e2712

private def e2716 : S 13 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f7cab4144f5b47bea6ec) (e1298)

private def e2719 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e621f309f62d71d0df1e e2716

private def e2721 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2f7593aa93f413acf863 e2719


private def e2730 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7e07ca75fcdbc84f71a8 e849

private def e2745 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2596),
      (e2605),
      (e2622),
      (e2635),
      (e2650),
      (e2667),
      (e2684),
      (e2694),
      (e2705),
      (e2714),
      (e2721),
      (e2730)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e154fbed77bbef3e0f01),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f58e9e75585a5879503),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8663d38da677c0351422),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_69e01dd9add2c78dd470),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8e6cc3855de604803378),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3df9fc7db8282ac6c9aa),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_aef2ca2a6b936ea8ae8d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad4c2d2b4c36e211e5b2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e3b30f449fe8d6f8c470)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2746:T9:convert:xe154fbed77bbef3e0f01,xfa34719ab4861ce3b645,e2585,e2589,e2745;e2747:T9:appElim:xc7bd2623d7ade2c187ee,xd1c89b3700d87ae188dc,i0,e1112;e2748:T13:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e1120,e1121;e2749:T13:cumul:x1b8578195b133fac70a1,i2;e2750:T12:lamIntro:xc7646540dd7e659fc407,e698,i3;e2751:T11:lamIntro:xe1d07338c040d26dff49,e699,i4;e2752:T10:lamIntro:xb7e6cb354a8df3738086,e700,i5;e2753:T9:lamIntro:x088ec0f4742a888f4d7e,e701,i6;e2754:T9:appElim:x457e7c1aa2679ed701ee,xc6b4e97c573d939f7572,i1,i7;e2755:T9:appElim:x9e056103386ad05d9d9f,x942e3b1b8ce4b70c0845,i8,e201",
  "e2756:T9:appElim:x58bdea1e3c28d008f853,x307e4da5e86f9f55da07,i9,e201;e2757:T8:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e2577,i10;e2762:T11:lamIntro:x0b123886a2f1ca52dc20,e1145,e446;e2763:T10:lamIntro:xc7c74dd6d73ced3b4686,e1146,i12;e2764:T10:appElim:xe7ec7edf80467edc44ac,xb1e77cb36f42c9100d1e,e1144,i13;e2765:T13:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,e1156,e926;e2766:T12:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,e1162,i15;e2767:T11:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,e1572,i16;e2768:T10:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,e204,i17;e2772:S10:betaPi:xcc7edc238326af0e3cee,x475c000db9bd199af6df",
  "e2773:S10:congAppFun:i19,x32af9ebf291ed8ef17cf;e2775:S10:congPiDom:i20,xda4a375aec2e00b54f57;e2783:S10:betaPi:xdf96c216643bb607dff9,x32af9ebf291ed8ef17cf;e2784:S10:congPiDom:i22,xda4a375aec2e00b54f57;e2792:S14:betaPi:x938297c0822b9302b9c4,x9da7ed4482c448caf80e;e2793:S14:congAppFun:i24,xaf376959c7b0218ec3fe"
] [
]

private def e2801 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b1f92cab685d1ae7d998 e2793

private def e2808 : S 14 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_895bebae4ae10a54af4f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af376959c7b0218ec3fe)

private def e2814 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b1f92cab685d1ae7d998 e2808

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2822:S15:betaPi:xf98227b264cbb5dc3d9d,x5276658f04e13382bd2a;e2823:S15:congAppFun:i0,x37149dfc25e428fd546c"
] [
]

private def e2827 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e9a392ea7a73c1576a1 e2823

private def e2829 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6373a9abacb048f4762 e2827

private def e2840 : S 15 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eb4228d3dadaeed7e12) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37149dfc25e428fd546c)

private def e2844 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e9a392ea7a73c1576a1 e2840

private def e2846 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6373a9abacb048f4762 e2844

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2858:S14:betaPi:x938297c0822b9302b9c4,x61f6c306fcb0ca95d8bd;e2859:S14:congAppFun:i0,xaf376959c7b0218ec3fe"
] [
]

private def e2863 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e2859


private def e2873 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e2808

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2883:S10:head:x182c33fe793f56022840,x182c33fe793f56022840;e2884:S10:congPiDom:i0,x5d3bf7bc4937b4a8d675"
] [
]

private def e2893 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d0fa58d55c8a0da5a81d e1078


private def e2898 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e9a392ea7a73c1576a1 e1524

private def e2900 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_09d4d5b801e53c8f878c e2898


private def e2909 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e1078

private def e2924 : C 10 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2775),
      (e2784),
      (e2801),
      (e2814),
      (e2829),
      (e2846),
      (e2863),
      (e2873),
      (e2884),
      (e2893),
      (e2900),
      (e2909)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c0ad6a36182aa22d8a29),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a381c72d13f5b205df38),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b91374b0f644ded6df16),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91bbab19e9b81795c64a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_57d9f36cb385feed4f34),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb6174fec739df3504a6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c791111009ad70c9270c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_db41209bff5dde7aa954),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9bf75fdb2ac613ba6845)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2925:T10:convert:xc0ad6a36182aa22d8a29,x404b5de2e790e15a378c,e2764,e2768,e2924;e2926:T10:appElim:x683a421a2ec88ad82286,x5d3bf7bc4937b4a8d675,i0,e1341;e2927:T14:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e1349,e1350;e2928:T14:cumul:x50d54f6ca4190fd6bc72,i2;e2929:T13:lamIntro:xd3bc479f5fb249b99ac2,e927,i3;e2930:T12:lamIntro:xc6b51e3ba4892036cdb0,e928,i4;e2931:T11:lamIntro:x45e80a32c899dfd6b11b,e929,i5;e2932:T10:lamIntro:xfafdfa0063130741b0e7,e930,i6;e2933:T10:appElim:xb294f6f5b0947f91e7dc,x2edfeff78e8f848ef00f,i1,i7;e2934:T10:appElim:xffbcdddae5a4ba50f754,x14a8f79d091054a49f83,i8,e409",
  "e2935:T10:appElim:xde0d936cd54f5c2b0737,xdf96c216643bb607dff9,i9,e409;e2936:T9:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e1133,i10;e2937:T8:piForm:x1b8578195b133fac70a1,x50d54f6ca4190fd6bc72,e2757,i11;e2938:T7:piForm:x740ec890a37b2842695e,x14a0af32c0145b2cf8b7,e2575,i12;e2939:T6:piForm:x08ae2de3ec478e9612f9,xd453b693521a270c561c,e2218,i13;e2940:T5:piForm:x08ae2de3ec478e9612f9,x217f07fc0d8c07594d0c,e91,i14;e2941:T4:piForm:x2006796238039c1078f5,xed30faf711b4277b9b7f,e144,i15;e2943:T9:fstElim:xa26c5e6b4110585c535a,e201;e2947:T9:sndElim:x3cf8cf39bd8dcb022fc6,xa26c5e6b4110585c535a,e201;e2948:T9:appElim:x8a9d15332adb35642721,x07926061efb71da5e015,e201,i18",
  "e2949:T9:pairIntro:x50d54f6ca4190fd6bc72,i11,i17,i19;e2950:T8:lamIntro:x14a0af32c0145b2cf8b7,i12,i20;e2951:T7:lamIntro:xd453b693521a270c561c,i13,i21;e2952:T6:lamIntro:x217f07fc0d8c07594d0c,i14,i22;e2953:T5:lamIntro:xed30faf711b4277b9b7f,i15,i23;e2954:T4:lamIntro:x3985418a8997277ad8ea,i16,i24;e2955:T4:appElim:x76efe700037b7cbc1ed5,x9a0132e7e589211e2d5e,e2214,i25;e2956:T4:appElim:x7090374f1485408a1741,xb87224409c0fa808c08e,i26,e84;e2957:T4:appElim:x5d2fe1eb531662373187,x09dfea1df22446be66a0,i27,e84;e2972:T7:lamIntro:x0b123886a2f1ca52dc20,e181,e180",
  "e2973:T6:lamIntro:xc7c74dd6d73ced3b4686,e182,i29;e2974:T6:appElim:xe11e484bc56d77ac660e,xfa43449128fc9673bc03,e173,i30;e2975:T9:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,e203,e204;e2976:T8:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,e211,i32;e2977:T7:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,e639,i33;e2978:T6:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,e155,i34;e2982:S6:betaPi:xdef06f6a6eeca489f536,x07a1d7b4a030d2d416f2"
] [
]

private def e2985 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_143cd933a49d483c5026 e2982

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2993:S6:betaPi:xd0f4a08c893ea38d53fb,xc29849df4a7f3412755d;e2994:S6:congPiDom:i0,x8d432664f151582c0a17;e3002:S10:betaPi:xcc7edc238326af0e3cee,x05b075e7750afd998d8f"
] [
]

private def e3005 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_354fa0a89f364b180823 e3002

private def e3011 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e3005

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3018:S10:betaPi:xdf96c216643bb607dff9,xb6263f8b29eb9d152bde;e3019:S10:congPiDom:i0,x87efbeb07db02d4cda38"
] [
]

private def e3024 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e3019

private def e3032 : S 11 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65561d1b7fcbb3a625a4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c1bdd3d0533bd5ac753)

private def e3034 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1f3b369a944ea221ea35 e3032

private def e3039 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e3034

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3050:S11:betaPi:xb02738bed1f938162bff,x43b596ae32b4a7f59f6a;e3051:S10:congPiCod:x683a421a2ec88ad82286,i0"
] [
]

private def e3056 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e3051

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3068:S10:betaPi:xcc7edc238326af0e3cee,x2c3a73b45b381f28af93;e3069:S10:congAppFun:i0,xb6263f8b29eb9d152bde"
] [
]

private def e3073 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e3069


private def e3083 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e3018

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3093:S6:head:x182c33fe793f56022840,x182c33fe793f56022840;e3094:S6:congPiDom:i0,x6e872420dce694944953;e3098:S10:congPiDom:e2883,xdf96c216643bb607dff9"
] [
]

private def e3101 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3098

private def e3103 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_63b40ff295ebaaf963f8 e3101

private def e3105 : S 10 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e591)

private def e3108 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b155c141df12be6d9e69 e3105

private def e3110 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_63b40ff295ebaaf963f8 e3108


private def e3119 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e2883

private def e3134 : C 6 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2985),
      (e2994),
      (e3011),
      (e3024),
      (e3039),
      (e3056),
      (e3073),
      (e3083),
      (e3094),
      (e3103),
      (e3110),
      (e3119)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b87849a278a7e06e7dff),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c9261219a74d2f05ac24),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4d989d7b1f261f1c9228),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1aa458b24d012a127bf),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83596203408b77822497),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98c43adc545cfc6e76ba),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79a5fd8c3403e91e18eb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_942885619084b14fdee4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9db5085ffad2e4b0856a)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3135:T6:convert:xb87849a278a7e06e7dff,x404b5de2e790e15a378c,e2974,e2978,e3134;e3136:T6:appElim:xe90387a90b9c8c3c4369,x6e872420dce694944953,i0,e394;e3137:T9:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,e400,e204;e3138:T8:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,e399,i2;e3139:T7:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,e105,i3;e3140:T6:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,e174,i4;e3141:T10:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e410,e411;e3142:T10:cumul:x50d54f6ca4190fd6bc72,i6;e3143:T9:lamIntro:xd3bc479f5fb249b99ac2,i2,i7;e3144:T8:lamIntro:xc6b51e3ba4892036cdb0,i3,i8",
  "e3145:T7:lamIntro:x45e80a32c899dfd6b11b,i4,i9;e3146:T6:lamIntro:xfafdfa0063130741b0e7,i5,i10;e3147:T6:appElim:x569d8f7902f0377d05f7,x1edfeaf482acab581d3e,i1,i11;e3148:T6:appElim:x545fb4a3c03c82a175c1,x6d27501b0eb014630e09,i12,e98;e3149:T6:appElim:xea1e125d0ec89812d6af,xd0f4a08c893ea38d53fb,i13,e98;e3150:T6:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i14,e2396;e3151:T6:cumul:x897db4146fa986a8835c,i15;e3152:T5:lamIntro:x0b123886a2f1ca52dc20,e156,i16;e3153:T4:lamIntro:xc7c74dd6d73ced3b4686,e157,i17;e3154:T4:appElim:x89527f5dfaa1127aa13d,x76dc3e2382c3319235d6,e154,i18",
  "e3162:T8:appElim:xd605eaa8fe553c607b85,x23593caaab521d12b976,e2573,e194;e3163:T9:appElim:xe27d476541af3f543f0a,x307e4da5e86f9f55da07,e2755,e201;e3164:T8:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i20,i21;e3165:T10:appElim:xc3236b8af09bfef25606,xdf96c216643bb607dff9,e2934,e409;e3166:T9:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e1133,i23;e3170:T13:cumul:xeca3dc2b6caf4867e1d4,e697;e3171:T12:lamIntro:x0b123886a2f1ca52dc20,e1372,i25;e3172:T11:lamIntro:xc7c74dd6d73ced3b4686,e1373,i26;e3173:T11:appElim:xa242157d2a1bd1ea4303,x4b5356b75b8b8a00e7b3,e1371,i27;e3174:T15:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,e1157,e1383",
  "e3175:T14:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,e1382,i29;e3176:T13:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,e892,i30;e3177:T12:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,e1162,i31;e3178:T14:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,e1382,e1157;e3179:T13:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,e1388,i33;e3180:T12:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,i32,i34;e3181:T11:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,e205,i35;e3184:S11:betaPi:xa8c8fc618452e2baa732,x2eaee24c6d721e8df837;e3185:S11:congAppFun:i37,xf6e12c6825f2cf9ea459;e3187:S11:congPiDom:i38,xd69d07814c51170bd89f",
  "e3195:S11:betaPi:x1f7880e8737675c0efb8,xf6e12c6825f2cf9ea459;e3196:S11:congPiDom:i40,xd69d07814c51170bd89f;e3204:S15:betaPi:x56a9fec14cedcff48cd7,x04a708e769f1cada2490;e3205:S15:congAppFun:i42,x5bd042cad00d92762eeb"
] [
]

private def e3213 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a59307006d4fdc05e31d e3205

private def e3220 : S 15 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c29adbab43852c2623f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bd042cad00d92762eeb)

private def e3226 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a59307006d4fdc05e31d e3220

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3235:S16:betaPi:x42861d73735014093419,xdba10e79403fd13bc086;e3236:S16:congAppFun:i0,x582e857bd844c7a930da"
] [
]

private def e3242 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02d7e4eec9665d12da41 e3236

private def e3254 : S 16 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a1520984194c4efd805) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582e857bd844c7a930da)

private def e3260 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02d7e4eec9665d12da41 e3254

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3273:S15:betaPi:x56a9fec14cedcff48cd7,xcf6e488ca34133c21eec;e3274:S15:congAppFun:i0,x5bd042cad00d92762eeb"
] [
]

private def e3278 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b7cdd9ff2bb3227fe924 e3274


private def e3288 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b7cdd9ff2bb3227fe924 e3220

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3298:S11:congPiDom:e360,x6806caf1582d938d9203;e3302:S15:congPiDom:e1307,x1c29adbab43852c2623f"
] [
]

private def e3305 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3302

private def e3308 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_642707055fd1a2e4283b e3305

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3310:S16:head:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd;e3311:S15:congPiCod:xf0868d73562a3a4eaa82,i0"
] [
]

private def e3314 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e5f8d0ebf94833ed3e1 e3311

private def e3316 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_642707055fd1a2e4283b e3314


private def e3325 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b7cdd9ff2bb3227fe924 e1307

private def e3340 : C 11 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e3187),
      (e3196),
      (e3213),
      (e3226),
      (e3242),
      (e3260),
      (e3278),
      (e3288),
      (e3298),
      (e3308),
      (e3316),
      (e3325)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3bab1b502735210f7920),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cea14689bfd72867a7b0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_899cb3083a50114d01a8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c301c4397f810c69445c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f527c5282a0f6a594e2e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f59fedd5031a82cbbf2b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e5d08cffb6c1fbd721d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_30e6a04d6bdaa2c6b64d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c5dbfe09094c42cefd7d)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3341:T11:convert:x3bab1b502735210f7920,xfa34719ab4861ce3b645,e3173,e3181,e3340;e3342:T11:appElim:xc4973f6eacdd028898bc,x6806caf1582d938d9203,i0,e1567;e3343:T15:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e1575,e1576;e3344:T15:cumul:x1b8578195b133fac70a1,i2;e3345:T14:lamIntro:xc7646540dd7e659fc407,e1158,i3;e3346:T13:lamIntro:xe1d07338c040d26dff49,e1159,i4;e3347:T12:lamIntro:xb7e6cb354a8df3738086,e1160,i5;e3348:T11:lamIntro:x088ec0f4742a888f4d7e,e1161,i6;e3349:T11:appElim:x7eb92b847aba15e06319,xb7c34b2caceb9e7e9be7,i1,i7;e3350:T11:appElim:x1bed53fd97751c172144,x3aae42e08117325f8f16,i8,e411",
  "e3351:T11:appElim:x17d93a2bc00a94892c2c,x1f7880e8737675c0efb8,i9,e411;e3352:T10:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e410,i10;e3353:T9:piForm:x50d54f6ca4190fd6bc72,x1b8578195b133fac70a1,e3166,i11;e3354:T8:piForm:x897db4146fa986a8835c,xf1549bf852781838d6c5,e3164,i12;e3355:T7:piForm:x08ae2de3ec478e9612f9,x6c772fe621a1375eb824,e179,i13;e3356:T6:piForm:x08ae2de3ec478e9612f9,x5642d04a54cecaaea919,e98,i14;e3357:T5:piForm:x2006796238039c1078f5,x751110256ad19670d29c,e662,i15;e3359:T8:appElim:x369043ee55c31306fc04,x23593caaab521d12b976,e2573,e194;e3360:T9:appElim:x41dd040c100b76251cb9,x307e4da5e86f9f55da07,e2755,e201;e3361:T8:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i17,i18",
  "e3362:T7:piForm:x08ae2de3ec478e9612f9,x897db4146fa986a8835c,e179,i19;e3363:T6:piForm:x2006796238039c1078f5,x8ff6182553f1ec326b3b,e174,i20;e3364:T5:piForm:x443ac7106a81a478d351,x51eec7f52bc4a38ae682,i16,i21;e3365:T4:piForm:x2ff527e667e033dd20bc,x4dac8117c17dc24f091f,e665,i22;e3377:S4:betaPi:x84120a1e0a0ba545efc5,x82a2893d012540d0191a;e3378:S4:congAppFun:i24,x9c85be851750b97e18c4;e3380:S4:congPiDom:i25,x66f544684c4d55cbd81c;e3396:S4:betaPi:x8bc7664173f3461ddfb2,x9c85be851750b97e18c4;e3397:S4:congPiDom:i27,x66f544684c4d55cbd81c"
] [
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

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3409:S4:root:e3408;e3411:S4:congPiDom:i0,x93ae023dc5aceab96416;e3412:S4:congPiDom:i1,x66f544684c4d55cbd81c"
] [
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

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3426:S5:root:e3425;e3427:S4:congPiCod:x4ef2ce4b89eded36da33,i0;e3428:S4:congPiDom:i1,x66f544684c4d55cbd81c;e3447:S8:betaPi:xd0eff06765e6a4c22fa1,xe93106dbc2bfff46a368;e3448:S8:congAppFun:i3,x9c4e10a7ef594a772e44;e3450:S8:congPiDom:i4,x1c4a63f9fd7d7e76202b"
] [
]

private def e3456 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3450

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3472:S8:betaPi:xf344cfca29b5b23dcead,x9c4e10a7ef594a772e44;e3473:S8:congPiDom:i0,x1c4a63f9fd7d7e76202b"
] [
]

private def e3478 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3473

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3495:S9:betaPi:x4188421e1a7d6c66042d,x44030ca211a2a92d0431;e3496:S9:congAppFun:i0,x93ab7058ba75994f43b7;e3497:S8:congPiCod:xf4b2150a2d60fb9f5302,i1"
] [
]

private def e3502 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3497

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3520:S9:betaPi:x8dfd890288d3fcce5293,x93ab7058ba75994f43b7;e3521:S8:congPiCod:xf4b2150a2d60fb9f5302,i0"
] [
]

private def e3526 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3521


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

private def e3548 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3543


private def e3557 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e802e4e3f00a94194b89 e1806

private def e3562 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3557


private def e3573 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e802e4e3f00a94194b89 e1826

private def e3578 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3573


private def e3589 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e802e4e3f00a94194b89 e1844

private def e3594 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3589

private def e3608 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_089d27026a3bb50d9612) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e44fc4ff9a062b8f1283)

private def e3610 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_49d8dc4eb5582c38886c e3608

private def e3615 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3610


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

private def e3644 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3639


private def e3659 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8c6aeb2882e0388bfdbd e1915


private def e3675 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8c6aeb2882e0388bfdbd e1935


private def e3691 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8c6aeb2882e0388bfdbd e1953

private def e3705 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcb21dd51d62b76623ef) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_de9ad929c7efa7db1993)

private def e3707 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae7e50291a6821476929 e3705

private def e3712 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_046fe440a2b59a3fa925 e3707

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3738:S8:betaPi:xd0eff06765e6a4c22fa1,xf53fa47f7bbcf2b1a226;e3739:S8:congAppFun:i0,x9c4e10a7ef594a772e44"
] [
]

private def e3743 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c3692950147c8db07d75 e3739

private def e3759 : S 8 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4445239a7d496712b75c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4e10a7ef594a772e44)

private def e3763 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c3692950147c8db07d75 e3759

private def e3782 : S 9 :=
.congLam (e2883)

private def e3786 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_82d78296a04d5f6732a1 e3782

private def e3788 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_877102d809db58b3befb e3786

private def e3789 : S 8 :=
.congPiDom (e3788) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4061c059fb13ad753bf9)

private def e3797 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_144ed4b51dc4bb2bf9f6 e3789


private def e3809 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_23598baa68957ccb5f95 e360

private def e3811 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e756f4c995276ef991c e3809

private def e3812 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_09cea882e4b701f5ec24) (e3811)

private def e3818 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_144ed4b51dc4bb2bf9f6 e3812

private def e3826 : S 11 :=
.congLam (e600)

private def e3833 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8b01caf0d6f98d9042b9 e3826

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3835:S9:congPiDom:e3833,xea6f78be6ea87ad7f33b;e3836:S8:congPiCod:xf4b2150a2d60fb9f5302,i0"
] [
]

private def e3839 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3836

private def e3841 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f21417b5550005bc1ea9 e3839


private def e3856 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da4819e167523482cce7 e849

private def e3858 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae7e50291a6821476929 e3856

private def e3861 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e3858

private def e3863 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f21417b5550005bc1ea9 e3861


private def e3877 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31310589a92327399900 e3786

private def e3879 : S 8 :=
.congPiDom (e3877) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0873cab43833b30f4ac0)

private def e3883 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c3692950147c8db07d75 e3879


private def e3892 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31c91d5458e6d3b63ec0 e3809

private def e3893 : S 8 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50101f484b795e64660f) (e3892)

private def e3897 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c3692950147c8db07d75 e3893

private def e3921 : C 4 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_d7a18b5bc7fcb11920b2
    ⟨#[
      (e3380),
      (e3397),
      (e3412),
      (e3428),
      (e3456),
      (e3478),
      (e3502),
      (e3526),
      (e3548),
      (e3562),
      (e3578),
      (e3594),
      (e3615),
      (e3644),
      (e3659),
      (e3675),
      (e3691),
      (e3712),
      (e3743),
      (e3763),
      (e3797),
      (e3818),
      (e3841),
      (e3863),
      (e3883),
      (e3897)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_71a23abde25460919e7a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_22e6f84bd1ce14e1b37c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ef6b9d46e58c26b809f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_35cbf2b3f52fbe9fb93a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_590850bed74d2b43868d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0078b98598dd8acf25ae),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39ce7731a1f60e65ab49),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ac010d6c486459156d59),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ec86057d08b22890ddd1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5b93780d024503a926d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7c5bc0b332fe5ef1d3ce),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1ce87a7fda4308fd7b01),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f21eb40853d8825a62c5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f978bdf223e7641389c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37da983cc9efcfc71348),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f8bf19577d63b33accc3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ae41271a3b532118fc2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8cb0511d84d36635f5da),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_09f815b3b935dcc1aeef),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c01a4984e1c84d7d19d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb66a7cc1866740ebbeb)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3922:T4:convert:x71a23abde25460919e7a,x8b6debaba22eb463dd9e,e3154,e3365,e3921;e3923:T4:appElim:x74fb1b39a5b51559f622,x72c34ef8f8535463a158,i0,e2213;e3924:T8:appElim:x6164f46507e2b2c8afe0,xc7bd2623d7ade2c187ee,e900,e194;e3925:T7:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,e653,i2;e3926:T9:appElim:x58bdea1e3c28d008f853,x683a421a2ec88ad82286,e1129,e201;e3927:T8:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e2577,i4;e3928:T10:appElim:xde0d936cd54f5c2b0737,xc4973f6eacdd028898bc,e1358,e409;e3929:T9:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e1133,i6;e3930:T8:piForm:x50d54f6ca4190fd6bc72,x1b8578195b133fac70a1,i5,i7;e3931:T7:piForm:x897db4146fa986a8835c,xf1549bf852781838d6c5,i3,i8",
  "e3932:T6:piForm:x08ae2de3ec478e9612f9,x6c772fe621a1375eb824,e2218,i9;e3933:T5:piForm:x08ae2de3ec478e9612f9,x5642d04a54cecaaea919,e91,i10;e3934:T4:piForm:x2006796238039c1078f5,x751110256ad19670d29c,e144,i11;e3935:T9:fstElim:x07926061efb71da5e015,e201;e3937:T9:sndElim:x3cf8cf39bd8dcb022fc6,x07926061efb71da5e015,e201;e3938:T9:appElim:xd75e96a3e044e8a374c1,xa26c5e6b4110585c535a,e201,i14;e3939:T9:pairIntro:x1b8578195b133fac70a1,i7,i13,i15;e3940:T8:lamIntro:xf1549bf852781838d6c5,i8,i16;e3941:T7:lamIntro:x6c772fe621a1375eb824,i9,i17;e3942:T6:lamIntro:x5642d04a54cecaaea919,i10,i18",
  "e3943:T5:lamIntro:x751110256ad19670d29c,i11,i19;e3944:T4:lamIntro:x443ac7106a81a478d351,i12,i20;e3945:T4:appElim:xaf5970070b0d1019df0a,x9c88616d2558bb960e3a,i1,i21;e3946:T4:appElim:x7090374f1485408a1741,x3e0ffc50661ac8187411,i22,e84"
] [
]

private def e3947 : T 4 :=
.appElim (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37088996ff9bd65a2653) (e3946) (e84)
def forwardSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e28, term := e2957 }

def backwardSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e28, term := e3947 }



end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.Universes.CumulativeElimination.EvidenceMaps.Certificate
