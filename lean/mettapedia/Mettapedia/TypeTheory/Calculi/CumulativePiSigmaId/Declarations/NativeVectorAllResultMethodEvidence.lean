module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorAllResultAssembly
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts

public meta import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
public meta import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorAllResultAssembly
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorAllResultAssembly
public meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public meta import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public meta import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
public meta import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
public section

/-! Generated finite evidence; independently replayed by the checking companion. -/

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAllResultComparison.Named.Assembly.Evidence
open Presentation Declaration
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head decoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head decoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e6:X2:snoc:r574e564d3cdf9e872915,xfd68df30b6526d2aba98,r2ec113d8b40f7f163a79;e10:X3:snoc:i0,x2006796238039c1078f5,r2a0decba183f967a7699;e26:X4:snoc:i1,x08ae2de3ec478e9612f9,rbe261adb759aa3486f8c;e156:T6:const:xebe6539c4b4eb6ba35d4,r6bde1c8708a73cc59d36;e157:T6:appElim:x39e100ccd2d3487475a1,x7016e26b82e148b9a138,i3,rfb92de9ad2d284eba393;e165:T7:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,rd46b9e98b3e6a82d2405,r364e906c32a1fece265a;e166:T6:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,r811c48c79398f6d0dc39,i5;e168:T8:cumul:xeca3dc2b6caf4867e1d4,r364e906c32a1fece265a;e169:T7:lamIntro:x0b123886a2f1ca52dc20,i5,i7;e170:T6:lamIntro:xc7c74dd6d73ced3b4686,i6,i8",
  "e171:T6:appElim:xe11e484bc56d77ac660e,xfa43449128fc9673bc03,i4,i9;e196:T9:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,r18e264ae7443180c79f8,rb7b0d4f9c05076ab70ae;e197:T8:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,rb0145ff60fc18bc29654,i11;e198:T7:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,ref66033bccd33ddfc79b,i12;e199:T6:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,rff33acd87c5b03c2f11e,i13;e204:S6:betaPi:xd146da0d1a9ab720cb6e,x07a1d7b4a030d2d416f2"
] [
]

private def e208 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_adc23c960d3d27a6390e e204

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e215:S6:betaPi:x7055a000b335b678e2ab,xc29849df4a7f3412755d;e216:S6:congPiDom:i0,x92df12845a93a3adda6b;e230:S10:betaPi:x3d14aa0ee1750cdf2678,x05b075e7750afd998d8f"
] [
]

private def e234 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a7335c181b4aa3d37d98 e230

private def e240 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e234

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e248:S10:betaPi:xc4973f6eacdd028898bc,xb6263f8b29eb9d152bde;e249:S10:congPiDom:i0,xc2e3450cdd2fc60e5bba"
] [
]

private def e254 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e249

private def e267 : S 11 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8c8fc618452e2baa732) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c1bdd3d0533bd5ac753)

private def e270 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ebfe12387dcda81662da e267

private def e275 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e270

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e283:S11:betaPi:x1f7880e8737675c0efb8,x43b596ae32b4a7f59f6a;e284:S10:congPiCod:x307e4da5e86f9f55da07,i0"
] [
]

private def e289 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8a111d3a403f5efae7a8 e284

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e314:S10:betaPi:x3d14aa0ee1750cdf2678,x2c3a73b45b381f28af93;e315:S10:congAppFun:i0,xb6263f8b29eb9d152bde"
] [
]

private def e319 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e315


private def e329 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_48221895fb770ca73b2b e248

private def e349 : C 6 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_c7f13fa8be7d83d8a317
    ⟨#[
      (e208),
      (e216),
      (e240),
      (e254),
      (e275),
      (e289),
      (e319),
      (e329)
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
  "e350:T6:convert:xd44a3b8e82eed410af2f,xfa34719ab4861ce3b645,e171,e199,e349;e352:T6:idForm:x2006796238039c1078f5,r811c48c79398f6d0dc39,rf690a064aabb944975e0,rf690a064aabb944975e0;e353:T6:cumul:x2006796238039c1078f5,i1;e354:T6:appElim:x3e4f6621568ccac500dc,x2b57fae7b4fab92b5ea7,i0,i2;e360:T9:piForm:xeca3dc2b6caf4867e1d4,xeca3dc2b6caf4867e1d4,rcf26163fe59a0dbcc31b,rb7b0d4f9c05076ab70ae;e361:T8:piForm:x08ae2de3ec478e9612f9,xc7646540dd7e659fc407,r3e07c8af8123696e3523,i4;e362:T7:piForm:x08ae2de3ec478e9612f9,xe1d07338c040d26dff49,re197ee63c3c9ea3d9b51,i5;e363:T6:piForm:x2006796238039c1078f5,xb7e6cb354a8df3738086,r811c48c79398f6d0dc39,i6;e370:T10:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r8dd06e568960d2567ea5,re78213c920befa21e944;e372:T10:lamIntro:x80d7abfcb57830595ef4,i8,r7fbeba8818273106d8c8",
  "e373:T10:appElim:x43d55c8961861bb41778,xe8e4b831c3ede895f4ee,i9,r8dd06e568960d2567ea5;e374:T10:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,i10,r7fbeba8818273106d8c8;e375:T10:cumul:x1b8578195b133fac70a1,i11;e376:T9:lamIntro:xc7646540dd7e659fc407,i4,i12;e377:T8:lamIntro:xe1d07338c040d26dff49,i5,i13;e378:T7:lamIntro:xb7e6cb354a8df3738086,i6,i14;e379:T6:lamIntro:x088ec0f4742a888f4d7e,i7,i15;e380:T6:appElim:x75331d7791745b76e4ef,xae4f42e3a7f47cd6d362,i3,i16;e381:T6:appElim:x545fb4a3c03c82a175c1,x2ac9d2a7e8083e27f05a,i17,rfb92de9ad2d284eba393;e382:T6:appElim:xea1e125d0ec89812d6af,x7055a000b335b678e2ab,i18,rfb92de9ad2d284eba393",
  "e390:T7:cumul:x5d3e7b0e50ed7249e009,re197ee63c3c9ea3d9b51;e391:T7:appElim:x7055a000b335b678e2ab,x0ef4b34943d70aaa2195,rce283a65c0631acae2f9,i20;e392:T7:appElim:x9f9a03288a6b4e36d75e,x463cd5d893fe98804d67,i21,re197ee63c3c9ea3d9b51;e447:C4:trans:r22fcd52f36d27eb68401,rca60108fe6e223d68618;e454:C4:trans:i23,r412ad41ccb6b083dfc2a;e455:C4:symm:re28d47ca058d4a30f082;e456:C4:trans:re28d47ca058d4a30f082,i25;e457:C4:trans:i24,i26;e493:C4:symm:r3b9114e3e22667e336ee;e494:C4:trans:r3b9114e3e22667e336ee,i28",
  "e495:C4:trans:ra3b60ba0f451de1c571d,i29;e513:C4:trans:r61b63880132a7d929884,r777728b99bb48d5639d4;e514:C4:trans:i31,r8624ae8f1896ec0b7635;e527:C4:trans:i32,r16529f17a5de5d3877bf;e528:C4:symm:r6e788303dab2203fc3cc;e529:C4:trans:r6e788303dab2203fc3cc,i34;e530:C4:trans:i33,i35;e531:C4:trans:i30,i36;e532:C4:trans:i37,i34;e533:C4:trans:re28d47ca058d4a30f082,i38",
  "e534:C4:trans:re28d47ca058d4a30f082,i39;e535:C4:trans:i40,i34;e536:C4:trans:re28d47ca058d4a30f082,i41;e537:C4:trans:re28d47ca058d4a30f082,i42;e538:C4:trans:i43,i34;e539:C4:trans:re28d47ca058d4a30f082,i44;e540:C4:trans:re28d47ca058d4a30f082,i45;e541:C4:trans:i46,i34;e542:C4:trans:re28d47ca058d4a30f082,i47;e568:C4:symm:rf4d774c5fbc1c3c8e18a",
  "e569:C4:trans:rf4d774c5fbc1c3c8e18a,i49;e570:C4:trans:r5b44aa3019758da7b6a5,i50;e571:C4:trans:r6e788303dab2203fc3cc,i51;e572:C4:trans:i52,i49;e573:C4:trans:r6e788303dab2203fc3cc,i53;e574:C4:trans:r6e788303dab2203fc3cc,i54;e575:C4:trans:i55,i49;e576:C4:trans:r6e788303dab2203fc3cc,i56;e577:C4:trans:i48,i57;e578:C4:trans:i58,i49",
  "e579:C4:trans:re28d47ca058d4a30f082,i59;e580:C4:trans:i27,i60;e581:C4:trans:i61,i49;e582:C4:trans:r89f2ff6b5cda72ace594,i62;e583:T4:convert:x401061806bcf8f317749,x404b5de2e790e15a378c,r96641d66eb368f59f29a,rb41d017dd3808b1d0a20,i63;e587:T4:appElim:xb85ac78fceba4809d7ed,xc4927d7ed31f637c42bd,i64,r74ee98dff50bb31e1ba0;e608:T4:appElim:xa08b915b3440d750f218,x637e2208361746e72f13,i65,r93519d0d617524026cb7;e609:T4:appElim:x7090374f1485408a1741,xd7626e99262c9e21ec07,i66,rf89a0d3fd4af1bf7786d;e610:T4:appElim:x5d2fe1eb531662373187,xc070633b7877d5417c64,i67,rf89a0d3fd4af1bf7786d;e617:T4:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i68,rab222404a1b298e073e0",
  "e618:T3:piForm:x08ae2de3ec478e9612f9,x897db4146fa986a8835c,rbe261adb759aa3486f8c,i69;e619:T2:piForm:x2006796238039c1078f5,x8ff6182553f1ec326b3b,r2a0decba183f967a7699,i70;e620:T1:piForm:xfd68df30b6526d2aba98,x51eec7f52bc4a38ae682,r2ec113d8b40f7f163a79,i71;e621:T0:piForm:xd9099ae41a1c6a1cb998,x7aa05895bba95790d433,r7a268c731e7a9afff236,i72;e622:T7:const:xfd72d6a3055c3dc99790,i73;e623:T7:appElim:xd064c25dd26291905510,x20a94ea8338ebcab79f3,i74,re197ee63c3c9ea3d9b51;e624:T7:appElim:xcce8a3ce3397a9d6a0fb,x882d6b56834a7cc595c6,i75,re197ee63c3c9ea3d9b51;e625:T7:appElim:x9f9a03288a6b4e36d75e,x56572cec585184e29862,i76,re197ee63c3c9ea3d9b51;e626:T7:appElim:x61babc0a06ef8aba8578,x2bda5d9afbc1daa58bcc,i77,re197ee63c3c9ea3d9b51;e637:T1:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r579b334deaab55db1c09,r7b7ffdffff88fd07525e",
  "e670:C4:trans:r4917577ee7a963f4d446,r332cb53a039cc4844568;e677:C4:trans:i80,r343f3582a5e6fcc35c51;e678:C4:symm:r1ef9e98b5d957b34501c;e679:C4:trans:r1ef9e98b5d957b34501c,i82;e680:C4:trans:i81,i83;e712:C4:symm:rdf5039f7aebf0d6fee20;e713:C4:trans:rdf5039f7aebf0d6fee20,i85;e714:C4:trans:r12edbc43fc88433183d9,i86;e729:C4:trans:r87dc56f04aa29f132622,r155efaaa5a4dfc7ab61f;e730:C4:trans:i88,r79fb5d93c6220bf677bb",
  "e742:C4:trans:i89,rdb01122b6caabf57215f;e743:C4:symm:r3b8a18202ea4d77970ef;e744:C4:trans:r3b8a18202ea4d77970ef,i91;e745:C4:trans:i90,i92;e746:C4:trans:i87,i93;e747:C4:trans:i94,i91;e748:C4:trans:r1ef9e98b5d957b34501c,i95;e749:C4:trans:r1ef9e98b5d957b34501c,i96;e750:C4:trans:i97,i91;e751:C4:trans:r1ef9e98b5d957b34501c,i98",
  "e752:C4:trans:r1ef9e98b5d957b34501c,i99;e753:C4:trans:i100,i91;e754:C4:trans:r1ef9e98b5d957b34501c,i101;e755:C4:trans:r1ef9e98b5d957b34501c,i102;e756:C4:trans:i103,i91;e757:C4:trans:r1ef9e98b5d957b34501c,i104;e781:C4:symm:r351d109bc2376943f6b7;e782:C4:trans:r351d109bc2376943f6b7,i106;e783:C4:trans:rf2925321eb8effe818ab,i107;e784:C4:trans:r3b8a18202ea4d77970ef,i108",
  "e785:C4:trans:i109,i106;e786:C4:trans:r3b8a18202ea4d77970ef,i110;e787:C4:trans:r3b8a18202ea4d77970ef,i111;e788:C4:trans:i112,i106;e789:C4:trans:r3b8a18202ea4d77970ef,i113;e790:C4:trans:i105,i114;e791:C4:trans:i115,i106;e792:C4:trans:r1ef9e98b5d957b34501c,i116;e793:C4:trans:i84,i117;e794:C4:trans:i118,i106",
  "e795:C4:trans:r82c598fa0a37dcdd0491,i119;e796:T4:convert:x58fe618fc0a2e1e6f45e,xfa34719ab4861ce3b645,rf2e3de18fedd0b401227,r94a3b7ece31e420af80f,i120;e797:T4:appElim:xef6e0e4f36d08ea7d9c5,xce5473ba2d9a755014a2,i121,r74ee98dff50bb31e1ba0;e802:T8:appElim:xed88dce83fa3ae5d4c4a,x5185e3c12dc65a8f34dd,r534aece673191f529e08,r534aece673191f529e08;e803:T8:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,i123,r07c41680d17703d7171f;e804:T8:cumul:x1b8578195b133fac70a1,i124;e805:T7:lamIntro:xc7646540dd7e659fc407,r85991d854c553f3e4785,i125;e806:T6:lamIntro:xe1d07338c040d26dff49,r99250ba2c83e1ee4203c,i126"
] [
]

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e807:T5:lamIntro:xb7e6cb354a8df3738086,r8850b683f58bf593247f,e806;e808:T4:lamIntro:x088ec0f4742a888f4d7e,ra9c796b8ff0163b24c93,i0;e809:T4:appElim:x38dcfc071d8c128428ec,x305ed71e288652e70783,e797,i1;e810:T4:appElim:x7090374f1485408a1741,xb35f427e4a9d98e9180b,i2,rf89a0d3fd4af1bf7786d;e811:T4:appElim:x5d2fe1eb531662373187,xa27060780ae3276936d3,i3,rf89a0d3fd4af1bf7786d;e825:T6:lamIntro:x0b123886a2f1ca52dc20,r40a4e5b94fc0e4e4dda6,r4ec057243fb248f73891;e826:T5:lamIntro:xc7c74dd6d73ced3b4686,r3b2208d0e18866e8bf53,i5;e827:T5:appElim:xdf0f30f1ec3dce3eb86a,xd9b222a9ccd79e463a7a,r6b2965139ed23ce2e3db,i6;e829:T9:piForm:xb4f93e456b4620d589d9,xb4f93e456b4620d589d9,rcf26163fe59a0dbcc31b,rb7b0d4f9c05076ab70ae;e830:T8:piForm:x08ae2de3ec478e9612f9,xd3bc479f5fb249b99ac2,r3e07c8af8123696e3523,i8",
  "e831:T7:piForm:x08ae2de3ec478e9612f9,xc6b51e3ba4892036cdb0,re197ee63c3c9ea3d9b51,i9;e832:T6:piForm:x2006796238039c1078f5,x45e80a32c899dfd6b11b,r811c48c79398f6d0dc39,i10;e833:T8:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,r3e07c8af8123696e3523,rcf26163fe59a0dbcc31b;e834:T7:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,r0432db7c6e4e1e541d38,i12;e835:T6:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,i11,i13;e836:T5:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,r587987cca324d4b0199b,i14;e841:S5:betaPi:x3945e65c35a525e9e92c,x10a09856ff4a49f9d49f;e843:S5:congAppFun:i16,x673e4ecc26f1f0b1d4b3;e845:S5:congPiDom:i17,x30a1857aa99a4f7a1b30;e852:S5:betaPi:xe90387a90b9c8c3c4369,x673e4ecc26f1f0b1d4b3",
  "e853:S5:congPiDom:i19,x30a1857aa99a4f7a1b30;e865:S9:betaPi:xcd5320a4a07f9b6b73ff,x6ec5fb851516271acc72;e867:S9:congAppFun:i21,x46822c41966942c14476"
] [
]

private def e875 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9896556e862502c79e3e e867

private def e882 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46822c41966942c14476)

private def e888 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9896556e862502c79e3e e882

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e900:S10:betaPi:xcc7edc238326af0e3cee,x29e6362be00331af1526;e902:S10:congAppFun:i0,xfd8f671c52437c194141"
] [
]

private def e908 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dfaf14bc34fce829b780 e902

private def e916 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd8f671c52437c194141)

private def e922 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dfaf14bc34fce829b780 e916

private def e947 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cd5320a4a07f9b6b73ff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcc403caa19d1550c37)

private def e950 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfbd3b0df1143ac672b1 e947

private def e952 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_065b05e15c7239679f4c e950


private def e960 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e39639aceda0a011f6f8 e882

private def e962 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_065b05e15c7239679f4c e960

private def e982 : C 5 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_c7f13fa8be7d83d8a317
    ⟨#[
      (e845),
      (e853),
      (e875),
      (e888),
      (e908),
      (e922),
      (e952),
      (e962)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1eed3a546a0810a4bb37),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f9c6c18220641a056f61),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7c61d582e0a67467eed),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0d8bd56cff3673ff270f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b92fee645f17413bf30d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f8e5cdbf3ca1d030b77),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6e6096956e837ec73fb5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0ea0b3b8212ec2f3fac4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_389990b5029e03a9f2a0)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e983:T5:convert:x1eed3a546a0810a4bb37,x404b5de2e790e15a378c,e827,e836,e982;e986:T5:cumul:x2006796238039c1078f5,re8c0af6d55b0a0664088;e987:T5:appElim:xc070633b7877d5417c64,x75fc559dd31e1b354316,i0,i1;e990:T9:appElim:x62e2c1e2e15bb0cda87a,xf1eda03ec62354b37392,r07c41680d17703d7171f,r07c41680d17703d7171f;e991:T9:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,i3,r8dd06e568960d2567ea5;e992:T9:cumul:x50d54f6ca4190fd6bc72,i4;e993:T8:lamIntro:xd3bc479f5fb249b99ac2,r8036bcfeb0456385daaf,i5;e994:T7:lamIntro:xc6b51e3ba4892036cdb0,r4a62f00bbd3e83841de6,i6;e995:T6:lamIntro:x45e80a32c899dfd6b11b,r5a7cceec38683602eacb,i7;e996:T5:lamIntro:xfafdfa0063130741b0e7,r80aaec9f914651cac440,i8",
  "e997:T5:appElim:x76cbbd042a63e503c23a,x8a3ddd93b5dd8585de36,i2,i9;e998:T5:appElim:x02c898a5fa9dca7e390e,x3bd098284048916a723a,i10,r088a7fed4563d6a06e7a;e999:T5:appElim:x5331ca9ad2f18da19b3f,xe90387a90b9c8c3c4369,i11,r088a7fed4563d6a06e7a;e1000:T4:piForm:x9dcfb49953f0cbf1e6dd,x182c33fe793f56022840,e811,i12;e1001:T3:piForm:x08ae2de3ec478e9612f9,x740ec890a37b2842695e,rbe261adb759aa3486f8c,i13;e1002:T2:piForm:x2006796238039c1078f5,x958eb1fcf8807382497d,r2a0decba183f967a7699,i14;e1003:T1:piForm:x80d7abfcb57830595ef4,xd290590ef4670695bc25,e637,i15;e1004:T0:piForm:xd9099ae41a1c6a1cb998,x16fc13aa9e28f95869b3,r7a268c731e7a9afff236,i16;e1005:T7:const:xbb05b86c587b7291cc54,i17;e1006:T7:appElim:xd064c25dd26291905510,xb422fd9dac405e996ba9,i18,re197ee63c3c9ea3d9b51",
  "e1007:T7:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,re197ee63c3c9ea3d9b51,r364e906c32a1fece265a;e1008:T7:lamIntro:x80d7abfcb57830595ef4,i20,r534aece673191f529e08;e1009:T7:appElim:x70aa1eb6b5fc777f1a97,x393f1a4c93d4a984677d,i19,i21;e1010:T7:appElim:x9f9a03288a6b4e36d75e,x1a7e215b2e10f9b6490e,i22,re197ee63c3c9ea3d9b51;e1011:T7:appElim:x61babc0a06ef8aba8578,x851fa6c145ef55c2208e,i23,re197ee63c3c9ea3d9b51;e1012:T7:appElim:xbeaf96c439d2f4e74e7a,xca7f70fa5ba39fd3f253,i24,re197ee63c3c9ea3d9b51;e1013:T7:appElim:x74251133736ce4f309d3,x4771ebae3507c900a130,e626,i25;e1028:T4:appElim:x38dcfc071d8c128428ec,x305ed71e288652e70783,e797,r342a3e5c9d201e37271a;e1029:T4:appElim:x7090374f1485408a1741,xb35f427e4a9d98e9180b,i27,rf89a0d3fd4af1bf7786d;e1030:T4:appElim:x5d2fe1eb531662373187,xa27060780ae3276936d3,i28,rf89a0d3fd4af1bf7786d",
  "e1031:T4:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i29,rab222404a1b298e073e0;e1032:T3:piForm:x08ae2de3ec478e9612f9,x23e09003749289e9f868,rbe261adb759aa3486f8c,i30;e1033:T2:piForm:x2006796238039c1078f5,x0d57e3d72177d769f8da,r2a0decba183f967a7699,i31;e1034:T1:piForm:xfd68df30b6526d2aba98,xd49b64c606e9a898c42f,r2ec113d8b40f7f163a79,i32;e1035:T0:piForm:xd9099ae41a1c6a1cb998,xd7390df4c139c4a2ad89,r7a268c731e7a9afff236,i33;e1036:T7:const:x83f28e98241a6dba6c95,i34;e1037:T7:appElim:xd064c25dd26291905510,x9b196e7ac04b6e7e7096,i35,re197ee63c3c9ea3d9b51;e1038:T7:appElim:xcce8a3ce3397a9d6a0fb,xf5ecc3527cb7fc5b117b,i36,re197ee63c3c9ea3d9b51;e1039:T7:appElim:x9f9a03288a6b4e36d75e,x857a0706292a503987bc,i37,re197ee63c3c9ea3d9b51;e1040:T7:appElim:x61babc0a06ef8aba8578,xbb95ad11973cf58b3d75,i38,re197ee63c3c9ea3d9b51",
  "e1041:T7:appElim:xbeaf96c439d2f4e74e7a,x4771ebae3507c900a130,i39,re197ee63c3c9ea3d9b51;e1042:T7:idForm:x9dcfb49953f0cbf1e6dd,e392,i26,i40;e1043:T6:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,e382,i41;e1044:T6:cumul:x23e09003749289e9f868,i42;e1045:T5:lamIntro:x0b123886a2f1ca52dc20,r7dc6b8e83ee36a07c70d,i43;e1046:T4:lamIntro:xc7c74dd6d73ced3b4686,raec4c85cb0ac134bc5ba,i44;e1048:T5:appElim:x02c898a5fa9dca7e390e,x3e4f6621568ccac500dc,rf358fdbe24832d62b672,rc88c45c22b9888b30470;e1058:T5:const:xfd72d6a3055c3dc99790,e621;e1059:T5:appElim:x5978e1f6d4b31cb31598,xa20301261146c68a2bc3,i47,r088a7fed4563d6a06e7a;e1060:T5:appElim:xa5c6fc596f7509be6eba,x7b5eff9df9b574500d25,i48,r088a7fed4563d6a06e7a",
  "e1061:T5:appElim:x02c898a5fa9dca7e390e,x065c86a4bb0310e90152,i49,rc88c45c22b9888b30470;e1063:T5:const:xcbf15d421a0ecd2260a1,re745b811a26bc658ec14;e1064:T5:appElim:x5978e1f6d4b31cb31598,xc982ffd4ae8a1456b506,i51,r088a7fed4563d6a06e7a;e1065:T5:appElim:x25bb4742f53c566750d8,x61d729ec072a6887b3b7,i50,i52;e1072:C5:refl:x7128d8b44a5eea52e7f8;e1073:C5:trans:i54,i54;e1074:C5:trans:i55,i54;e1075:C5:trans:i56,i54;e1076:C5:trans:i57,i54;e1077:C5:trans:i58,i54",
  "e1078:C5:trans:i59,i54"
] [
]

private def e1079 : decoder.Code 5 :=
.inherited (.declared (.inl (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1080:S5:root:e1079;e1081:S5:congPiDom:i0,xe588931236a24b22cb84;e1082:C5:single:i1;e1084:C5:refl:xc78ddb585b6e3fe140e7;e1085:C5:trans:i2,i3;e1086:C5:trans:e1078,i4;e1087:C5:symm:i3;e1088:C5:trans:i3,i6;e1089:C5:trans:i5,i7;e1090:C5:trans:i8,i3",
  "e1091:C5:trans:i9,i6;e1092:C5:trans:e1072,i10;e1093:T5:convert:x7128d8b44a5eea52e7f8,x4e574fe3584e51e8790c,e1065,rf5a306917e0471b25969,i11;e1101:T5:const:xbb05b86c587b7291cc54,e1004;e1102:T5:appElim:x5978e1f6d4b31cb31598,x69623034ec7d191c0aea,i13,r088a7fed4563d6a06e7a;e1103:T5:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r088a7fed4563d6a06e7a,rff33acd87c5b03c2f11e;e1104:T5:lamIntro:x80d7abfcb57830595ef4,i15,rfb92de9ad2d284eba393;e1105:T5:appElim:x309688c12a1ce983731b,x3c838a12f284703c77d3,i14,i16;e1106:T5:appElim:x02c898a5fa9dca7e390e,xb4777b74b12da0e49bc9,i17,rc88c45c22b9888b30470;e1107:T5:appElim:x25bb4742f53c566750d8,xd343f1dbfcf61f6b1a2e,i18,e1064",
  "e1108:T5:piForm:x2006796238039c1078f5,x2006796238039c1078f5,re8c0af6d55b0a0664088,e352;e1109:C5:refl:x8b407b7f762ec7a0add7;e1110:C5:trans:i21,i21;e1111:C5:trans:i22,i21;e1112:C5:trans:i23,i21;e1113:C5:trans:i24,i21;e1114:C5:trans:i25,i21;e1115:C5:trans:i26,i21"
] [
]

private def e1116 : decoder.Code 5 :=
.inherited (.declared (.inl (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1117:S5:root:e1116;e1119:S5:congPiDom:i0,x7b3937391f90337a4426;e1120:C5:single:i1;e1122:C5:refl:x6fb1be7619d2bb9eed22;e1123:C5:trans:i2,i3;e1124:C5:trans:e1115,i4;e1125:C5:symm:i3;e1126:C5:trans:i3,i6;e1127:C5:trans:i5,i7;e1128:C5:trans:i3,i3",
  "e1129:C5:trans:i9,i3;e1130:C5:trans:i10,i3;e1131:C5:trans:i11,i3;e1132:C5:trans:i12,i3;e1133:C5:trans:i13,i3"
] [
]

private def e1134 : decoder.Code 6 :=
.inherited (.declared (.inl (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 5]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1135:S6:root:e1134;e1136:S5:congPiCod:xa2fa25f72f21de9dabb3,i0;e1137:C5:single:i1;e1139:C5:refl:x9b03aec14dc2b5e845af;e1140:C5:trans:i2,i3;e1141:C5:trans:e1133,i4;e1142:C5:symm:i3;e1143:C5:trans:i3,i6;e1144:C5:trans:i5,i7;e1145:C5:trans:e1127,i8",
  "e1146:C5:trans:i9,i6;e1147:C5:trans:e1109,i10;e1148:T5:convert:x8b407b7f762ec7a0add7,x2ff527e667e033dd20bc,e1107,e1108,i11;e1149:T5:appElim:xa2fa25f72f21de9dabb3,x3aa92ecdc050920d21ee,i12,r088a7fed4563d6a06e7a;e1150:T5:appElim:xa2fa25f72f21de9dabb3,xe588931236a24b22cb84,e1093,i13;e1156:T5:const:x83f28e98241a6dba6c95,e1035;e1157:T5:appElim:x5978e1f6d4b31cb31598,x7c06c8da685c07a49345,i15,r088a7fed4563d6a06e7a;e1158:T5:appElim:xa5c6fc596f7509be6eba,x3eddafbc5871a39810e4,i16,r088a7fed4563d6a06e7a;e1159:T5:appElim:x02c898a5fa9dca7e390e,x2a395f51052d7be435f6,i17,rc88c45c22b9888b30470;e1160:T5:appElim:x25bb4742f53c566750d8,xd194e48e5b0c9ca7ea0b,i18,e1064",
  "e1161:C5:refl:x22987b8d8a073174d5d3;e1162:C5:trans:i20,i20;e1163:C5:trans:i21,i20;e1164:C5:trans:i22,i20;e1165:C5:trans:i23,i20;e1166:C5:trans:i24,i20;e1167:C5:trans:i25,i20;e1168:S5:congPiDom:e1117,xe588931236a24b22cb84;e1169:C5:single:i27;e1170:C5:trans:i28,e1084",
  "e1171:C5:trans:i26,i29;e1172:C5:trans:i30,e1088;e1173:C5:trans:i31,e1084;e1174:C5:trans:i32,e1087;e1175:C5:trans:i20,i33;e1176:T5:convert:x22987b8d8a073174d5d3,x4e574fe3584e51e8790c,i19,rf5a306917e0471b25969,i34;e1177:T5:appElim:xa2fa25f72f21de9dabb3,xe588931236a24b22cb84,i35,r088a7fed4563d6a06e7a;e1178:T5:idForm:x9dcfb49953f0cbf1e6dd,e1048,i14,i36;e1179:T4:piForm:x2006796238039c1078f5,x9dcfb49953f0cbf1e6dd,r4cc623b12c4b86cfe50a,i37;e1191:T5:const:xe55a5c7df4a3c442f8a5,r212f5b8aa49c5ced1152",
  "e1192:T5:appElim:xa27060780ae3276936d3,x8c7354174e36de58a467,i39,r3525b0875924370d4991;e1193:T5:reflIntro:xebbeadb7fa87ad5fc506,i40;e1194:C5:refl:xc8190ca12c764c3fe675;e1195:C5:trans:i42,i42;e1197:C5:refl:xdfa64be5a5e69455fa25"
] [
]

private def e1198 : decoder.Code 5 :=
.delta (`CumulativeTower.AllResults.upper)

private def e1199 : S 5 :=
.root (e1198)

private def e1203 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da8fed02c58ddd1c659b e1199

private def e1205 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e154d47debcc2968655d e1203

private def e1209 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5213f8c17039c9d04c6e e1205

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1210:C5:single:e1209;e1212:C5:refl:x76919da23fa3e06c23df;e1213:C5:trans:i0,i1;e1214:C5:trans:e1197,i2;e1215:C5:trans:i3,i1;e1217:S5:betaPi:x13b6e2baa55c935d82ea,xf76f44da44e23bb59ec9;e1218:S5:congAppFun:i5,x0e51269d558adbeb16ee"
] [
]

private def e1220 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e154d47debcc2968655d e1218

private def e1222 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5213f8c17039c9d04c6e e1220

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1223:C5:single:e1222;e1225:C5:refl:xb83de8b6c1f6adaa7a71;e1226:C5:trans:i0,i1;e1227:C5:trans:e1215,i2;e1228:C5:trans:i3,i1;e1230:S5:betaPi:x2bd0b06ac8530616b7e3,x0e51269d558adbeb16ee"
] [
]

private def e1232 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e154d47debcc2968655d e1230

private def e1234 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5213f8c17039c9d04c6e e1232

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1235:C5:single:e1234;e1237:C5:refl:x922d38c5102599521841;e1238:C5:trans:i0,i1;e1239:C5:trans:e1228,i2;e1240:C5:trans:i3,i1;e1242:S5:betaPi:x08a6bed65b76df8a9b3d,x10a09856ff4a49f9d49f;e1243:S5:congAppFun:i5,x673e4ecc26f1f0b1d4b3"
] [
]

private def e1245 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5213f8c17039c9d04c6e e1243

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1246:C5:single:e1245;e1248:C5:refl:xa3b1be356fe8b0b36eb1;e1249:C5:trans:i0,i1;e1250:C5:trans:e1240,i2;e1251:C5:trans:i3,i1;e1253:S5:betaPi:x5fe6baf587bf4ec7fb6a,x673e4ecc26f1f0b1d4b3"
] [
]

private def e1255 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5213f8c17039c9d04c6e e1253

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1256:C5:single:e1255;e1258:C5:refl:x534198158614bc12833f;e1259:C5:trans:i0,i1;e1260:C5:trans:e1251,i2;e1261:C5:trans:i3,i1;e1263:S5:betaPi:x654fba80bd6b6fd066fb,x4de9e816e9901b10a0d0;e1264:S5:congIdLeft:xebbeadb7fa87ad5fc506,i5,x2bbcc6ac1880b5bc9d35;e1265:C5:single:i6;e1267:C5:refl:x361e1ef243c3944a5868;e1268:C5:trans:i8,i8",
  "e1269:C5:trans:i9,i8;e1270:C5:trans:i10,i8;e1271:C5:trans:i11,i8;e1272:C5:trans:i12,i8;e1273:C5:trans:i13,i8"
] [
]

private def e1274 : decoder.Code 5 :=
.inherited (.declared (.inl (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.VecUpper.cons)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.fst
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.snd
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper.nil)
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4)),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pi
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 6))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper)
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 6))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩)))

private def e1275 : S 5 :=
.root (e1274)

private def e1277 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5213f8c17039c9d04c6e e1275

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1278:C5:single:e1277;e1280:C5:refl:x1bc452641397eaf7de43;e1281:C5:trans:i0,i1;e1282:C5:trans:e1273,i2;e1283:C5:trans:i3,i1;e1285:S5:betaPi:xeb4d2e5497f8b684d8d8,x4de9e816e9901b10a0d0;e1286:S5:congIdLeft:xebbeadb7fa87ad5fc506,i5,x2bbcc6ac1880b5bc9d35;e1287:C5:single:i6;e1288:C5:trans:i7,e1195;e1289:C5:trans:i4,i8",
  "e1290:C5:trans:e1265,i9;e1291:C5:trans:e1261,i10;e1292:C5:symm:i11;e1293:C5:trans:e1194,i12;e1294:C5:trans:e1195,i13;e1295:C5:trans:e1197,e1197;e1297:C5:refl:x141851f31c5c3555ad58"
] [
]

private def e1299 : decoder.Code 5 :=
.delta (`CumulativeTower.AllResults.lower)

private def e1300 : S 5 :=
.root (e1299)

private def e1302 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_da8fed02c58ddd1c659b e1300

private def e1304 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e154d47debcc2968655d e1302

private def e1307 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_563be4fb0745ac5cf2d6 e1304

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1308:C5:single:e1307;e1310:C5:refl:x4450196b0fb8b62d1bbb;e1311:C5:trans:i0,i1;e1312:C5:trans:e1297,i2;e1313:C5:trans:i3,i1;e1315:S5:betaPi:x41362e8ad5a3cb0dff21,xf76f44da44e23bb59ec9;e1316:S5:congAppFun:i5,x0e51269d558adbeb16ee"
] [
]

private def e1318 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e154d47debcc2968655d e1316

private def e1320 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_563be4fb0745ac5cf2d6 e1318

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1321:C5:single:e1320;e1323:C5:refl:xa08090506ce311bd7a3a;e1324:C5:trans:i0,i1;e1325:C5:trans:e1313,i2;e1326:C5:trans:i3,i1;e1328:S5:betaPi:xc424953c895bf24290e0,x0e51269d558adbeb16ee"
] [
]

private def e1330 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e154d47debcc2968655d e1328

private def e1332 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_563be4fb0745ac5cf2d6 e1330

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1333:C5:single:e1332;e1335:C5:refl:x6d64343ef667b987c6bc;e1336:C5:trans:i0,i1;e1337:C5:trans:e1326,i2;e1338:C5:trans:i3,i1;e1340:S5:betaPi:x6f91993fb9355f58a096,x10a09856ff4a49f9d49f;e1341:S5:congAppFun:i5,x673e4ecc26f1f0b1d4b3"
] [
]

private def e1343 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_563be4fb0745ac5cf2d6 e1341

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1344:C5:single:e1343;e1346:C5:refl:xd1209211fd4ff24c6a5e;e1347:C5:trans:i0,i1;e1348:C5:trans:e1338,i2;e1349:C5:trans:i3,i1;e1351:S5:betaPi:x8d8c99413ec3ab71b3c1,x673e4ecc26f1f0b1d4b3"
] [
]

private def e1353 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_563be4fb0745ac5cf2d6 e1351

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1354:C5:single:e1353;e1356:C5:refl:xc5253a58a793fb72c204;e1357:C5:trans:i0,i1;e1358:C5:trans:e1349,i2;e1359:C5:trans:i3,i1;e1361:S5:betaPi:x03f2dc1272cdf3621c35,x5828ffe8fb218f9a07e9;e1362:S5:congIdRight:xebbeadb7fa87ad5fc506,x5ff5b42fc060dd1ae6f1,i5;e1363:C5:single:i6;e1365:C5:refl:xaa5f90fa685ad7eb7230;e1366:C5:trans:i8,i8",
  "e1367:C5:trans:i9,i8;e1368:C5:trans:i10,i8;e1369:C5:trans:i11,i8;e1370:C5:trans:i12,i8;e1371:C5:trans:i13,i8"
] [
]

private def e1372 : decoder.Code 5 :=
.inherited (.declared (.inl (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.VecUpper.cons)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.fst
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.snd
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper.nil)
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4)),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pi
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 6))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper)
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 6))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩)))

private def e1373 : S 5 :=
.root (e1372)

private def e1375 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_563be4fb0745ac5cf2d6 e1373

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1376:C5:single:e1375;e1378:C5:refl:x7c2391a30b9070c66d20;e1379:C5:trans:i0,i1;e1380:C5:trans:e1371,i2;e1381:C5:trans:i3,i1;e1382:S5:betaPi:xeb4d2e5497f8b684d8d8,x5828ffe8fb218f9a07e9;e1383:S5:congIdRight:xebbeadb7fa87ad5fc506,x5ff5b42fc060dd1ae6f1,i5;e1384:C5:single:i6;e1385:C5:trans:i7,e1295;e1386:C5:trans:i4,i8",
  "e1387:C5:trans:e1363,i9;e1388:C5:trans:e1359,i10;e1389:C5:symm:i11;e1390:C5:trans:e1197,i12;e1391:C5:trans:e1295,i13;e1392:C5:trans:e1294,i14;e1393:C5:trans:e1194,i15;e1394:C5:symm:e1297;e1395:C5:trans:i16,i17;e1396:C5:trans:e1194,i18",
  "e1397:T5:convert:xc8190ca12c764c3fe675,x9dcfb49953f0cbf1e6dd,e1193,e1178,i19;e1398:T4:lamIntro:x4e574fe3584e51e8790c,e1179,i20;e1449:C7:trans:rb4cf87fb600db2272b1c,r9f7acb9ba3c027bb012f;e1456:C7:trans:i22,r03e8e466c7d79566d240;e1457:C7:symm:rb0fbaebf45708183975a;e1458:C7:trans:rb0fbaebf45708183975a,i24;e1459:C7:trans:i23,i25;e1492:C7:symm:rd86f4cac092cba1e9edd;e1493:C7:trans:rd86f4cac092cba1e9edd,i27;e1494:C7:trans:r281bf456bee54fc8418c,i28",
  "e1511:C7:trans:r122dfe31d97e8f891b69,re137911dd2a78cc1279d;e1512:C7:trans:i30,r998a3aa3c6e631aa82ed;e1525:C7:trans:i31,r6de9f732f6fe01e23196;e1526:C7:symm:r39ba739bac3ef784d92a;e1527:C7:trans:r39ba739bac3ef784d92a,i33;e1528:C7:trans:i32,i34;e1529:C7:trans:i29,i35;e1530:C7:trans:i36,i33;e1531:C7:trans:rb0fbaebf45708183975a,i37;e1532:C7:trans:rb0fbaebf45708183975a,i38",
  "e1533:C7:trans:i39,i33;e1534:C7:trans:rb0fbaebf45708183975a,i40;e1535:C7:trans:rb0fbaebf45708183975a,i41;e1536:C7:trans:i42,i33;e1537:C7:trans:rb0fbaebf45708183975a,i43;e1538:C7:trans:rb0fbaebf45708183975a,i44;e1539:C7:trans:i45,i33;e1540:C7:trans:rb0fbaebf45708183975a,i46;e1566:C7:symm:r81b38a4292b8bf7eee14;e1567:C7:trans:r81b38a4292b8bf7eee14,i48",
  "e1568:C7:trans:r472a333dd3b5d1ffcb39,i49;e1569:C7:trans:r39ba739bac3ef784d92a,i50;e1570:C7:trans:i51,i48;e1571:C7:trans:r39ba739bac3ef784d92a,i52;e1572:C7:trans:r39ba739bac3ef784d92a,i53;e1573:C7:trans:i54,i48;e1574:C7:trans:r39ba739bac3ef784d92a,i55;e1575:C7:trans:i47,i56;e1576:C7:trans:i57,i48;e1577:C7:trans:rb0fbaebf45708183975a,i58",
  "e1578:C7:trans:i26,i59;e1579:C7:trans:i60,i48;e1580:C7:trans:r35d683e74518daf12740,i61;e1581:T7:convert:xc0aaf31bbcc06bb12148,xfa34719ab4861ce3b645,r90f4092944132d540b65,r4f91c106a310d3dffbc1,i62;e1585:T7:appElim:x7055a000b335b678e2ab,xa29128a05eed32aa34c6,i63,rffab124b380a29bf4936;e1598:T7:appElim:x60ec318a62e44b6c9d5f,x355dea50cdf532962853,i64,rfda089b4762d15cade6c;e1599:T7:appElim:x9f9a03288a6b4e36d75e,x1b54ab3d080b4805429a,i65,re197ee63c3c9ea3d9b51;e1600:T7:appElim:x61babc0a06ef8aba8578,x463cd5d893fe98804d67,i66,re197ee63c3c9ea3d9b51;e1614:T8:const:xfd72d6a3055c3dc99790,e621;e1615:T8:appElim:x83774d5525e9e22ed9e1,x49d03262633c12b079b5,i68,r534aece673191f529e08",
  "e1616:T8:appElim:x0a7e9ff39cee93a516e0,xd511720bae07ffc5b226,i69,r534aece673191f529e08;e1617:T8:appElim:x56760c9c60918cbf3d6f,xe770e4dfe88f3d1868b5,i70,r534aece673191f529e08;e1618:T8:appElim:x6164f46507e2b2c8afe0,x4563b2374deb9ad08756,i71,r534aece673191f529e08;e1626:T8:const:xbb05b86c587b7291cc54,e1004;e1627:T8:appElim:x83774d5525e9e22ed9e1,x513008f63a82d721baf3,i73,r534aece673191f529e08;e1628:T8:appElim:xb58f76c63882e11d87a9,xc3aa6fc99c918b9531bd,i74,r87793defc7b760df9b5d;e1629:T8:appElim:x56760c9c60918cbf3d6f,x12392b7af66212bac61d,i75,r534aece673191f529e08;e1630:T8:appElim:x6164f46507e2b2c8afe0,x06461d7038e739e78f96,i76,r534aece673191f529e08;e1631:T8:appElim:x0414169e5ce74c2eaeff,x91a3417e737975260050,i77,r534aece673191f529e08;e1632:T8:appElim:xb53c96dd3c862d772319,x43cd7be8392b3b43057e,i72,i78",
  "e1637:T8:const:x83f28e98241a6dba6c95,e1035;e1638:T8:appElim:x83774d5525e9e22ed9e1,x46b209e35101c27b2a4a,i80,r534aece673191f529e08;e1639:T8:appElim:x0a7e9ff39cee93a516e0,xaa1f3c041976279e8e17,i81,r534aece673191f529e08;e1640:T8:appElim:x56760c9c60918cbf3d6f,x33cb78e1e3316c750fe1,i82,r534aece673191f529e08;e1641:T8:appElim:x6164f46507e2b2c8afe0,x95dc4ff5ff5ca4df7d6e,i83,r534aece673191f529e08;e1642:T8:appElim:x0414169e5ce74c2eaeff,x43cd7be8392b3b43057e,i84,r534aece673191f529e08;e1643:T8:idForm:x9dcfb49953f0cbf1e6dd,rac6edf2f011575ef77cc,i79,i85;e1644:T7:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i67,i86;e1694:C9:trans:r3be32a3cf696a520f5ae,r965333efd8365157ded4;e1701:C9:trans:i88,rd243d101085e6e84dcc6",
  "e1702:C9:symm:r123a5ae65bfcdebb77cf;e1703:C9:trans:r123a5ae65bfcdebb77cf,i90;e1704:C9:trans:i89,i91;e1739:C9:symm:r8ee1f1ea4adb15d2536f;e1740:C9:trans:r8ee1f1ea4adb15d2536f,i93;e1741:C9:trans:r886ca2f7fff2798c4d67,i94;e1758:C9:trans:r25baaeb204fa0fc445cc,r73f32aff7489882d854d;e1759:C9:trans:i96,r210c0cb655f3e2e5deba;e1772:C9:trans:i97,r4fe5d7bd22cbec91fb26;e1773:C9:symm:re340acdd2db3c199e7d2",
  "e1774:C9:trans:re340acdd2db3c199e7d2,i99;e1775:C9:trans:i98,i100;e1776:C9:trans:i95,i101;e1777:C9:trans:i102,i99;e1778:C9:trans:r123a5ae65bfcdebb77cf,i103;e1779:C9:trans:r123a5ae65bfcdebb77cf,i104;e1780:C9:trans:i105,i99;e1781:C9:trans:r123a5ae65bfcdebb77cf,i106;e1782:C9:trans:r123a5ae65bfcdebb77cf,i107;e1783:C9:trans:i108,i99",
  "e1784:C9:trans:r123a5ae65bfcdebb77cf,i109;e1785:C9:trans:r123a5ae65bfcdebb77cf,i110;e1786:C9:trans:i111,i99;e1787:C9:trans:r123a5ae65bfcdebb77cf,i112;e1814:C9:symm:r7d918bc20c4859998095;e1815:C9:trans:r7d918bc20c4859998095,i114;e1816:C9:trans:r3b35dcb485b0d575ded1,i115;e1817:C9:trans:re340acdd2db3c199e7d2,i116;e1818:C9:trans:i117,i114;e1819:C9:trans:re340acdd2db3c199e7d2,i118",
  "e1820:C9:trans:re340acdd2db3c199e7d2,i119;e1821:C9:trans:i120,i114;e1822:C9:trans:re340acdd2db3c199e7d2,i121;e1823:C9:trans:i113,i122;e1824:C9:trans:i123,i114;e1825:C9:trans:r123a5ae65bfcdebb77cf,i124;e1826:C9:trans:i92,i125;e1827:C9:trans:i126,i114"
] [
]

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1828:C9:trans:r8ca49885f35b4e4cd952,e1827;e1829:T9:convert:xe154fbed77bbef3e0f01,xfa34719ab4861ce3b645,rfb60defb6850959f3c3b,r569bb0b655c028c0fa14,i0;e1833:T9:appElim:xc7bd2623d7ade2c187ee,xd1c89b3700d87ae188dc,i1,r8f68fd41cbd38b75604c;e1845:T13:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r8dab544be16d5febf71b,r39520f2102ac9d665fff;e1847:T13:lamIntro:x80d7abfcb57830595ef4,i3,r730a0c3ead453f836005;e1848:T13:appElim:xb56a1922a5a71afc4661,xb5fdadc9bc8fe3a4b0aa,i4,r8dab544be16d5febf71b;e1849:T13:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,i5,r730a0c3ead453f836005;e1850:T13:cumul:x1b8578195b133fac70a1,i6;e1851:T12:lamIntro:xc7646540dd7e659fc407,rc44554f2ec03401dae60,i7;e1852:T11:lamIntro:xe1d07338c040d26dff49,r0deba36dfc04bce93eef,i8",
  "e1853:T10:lamIntro:xb7e6cb354a8df3738086,red46235597880bcfdcf3,i9;e1854:T9:lamIntro:x088ec0f4742a888f4d7e,r5b7174da1306c1fd124b,i10;e1855:T9:appElim:x457e7c1aa2679ed701ee,xc6b4e97c573d939f7572,i2,i11;e1856:T9:appElim:x9e056103386ad05d9d9f,x942e3b1b8ce4b70c0845,i12,r07c41680d17703d7171f;e1857:T9:appElim:x58bdea1e3c28d008f853,x307e4da5e86f9f55da07,i13,r07c41680d17703d7171f;e1858:T8:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,r534aece673191f529e08,i14;e1865:T9:appElim:x9e056103386ad05d9d9f,x307e4da5e86f9f55da07,rf01d03acf0e8385b1342,r7943c3e0fd7c8e285c77;e1875:T9:const:xfd72d6a3055c3dc99790,e621;e1876:T9:appElim:xc537445f28d8d4cca5c8,xaf9382af94a69e21fca6,i17,r07c41680d17703d7171f;e1877:T9:appElim:x5185e3c12dc65a8f34dd,x56404232de5cd70ab714,i18,r07c41680d17703d7171f",
  "e1878:T9:appElim:x9e056103386ad05d9d9f,xc3d172b4624b6e11b26d,i19,r7943c3e0fd7c8e285c77;e1885:T9:appElim:x9e056103386ad05d9d9f,xbde16b11ff66bda5c8d7,r1f73f335c703f4e1292a,r07c41680d17703d7171f;e1886:T9:appElim:x62e2c1e2e15bb0cda87a,x8b93c30311fd5361729c,i21,r07c41680d17703d7171f;e1887:T9:appElim:x58bdea1e3c28d008f853,xa40f248fe594a62e2d0e,i22,r07c41680d17703d7171f;e1888:T9:appElim:x04a2886bde316b33b302,xce557b152913180765a4,i20,i23;e1934:C10:trans:r3b68318621758ff2b007,ra71959968da9f2810ccc;e1941:C10:trans:i25,r93ee2d65f1164b786699;e1942:C10:symm:r64fa7d30378ce9e1c860;e1943:C10:trans:r64fa7d30378ce9e1c860,i27;e1944:C10:trans:i26,i28",
  "e1980:C10:symm:rd2b07b59ff2ac67624a1;e1981:C10:trans:rd2b07b59ff2ac67624a1,i30;e1982:C10:trans:r478420457564b488b7bb,i31;e2000:C10:trans:r2ccbd0a8acf33a57e275,r188e8232d1c2f98c8249;e2001:C10:trans:i33,r0e09bd84c2fb65b02d16;e2014:C10:trans:i34,r6de0a5f2b6ea51206750;e2015:C10:symm:r4f2aa86a55eb734ba868;e2016:C10:trans:r4f2aa86a55eb734ba868,i36;e2017:C10:trans:i35,i37;e2018:C10:trans:i32,i38",
  "e2019:C10:trans:i39,i36;e2020:C10:trans:r64fa7d30378ce9e1c860,i40;e2021:C10:trans:r64fa7d30378ce9e1c860,i41;e2022:C10:trans:i42,i36;e2023:C10:trans:r64fa7d30378ce9e1c860,i43;e2024:C10:trans:r64fa7d30378ce9e1c860,i44;e2025:C10:trans:i45,i36;e2026:C10:trans:r64fa7d30378ce9e1c860,i46;e2027:C10:trans:r64fa7d30378ce9e1c860,i47;e2028:C10:trans:i48,i36",
  "e2029:C10:trans:r64fa7d30378ce9e1c860,i49;e2055:C10:symm:r847a0844b4a9dc6e9de0;e2056:C10:trans:r847a0844b4a9dc6e9de0,i51;e2057:C10:trans:r14743da4db237c9360ec,i52;e2058:C10:trans:r4f2aa86a55eb734ba868,i53;e2059:C10:trans:i54,i51;e2060:C10:trans:r4f2aa86a55eb734ba868,i55;e2061:C10:trans:r4f2aa86a55eb734ba868,i56;e2062:C10:trans:i57,i51;e2063:C10:trans:r4f2aa86a55eb734ba868,i58",
  "e2064:C10:trans:i50,i59;e2065:C10:trans:i60,i51;e2066:C10:trans:r64fa7d30378ce9e1c860,i61;e2067:C10:trans:i29,i62;e2068:C10:trans:i63,i51;e2069:C10:trans:r3255046a4e38195667f1,i64;e2070:T10:convert:xc0ad6a36182aa22d8a29,x404b5de2e790e15a378c,r0987acba82150fea5c56,rbf5cf61dc7256686b556,i65;e2074:T10:appElim:x683a421a2ec88ad82286,x5d3bf7bc4937b4a8d675,i66,r71189f869dd37629b9df;e2081:T14:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r730a0c3ead453f836005,rdb148fd65b599d74a887;e2083:T14:lamIntro:x80d7abfcb57830595ef4,i68,r2c304eb7e4ba83000148",
  "e2084:T14:appElim:xce2c4836dd8e02f7720c,xd23443c318fa6d28ee8f,i69,r730a0c3ead453f836005;e2085:T14:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,i70,r2c304eb7e4ba83000148;e2086:T14:cumul:x50d54f6ca4190fd6bc72,i71;e2087:T13:lamIntro:xd3bc479f5fb249b99ac2,r026903513c8aa1a3c0ec,i72;e2088:T12:lamIntro:xc6b51e3ba4892036cdb0,r90a1a7c7eb898d3f1698,i73;e2089:T11:lamIntro:x45e80a32c899dfd6b11b,r8cb9fc469614bc44e21f,i74;e2090:T10:lamIntro:xfafdfa0063130741b0e7,rf08d0c1b4df9c93cc0d2,i75;e2091:T10:appElim:xb294f6f5b0947f91e7dc,x2edfeff78e8f848ef00f,i67,i76;e2092:T10:appElim:xffbcdddae5a4ba50f754,x14a8f79d091054a49f83,i77,r8dd06e568960d2567ea5;e2093:T10:appElim:xde0d936cd54f5c2b0737,xdf96c216643bb607dff9,i78,r8dd06e568960d2567ea5",
  "e2094:T9:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,r07c41680d17703d7171f,i79;e2102:T9:piForm:x50d54f6ca4190fd6bc72,x9dcfb49953f0cbf1e6dd,i80,r7c17c9803ae92cfc6233;e2103:C9:refl:x07887d426b2fa3b06b04;e2104:C9:trans:i82,i82;e2105:C9:trans:i83,i82;e2106:C9:trans:i84,i82;e2107:C9:trans:i85,i82;e2108:C9:trans:i86,i82;e2109:C9:trans:i87,i82"
] [
]

private def e2110 : decoder.Code 9 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2111:S9:root:e2110;e2112:S9:congPiDom:i0,x0c0b22ad1b74f63f5d05;e2113:C9:single:i1;e2115:C9:refl:x3464e39d7d13aed4179f;e2116:C9:trans:i3,i3;e2119:S9:betaPi:xe430d20317f9c73b29a5,x392da6367ef5b8ce2820"
] [
]

private def e2122 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c9480753a0b6a39bb734 e2119

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2123:S9:congAppFun:e2122,x91a3417e737975260050;e2124:S9:congPiDom:i0,x0c0b22ad1b74f63f5d05;e2125:C9:single:i1;e2127:C9:refl:xe03f98f8670949f6175d;e2128:C9:trans:i2,i3;e2129:C9:trans:e2116,i4;e2130:C9:trans:i5,i3;e2132:S9:betaPi:x33a0f5a9a39a48489031,xea50578066f1875556e5;e2133:S9:congAppFun:i7,x6ec5fb851516271acc72;e2134:S9:congAppFun:i8,x91a3417e737975260050",
  "e2135:S9:congPiDom:i9,x0c0b22ad1b74f63f5d05;e2136:C9:single:i10;e2138:C9:refl:xf9a629d49a12dea22c51;e2139:C9:trans:i11,i12;e2140:C9:trans:i6,i13;e2141:C9:trans:i14,i12;e2143:S9:betaPi:xd5b00a731e3d66266d34,x6ec5fb851516271acc72;e2144:S9:congAppFun:i16,x91a3417e737975260050;e2145:S9:congPiDom:i17,x0c0b22ad1b74f63f5d05;e2146:C9:single:i18",
  "e2148:C9:refl:x489539aa44735cd3a1cc;e2149:C9:trans:i19,i20;e2150:C9:trans:i15,i21;e2151:C9:trans:i22,i20;e2153:S9:betaPi:xf2799545315fa87651c8,x91a3417e737975260050;e2154:S9:congPiDom:i24,x0c0b22ad1b74f63f5d05;e2155:C9:single:i25;e2157:C9:refl:x0ed4930f2695c4e1d447;e2158:C9:trans:i26,i27;e2159:C9:trans:i23,i28",
  "e2160:C9:trans:e2113,i29;e2161:C9:trans:e2109,i30;e2162:C9:trans:i27,i27;e2164:S9:betaPi:x1e48b53379ef509db2cd,xea50578066f1875556e5;e2166:S9:congSigmaDom:i33,xc9530908dcf6c5275717;e2167:S9:congPiDom:i34,x0c0b22ad1b74f63f5d05;e2168:C9:single:i35;e2170:C9:refl:xa972a67a4f13b697f398;e2171:C9:trans:i36,i37;e2172:C9:trans:i32,i38",
  "e2173:C9:symm:i37;e2174:C9:trans:i37,i40;e2175:C9:trans:i39,i41;e2176:C9:trans:i42,i37;e2177:C9:trans:i43,i40;e2178:C9:trans:i31,i44;e2179:C9:trans:i45,i37;e2180:C9:trans:i46,i40;e2181:C9:trans:e2103,i47;e2182:T9:convert:x07887d426b2fa3b06b04,x3113b23543c4066f3ea8,e1888,e2102,i48",
  "e2192:T9:const:xbb05b86c587b7291cc54,e1004;e2193:T9:appElim:xc537445f28d8d4cca5c8,x081f6aad3d12cc933697,i50,r07c41680d17703d7171f;e2194:T9:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r07c41680d17703d7171f,rb7b0d4f9c05076ab70ae;e2195:T9:lamIntro:x80d7abfcb57830595ef4,i52,r8dd06e568960d2567ea5;e2196:T9:appElim:x2ef36b27edf683785e3e,xb4325f4e1d6bc657eced,i51,i53;e2197:T9:appElim:x9e056103386ad05d9d9f,x3a498e1101a964a28c24,i54,r7943c3e0fd7c8e285c77;e2198:T9:appElim:x04a2886bde316b33b302,x7bef6126dc4a0cb6f358,i55,e1887;e2226:C10:trans:rb0af1a6b71f3e5efb722,r63ad134561a3273d4b61;e2233:C10:trans:i57,rf5a5ee36481a9244e106;e2234:C10:symm:raaf9e27e26346492a2c2",
  "e2235:C10:trans:raaf9e27e26346492a2c2,i59;e2236:C10:trans:i58,i60;e2266:C10:symm:r7cc0b9616f5928bf8640;e2267:C10:trans:r7cc0b9616f5928bf8640,i62;e2268:C10:trans:r6488e6f069b22cd77993,i63;e2283:C10:trans:rd3cabcbe72e086ae4e48,raaaf61b9552aafa6c659;e2284:C10:trans:i65,rd3d1e46981cea056f66d;e2297:C10:trans:i66,rb943cee8cd11a270a877;e2298:C10:symm:r75e85702dae7736fa8b4;e2299:C10:trans:r75e85702dae7736fa8b4,i68",
  "e2300:C10:trans:i67,i69;e2301:C10:trans:i64,i70;e2302:C10:trans:i71,i68;e2303:C10:trans:raaf9e27e26346492a2c2,i72;e2304:C10:trans:raaf9e27e26346492a2c2,i73;e2305:C10:trans:i74,i68;e2306:C10:trans:raaf9e27e26346492a2c2,i75;e2307:C10:trans:raaf9e27e26346492a2c2,i76;e2308:C10:trans:i77,i68;e2309:C10:trans:raaf9e27e26346492a2c2,i78",
  "e2310:C10:trans:raaf9e27e26346492a2c2,i79;e2311:C10:trans:i80,i68;e2312:C10:trans:raaf9e27e26346492a2c2,i81;e2336:C10:symm:r944acdca319785544480;e2337:C10:trans:r944acdca319785544480,i83;e2338:C10:trans:rb163de3a089fbf22d61a,i84;e2339:C10:trans:r75e85702dae7736fa8b4,i85;e2340:C10:trans:i86,i83;e2341:C10:trans:r75e85702dae7736fa8b4,i87;e2342:C10:trans:r75e85702dae7736fa8b4,i88",
  "e2343:C10:trans:i89,i83;e2344:C10:trans:r75e85702dae7736fa8b4,i90;e2345:C10:trans:i82,i91;e2346:C10:trans:i92,i83;e2347:C10:trans:raaf9e27e26346492a2c2,i93;e2348:C10:trans:i61,i94;e2349:C10:trans:i95,i83;e2350:C10:trans:raf81fa67013d611a7771,i96;e2351:T10:convert:x5284155d7283304dd04e,xfa34719ab4861ce3b645,r030ad53cab78c2f5ce25,r269ab6e96ec062014711,i97;e2352:T10:appElim:x307e4da5e86f9f55da07,x0f453802f734e64d2ba4,i98,r71189f869dd37629b9df",
  "e2353:T14:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e2084,r2c304eb7e4ba83000148;e2354:T14:cumul:x1b8578195b133fac70a1,i100;e2355:T13:lamIntro:xc7646540dd7e659fc407,r7f3666ee4d524ac33d36,i101;e2356:T12:lamIntro:xe1d07338c040d26dff49,r65cfbcfdb47151e397fb,i102;e2357:T11:lamIntro:xb7e6cb354a8df3738086,r301d0620346f66a82c71,i103;e2358:T10:lamIntro:x088ec0f4742a888f4d7e,rb2ef58dbd0b820f90b19,i104;e2359:T10:appElim:x9dc66c4550ea05fa8a82,xa165307c13c5e80f57a2,i99,i105;e2360:T10:appElim:xffbcdddae5a4ba50f754,xfce151a8c88fcceb10d2,i106,r8dd06e568960d2567ea5;e2361:T10:appElim:xde0d936cd54f5c2b0737,xc4973f6eacdd028898bc,i107,r8dd06e568960d2567ea5;e2362:T9:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,r07c41680d17703d7171f,i108",
  "e2409:C11:trans:reac1540dcf5ad6d5167f,r45c243bec42b79b7e1ab;e2416:C11:trans:i110,r75bd5a977e40c3f5df67;e2417:C11:symm:r98a799e5f3813e126e74;e2418:C11:trans:r98a799e5f3813e126e74,i112;e2419:C11:trans:i111,i113;e2452:C11:symm:rb4e3a8ac0319e82d697e;e2453:C11:trans:rb4e3a8ac0319e82d697e,i115;e2454:C11:trans:rc3e3c5edef01e56dcc1c,i116;e2471:C11:trans:rb4df30bc953cdc3c4df3,rd7ea25231f6a375a951b;e2472:C11:trans:i118,rd766709ca1ca376223d4",
  "e2485:C11:trans:i119,r43d4700812b0fd930f55;e2486:C11:symm:rc56d8bc91436750863bf;e2487:C11:trans:rc56d8bc91436750863bf,i121;e2488:C11:trans:i120,i122;e2489:C11:trans:i117,i123;e2490:C11:trans:i124,i121;e2491:C11:trans:r98a799e5f3813e126e74,i125;e2492:C11:trans:r98a799e5f3813e126e74,i126"
] [
]

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2493:C11:trans:e2492,e2486;e2494:C11:trans:r98a799e5f3813e126e74,i0;e2495:C11:trans:r98a799e5f3813e126e74,i1;e2496:C11:trans:i2,e2486;e2497:C11:trans:r98a799e5f3813e126e74,i3;e2498:C11:trans:r98a799e5f3813e126e74,i4;e2499:C11:trans:i5,e2486;e2500:C11:trans:r98a799e5f3813e126e74,i6;e2526:C11:symm:rcc681c77d3378ef56658;e2527:C11:trans:rcc681c77d3378ef56658,i8",
  "e2528:C11:trans:re53df1d2e25dd78a6aaa,i9;e2529:C11:trans:rc56d8bc91436750863bf,i10;e2530:C11:trans:i11,i8;e2531:C11:trans:rc56d8bc91436750863bf,i12;e2532:C11:trans:rc56d8bc91436750863bf,i13;e2533:C11:trans:i14,i8;e2534:C11:trans:rc56d8bc91436750863bf,i15;e2535:C11:trans:i7,i16;e2536:C11:trans:i17,i8;e2537:C11:trans:r98a799e5f3813e126e74,i18",
  "e2538:C11:trans:e2419,i19;e2539:C11:trans:i20,i8;e2540:C11:trans:r2fa735a334f18834a861,i21;e2541:T11:convert:x79bf2d9bd7c77e1823c3,x404b5de2e790e15a378c,r481a9aa371614c927569,rc478c8a8b5798b38a1c5,i22;e2545:T11:appElim:xdf96c216643bb607dff9,x96b9158510328928b39b,i23,rc93a4b141e1ddc8ceb10;e2548:T15:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,r2c304eb7e4ba83000148,r2dfd2a610fc484ec894e;e2550:T15:lamIntro:x80d7abfcb57830595ef4,i25,r7bbd6a1783772f9a6990;e2551:T15:appElim:x1dcab4068fe977ee55c8,x62290bcf78302eb1e870,i26,r2c304eb7e4ba83000148;e2552:T15:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,i27,r7bbd6a1783772f9a6990;e2553:T15:cumul:x50d54f6ca4190fd6bc72,i28",
  "e2554:T14:lamIntro:xd3bc479f5fb249b99ac2,r1fd3900629d98a711342,i29;e2555:T13:lamIntro:xc6b51e3ba4892036cdb0,r39fd35ec10b3c1d27b07,i30;e2556:T12:lamIntro:x45e80a32c899dfd6b11b,r8f8519791580d44d907d,i31;e2557:T11:lamIntro:xfafdfa0063130741b0e7,r141202d8fcfac7fb06cd,i32;e2558:T11:appElim:xbbbfb819dfb20b145875,x2ddf13902f33d10b9278,i24,i33;e2559:T11:appElim:x1bed53fd97751c172144,x815ef5d05c8514ec459c,i34,r7fbeba8818273106d8c8;e2560:T11:appElim:x4e0bd14f54be2011bbdb,xb02738bed1f938162bff,i35,r7fbeba8818273106d8c8;e2561:T10:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,r8dd06e568960d2567ea5,i36;e2562:T9:piForm:x1b8578195b133fac70a1,x50d54f6ca4190fd6bc72,e2362,i37"
] [
]

private def e2570 : decoder.Code 9 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2571:S9:root:e2570;e2573:S9:congPiDom:i0,x4f1ffa48d98996a6db77;e2579:S9:congAppFun:e2122,xc147bd3db1fd948411b6;e2580:S9:congPiDom:i2,x4f1ffa48d98996a6db77;e2587:S9:congAppFun:e2133,xc147bd3db1fd948411b6;e2588:S9:congPiDom:i4,x4f1ffa48d98996a6db77;e2595:S9:congAppFun:e2143,xc147bd3db1fd948411b6;e2596:S9:congPiDom:i6,x4f1ffa48d98996a6db77;e2603:S9:betaPi:xf2799545315fa87651c8,xc147bd3db1fd948411b6;e2604:S9:congPiDom:i8,x4f1ffa48d98996a6db77",
  "e2614:S9:congSigmaDom:e2164,x0e9c073bd7cf6856c0f8;e2615:S9:congPiDom:i10,x4f1ffa48d98996a6db77"
] [
]

private def e2633 : decoder.Code 10 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 5,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 13))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2634:S10:root:e2633;e2635:S9:congPiCod:x53a3d94e880c845f90cc,i0;e2642:S10:betaPi:x9abfa21b0b877572d400,x7ab78a8c29b0a1fb1fa4;e2644:S10:congAppFun:i2,x5f1b5206711b41dd8873;e2646:S10:congAppFun:i3,x4a335c7ece839d5c562e"
] [
]

private def e2648 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bbb4f44c46d0295a629 e2646

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2656:S10:betaPi:xbd06193f1636289f6db8,x5f1b5206711b41dd8873;e2657:S10:congAppFun:i0,x4a335c7ece839d5c562e"
] [
]

private def e2659 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bbb4f44c46d0295a629 e2657

private def e2667 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fdc97ffd338ea0dcd605) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a335c7ece839d5c562e)

private def e2669 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bbb4f44c46d0295a629 e2667

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2677:S10:betaPi:x3796eb9c049c940c2c21,xc9530908dcf6c5275717;e2678:S9:congPiCod:x53a3d94e880c845f90cc,i0;e2688:S10:betaPi:x8304ec2301382ae96f36,x5f1b5206711b41dd8873;e2690:S10:congSigmaDom:i2,x151601d70406d501031f;e2691:S9:congPiCod:x53a3d94e880c845f90cc,i3"
] [
]

private def e2705 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_8d7a9d89a44ac25ecfe7
    ⟨#[
      (e2573),
      (e2580),
      (e2588),
      (e2596),
      (e2604),
      (e2615),
      (e2635),
      (e2648),
      (e2659),
      (e2669),
      (e2678),
      (e2691)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d180dc59773623b8ec2f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd1a7edaddae24c33b2a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0e42dd2575b7051bf9e0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6131458f019bf6f97173),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4f348e418a6e38c9f7bf),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c179b902f09ad4e760aa),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_90beb425772a41e9474b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a18469eb3eeb0cc40e2f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bbee6ce5e6965bc112a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d68f5333c90c401d87f0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5b30ffc4d200a30f756a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d4a46dc57607f404dce),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_811967a8e994dab69715)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2706:T9:convert:xd180dc59773623b8ec2f,x14a0af32c0145b2cf8b7,e2198,e2562,e2705;e2707:T9:appElim:x53a3d94e880c845f90cc,xb5fb0721673927e700a9,i0,r07c41680d17703d7171f;e2708:T9:appElim:xc34919923848a2b3766f,x0c0b22ad1b74f63f5d05,e2182,i1;e2714:T9:const:x83f28e98241a6dba6c95,e1035;e2715:T9:appElim:xc537445f28d8d4cca5c8,x735cf3379896fd355cf5,i3,r07c41680d17703d7171f;e2716:T9:appElim:x5185e3c12dc65a8f34dd,x461467197017cefa64f8,i4,r07c41680d17703d7171f;e2717:T9:appElim:x9e056103386ad05d9d9f,x25a79c6a512df03ceac3,i5,r7943c3e0fd7c8e285c77;e2718:T9:appElim:x04a2886bde316b33b302,xc9d53bc8a5fa50146bc6,i6,e1887;e2719:T9:piForm:x1b8578195b133fac70a1,x9dcfb49953f0cbf1e6dd,e2362,r7c17c9803ae92cfc6233;e2720:C9:refl:x5fea12cfa61bad1bf56c",
  "e2721:C9:trans:i9,i9;e2722:C9:trans:i10,i9;e2723:C9:trans:i11,i9;e2724:C9:trans:i12,i9;e2725:C9:trans:i13,i9;e2726:C9:trans:i14,i9;e2727:S9:congPiDom:e2571,x0c0b22ad1b74f63f5d05;e2728:C9:single:i16;e2730:C9:refl:x7cdace3f96c8deb3f1be;e2731:C9:trans:i18,i18",
  "e2732:S9:congPiDom:e2579,x0c0b22ad1b74f63f5d05;e2733:C9:single:i20;e2735:C9:refl:xa89ec9758c4073f44f86;e2736:C9:trans:i21,i22;e2737:C9:trans:i19,i23;e2738:C9:trans:i24,i22;e2739:S9:congPiDom:e2587,x0c0b22ad1b74f63f5d05;e2740:C9:single:i26;e2742:C9:refl:x309821db71729e0eae96;e2743:C9:trans:i27,i28",
  "e2744:C9:trans:i25,i29;e2745:C9:trans:i30,i28;e2746:S9:congPiDom:e2595,x0c0b22ad1b74f63f5d05;e2747:C9:single:i32;e2749:C9:refl:xcfd254b2eb053d0aadbf;e2750:C9:trans:i33,i34;e2751:C9:trans:i31,i35;e2752:C9:trans:i36,i34;e2753:S9:congPiDom:e2603,x0c0b22ad1b74f63f5d05;e2754:C9:single:i38",
  "e2756:C9:refl:x539d335a041a831a475b;e2757:C9:trans:i39,i40;e2758:C9:trans:i37,i41;e2759:C9:trans:i17,i42;e2760:C9:trans:i15,i43;e2761:C9:trans:i40,i40;e2762:S9:congPiDom:e2614,x0c0b22ad1b74f63f5d05;e2763:C9:single:i46;e2765:C9:refl:x0329168d01f574932469;e2766:C9:trans:i47,i48",
  "e2767:C9:trans:i45,i49;e2768:C9:symm:i48;e2769:C9:trans:i48,i51;e2770:C9:trans:i50,i52;e2771:C9:trans:i53,i48;e2772:C9:trans:i54,i51;e2773:C9:trans:i44,i55;e2774:C9:trans:i56,i48;e2775:C9:trans:i57,i51;e2776:C9:trans:i9,i58",
  "e2777:T9:convert:x5fea12cfa61bad1bf56c,xf0f123abfc5045ff007f,i7,i8,i59;e2778:T9:appElim:x53a3d94e880c845f90cc,x0c0b22ad1b74f63f5d05,i60,r07c41680d17703d7171f;e2779:T9:idForm:x9dcfb49953f0cbf1e6dd,e1865,i2,i61;e2780:T8:piForm:x1b8578195b133fac70a1,x9dcfb49953f0cbf1e6dd,e1858,i62;e2781:T7:piForm:x23e09003749289e9f868,xf0f123abfc5045ff007f,e1644,i63;e2782:T6:piForm:x08ae2de3ec478e9612f9,x66455137451fba038b86,r629e69ece1b1fb7e3753,i64;e2783:T5:piForm:x08ae2de3ec478e9612f9,x1bfe7411e0715fdc3608,r088a7fed4563d6a06e7a,i65;e2784:T4:piForm:x2006796238039c1078f5,xbeabd34e09ddd5a95e6a,r909a1aacbbe83fd007eb,i66;e2803:T3:idForm:x182c33fe793f56022840,r8ac3920e24449662ac7d,r8ac3920e24449662ac7d,r8ac3920e24449662ac7d;e2804:T3:piForm:x182c33fe793f56022840,xb4f93e456b4620d589d9,i68,r9a8c52ee0ece732b2898",
  "e2805:T2:piForm:x182c33fe793f56022840,xc9d09888446f1f703992,r67648559da2b4f1cdeb2,i69;e2810:T3:appElim:x00835ccb59a9bb61fd8d,x81c1a64876d9dea24387,r8ac3920e24449662ac7d,r8ac3920e24449662ac7d;e2811:T3:reflIntro:x00835ccb59a9bb61fd8d,r8ac3920e24449662ac7d;e2812:T3:appElim:x00dff80d06855bd328ad,xb85ac78fceba4809d7ed,i71,i72;e2814:T5:idForm:x182c33fe793f56022840,r088a7fed4563d6a06e7a,r088a7fed4563d6a06e7a,r088a7fed4563d6a06e7a;e2818:T6:appElim:x987df36b061ff751f22f,x4e15442c25f694629c07,rfb92de9ad2d284eba393,rfb92de9ad2d284eba393;e2819:T6:appElim:x178acf133714c5a1a603,xd0f4a08c893ea38d53fb,i75,rfb92de9ad2d284eba393;e2820:T5:piForm:x182c33fe793f56022840,x182c33fe793f56022840,i74,i76;e2821:T4:piForm:x182c33fe793f56022840,xe979c982a49a5e779dc2,rf89a0d3fd4af1bf7786d,i77;e2822:T3:piForm:x182c33fe793f56022840,x42723fb932d076f649b0,i73,i78",
  "e2823:T2:piForm:x8140b3a563a0f9321107,xe88e4a70c4eab7de114f,i70,i79;e2824:T1:piForm:x182c33fe793f56022840,xcb951c7f04492ec430ee,r579b334deaab55db1c09,i80;e2825:T0:piForm:xb4f93e456b4620d589d9,x11fb8744af12c4e1d0c2,r7a268c731e7a9afff236,i81;e2826:T9:const:x3e1361a4a26f6d05e372,i82;e2828:T9:cumul:x9dcfb49953f0cbf1e6dd,r6377a49faab46f0b3589;e2829:T9:appElim:x23593caaab521d12b976,xa18fc26955d8ed2dbbac,i83,i84;e2832:T9:appElim:x9e056103386ad05d9d9f,xc3d172b4624b6e11b26d,e1877,r07c41680d17703d7171f;e2833:T9:appElim:x58bdea1e3c28d008f853,xaa49eda6ae6da9b5a162,i86,r07c41680d17703d7171f;e2835:T9:appElim:x9e056103386ad05d9d9f,x3a498e1101a964a28c24,e2196,r07c41680d17703d7171f;e2836:T9:appElim:x58bdea1e3c28d008f853,x46868324d5724081a32a,i88,r07c41680d17703d7171f",
  "e2838:T9:sndElim:x198d6bd75ff0377bcd7c,x0e9c073bd7cf6856c0f8,r07c41680d17703d7171f;e2839:T9:appElim:xc147bd3db1fd948411b6,xc9530908dcf6c5275717,i89,i90;e2840:T9:appElim:x91a3417e737975260050,x7acbea17057f912a2e1f,i87,i91;e2841:T9:appElim:x43cd7be8392b3b43057e,x2a40f50a9220bc974333,i85,i92;e2850:T10:const:xfd72d6a3055c3dc99790,e621;e2851:T10:appElim:x1b74e03acbfc24aeb10e,x55b9dc90ea76ca684af0,i94,r8dd06e568960d2567ea5;e2852:T10:appElim:xf1eda03ec62354b37392,xfa8467eba76e35aa670f,i95,r8dd06e568960d2567ea5;e2853:T10:appElim:xffbcdddae5a4ba50f754,x4435115370761c68ffed,i96,r8dd06e568960d2567ea5;e2854:T10:appElim:xde0d936cd54f5c2b0737,x07c82b89542f1a60ac75,i97,r8dd06e568960d2567ea5;e2860:T10:const:xbb05b86c587b7291cc54,e1004",
  "e2861:T10:appElim:x1b74e03acbfc24aeb10e,xf2f723e3d4ab04de6a3b,i99,r8dd06e568960d2567ea5;e2862:T10:appElim:x5788cbd50333d7cba0b5,xf3f8b5dabf41ee3b7a5b,i100,e372;e2863:T10:appElim:xffbcdddae5a4ba50f754,x13ff2074f137754fa841,i101,r8dd06e568960d2567ea5;e2864:T10:appElim:xde0d936cd54f5c2b0737,xf5c9f180a5df98b3f6bb,i102,r8dd06e568960d2567ea5;e2866:T10:sndElim:x1e48b53379ef509db2cd,x6070d91bc17ad1d91bc8,r8dd06e568960d2567ea5;e2867:T10:appElim:x0e9c073bd7cf6856c0f8,x151601d70406d501031f,i103,i104;e2868:T10:appElim:xc9530908dcf6c5275717,x5b38fe4a9e893712e8f5,i98,i105;e2869:T10:idForm:x9dcfb49953f0cbf1e6dd,r38dd6b1b76e4eaa10164,i106,r8dd06e568960d2567ea5;e2870:T10:piForm:x9dcfb49953f0cbf1e6dd,xb4f93e456b4620d589d9,i107,re78213c920befa21e944;e2871:T9:piForm:x9dcfb49953f0cbf1e6dd,xacf7017ce42f9b0db39d,r6377a49faab46f0b3589,i108",
  "e2880:T11:appElim:x1bed53fd97751c172144,x1f7880e8737675c0efb8,rd652d74b2d50fe7ed68a,r7fbeba8818273106d8c8;e2883:T12:cumul:x5d3e7b0e50ed7249e009,rc1e92b3aeffe2c000a2a;e2884:T12:appElim:x1f7880e8737675c0efb8,xdf5cbd2db79ad5eed082,rd54011a6a8cb2a23b315,i111;e2887:T12:appElim:x76bf2a76d66e1cc66026,xf7cab4144f5b47bea6ec,i112,r5e73c6d8d007958b70e4;e2888:T11:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i110,i113;e2911:T12:const:x09b47c13d4d45db21f0e,r6e057c2b1ec3bcbf6efc;e2912:T12:appElim:x1f7880e8737675c0efb8,xa9bac2d8483eb2361229,i115,i111;e2913:T12:appElim:x76bf2a76d66e1cc66026,x86fff67b47fbe4cd99f0,i116,rc1e92b3aeffe2c000a2a;e2915:T12:fstElim:x89e69438b08397b3b26c,rc1e92b3aeffe2c000a2a;e2916:T12:appElim:x2cbd13c1b0d830c739b7,x061d46b0be70038a96e4,i117,i118",
  "e2917:T12:appElim:xa7c6077368bfe7e62c76,x34dba01e61e8a9ddf283,i119,rc1e92b3aeffe2c000a2a;e2918:T11:lamIntro:x23e09003749289e9f868,i114,i120;e2923:T11:const:xfd72d6a3055c3dc99790,e621;e2924:T11:appElim:x9528e48ce4f30ad868d8,xed3d94411ef4bf7debc6,i122,r7fbeba8818273106d8c8;e2925:T11:appElim:xe8e4b831c3ede895f4ee,x1d285175f7e2f048d272,i123,r7fbeba8818273106d8c8;e2926:T11:appElim:x1bed53fd97751c172144,x593dd3fefd54cf6e0cb1,i124,r7fbeba8818273106d8c8;e2927:T11:appElim:x4e0bd14f54be2011bbdb,xcec34bae2ebc177b1b5c,i125,r7fbeba8818273106d8c8;e2934:T11:const:xbb05b86c587b7291cc54,e1004"
] [
]

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2935:T11:appElim:x9528e48ce4f30ad868d8,x45de3f87d637131f7c21,e2934,r7fbeba8818273106d8c8;e2936:T11:appElim:x93bc1dc99b942fdecf01,x139f85dac93b441234bc,i0,rb7c1a32946869ad8b824;e2937:T11:appElim:x1bed53fd97751c172144,x47d8478054a39bbe7081,i1,r7fbeba8818273106d8c8;e2938:T11:appElim:x4e0bd14f54be2011bbdb,x3baa57bfa49a374cb598,i2,r7fbeba8818273106d8c8;e2940:T11:sndElim:x8304ec2301382ae96f36,xb006f548fe947033feb3,r7fbeba8818273106d8c8;e2941:T11:appElim:x6070d91bc17ad1d91bc8,x0caf5b45b395fbd0200b,i3,i4;e2942:T11:appElim:x151601d70406d501031f,xa7c6077368bfe7e62c76,e2927,i5;e2943:T11:appElim:x5b38fe4a9e893712e8f5,xaa0a81f376b61e120915,e2918,i6;e2944:T11:appElim:x5b38fe4a9e893712e8f5,xaa0a81f376b61e120915,e2918,r7fbeba8818273106d8c8;e2945:T11:idForm:x9dcfb49953f0cbf1e6dd,r96656f23ea73a7756060,i7,i8",
  "e2946:T11:cumul:x9dcfb49953f0cbf1e6dd,i9;e2947:T10:lamIntro:xacf7017ce42f9b0db39d,e2870,i10;e2948:T9:lamIntro:x355f5fe51b324cac9ec6,e2871,i11;e2949:T9:appElim:x4dbff59f06325eb1b2d4,xc4b8cd1cd40b8dfd83fd,e2841,i12;e2950:T9:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,r6377a49faab46f0b3589,r7c17c9803ae92cfc6233;e2958:T10:fstElim:x6070d91bc17ad1d91bc8,r8dd06e568960d2567ea5;e2959:T10:appElim:x1e48b53379ef509db2cd,x01b217c61da8aff85c88,rb9c16285c0fa5ea2d735,i15;e2960:T10:appElim:x7acbea17057f912a2e1f,x2dad9618308ff0113d64,i16,r8dd06e568960d2567ea5;e2961:T9:lamIntro:x23e09003749289e9f868,i14,i17;e2962:T9:appElim:x43cd7be8392b3b43057e,x0c0b22ad1b74f63f5d05,i18,e2840",
  "e2963:T9:idForm:x9dcfb49953f0cbf1e6dd,e1865,i19,i19;e2964:T11:idForm:x9dcfb49953f0cbf1e6dd,e2880,i6,r7fbeba8818273106d8c8;e2965:T12:appElim:x76bf2a76d66e1cc66026,xf7cab4144f5b47bea6ec,e2884,rc1e92b3aeffe2c000a2a;e2968:T13:cumul:x5d3e7b0e50ed7249e009,r8dab544be16d5febf71b;e2969:T13:appElim:xf7cab4144f5b47bea6ec,x785d470a04a6647bb790,r4066fb5b33379c35f222,i23;e2970:T13:const:x2ff527e667e033dd20bc,rb09ed5596b6916f74be9;e2971:T13:appElim:xc2c7c8a4e5915c01ed88,xd7f6d5bd6ff0bc695995,i25,r8dab544be16d5febf71b;e2972:T13:appElim:xc2c7c8a4e5915c01ed88,xd73181edcb26dbe55a02,i24,i26;e2973:T12:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i22,i27;e2980:T13:const:x09b47c13d4d45db21f0e,r6e057c2b1ec3bcbf6efc",
  "e2981:T13:appElim:xf7cab4144f5b47bea6ec,x2c4ba7cc84cba0b9c602,i29,i23;e2982:T13:appElim:xc2c7c8a4e5915c01ed88,x0d5c2f698b2ca08e586b,i30,r8dab544be16d5febf71b;e2984:T13:fstElim:x444a26688edced543b77,r8dab544be16d5febf71b;e2985:T13:appElim:x63be3dfe28f667bec1df,x3c1b34a96babe84579aa,i31,i32;e2986:T13:appElim:x4d666b839df4228f54d6,x9aaa273cc8e63d451349,i33,r8dab544be16d5febf71b;e2987:T12:lamIntro:x23e09003749289e9f868,i28,i34;e2993:T12:const:xfd72d6a3055c3dc99790,e621;e2994:T12:appElim:xdd4fc597f6a31798810d,x3dbe69f1b7ded9613e0d,i36,rc1e92b3aeffe2c000a2a;e2995:T12:appElim:x9f0e9a76be79e0b80849,x4a78b217a07e51d48579,i37,rc1e92b3aeffe2c000a2a;e2996:T12:appElim:x76bf2a76d66e1cc66026,x867458a58ba4e4a8ce08,i38,rc1e92b3aeffe2c000a2a",
  "e2997:T12:appElim:xfe88179aa6c8dfa346aa,x24d698de3ff209428a49,i39,rc1e92b3aeffe2c000a2a;e3004:T12:const:xbb05b86c587b7291cc54,e1004;e3005:T12:appElim:xdd4fc597f6a31798810d,xf7ea1fe3f5c18dcf547c,i41,rc1e92b3aeffe2c000a2a;e3006:T12:piForm:x08ae2de3ec478e9612f9,xfd68df30b6526d2aba98,rc1e92b3aeffe2c000a2a,r13cf0c5003c2ff085491;e3007:T12:lamIntro:x80d7abfcb57830595ef4,i43,r8dab544be16d5febf71b;e3008:T12:appElim:x5a2c5de69dc02b98119c,x669b2d3b07fa630ad123,i42,i44;e3009:T12:appElim:x76bf2a76d66e1cc66026,x240ad5c9056ba654f71c,i45,rc1e92b3aeffe2c000a2a;e3010:T12:appElim:xfe88179aa6c8dfa346aa,xd08050522e74f57393f2,i46,rc1e92b3aeffe2c000a2a;e3011:T12:sndElim:x2cbd13c1b0d830c739b7,x89e69438b08397b3b26c,rc1e92b3aeffe2c000a2a;e3012:T12:appElim:xb006f548fe947033feb3,x1d9546e4677c786bbc69,i47,i48",
  "e3013:T12:appElim:x0caf5b45b395fbd0200b,x4d666b839df4228f54d6,i40,i49;e3014:T12:appElim:xa7c6077368bfe7e62c76,x34dba01e61e8a9ddf283,i35,i50;e3015:T12:appElim:xa7c6077368bfe7e62c76,x34dba01e61e8a9ddf283,i35,rc1e92b3aeffe2c000a2a;e3016:T12:idForm:x9dcfb49953f0cbf1e6dd,e2887,i51,i52;e3017:T11:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i21,i53;e3018:T10:piForm:x9dcfb49953f0cbf1e6dd,x23e09003749289e9f868,r38dd6b1b76e4eaa10164,i54;e3019:T9:piForm:x9dcfb49953f0cbf1e6dd,x833055146ebc3616f75b,i20,i55;e3024:S9:betaPi:xe1b369f06b42c194f64e,xe60cc1a5b8bc4e8f1cce;e3026:S9:congAppFun:i57,x676cb4918483cca919bf;e3028:S9:congPiDom:i58,x58fd50ec2e31064d341c",
  "e3036:S9:betaPi:x176fa5d6a3a7ab536af8,x676cb4918483cca919bf;e3037:S9:congPiDom:i60,x58fd50ec2e31064d341c;e3050:S12:betaPi:x745ed1840054d3c3275b,x2f252033ccef6a6a834a;e3052:S12:congAppFun:i62,xf6020bec2f79974210d6"
] [
]

private def e3055 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_acf8b9fcf9d0927d592c e3052

private def e3063 : S 12 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_758ceb9172ca1b424f6d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6)

private def e3066 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_acf8b9fcf9d0927d592c e3063

private def e3083 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_e2c22d657c2c7f73410f
    ⟨#[
      (e3028),
      (e3037),
      (e3055),
      (e3066)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f06e046f1e5659359c2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c9f25a1e03df65a1dd21),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83bef5d70c6323d42a13),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2e0e29a4add00986797b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_928e0aa1c72b1667f890)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3084:T9:convert:x8f06e046f1e5659359c2,x12f905a83669d167121c,e2949,e3019,e3083;e3086:T9:reflIntro:x2fe352697cee79e049c1,e2962;e3087:T9:appElim:x8707bb823eda37d85d61,x7956c485ab2e3d6ed2e2,i0,i1;e3089:T9:appElim:x9e056103386ad05d9d9f,x25a79c6a512df03ceac3,e2716,r07c41680d17703d7171f;e3090:T9:appElim:x58bdea1e3c28d008f853,xcdd00d5c8ca522367f0f,i3,r07c41680d17703d7171f;e3091:T9:appElim:xc147bd3db1fd948411b6,x7acbea17057f912a2e1f,i4,e2838;e3092:T9:appElim:x43cd7be8392b3b43057e,x18fb3e7bb1e7781ab5fd,i2,i5;e3094:T9:appElim:xc147bd3db1fd948411b6,x2f89518f608f0ee6e0e8,r07c41680d17703d7171f,e2838;e3095:T9:appElim:xa9523ff5b2f4bb053b85,x2e934858c006d366d528,i6,i7;e3099:S9:betaPi:xff7f49280c21442dc691,xe60cc1a5b8bc4e8f1cce",
  "e3101:S9:congIdLeft:x2fe352697cee79e049c1,i9,xdb658204f0bce545a9be"
] [
]

private def e3114 : decoder.Code 9 :=
.delta (`CumulativeTower.AllEvidence.raise)

private def e3115 : S 9 :=
.root (e3114)

private def e3118 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_704ff295b9be10101995 e3115

private def e3123 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_32efab38938c2a2255f6 e3118

private def e3127 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3123

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3135:S9:betaPi:xdbd241c12d2ee675fdc7,x62e2c1e2e15bb0cda87a;e3136:S9:congAppFun:i0,xbb05cfdcba93e50df46b"
] [
]

private def e3139 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_32efab38938c2a2255f6 e3136

private def e3143 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3139

private def e3151 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bb977ceb6d257baeaed3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bb05cfdcba93e50df46b)

private def e3154 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_32efab38938c2a2255f6 e3151

private def e3158 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3154

private def e3166 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62c0b114846e66e27825) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_969f5c4050c59417fa55)

private def e3168 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9b4d5783939cbdcf943e e3166

private def e3172 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3168

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3180:S9:betaPi:xb49376c9dff958f4c5ef,x38f6d713e98910bb6fa6;e3181:S9:congAppFun:i0,x46822c41966942c14476"
] [
]

private def e3185 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3181


private def e3195 : decoder.Code 9 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pair
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.fst
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.snd
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pi
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 14))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 11))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 15))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3196:S9:root:e3195;e3197:S9:congAppFun:i0,x46822c41966942c14476"
] [
]

private def e3201 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3197

private def e3207 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6298d5a9a5fb70600c5e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_392da6367ef5b8ce2820)

private def e3209 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c9480753a0b6a39bb734 e3207

private def e3212 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e6f255fdf60657c24e08 e3209

private def e3216 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3212

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3224:S9:betaPi:x80e9f87ead83ce958248,xea50578066f1875556e5;e3225:S9:congAppFun:i0,x6ec5fb851516271acc72"
] [
]

private def e3227 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e6f255fdf60657c24e08 e3225

private def e3231 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3227

private def e3239 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a11c7096ed6dbb3b5f3c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ec5fb851516271acc72)

private def e3241 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e6f255fdf60657c24e08 e3239

private def e3245 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3241

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3253:S9:betaPi:x8e97b24d23d0cb38a5d9,xd12413b5519ee2f5b8e8;e3254:S9:congAppFun:i0,x46822c41966942c14476"
] [
]

private def e3258 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3254

private def e3270 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6f65389ccfda695bbcf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46822c41966942c14476)

private def e3274 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2bc48817ede44f92f208 e3270

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3282:S9:betaSigmaFst:xa97388c54c77a8f2aaf2,x8bf21fc4c2eeac97045e;e3283:S9:congAppArg:xb18cdd29e7c1bfd5a735,i0;e3284:S9:congAppFun:i1,xe60cc1a5b8bc4e8f1cce;e3285:S9:congIdLeft:x2fe352697cee79e049c1,i2,xdb658204f0bce545a9be"
] [
]

private def e3300 : decoder.Code 9 :=
.delta (`CumulativeTower.AllResults.upper)

private def e3301 : S 9 :=
.root (e3300)

private def e3303 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd7b61a76e959ee88988 e3301

private def e3305 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edb45ca57928b8433bf7 e3303

private def e3309 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1dfc78c9f08e0c4af9d5 e3305

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3317:S9:betaPi:x39da0be559b561a5558e,x62e2c1e2e15bb0cda87a;e3318:S9:congAppFun:i0,x198d6bd75ff0377bcd7c"
] [
]

private def e3320 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edb45ca57928b8433bf7 e3318

private def e3323 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1dfc78c9f08e0c4af9d5 e3320

private def e3331 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3c43c5206d04a81cd1b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_198d6bd75ff0377bcd7c)

private def e3333 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edb45ca57928b8433bf7 e3331

private def e3336 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1dfc78c9f08e0c4af9d5 e3333

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3344:S9:betaPi:xf17fd2f5dcdcae4261ac,x392da6367ef5b8ce2820;e3345:S9:congAppFun:i0,x6ec5fb851516271acc72"
] [
]

private def e3348 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1dfc78c9f08e0c4af9d5 e3345

private def e3356 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a7e3dd50cdd17337b5b9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ec5fb851516271acc72)

private def e3359 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1dfc78c9f08e0c4af9d5 e3356

private def e3367 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7476078b94842f347d61) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a77afe932411a4df5783)

private def e3369 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ab534660b25598ded371 e3367


private def e3386 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_07cfa6b3df603a3d60c9 e3118

private def e3389 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02df2d32864ef2598a1e e3386


private def e3398 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_07cfa6b3df603a3d60c9 e3136

private def e3401 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02df2d32864ef2598a1e e3398


private def e3410 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_07cfa6b3df603a3d60c9 e3151

private def e3413 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02df2d32864ef2598a1e e3410

private def e3420 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62c0b114846e66e27825) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_392da6367ef5b8ce2820)

private def e3422 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1503f0a22ab7452e9894 e3420

private def e3425 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02df2d32864ef2598a1e e3422

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3433:S9:betaPi:xcae4a7cdf132eb9a1fef,x6ec5fb851516271acc72;e3434:S9:congAppFun:i0,x3979198e3a749251a51e"
] [
]

private def e3437 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02df2d32864ef2598a1e e3434


private def e3455 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3123


private def e3465 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3139


private def e3475 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3154


private def e3485 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3168


private def e3495 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3181


private def e3508 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3197


private def e3516 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3212


private def e3526 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3227


private def e3536 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3241


private def e3546 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3254


private def e3560 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5281ab0e800a945e12d7 e3270

private def e3566 : S 9 :=
.betaSigmaSnd (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a97388c54c77a8f2aaf2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8bf21fc4c2eeac97045e)

private def e3569 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_02df2d32864ef2598a1e e3566


private def e3592 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f15e2585ce1458143f8e e3303

private def e3595 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3592


private def e3603 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f15e2585ce1458143f8e e3318

private def e3605 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3603


private def e3613 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f15e2585ce1458143f8e e3331

private def e3615 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3613

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3622:S9:betaPi:xf17fd2f5dcdcae4261ac,x969f5c4050c59417fa55;e3623:S9:congAppFun:i0,x38f6d713e98910bb6fa6"
] [
]

private def e3625 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3623

private def e3633 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bdd7a14696c514a554f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38f6d713e98910bb6fa6)

private def e3635 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3633

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3643:S9:betaPi:x895d3c5c49bdc6689932,xc8aca099393e9328f87a;e3644:S9:congIdLeft:x2fe352697cee79e049c1,i0,xdb658204f0bce545a9be"
] [
]

private def e3654 : decoder.Code 9 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.VecUpper.cons)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.fst
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.snd
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper.nil)
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8)),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pi
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 14))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper)
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩)))

private def e3655 : S 9 :=
.root (e3654)

private def e3657 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3655

private def e3663 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc86d1408f182201808a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_392da6367ef5b8ce2820)

private def e3665 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c9480753a0b6a39bb734 e3663

private def e3666 : S 9 :=
.congAppFun (e3665) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_beff81da6623c170545c)

private def e3668 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3666

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3676:S9:betaPi:x2c80f0b7baf74584180d,xea50578066f1875556e5;e3677:S9:congAppFun:i0,x6ec5fb851516271acc72;e3678:S9:congAppFun:i1,xbeff81da6623c170545c"
] [
]

private def e3680 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3678

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3688:S9:betaPi:xb140272fe91f42a981df,x6ec5fb851516271acc72;e3689:S9:congAppFun:i0,xbeff81da6623c170545c"
] [
]

private def e3691 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3689

private def e3699 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_507a502f73a13d5e8b9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_beff81da6623c170545c)

private def e3701 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9f435fb021f99aaa61f0 e3699

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3711:S9:betaPi:xa68a2a8b7bb33d675319,xc8aca099393e9328f87a;e3712:S9:congIdLeft:x2fe352697cee79e049c1,i0,xdb658204f0bce545a9be;e3724:S9:betaPi:xff7f49280c21442dc691,xa89b869b2163308823c5;e3725:S9:congIdRight:x2fe352697cee79e049c1,x81e17242e3807ca21c99,i2"
] [
]

private def e3736 : decoder.Code 9 :=
.delta (`CumulativeTower.AllResults.lower)

private def e3737 : S 9 :=
.root (e3736)

private def e3739 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd7b61a76e959ee88988 e3737

private def e3741 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edb45ca57928b8433bf7 e3739

private def e3744 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_13c0779004ff71080c6e e3741

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3752:S9:betaPi:x96f36c4de576ebeed9fb,x62e2c1e2e15bb0cda87a;e3753:S9:congAppFun:i0,x198d6bd75ff0377bcd7c"
] [
]

private def e3755 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edb45ca57928b8433bf7 e3753

private def e3758 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_13c0779004ff71080c6e e3755

private def e3766 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f33a02851fd218253499) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_198d6bd75ff0377bcd7c)

private def e3768 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_edb45ca57928b8433bf7 e3766

private def e3771 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_13c0779004ff71080c6e e3768

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3779:S9:betaPi:xb8513bdc322d5e5c85a1,x392da6367ef5b8ce2820;e3780:S9:congAppFun:i0,x6ec5fb851516271acc72"
] [
]

private def e3783 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_13c0779004ff71080c6e e3780

private def e3791 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_28ced2981c1ebab3522e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ec5fb851516271acc72)

private def e3794 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_13c0779004ff71080c6e e3791

private def e3802 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_284165a1d561d43df78c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3979198e3a749251a51e)

private def e3804 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f3a8eeed2a1a63661a63 e3802


private def e3824 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f15e2585ce1458143f8e e3739

private def e3826 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3824


private def e3834 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f15e2585ce1458143f8e e3753

private def e3836 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3834


private def e3844 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f15e2585ce1458143f8e e3766

private def e3846 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3844

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3853:S9:betaPi:xb8513bdc322d5e5c85a1,x969f5c4050c59417fa55;e3854:S9:congAppFun:i0,x38f6d713e98910bb6fa6"
] [
]

private def e3856 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3854

private def e3864 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e7bf54c8757ee60cf3a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38f6d713e98910bb6fa6)

private def e3866 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3864

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3874:S9:betaPi:x58dbe1e6fbe4d35289c4,x46822c41966942c14476;e3875:S9:congIdRight:x2fe352697cee79e049c1,x81e17242e3807ca21c99,i0"
] [
]

private def e3885 : decoder.Code 9 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.VecUpper.cons)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.fst
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.snd
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper.nil)
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8)),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pi
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 14))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.VecUpper)
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩)))

private def e3886 : S 9 :=
.root (e3885)

private def e3888 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3886

private def e3894 : S 9 :=
.congAppFun (e3665) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dbe8d03f4033747fe0ff)

private def e3896 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3894

private def e3903 : S 9 :=
.congAppFun (e3677) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dbe8d03f4033747fe0ff)

private def e3905 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3903

private def e3912 : S 9 :=
.congAppFun (e3688) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dbe8d03f4033747fe0ff)

private def e3914 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3912

private def e3921 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_507a502f73a13d5e8b9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dbe8d03f4033747fe0ff)

private def e3923 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0f4ce39735256c08eab7 e3921

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3933:S9:betaPi:xec064c5a5afeadcfde2d,x46822c41966942c14476;e3934:S9:congIdRight:x2fe352697cee79e049c1,x81e17242e3807ca21c99,i0"
] [
]

private def e3947 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_61f7685a2009d9e1937f
    ⟨#[
      (e3101),
      (e3127),
      (e3143),
      (e3158),
      (e3172),
      (e3185),
      (e3201),
      (e3216),
      (e3231),
      (e3245),
      (e3258),
      (e3274),
      (e3285),
      (e3309),
      (e3323),
      (e3336),
      (e3348),
      (e3359),
      (e3369),
      (e3389),
      (e3401),
      (e3413),
      (e3425),
      (e3437),
      (e3455),
      (e3465),
      (e3475),
      (e3485),
      (e3495),
      (e3508),
      (e3516),
      (e3526),
      (e3536),
      (e3546),
      (e3560),
      (e3569),
      (e3595),
      (e3605),
      (e3615),
      (e3625),
      (e3635),
      (e3644),
      (e3657),
      (e3668),
      (e3680),
      (e3691),
      (e3701),
      (e3712),
      (e3725),
      (e3744),
      (e3758),
      (e3771),
      (e3783),
      (e3794),
      (e3804),
      (e3826),
      (e3836),
      (e3846),
      (e3856),
      (e3866),
      (e3875),
      (e3888),
      (e3896),
      (e3905),
      (e3914),
      (e3923),
      (e3934)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_87dafa7fe183795b389a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_edf6bcdb32deac233a46),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d1cd79c339065c280eec),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_252fb9388060c783a0a2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_489af1d1c897a33775af),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_285f39b8cfe4eb504506),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7dff26ba96b3b37838c2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf5e1888e5d86b5f15a5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2b0c30d1b7d2459bcbef),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7cef028fb9ed2f9bc8d5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_81e9fa294d6bc14334d9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c50d6aee3bbc81ddd0f8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9637328a4df87feb18ae),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4588576eb26428fce02),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f8cddd9f580b70049fdb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6f0ce390e7a9ae1fda3e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf907fb04968381d1956),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7cede3b6b9ea99641e38),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9b741c61865cd8201354),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_94fb65bcf741e36aa176),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_49b8ca23b8e69e3e932a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a237e8d4a4ffc28a6417),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d62683e84820e7331935),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_acdc60822b6abe4f1cf9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_41f0b8ad9d73172994dc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_60879b885adda11d0d33),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e71191dbaae6691859ed),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d30af2ec82855493fa20),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_27ecb2f6b3a1fd6202c5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_015710bc59c1fca432bb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8b082009c2e20f8d17c4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6a01e34e26647e5a0ec7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_75cbfc4d67ede59e9a3e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e38887d07b99016b5b08),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_381defcf1c1eff59dcd6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b8eabe200afb2f4d6c99),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2c0fcbd9aa4503246510),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f230e591f170db964327),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_52bde167a4eeb8beda9c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51f0b40d1e35cee50fb6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4febe5b10935bf91e111),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3fbc1431f2a9639a8a1c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_515cf48e886f640c9e0d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_490b3a2bf9c513232d5c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6d1cc274db5f9716d51f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5aa2145121e6017b196),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5dee4707412c369b7e5f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ca2246370b9a5a1d4b8e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c02d0578923d7c8f3d97),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ba18f7f1f902c7a45b1f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6ab83ffea6a0bc5fa620),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2f67aa335103ce5d51d2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f5a2fbfe92634d31c20),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ae462cd8e602bf92f66),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_21fb3f715d99367f31dd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61f6c1d93f8a30b507b4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5efe9e6ee4814d7a480e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_49215d73c97b3cd99e55),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9329a718e5a182a2474),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8618fa81397377b786e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e0483ae1ee812962bc89),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9ab142a8e5a50dbb8753),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0486d2773cf6c41be9bb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebab51e58d6e12318ea3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4aab6f303bafb8dc421),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fde0a54cedda75768e7d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2602f3114f75c87945c1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d42e889f3cd0d79d6f92)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3948:T9:convert:x87dafa7fe183795b389a,x9dcfb49953f0cbf1e6dd,e3095,e2779,e3947;e3949:T8:lamIntro:xf0f123abfc5045ff007f,e2780,i0;e3950:T7:lamIntro:x66455137451fba038b86,e2781,i1;e3951:T6:lamIntro:x1bfe7411e0715fdc3608,e2782,i2;e3952:T5:lamIntro:xbeabd34e09ddd5a95e6a,e2783,i3;e3953:T4:lamIntro:x9a1c6e27e481b4f8195f,e2784,i4;e3957:T5:appElim:x02c898a5fa9dca7e390e,x065c86a4bb0310e90152,e1060,r088a7fed4563d6a06e7a;e3958:T5:appElim:x5331ca9ad2f18da19b3f,x36b855cd183c87bb02c2,i6,r088a7fed4563d6a06e7a;e3962:T5:appElim:x02c898a5fa9dca7e390e,xb4777b74b12da0e49bc9,e1105,r088a7fed4563d6a06e7a;e3963:T5:appElim:x5331ca9ad2f18da19b3f,xd7015a3cae846e11eaf5,i8,r088a7fed4563d6a06e7a",
  "e3964:T5:appElim:x8337ad982447bb9b9de5,xc53931b4b7092fa26b36,i9,r088a7fed4563d6a06e7a;e3965:T5:appElim:xbac685e13a2fd02b0bc2,xf4571ec60826300f8ca3,i7,i10;e3967:T5:appElim:x02c898a5fa9dca7e390e,x2a395f51052d7be435f6,e1158,r088a7fed4563d6a06e7a;e3968:T5:appElim:x5331ca9ad2f18da19b3f,x25037791ada4f23c2d8b,i12,r088a7fed4563d6a06e7a;e3969:T5:appElim:x8337ad982447bb9b9de5,xf4571ec60826300f8ca3,i13,r088a7fed4563d6a06e7a;e3970:T5:idForm:x9dcfb49953f0cbf1e6dd,rab222404a1b298e073e0,i11,i14;e3971:T4:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,e1030,i15;e3972:T4:cumul:x23e09003749289e9f868,i16;e3977:T7:lamIntro:x0b123886a2f1ca52dc20,e165,r364e906c32a1fece265a;e3978:T6:lamIntro:xc7c74dd6d73ced3b4686,e166,i18",
  "e3979:T6:appElim:xe11e484bc56d77ac660e,xfa43449128fc9673bc03,e157,i19;e3984:T9:piForm:x08ae2de3ec478e9612f9,xb4f93e456b4620d589d9,r18e264ae7443180c79f8,rb7b0d4f9c05076ab70ae;e3985:T8:piForm:x2006796238039c1078f5,x8d299427678534d5d57c,rb0145ff60fc18bc29654,i21;e3986:T7:piForm:xfafdfa0063130741b0e7,x196d73933a2b663cb491,r47c498e0b1f33021db6c,i22;e3987:T6:piForm:xb4f93e456b4620d589d9,x6aabb8dd5a1429128d77,rff33acd87c5b03c2f11e,i23;e3991:S6:betaPi:xdef06f6a6eeca489f536,x07a1d7b4a030d2d416f2"
] [
]

private def e3994 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_143cd933a49d483c5026 e3991

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4001:S6:betaPi:xd0f4a08c893ea38d53fb,xc29849df4a7f3412755d;e4002:S6:congPiDom:i0,x8d432664f151582c0a17;e4012:S10:betaPi:xcc7edc238326af0e3cee,x05b075e7750afd998d8f"
] [
]

private def e4015 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_354fa0a89f364b180823 e4012

private def e4021 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e4015

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4028:S10:betaPi:xdf96c216643bb607dff9,xb6263f8b29eb9d152bde;e4029:S10:congPiDom:i0,x87efbeb07db02d4cda38"
] [
]

private def e4034 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e4029

private def e4044 : S 11 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65561d1b7fcbb3a625a4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c1bdd3d0533bd5ac753)

private def e4046 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1f3b369a944ea221ea35 e4044

private def e4051 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e4046

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4058:S11:betaPi:xb02738bed1f938162bff,x43b596ae32b4a7f59f6a;e4059:S10:congPiCod:x683a421a2ec88ad82286,i0"
] [
]

private def e4064 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f704db0217e7b5dfe73e e4059

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4087:S10:betaPi:xcc7edc238326af0e3cee,x2c3a73b45b381f28af93;e4088:S10:congAppFun:i0,xb6263f8b29eb9d152bde"
] [
]

private def e4092 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e4088


private def e4102 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4bd3197e462b107f48ff e4028

private def e4122 : C 6 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_c7f13fa8be7d83d8a317
    ⟨#[
      (e3994),
      (e4002),
      (e4021),
      (e4034),
      (e4051),
      (e4064),
      (e4092),
      (e4102)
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
  "e4123:T6:convert:xb87849a278a7e06e7dff,x404b5de2e790e15a378c,e3979,e3987,e4122;e4124:T6:appElim:xe90387a90b9c8c3c4369,x6e872420dce694944953,i0,e353;e4125:T10:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e373,r7fbeba8818273106d8c8;e4126:T10:cumul:x50d54f6ca4190fd6bc72,i2;e4127:T9:lamIntro:xd3bc479f5fb249b99ac2,e829,i3;e4128:T8:lamIntro:xc6b51e3ba4892036cdb0,e830,i4;e4129:T7:lamIntro:x45e80a32c899dfd6b11b,e831,i5;e4130:T6:lamIntro:xfafdfa0063130741b0e7,e832,i6;e4131:T6:appElim:x569d8f7902f0377d05f7,x1edfeaf482acab581d3e,i1,i7;e4132:T6:appElim:x545fb4a3c03c82a175c1,x6d27501b0eb014630e09,i8,rfb92de9ad2d284eba393",
  "e4133:T6:appElim:xea1e125d0ec89812d6af,xd0f4a08c893ea38d53fb,i9,rfb92de9ad2d284eba393;e4141:T8:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e802,r07c41680d17703d7171f;e4142:T8:cumul:x50d54f6ca4190fd6bc72,i11;e4143:T7:lamIntro:xd3bc479f5fb249b99ac2,r4c4f4414acb960b7a430,i12;e4144:T6:lamIntro:xc6b51e3ba4892036cdb0,r9673219d6998fe9a6a18,i13;e4145:T5:lamIntro:x45e80a32c899dfd6b11b,r3d0880162e3671a4b59b,i14;e4146:T4:lamIntro:xfafdfa0063130741b0e7,rca42dd954d17dc8bcc9a,i15;e4147:T4:appElim:xa08b915b3440d750f218,x637e2208361746e72f13,e587,i16;e4148:T4:appElim:x7090374f1485408a1741,xd7626e99262c9e21ec07,i17,rf89a0d3fd4af1bf7786d;e4149:T4:appElim:x5d2fe1eb531662373187,xc070633b7877d5417c64,i18,rf89a0d3fd4af1bf7786d",
  "e4154:T7:cumul:xeca3dc2b6caf4867e1d4,r4ec057243fb248f73891;e4155:T6:lamIntro:x0b123886a2f1ca52dc20,r40a4e5b94fc0e4e4dda6,i20;e4156:T5:lamIntro:xc7c74dd6d73ced3b4686,r3b2208d0e18866e8bf53,i21;e4157:T5:appElim:xdf0f30f1ec3dce3eb86a,xd9b222a9ccd79e463a7a,r6b2965139ed23ce2e3db,i22;e4158:T8:piForm:x08ae2de3ec478e9612f9,xeca3dc2b6caf4867e1d4,r3e07c8af8123696e3523,rcf26163fe59a0dbcc31b;e4159:T7:piForm:x2006796238039c1078f5,x5fcd81028f8a0038e5e4,r0432db7c6e4e1e541d38,i24;e4160:T6:piForm:x088ec0f4742a888f4d7e,xb237fdc24d2997bfa210,e363,i25;e4161:T5:piForm:xeca3dc2b6caf4867e1d4,xb1a28e9d42d7f3e26777,r587987cca324d4b0199b,i26;e4165:S5:betaPi:xa43a52c313f164b3d555,x10a09856ff4a49f9d49f;e4166:S5:congAppFun:i28,x673e4ecc26f1f0b1d4b3",
  "e4168:S5:congPiDom:i29,x16211ee915694961e9ca;e4175:S5:betaPi:x3e4f6621568ccac500dc,x673e4ecc26f1f0b1d4b3;e4176:S5:congPiDom:i31,x16211ee915694961e9ca;e4186:S9:betaPi:xb5e1523785aff7d931ca,x6ec5fb851516271acc72;e4187:S9:congAppFun:i33,x46822c41966942c14476"
] [
]

private def e4195 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_24e2de1ab9d9062e9d5f e4187

private def e4202 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46822c41966942c14476)

private def e4208 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_24e2de1ab9d9062e9d5f e4202

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4218:S10:betaPi:x3d14aa0ee1750cdf2678,x29e6362be00331af1526;e4219:S10:congAppFun:i0,xfd8f671c52437c194141"
] [
]

private def e4225 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1bd4ab63bc8a1398d9dd e4219

private def e4232 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd8f671c52437c194141)

private def e4238 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1bd4ab63bc8a1398d9dd e4232

private def e4260 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5e1523785aff7d931ca) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcc403caa19d1550c37)

private def e4263 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfbd3b0df1143ac672b1 e4260

private def e4265 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4cef33cf4b2185ab84ac e4263


private def e4273 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e39639aceda0a011f6f8 e4202

private def e4275 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4cef33cf4b2185ab84ac e4273

private def e4295 : C 5 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_c7f13fa8be7d83d8a317
    ⟨#[
      (e4168),
      (e4176),
      (e4195),
      (e4208),
      (e4225),
      (e4238),
      (e4265),
      (e4275)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77e6e870dcc2945ab3de),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bb3d6764afd071181d74),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e44140390b5b5fe8fb3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8286708f6ac9265bfa07),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fabf1c969b1574301f81),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7b115948640f8b59ad2c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6d390f147392e0220f9a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_043fb251af4665f4d69c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_25391acfd85aee057329)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4296:T5:convert:x77e6e870dcc2945ab3de,xfa34719ab4861ce3b645,e4157,e4161,e4295;e4297:T5:appElim:xa27060780ae3276936d3,xcf77fe7a5f6e39c63032,i0,e986;e4298:T9:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e990,r8dd06e568960d2567ea5;e4299:T9:cumul:x1b8578195b133fac70a1,i2;e4300:T8:lamIntro:xc7646540dd7e659fc407,rc69e1bf9ab563402ad4c,i3;e4301:T7:lamIntro:xe1d07338c040d26dff49,r73b42d71dc0e57c9a9de,i4;e4302:T6:lamIntro:xb7e6cb354a8df3738086,r5ec50523c2085f963d11,i5;e4303:T5:lamIntro:x088ec0f4742a888f4d7e,r827a3e78871e902abbf5,i6;e4304:T5:appElim:x7283ed2d25f76e4f5fa6,x31185dbddd1d8b9683a6,i1,i7;e4305:T5:appElim:x02c898a5fa9dca7e390e,x6f4154d4d0501fa10b71,i8,r088a7fed4563d6a06e7a",
  "e4306:T5:appElim:x5331ca9ad2f18da19b3f,x3e4f6621568ccac500dc,i9,r088a7fed4563d6a06e7a;e4307:T4:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,e4149,i10;e4308:T3:piForm:x08ae2de3ec478e9612f9,x897db4146fa986a8835c,rbe261adb759aa3486f8c,i11;e4309:T2:piForm:x2006796238039c1078f5,x8ff6182553f1ec326b3b,r2a0decba183f967a7699,i12;e4310:T1:piForm:x80d7abfcb57830595ef4,x51eec7f52bc4a38ae682,e637,i13;e4311:T0:piForm:xd9099ae41a1c6a1cb998,x0b5780754692a70b4821,r7a268c731e7a9afff236,i14;e4312:T7:const:x8b8b2762f64034c755e4,i15;e4313:T7:appElim:xd064c25dd26291905510,x9a3c7f2aaf59bc512f2a,i16,re197ee63c3c9ea3d9b51;e4314:T7:appElim:x70aa1eb6b5fc777f1a97,x4b236ec7e809846ad556,i17,e1008;e4315:T7:appElim:x9f9a03288a6b4e36d75e,x9918c4835afcd2815d8a,i18,re197ee63c3c9ea3d9b51",
  "e4316:T7:appElim:x61babc0a06ef8aba8578,x0666ff1dfb2a5aa7440f,i19,re197ee63c3c9ea3d9b51;e4317:T7:appElim:x74251133736ce4f309d3,x30415f090fc802aba167,i20,re197ee63c3c9ea3d9b51;e4318:T7:appElim:xbeaf96c439d2f4e74e7a,x4771ebae3507c900a130,e1040,i21;e4319:T7:appElim:x74251133736ce4f309d3,x4771ebae3507c900a130,e626,re197ee63c3c9ea3d9b51;e4320:T7:idForm:x9dcfb49953f0cbf1e6dd,e392,i22,i23;e4321:T6:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,e4133,i24;e4322:T6:cumul:x897db4146fa986a8835c,i25;e4323:T5:lamIntro:x0b123886a2f1ca52dc20,r7dc6b8e83ee36a07c70d,i26;e4324:T4:lamIntro:xc7c74dd6d73ced3b4686,raec4c85cb0ac134bc5ba,i27;e4330:T5:const:x8b8b2762f64034c755e4,i15",
  "e4331:T5:appElim:x5978e1f6d4b31cb31598,x39fd70a023f1267129bf,i29,r088a7fed4563d6a06e7a;e4332:T5:appElim:x309688c12a1ce983731b,x817958e66ce0d5db1ffe,i30,e1104;e4333:T5:appElim:x02c898a5fa9dca7e390e,x3bb382d71a95efa9d15f,i31,rc88c45c22b9888b30470;e4334:T5:appElim:x25bb4742f53c566750d8,x5b21252c6523c15a310e,i32,e1064;e4335:C5:refl:x6cce867c69373ac28f17;e4336:C5:trans:i34,i34;e4337:C5:trans:i35,i34;e4338:C5:trans:i36,i34;e4339:C5:trans:i37,i34;e4340:C5:trans:i38,i34",
  "e4341:C5:trans:i39,i34;e4343:S5:congPiDom:e1080,x410960f95e257622ed4c;e4344:C5:single:i41;e4346:C5:refl:x64911bfd4db0d74227e4;e4347:C5:trans:i42,i43;e4348:C5:trans:i40,i44;e4349:C5:symm:i43;e4350:C5:trans:i43,i46;e4351:C5:trans:i45,i47;e4352:C5:trans:i43,i43",
  "e4353:C5:trans:i49,i43;e4354:C5:trans:i50,i43;e4355:C5:trans:i51,i43;e4356:C5:trans:i52,i43;e4357:C5:trans:i53,i43"
] [
]

private def e4358 : decoder.Code 6 :=
.inherited (.declared (.inl (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 5]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4359:S6:root:e4358;e4360:S5:congPiCod:xa2fa25f72f21de9dabb3,i0;e4361:C5:single:i1;e4362:C5:trans:i2,e1139;e4363:C5:trans:e4357,i3;e4364:C5:trans:i4,e1143;e4365:C5:trans:e4351,i5;e4366:C5:trans:i6,e1142;e4367:C5:trans:e4335,i7;e4368:T5:convert:x6cce867c69373ac28f17,x2ff527e667e033dd20bc,e4334,e1108,i8",
  "e4369:T5:appElim:xa2fa25f72f21de9dabb3,x3aa92ecdc050920d21ee,i9,r088a7fed4563d6a06e7a;e4370:T5:appElim:xa2fa25f72f21de9dabb3,xe588931236a24b22cb84,e1176,i10;e4371:T5:appElim:xa2fa25f72f21de9dabb3,xe588931236a24b22cb84,e1093,r088a7fed4563d6a06e7a;e4372:T5:idForm:x9dcfb49953f0cbf1e6dd,e1048,i11,i12;e4373:T4:piForm:x2006796238039c1078f5,x9dcfb49953f0cbf1e6dd,r4cc623b12c4b86cfe50a,i13;e4375:C5:refl:x3d8a94dad8251df02860"
] [
]

private def e4378 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd101765cb75a95564a0 e1304

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4379:C5:single:e4378;e4381:C5:refl:xbb36badc369bcce14f9e;e4382:C5:trans:i0,i1;e4383:C5:trans:e4375,i2;e4384:C5:trans:i3,i1"
] [
]

private def e4386 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd101765cb75a95564a0 e1318

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4387:C5:single:e4386;e4389:C5:refl:x88f7347013ec51dd1c6e;e4390:C5:trans:i0,i1;e4391:C5:trans:e4384,i2;e4392:C5:trans:i3,i1"
] [
]

private def e4394 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd101765cb75a95564a0 e1330

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4395:C5:single:e4394;e4397:C5:refl:xa2776139bd57624b9824;e4398:C5:trans:i0,i1;e4399:C5:trans:e4392,i2;e4400:C5:trans:i3,i1"
] [
]

private def e4402 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd101765cb75a95564a0 e1341

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4403:C5:single:e4402;e4405:C5:refl:x89240f863d20b9056543;e4406:C5:trans:i0,i1;e4407:C5:trans:e4400,i2;e4408:C5:trans:i3,i1"
] [
]

private def e4410 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd101765cb75a95564a0 e1351

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4411:C5:single:e4410;e4413:C5:refl:x517797b38165468b3e72;e4414:C5:trans:i0,i1;e4415:C5:trans:e4408,i2;e4416:C5:trans:i3,i1;e4417:S5:betaPi:x03f2dc1272cdf3621c35,x5420194af32f2b048e6c;e4418:S5:congIdLeft:xebbeadb7fa87ad5fc506,i5,x2bbcc6ac1880b5bc9d35;e4419:C5:single:i6;e4421:C5:refl:x83e5b896a076d14aa3c7;e4422:C5:trans:i8,i8",
  "e4423:C5:trans:i9,i8;e4424:C5:trans:i10,i8;e4425:C5:trans:i11,i8;e4426:C5:trans:i12,i8;e4427:C5:trans:i13,i8"
] [
]

private def e4429 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cd101765cb75a95564a0 e1373

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4430:C5:single:e4429;e4432:C5:refl:x222f23c6831291ba4e6b;e4433:C5:trans:i0,i1;e4434:C5:trans:e4427,i2;e4435:C5:trans:i3,i1;e4436:S5:betaPi:xeb4d2e5497f8b684d8d8,x5420194af32f2b048e6c;e4437:S5:congIdLeft:xebbeadb7fa87ad5fc506,i5,x2bbcc6ac1880b5bc9d35;e4438:C5:single:i6;e4439:C5:trans:i7,e1195;e4440:C5:trans:i4,i8",
  "e4441:C5:trans:e4419,i9;e4442:C5:trans:e4416,i10;e4443:C5:symm:i11;e4444:C5:trans:e1194,i12;e4445:C5:trans:e1195,i13;e4446:C5:trans:e4375,e4375;e4448:C5:refl:xd8c29a40acdb3a1ba84b"
] [
]

private def e4451 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d275c90fa8dbf7777f31 e1205

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4452:C5:single:e4451;e4454:C5:refl:xdb1e7e82853fd1e7734e;e4455:C5:trans:i0,i1;e4456:C5:trans:e4448,i2;e4457:C5:trans:i3,i1"
] [
]

private def e4459 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d275c90fa8dbf7777f31 e1220

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4460:C5:single:e4459;e4462:C5:refl:x721b4245bd666d6cf9f2;e4463:C5:trans:i0,i1;e4464:C5:trans:e4457,i2;e4465:C5:trans:i3,i1"
] [
]

private def e4467 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d275c90fa8dbf7777f31 e1232

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4468:C5:single:e4467;e4470:C5:refl:xce7aa35e18e87e8d2352;e4471:C5:trans:i0,i1;e4472:C5:trans:e4465,i2;e4473:C5:trans:i3,i1"
] [
]

private def e4475 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d275c90fa8dbf7777f31 e1243

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4476:C5:single:e4475;e4478:C5:refl:x5a5204ecf032061c563f;e4479:C5:trans:i0,i1;e4480:C5:trans:e4473,i2;e4481:C5:trans:i3,i1"
] [
]

private def e4483 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d275c90fa8dbf7777f31 e1253

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4484:C5:single:e4483;e4486:C5:refl:x013b536ab065139e3ce9;e4487:C5:trans:i0,i1;e4488:C5:trans:e4481,i2;e4489:C5:trans:i3,i1;e4490:S5:betaPi:x654fba80bd6b6fd066fb,x5828ffe8fb218f9a07e9;e4491:S5:congIdRight:xebbeadb7fa87ad5fc506,xa34d521debc01e94518d,i5;e4492:C5:single:i6;e4494:C5:refl:x7994ab7708b42c2dfa46;e4495:C5:trans:i8,i8",
  "e4496:C5:trans:i9,i8;e4497:C5:trans:i10,i8;e4498:C5:trans:i11,i8;e4499:C5:trans:i12,i8;e4500:C5:trans:i13,i8"
] [
]

private def e4502 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d275c90fa8dbf7777f31 e1275

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4503:C5:single:e4502;e4505:C5:refl:xcaa23154d34c347a9902;e4506:C5:trans:i0,i1;e4507:C5:trans:e4500,i2;e4508:C5:trans:i3,i1;e4509:S5:congIdRight:xebbeadb7fa87ad5fc506,xa34d521debc01e94518d,e1382;e4510:C5:single:i5;e4511:C5:trans:i6,e4446;e4512:C5:trans:i4,i7;e4513:C5:trans:e4492,i8",
  "e4514:C5:trans:e4489,i9;e4515:C5:symm:i10;e4516:C5:trans:e4375,i11;e4517:C5:trans:e4446,i12;e4518:C5:trans:e4445,i13;e4519:C5:trans:e1194,i14;e4520:C5:symm:e4448;e4521:C5:trans:i15,i16;e4522:C5:trans:e1194,i17;e4523:T5:convert:xc8190ca12c764c3fe675,x9dcfb49953f0cbf1e6dd,e1193,e4372,i18",
  "e4524:T4:lamIntro:x4e574fe3584e51e8790c,e4373,i19;e4556:C7:trans:r14cccbd52fde40349f1e,r3b99f7bed1c0f6f7b413;e4563:C7:trans:i21,rb2aa3a7671ed45a37066;e4564:C7:symm:r05e9a3e6048cffcd49ca;e4565:C7:trans:r05e9a3e6048cffcd49ca,i23;e4566:C7:trans:i22,i24;e4596:C7:symm:r8df455f94ca42b2cd447;e4597:C7:trans:r8df455f94ca42b2cd447,i26;e4598:C7:trans:rafa165c5d4e2317f1151,i27;e4613:C7:trans:re3f696a43616d6542540,ra42a42dddcc11030523b",
  "e4614:C7:trans:i29,rb0b5e70f4c3c548a5304;e4627:C7:trans:i30,re5d66ab7f12349712d6a;e4628:C7:symm:r802339c4a77ba7f6b8b5;e4629:C7:trans:r802339c4a77ba7f6b8b5,i32;e4630:C7:trans:i31,i33;e4631:C7:trans:i28,i34;e4632:C7:trans:i35,i32;e4633:C7:trans:r05e9a3e6048cffcd49ca,i36;e4634:C7:trans:r05e9a3e6048cffcd49ca,i37;e4635:C7:trans:i38,i32",
  "e4636:C7:trans:r05e9a3e6048cffcd49ca,i39;e4637:C7:trans:r05e9a3e6048cffcd49ca,i40;e4638:C7:trans:i41,i32;e4639:C7:trans:r05e9a3e6048cffcd49ca,i42;e4640:C7:trans:r05e9a3e6048cffcd49ca,i43;e4641:C7:trans:i44,i32;e4642:C7:trans:r05e9a3e6048cffcd49ca,i45;e4666:C7:symm:r9ab9d18a394622a6d49c;e4667:C7:trans:r9ab9d18a394622a6d49c,i47;e4668:C7:trans:r9c83f75934ef70c96f23,i48",
  "e4669:C7:trans:r802339c4a77ba7f6b8b5,i49;e4670:C7:trans:i50,i47;e4671:C7:trans:r802339c4a77ba7f6b8b5,i51;e4672:C7:trans:r802339c4a77ba7f6b8b5,i52;e4673:C7:trans:i53,i47;e4674:C7:trans:r802339c4a77ba7f6b8b5,i54;e4675:C7:trans:i46,i55;e4676:C7:trans:i56,i47;e4677:C7:trans:r05e9a3e6048cffcd49ca,i57;e4678:C7:trans:i25,i58",
  "e4679:C7:trans:i59,i47;e4680:C7:trans:r4dab3437bf1a01d0d06c,i60;e4681:T7:convert:x8b4750ea4865a31225d0,x404b5de2e790e15a378c,r0c98ca10692a8e74c78f,r65e0c8e88a962c4e90ce,i61;e4682:T7:appElim:xd0f4a08c893ea38d53fb,xe43db659e3238c828d2a,i62,rffab124b380a29bf4936;e4689:T7:appElim:x3c0bc581b5c76103a008,x25754ce3a95bf2ac1065,i63,r33e2254c77bb5c3a755e;e4690:T7:appElim:x9f9a03288a6b4e36d75e,xac24a0a340e807ff46d1,i64,re197ee63c3c9ea3d9b51;e4691:T7:appElim:x61babc0a06ef8aba8578,xe8d9cb5ddbad2ec36aaf,i65,re197ee63c3c9ea3d9b51;e4696:T8:const:x8b8b2762f64034c755e4,e4311;e4697:T8:appElim:x83774d5525e9e22ed9e1,x2cd4d68304b85b6ea680,i67,r534aece673191f529e08;e4698:T8:appElim:xb58f76c63882e11d87a9,x8c0c56fa85e0ed9c6378,i68,r87793defc7b760df9b5d",
  "e4699:T8:appElim:x56760c9c60918cbf3d6f,x6a559ab14da0702c31d0,i69,r534aece673191f529e08;e4700:T8:appElim:x6164f46507e2b2c8afe0,x1c6ad556b7e726bf44f3,i70,r534aece673191f529e08;e4701:T8:appElim:xb53c96dd3c862d772319,xc147bd3db1fd948411b6,i71,r534aece673191f529e08;e4702:T8:appElim:x0414169e5ce74c2eaeff,x43cd7be8392b3b43057e,e1641,i72;e4703:T8:appElim:xb53c96dd3c862d772319,x43cd7be8392b3b43057e,e1618,r534aece673191f529e08;e4704:T8:idForm:x9dcfb49953f0cbf1e6dd,rac6edf2f011575ef77cc,i73,i74;e4705:T7:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i66,i75;e4729:C9:trans:r3dcaa86edfae438ca9bc,r84b74d269795e684261a;e4736:C9:trans:i77,r27b532003e453a9d684f;e4737:C9:symm:r786bd379cbaa7ded4b1e",
  "e4738:C9:trans:r786bd379cbaa7ded4b1e,i79;e4739:C9:trans:i78,i80;e4770:C9:symm:rbe6161fedb8057b37a20;e4771:C9:trans:rbe6161fedb8057b37a20,i82;e4772:C9:trans:racb9325c2083574f6bee,i83;e4786:C9:trans:rfa54c921a2e1c7de3179,r8d521c0487b569c98dea;e4787:C9:trans:i85,r687507273d8c682192f9;e4799:C9:trans:i86,rcc60bec2bf616356f0cf;e4800:C9:symm:rb7708d30c6d4c4cda7a9;e4801:C9:trans:rb7708d30c6d4c4cda7a9,i88",
  "e4802:C9:trans:i87,i89;e4803:C9:trans:i84,i90;e4804:C9:trans:i91,i88;e4805:C9:trans:r786bd379cbaa7ded4b1e,i92;e4806:C9:trans:r786bd379cbaa7ded4b1e,i93;e4807:C9:trans:i94,i88;e4808:C9:trans:r786bd379cbaa7ded4b1e,i95;e4809:C9:trans:r786bd379cbaa7ded4b1e,i96;e4810:C9:trans:i97,i88;e4811:C9:trans:r786bd379cbaa7ded4b1e,i98",
  "e4812:C9:trans:r786bd379cbaa7ded4b1e,i99;e4813:C9:trans:i100,i88;e4814:C9:trans:r786bd379cbaa7ded4b1e,i101;e4837:C9:symm:rcf451debd08fef0d077a;e4838:C9:trans:rcf451debd08fef0d077a,i103;e4839:C9:trans:rb9181b891b8253fe6ce1,i104;e4840:C9:trans:rb7708d30c6d4c4cda7a9,i105;e4841:C9:trans:i106,i103;e4842:C9:trans:rb7708d30c6d4c4cda7a9,i107;e4843:C9:trans:rb7708d30c6d4c4cda7a9,i108",
  "e4844:C9:trans:i109,i103;e4845:C9:trans:rb7708d30c6d4c4cda7a9,i110;e4846:C9:trans:i102,i111;e4847:C9:trans:i112,i103;e4848:C9:trans:r786bd379cbaa7ded4b1e,i113;e4849:C9:trans:i81,i114;e4850:C9:trans:i115,i103;e4851:C9:trans:re21ac326fbc5a0c1888d,i116;e4852:T9:convert:x91feb772ae723aed1602,x404b5de2e790e15a378c,r8f43a735b842cb7523bc,r719e93de639617d1a169,i117;e4853:T9:appElim:x23593caaab521d12b976,x662c3dd4cd3b98ff3a2f,i118,r8f68fd41cbd38b75604c",
  "e4858:T13:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,e1848,r730a0c3ead453f836005;e4859:T13:cumul:x50d54f6ca4190fd6bc72,i120;e4860:T12:lamIntro:xd3bc479f5fb249b99ac2,r0dfcd936da11ba5961d0,i121;e4861:T11:lamIntro:xc6b51e3ba4892036cdb0,rfe796ff5aeef66f8dc35,i122;e4862:T10:lamIntro:x45e80a32c899dfd6b11b,r13b3cc3ae79611258bfb,i123;e4863:T9:lamIntro:xfafdfa0063130741b0e7,r8478c25f21b5e72000e4,i124;e4864:T9:appElim:x20047ddd1d4fe86023f6,x2031aba0209be2a5cb64,i119,i125;e4865:T9:appElim:x9e056103386ad05d9d9f,x74f9490a4cec0739cd11,i126,r07c41680d17703d7171f"
] [
]

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4866:T9:appElim:x58bdea1e3c28d008f853,x683a421a2ec88ad82286,e4865,r07c41680d17703d7171f;e4867:T8:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,r534aece673191f529e08,i0;e4875:T9:const:x8b8b2762f64034c755e4,e4311;e4876:T9:appElim:xc537445f28d8d4cca5c8,x1e18357cd4454c60d304,i2,r07c41680d17703d7171f;e4877:T9:appElim:x2ef36b27edf683785e3e,x57f2de1a81069d53bc57,i3,e2195;e4878:T9:appElim:x9e056103386ad05d9d9f,x61ff19a605c7a340584e,i4,r7943c3e0fd7c8e285c77;e4879:T9:appElim:x04a2886bde316b33b302,x5fe258e75919e91cae58,i5,e1887;e4907:C11:trans:r7835b0909f791a09b724,rc8aac366b22a6d2f80a7;e4914:C11:trans:i7,re4def31c514d73e072f4;e4915:C11:symm:rbde18cda457e4d6e5a9f",
  "e4916:C11:trans:rbde18cda457e4d6e5a9f,i9;e4917:C11:trans:i8,i10;e4947:C11:symm:r49a98e1975d2f2b35d44;e4948:C11:trans:r49a98e1975d2f2b35d44,i12;e4949:C11:trans:rf96a95be3d768fca2dba,i13;e4964:C11:trans:r57fe8ba0e999a3932721,r7f267439a329937baba5;e4965:C11:trans:i15,rfab3bce7305375a9047a;e4978:C11:trans:i16,ra392178186b07b70dd0b;e4979:C11:symm:r51ab5b560199f805d93a;e4980:C11:trans:r51ab5b560199f805d93a,i18",
  "e4981:C11:trans:i17,i19;e4982:C11:trans:i14,i20;e4983:C11:trans:i21,i18;e4984:C11:trans:rbde18cda457e4d6e5a9f,i22;e4985:C11:trans:rbde18cda457e4d6e5a9f,i23;e4986:C11:trans:i24,i18;e4987:C11:trans:rbde18cda457e4d6e5a9f,i25;e4988:C11:trans:rbde18cda457e4d6e5a9f,i26;e4989:C11:trans:i27,i18;e4990:C11:trans:rbde18cda457e4d6e5a9f,i28",
  "e4991:C11:trans:rbde18cda457e4d6e5a9f,i29;e4992:C11:trans:i30,i18;e4993:C11:trans:rbde18cda457e4d6e5a9f,i31;e5017:C11:symm:r99e40603cc15ba113f09;e5018:C11:trans:r99e40603cc15ba113f09,i33;e5019:C11:trans:r6590e1027f25e055c59b,i34;e5020:C11:trans:r51ab5b560199f805d93a,i35;e5021:C11:trans:i36,i33;e5022:C11:trans:r51ab5b560199f805d93a,i37;e5023:C11:trans:r51ab5b560199f805d93a,i38",
  "e5024:C11:trans:i39,i33;e5025:C11:trans:r51ab5b560199f805d93a,i40;e5026:C11:trans:i32,i41;e5027:C11:trans:i42,i33;e5028:C11:trans:rbde18cda457e4d6e5a9f,i43;e5029:C11:trans:i11,i44;e5030:C11:trans:i45,i33;e5031:C11:trans:r872e2ac0c2f1db314175,i46;e5032:T11:convert:x3bab1b502735210f7920,xfa34719ab4861ce3b645,rcf4324c475a7d556d45d,r5d3ee164d0fd58f61332,i47;e5033:T11:appElim:xc4973f6eacdd028898bc,x6806caf1582d938d9203,i48,rc93a4b141e1ddc8ceb10",
  "e5034:T15:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,e2551,r7bbd6a1783772f9a6990;e5035:T15:cumul:x1b8578195b133fac70a1,i50;e5036:T14:lamIntro:xc7646540dd7e659fc407,r6b7bbe559cee7162f069,i51;e5037:T13:lamIntro:xe1d07338c040d26dff49,r7c586ac2dc75f6944927,i52;e5038:T12:lamIntro:xb7e6cb354a8df3738086,r6b41ac6edbef14999e2b,i53;e5039:T11:lamIntro:x088ec0f4742a888f4d7e,r96538965c8af472f10f5,i54;e5040:T11:appElim:x7eb92b847aba15e06319,xb7c34b2caceb9e7e9be7,i49,i55;e5041:T11:appElim:x1bed53fd97751c172144,x3aae42e08117325f8f16,i56,r7fbeba8818273106d8c8;e5042:T11:appElim:x4e0bd14f54be2011bbdb,x1f7880e8737675c0efb8,i57,r7fbeba8818273106d8c8;e5043:T10:sigmaForm:x5d3e7b0e50ed7249e009,x9dcfb49953f0cbf1e6dd,r8dd06e568960d2567ea5,i58",
  "e5044:T9:piForm:x50d54f6ca4190fd6bc72,x1b8578195b133fac70a1,e2094,i59;e5053:S9:congPiDom:e2111,xbe9bb8a2096c9f61993f;e5058:S9:congPiDom:e2123,xbe9bb8a2096c9f61993f;e5065:S9:congPiDom:e2134,xbe9bb8a2096c9f61993f;e5072:S9:congPiDom:e2144,xbe9bb8a2096c9f61993f;e5079:S9:congPiDom:e2153,xbe9bb8a2096c9f61993f;e5088:S9:congPiDom:e2166,xbe9bb8a2096c9f61993f"
] [
]

private def e5106 : decoder.Code 10 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 5,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 13))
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5107:S10:root:e5106;e5108:S9:congPiCod:xc34919923848a2b3766f,i0"
] [
]

private def e5114 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35943175a7141dd4ac30 e2646


private def e5122 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35943175a7141dd4ac30 e2657


private def e5130 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35943175a7141dd4ac30 e2667

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5137:S10:betaPi:x3796eb9c049c940c2c21,x0e9c073bd7cf6856c0f8;e5138:S9:congPiCod:xc34919923848a2b3766f,i0;e5147:S10:congSigmaDom:e2688,x6070d91bc17ad1d91bc8;e5148:S9:congPiCod:xc34919923848a2b3766f,i2"
] [
]

private def e5162 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_8d7a9d89a44ac25ecfe7
    ⟨#[
      (e5053),
      (e5058),
      (e5065),
      (e5072),
      (e5079),
      (e5088),
      (e5108),
      (e5114),
      (e5122),
      (e5130),
      (e5138),
      (e5148)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ac568e80b57a006474d9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83b658fbfd2f49b339cb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b1ac8f307967f591ea7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c58c532479067eaa6dad),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_09920e99fb9d479c3f9b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_139389591ee089d86a80),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9068a476d4f3499950f9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c385aa627acdaa16f268),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6113d21a40b905f1a073),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_60cd431410827077c52f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c192fd063ed6ac528bac),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_723a53e8c2c48eaf476f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_34a4bad7eaab1e6f0a74)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5163:T9:convert:xac568e80b57a006474d9,xf1549bf852781838d6c5,e4879,e5044,e5162;e5164:T9:appElim:xc34919923848a2b3766f,xf955f7cb06972bacc054,i0,r07c41680d17703d7171f;e5165:T9:appElim:x53a3d94e880c845f90cc,x0c0b22ad1b74f63f5d05,e2777,i1;e5166:T9:appElim:xc34919923848a2b3766f,x0c0b22ad1b74f63f5d05,e2182,r07c41680d17703d7171f;e5167:T9:idForm:x9dcfb49953f0cbf1e6dd,e1865,i2,i3;e5168:T8:piForm:x50d54f6ca4190fd6bc72,x9dcfb49953f0cbf1e6dd,e4867,i4;e5169:T7:piForm:x897db4146fa986a8835c,x3113b23543c4066f3ea8,e4705,i5;e5170:T6:piForm:x08ae2de3ec478e9612f9,xe739772b6969f56d5a19,r629e69ece1b1fb7e3753,i6;e5171:T5:piForm:x08ae2de3ec478e9612f9,x512bcf58ddc7c9e66ce6,r088a7fed4563d6a06e7a,i7;e5172:T4:piForm:x2006796238039c1078f5,xe39390df5491d175ad39,r909a1aacbbe83fd007eb,i8",
  "e5183:T9:appElim:x9e056103386ad05d9d9f,x61ff19a605c7a340584e,e4877,r07c41680d17703d7171f;e5184:T9:appElim:x58bdea1e3c28d008f853,x5546162d36cc597cdb84,i10,r07c41680d17703d7171f;e5185:T9:sndElim:x198d6bd75ff0377bcd7c,xc9530908dcf6c5275717,r07c41680d17703d7171f;e5186:T9:appElim:x91a3417e737975260050,x0e9c073bd7cf6856c0f8,i11,i12;e5187:T9:appElim:xc147bd3db1fd948411b6,x7acbea17057f912a2e1f,e3090,i13;e5188:T9:appElim:x43cd7be8392b3b43057e,x2a40f50a9220bc974333,e2829,i14;e5193:T10:const:x83f28e98241a6dba6c95,e1035;e5194:T10:appElim:x1b74e03acbfc24aeb10e,x16a566944e1d08fae3e4,i16,r8dd06e568960d2567ea5;e5195:T10:appElim:xf1eda03ec62354b37392,xd6131b032b3a43f01241,i17,r8dd06e568960d2567ea5;e5196:T10:appElim:xffbcdddae5a4ba50f754,x584b7a8ba57af589e021,i18,r8dd06e568960d2567ea5",
  "e5197:T10:appElim:xde0d936cd54f5c2b0737,x7552a3121e7db764fb44,i19,r8dd06e568960d2567ea5;e5202:T10:const:x8b8b2762f64034c755e4,e4311;e5203:T10:appElim:x1b74e03acbfc24aeb10e,xf35cb17c60147663cca5,i21,r8dd06e568960d2567ea5;e5204:T10:appElim:x5788cbd50333d7cba0b5,x9407535fd0b11a14f9c8,i22,e372;e5205:T10:appElim:xffbcdddae5a4ba50f754,xadfe04c2291c6b7b0371,i23,r8dd06e568960d2567ea5;e5206:T10:appElim:xde0d936cd54f5c2b0737,xd4f2241246a516c4fc26,i24,r8dd06e568960d2567ea5;e5207:T10:sndElim:x1e48b53379ef509db2cd,x151601d70406d501031f,r8dd06e568960d2567ea5;e5208:T10:appElim:xc9530908dcf6c5275717,x6070d91bc17ad1d91bc8,i25,i26;e5209:T10:appElim:x0e9c073bd7cf6856c0f8,x5b38fe4a9e893712e8f5,i20,i27;e5210:T10:idForm:x9dcfb49953f0cbf1e6dd,r38dd6b1b76e4eaa10164,i28,r8dd06e568960d2567ea5",
  "e5211:T10:piForm:x9dcfb49953f0cbf1e6dd,xb4f93e456b4620d589d9,i29,re78213c920befa21e944;e5212:T9:piForm:x9dcfb49953f0cbf1e6dd,xacf7017ce42f9b0db39d,r6377a49faab46f0b3589,i30;e5213:T12:fstElim:x1d9546e4677c786bbc69,rc1e92b3aeffe2c000a2a;e5214:T12:appElim:x2cbd13c1b0d830c739b7,x061d46b0be70038a96e4,e2913,i32;e5215:T12:appElim:xa7c6077368bfe7e62c76,x34dba01e61e8a9ddf283,i33,rc1e92b3aeffe2c000a2a;e5216:T11:lamIntro:x23e09003749289e9f868,e2888,i34;e5221:T11:const:x83f28e98241a6dba6c95,e1035;e5222:T11:appElim:x9528e48ce4f30ad868d8,xea5834bee7e411742514,i36,r7fbeba8818273106d8c8;e5223:T11:appElim:xe8e4b831c3ede895f4ee,x3ab7520bfa07e623d7d0,i37,r7fbeba8818273106d8c8;e5224:T11:appElim:x1bed53fd97751c172144,xdfb9c791ede41fcd2253,i38,r7fbeba8818273106d8c8",
  "e5225:T11:appElim:x4e0bd14f54be2011bbdb,x570744564ca3c9765efd,i39,r7fbeba8818273106d8c8;e5230:T11:const:x8b8b2762f64034c755e4,e4311;e5231:T11:appElim:x9528e48ce4f30ad868d8,x09e94c579babb8a90780,i41,r7fbeba8818273106d8c8;e5232:T11:appElim:x93bc1dc99b942fdecf01,xb39c02f7146484d873a8,i42,rb7c1a32946869ad8b824;e5233:T11:appElim:x1bed53fd97751c172144,x9fcb3fa794dac924e4cb,i43,r7fbeba8818273106d8c8;e5234:T11:appElim:x4e0bd14f54be2011bbdb,xb7f8bde1c2a0af14ec64,i44,r7fbeba8818273106d8c8;e5235:T11:sndElim:x8304ec2301382ae96f36,x0caf5b45b395fbd0200b,r7fbeba8818273106d8c8;e5236:T11:appElim:x151601d70406d501031f,xb006f548fe947033feb3,i45,i46;e5237:T11:appElim:x6070d91bc17ad1d91bc8,xa7c6077368bfe7e62c76,i40,i47;e5238:T11:appElim:x5b38fe4a9e893712e8f5,xaa0a81f376b61e120915,i35,i48",
  "e5239:T11:appElim:x5b38fe4a9e893712e8f5,xaa0a81f376b61e120915,i35,r7fbeba8818273106d8c8;e5240:T11:idForm:x9dcfb49953f0cbf1e6dd,r96656f23ea73a7756060,i49,i50;e5241:T11:cumul:x9dcfb49953f0cbf1e6dd,i51;e5242:T10:lamIntro:xacf7017ce42f9b0db39d,i30,i52;e5243:T9:lamIntro:x355f5fe51b324cac9ec6,i31,i53;e5244:T9:appElim:x72bb25e1161b081ef37d,x8e03b2cc365a2a1c6d76,i15,i54;e5245:T10:fstElim:x151601d70406d501031f,r8dd06e568960d2567ea5;e5246:T10:appElim:x1e48b53379ef509db2cd,x01b217c61da8aff85c88,rb9c16285c0fa5ea2d735,i56;e5247:T10:appElim:x7acbea17057f912a2e1f,x2dad9618308ff0113d64,i57,r8dd06e568960d2567ea5;e5248:T9:lamIntro:x23e09003749289e9f868,e2950,i58",
  "e5249:T9:appElim:x43cd7be8392b3b43057e,x0c0b22ad1b74f63f5d05,i59,i14;e5250:T9:idForm:x9dcfb49953f0cbf1e6dd,e1865,i60,i60;e5251:T11:idForm:x9dcfb49953f0cbf1e6dd,e2880,i48,r7fbeba8818273106d8c8;e5253:T13:fstElim:x3f5d15f6442f72be0125,r8dab544be16d5febf71b;e5254:T13:appElim:x63be3dfe28f667bec1df,x3c1b34a96babe84579aa,e2982,i63;e5255:T13:appElim:x4d666b839df4228f54d6,x9aaa273cc8e63d451349,i64,r8dab544be16d5febf71b;e5256:T12:lamIntro:x23e09003749289e9f868,e2973,i65;e5261:T12:const:x83f28e98241a6dba6c95,e1035;e5262:T12:appElim:xdd4fc597f6a31798810d,x4d65817f051162d79f0c,i67,rc1e92b3aeffe2c000a2a;e5263:T12:appElim:x9f0e9a76be79e0b80849,xf3d99153bae982e1b915,i68,rc1e92b3aeffe2c000a2a",
  "e5264:T12:appElim:x76bf2a76d66e1cc66026,x384aea72601acaf4b13b,i69,rc1e92b3aeffe2c000a2a;e5265:T12:appElim:xfe88179aa6c8dfa346aa,x3b1376f6375b7c440c77,i70,rc1e92b3aeffe2c000a2a;e5270:T12:const:x8b8b2762f64034c755e4,e4311;e5271:T12:appElim:xdd4fc597f6a31798810d,x177609853a4bdcb3d459,i72,rc1e92b3aeffe2c000a2a;e5272:T12:appElim:x5a2c5de69dc02b98119c,xe561c744a96f1e0ebf7a,i73,e3007;e5273:T12:appElim:x76bf2a76d66e1cc66026,xe893caebf17a03ea61a7,i74,rc1e92b3aeffe2c000a2a;e5274:T12:appElim:xfe88179aa6c8dfa346aa,xa2cef221b1df54bf01ef,i75,rc1e92b3aeffe2c000a2a;e5275:T12:sndElim:x2cbd13c1b0d830c739b7,x1d9546e4677c786bbc69,rc1e92b3aeffe2c000a2a;e5276:T12:appElim:x0caf5b45b395fbd0200b,x89e69438b08397b3b26c,i76,i77;e5277:T12:appElim:xb006f548fe947033feb3,x4d666b839df4228f54d6,i71,i78",
  "e5278:T12:appElim:xa7c6077368bfe7e62c76,x34dba01e61e8a9ddf283,i66,i79;e5279:T12:appElim:xa7c6077368bfe7e62c76,x34dba01e61e8a9ddf283,i66,rc1e92b3aeffe2c000a2a;e5280:T12:idForm:x9dcfb49953f0cbf1e6dd,e2887,i80,i81;e5281:T11:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i62,i82;e5282:T10:piForm:x9dcfb49953f0cbf1e6dd,x23e09003749289e9f868,r38dd6b1b76e4eaa10164,i83;e5283:T9:piForm:x9dcfb49953f0cbf1e6dd,x833055146ebc3616f75b,i61,i84;e5288:S9:betaPi:xd809ecba20934473962b,x47cb3d06c5a352c9771a;e5290:S9:congAppFun:i86,x0e30f2ce22ac293e50b5;e5292:S9:congPiDom:i87,xd922c2df4451da166257;e5300:S9:betaPi:x9c611ec0ec08d7477240,x0e30f2ce22ac293e50b5",
  "e5301:S9:congPiDom:i89,xd922c2df4451da166257;e5313:S12:betaPi:x2bfc9664a4ba1b2a16f3,x2f252033ccef6a6a834a;e5314:S12:congAppFun:i91,xf6020bec2f79974210d6"
] [
]

private def e5317 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5f08753c1089b4b622c4 e5314

private def e5325 : S 12 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8355f01bfda2f127d5df) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f6020bec2f79974210d6)

private def e5328 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5f08753c1089b4b622c4 e5325

private def e5345 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_e2c22d657c2c7f73410f
    ⟨#[
      (e5292),
      (e5301),
      (e5317),
      (e5328)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_31bfe4563ac329da223f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1a87df6a7935d37c8c72),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f64dfaade917e4144bc9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5f0e1ae601477772d4e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_588afb5dc6b946216aa7)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5346:T9:convert:x31bfe4563ac329da223f,x12f905a83669d167121c,e5244,e5283,e5345;e5347:T9:reflIntro:x2fe352697cee79e049c1,e5249;e5348:T9:appElim:x965fa5e7f34174f21daf,x2ad3d6a3ae1a88c613e1,i0,i1;e5349:T9:appElim:x91a3417e737975260050,x7acbea17057f912a2e1f,e2833,e5185;e5350:T9:appElim:x43cd7be8392b3b43057e,xa3a1435e63015ae7f5e3,i2,i3;e5352:T9:appElim:x91a3417e737975260050,x6bee6232e445da9d488f,r07c41680d17703d7171f,e5185;e5353:T9:appElim:x461be56eee80a1033f9e,x01117dd69395b026a3ae,i4,i5;e5356:S9:betaPi:xff7f49280c21442dc691,x47cb3d06c5a352c9771a;e5358:S9:congIdLeft:x2fe352697cee79e049c1,i7,xa71fc09fd03210e94123"
] [
]

private def e5370 : decoder.Code 9 :=
.delta (`CumulativeTower.AllEvidence.lower)

private def e5371 : S 9 :=
.root (e5370)

private def e5373 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_704ff295b9be10101995 e5371

private def e5376 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_32efab38938c2a2255f6 e5373

private def e5380 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5376

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5388:S9:betaPi:x7ee944fc1ac0fe2b701d,x62e2c1e2e15bb0cda87a;e5389:S9:congAppFun:i0,xbb05cfdcba93e50df46b"
] [
]

private def e5392 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_32efab38938c2a2255f6 e5389

private def e5396 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5392

private def e5404 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4126c369f6012a898de6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bb05cfdcba93e50df46b)

private def e5407 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_32efab38938c2a2255f6 e5404

private def e5411 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5407

private def e5419 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c8cd2b96f5e50f40775) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_969f5c4050c59417fa55)

private def e5421 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9b4d5783939cbdcf943e e5419

private def e5425 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5421

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5433:S9:betaPi:xfdb8ace2b2cf0f6c92cf,x38f6d713e98910bb6fa6;e5434:S9:congAppFun:i0,x46822c41966942c14476"
] [
]

private def e5438 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5434


private def e5448 : decoder.Code 9 :=
.inherited (.declared (.inl (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pair
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.fst
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.snd
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0)))))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pi
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 10))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                             (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2))
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 3)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 14))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                     `CumulativeTower.Vec.eliminate)
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 11))
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
                         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)
                           (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 2)))))))
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const
                   `CumulativeTower.Nat.zero)))
             (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
               (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                 (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
                           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 15))
                         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
                       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))))))
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2))
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8]⟩)))

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5449:S9:root:e5448;e5450:S9:congAppFun:i0,x46822c41966942c14476"
] [
]

private def e5454 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5450


private def e5461 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e8040060353797b58da e3209

private def e5465 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5461


private def e5473 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e8040060353797b58da e3225

private def e5477 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5473


private def e5485 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e8040060353797b58da e3239

private def e5489 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5485

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5496:S9:betaPi:x8e97b24d23d0cb38a5d9,xe144e587203f104c28a8;e5497:S9:congAppFun:i0,x46822c41966942c14476"
] [
]

private def e5501 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5497

private def e5513 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eec65f4c9e46b0e3d66e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46822c41966942c14476)

private def e5517 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_082cd1037bf237fba72e e5513

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5524:S9:betaSigmaFst:xa97388c54c77a8f2aaf2,x8f46704837e79054f88f;e5525:S9:congAppArg:xb18cdd29e7c1bfd5a735,i0;e5526:S9:congAppFun:i1,x47cb3d06c5a352c9771a;e5527:S9:congIdLeft:x2fe352697cee79e049c1,i2,xa71fc09fd03210e94123"
] [
]

private def e5545 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f7e6f93778f0508e22a e3741


private def e5554 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f7e6f93778f0508e22a e3755


private def e5563 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f7e6f93778f0508e22a e3768


private def e5572 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f7e6f93778f0508e22a e3780


private def e5581 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f7e6f93778f0508e22a e3791

private def e5588 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_284165a1d561d43df78c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ac9a8299506bb35a9268)

private def e5590 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_379a4fe0461c65475796 e5588


private def e5605 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_07cfa6b3df603a3d60c9 e5373

private def e5608 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a90446ec2e87e561a9b e5605


private def e5617 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_07cfa6b3df603a3d60c9 e5389

private def e5620 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a90446ec2e87e561a9b e5617


private def e5629 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_07cfa6b3df603a3d60c9 e5404

private def e5632 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a90446ec2e87e561a9b e5629

private def e5639 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c8cd2b96f5e50f40775) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_392da6367ef5b8ce2820)

private def e5641 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1503f0a22ab7452e9894 e5639

private def e5644 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a90446ec2e87e561a9b e5641

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5652:S9:betaPi:x6a7aebe9453ca836e683,x6ec5fb851516271acc72;e5653:S9:congAppFun:i0,x3979198e3a749251a51e"
] [
]

private def e5656 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a90446ec2e87e561a9b e5653


private def e5674 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5376


private def e5684 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5392


private def e5694 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5407


private def e5704 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5421


private def e5714 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5434


private def e5727 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5450


private def e5735 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5461


private def e5745 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5473


private def e5755 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5485


private def e5765 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5497


private def e5779 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_51345267d7f79175d26a e5513

private def e5785 : S 9 :=
.betaSigmaSnd (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a97388c54c77a8f2aaf2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f46704837e79054f88f)

private def e5788 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a90446ec2e87e561a9b e5785


private def e5812 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3824


private def e5820 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3834


private def e5828 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3844


private def e5836 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3854


private def e5844 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3864

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5851:S9:betaPi:x58dbe1e6fbe4d35289c4,xd232ac145fbe3a5491b3;e5852:S9:congIdLeft:x2fe352697cee79e049c1,i0,xa71fc09fd03210e94123"
] [
]

private def e5863 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3886


private def e5869 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3894


private def e5877 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3903


private def e5885 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3912


private def e5893 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ed4e253f67f0357034e8 e3921

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e5902:S9:betaPi:xec064c5a5afeadcfde2d,xd232ac145fbe3a5491b3;e5903:S9:congIdLeft:x2fe352697cee79e049c1,i0,xa71fc09fd03210e94123;e5915:S9:betaPi:xff7f49280c21442dc691,xacbd62657884c9a6f7ef;e5916:S9:congIdRight:x2fe352697cee79e049c1,x2be3dd17d7f26442f298,i2"
] [
]

private def e5928 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bf3b3e6921e1a706c1eb e3305


private def e5937 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bf3b3e6921e1a706c1eb e3320


private def e5946 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bf3b3e6921e1a706c1eb e3333


private def e5955 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bf3b3e6921e1a706c1eb e3345


private def e5964 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bf3b3e6921e1a706c1eb e3356

private def e5971 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7476078b94842f347d61) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3979198e3a749251a51e)

private def e5973 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_65c30f36cf7afdf2663d e5971


private def e5993 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3592


private def e6001 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3603


private def e6009 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3613


private def e6017 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3623


private def e6025 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3633

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e6032:S9:betaPi:x895d3c5c49bdc6689932,x46822c41966942c14476;e6033:S9:congIdRight:x2fe352697cee79e049c1,x2be3dd17d7f26442f298,i0"
] [
]

private def e6044 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3655


private def e6050 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3666


private def e6058 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3678


private def e6066 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3689


private def e6074 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b661e1b2eb5dec6c01d6 e3699

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e6083:S9:betaPi:xa68a2a8b7bb33d675319,x46822c41966942c14476;e6084:S9:congIdRight:x2fe352697cee79e049c1,x2be3dd17d7f26442f298,i0"
] [
]

private def e6097 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_61f7685a2009d9e1937f
    ⟨#[
      (e5358),
      (e5380),
      (e5396),
      (e5411),
      (e5425),
      (e5438),
      (e5454),
      (e5465),
      (e5477),
      (e5489),
      (e5501),
      (e5517),
      (e5527),
      (e5545),
      (e5554),
      (e5563),
      (e5572),
      (e5581),
      (e5590),
      (e5608),
      (e5620),
      (e5632),
      (e5644),
      (e5656),
      (e5674),
      (e5684),
      (e5694),
      (e5704),
      (e5714),
      (e5727),
      (e5735),
      (e5745),
      (e5755),
      (e5765),
      (e5779),
      (e5788),
      (e5812),
      (e5820),
      (e5828),
      (e5836),
      (e5844),
      (e5852),
      (e5863),
      (e5869),
      (e5877),
      (e5885),
      (e5893),
      (e5903),
      (e5916),
      (e5928),
      (e5937),
      (e5946),
      (e5955),
      (e5964),
      (e5973),
      (e5993),
      (e6001),
      (e6009),
      (e6017),
      (e6025),
      (e6033),
      (e6044),
      (e6050),
      (e6058),
      (e6066),
      (e6074),
      (e6084)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_40bd47d032ac48565488),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e6c830f8c6c24ea3ce5a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2fc2415e20f522bbfb24),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_53d4d6b82cecfbed67a1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32c02446a7e5b9548527),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_70beec9da33638d0e0a3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a4abd31d4661e4d64951),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6b2923fcc7aee3bada5d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4b59553e906d6df8dc4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd5d8fe58e880af4edce),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f599fe4da04d6cfa60b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8cd738c1faf0a97d2620),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b9a2401bbb0239c71eb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4bc9aea04d3751ef8369),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_779f4f988f21549771e4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_57cb661c6d7e67d7dc65),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d23d8585fa3418e0e82c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_05abb9c3444c05206adb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_30c883df9ceb45eb85ca),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_84f4942897dfda2ce2be),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf6d6b0b84e7af639c6b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2d0609e75ede930f501e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_367c39a53492663048dd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b3e23b4ded679ff613ef),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23cdc2118e9a62136569),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8b08f1393c30352c10f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b773fca1790e3ce891a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_01fdf482f6fed4b4e4ca),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb609461875bb036ae66),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9d2d5d86cf10e26a43be),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e03b98937769ef88a37),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_28d0e9a502ba7a2f0d6a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb0839260a41dfb180dc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08c9537f5ef92a03c157),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc4cb4332155f2926be2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a05e9ff92957a9cea51c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b9cd622a2075d43f606),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bba98d584dd704e80177),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c4fef90ad768ef0be00),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b33e11b880c51bb8fd52),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c9b05689f453d1fd731),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9edc58007f9e9b8dc0c2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_208adb080506182b79e0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_577c7bf1c8e0e9a3cea3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cd55c68e6fa2ba390508),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dbbb0b49d9df19ac0e25),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e15235f5dba40e8121b3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4cf44244417b49bcffde),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_de1ec7204564da5a8fe4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1246c7760865df30dfc5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_58a0e553f02d23bb0db0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_db8b6f0d9318517b52d7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7c2962bc77651cbad310),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_003e1fbc6b6de7d429e0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78f6a243345804627058),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f322f831ebc00804d5a2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f700c4d444779e92c2cf),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e62f47e60a393abd8fe0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be7a8869fe803f475461),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bbee40c1c00af7c422c9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9577e279019878fea8d8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_40f376353bc7c0a24147),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3524575f891ac05db046),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_25222179c5628bb51720),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c5b69c2231a12bf63d64),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78b2ca2c29f2e4da6171),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_36f521c7fdf113ef59c4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7347b9e9a771f951d887)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e6098:T9:convert:x40bd47d032ac48565488,x9dcfb49953f0cbf1e6dd,e5353,e5167,e6097;e6099:T8:lamIntro:x3113b23543c4066f3ea8,e5168,i0;e6100:T7:lamIntro:xe739772b6969f56d5a19,e5169,i1;e6101:T6:lamIntro:x512bcf58ddc7c9e66ce6,e5170,i2;e6102:T5:lamIntro:xe39390df5491d175ad39,e5171,i3;e6103:T4:lamIntro:x62ce3f6e3cb9391001b3,e5172,i4;e6106:T5:appElim:x02c898a5fa9dca7e390e,x3bb382d71a95efa9d15f,e4332,r088a7fed4563d6a06e7a;e6107:T5:appElim:x5331ca9ad2f18da19b3f,xc37c1558480d4f5b13d8,i6,r088a7fed4563d6a06e7a;e6108:T5:appElim:xbac685e13a2fd02b0bc2,x45cc30860220f5c4ca80,i7,r088a7fed4563d6a06e7a;e6109:T5:appElim:x8337ad982447bb9b9de5,xf4571ec60826300f8ca3,e3968,i8",
  "e6110:T5:appElim:xbac685e13a2fd02b0bc2,xf4571ec60826300f8ca3,e3958,r088a7fed4563d6a06e7a;e6111:T5:idForm:x9dcfb49953f0cbf1e6dd,rab222404a1b298e073e0,i9,i10;e6112:T4:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,e610,i11;e6113:T4:cumul:x897db4146fa986a8835c,i12"
] [
]

def forwardMotiveSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e1046 }

def forwardNilSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e1398 }

def forwardConsSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e3953 }

def forwardFamilySubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e3972 }

def backwardMotiveSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e4324 }

def backwardNilSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e4524 }

def backwardConsSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e6103 }

def backwardFamilySubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 4 :=
{ context := e26, term := e6113 }


end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAllResultComparison.Named.Assembly.Evidence

end
