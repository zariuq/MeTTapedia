module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorAllCommonRecursorProfile
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts

/-! Generated finite evidence; independently replayed by the checking companion. -/


public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAllCommonRecursorProfile.Projection.Evidence
open Presentation Declaration
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head decoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head decoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "-;-;-;e403:T3:piForm:x08ae2de3ec478e9612f9,x23e09003749289e9f868,rbe261adb759aa3486f8c,i2;e404:T2:piForm:x2006796238039c1078f5,x0d57e3d72177d769f8da,r2a0decba183f967a7699,i3;e405:T1:piForm:xfd68df30b6526d2aba98,xd49b64c606e9a898c42f,r2ec113d8b40f7f163a79,i4;e644:T7:convert:xc0aaf31bbcc06bb12148,xfa34719ab4861ce3b645,r90f4092944132d540b65,r4f91c106a310d3dffbc1,ra350b337c079f81996d6;-;-;e680:T7:piForm:x9dcfb49953f0cbf1e6dd,x9dcfb49953f0cbf1e6dd,i8,rac6edf2f011575ef77cc",
  "e681:T7:cumul:x23e09003749289e9f868,i9;-;e684:T5:appElim:xdf0f30f1ec3dce3eb86a,xd9b222a9ccd79e463a7a,r6b2965139ed23ce2e3db,i11;e909:T9:convert:xe154fbed77bbef3e0f01,xfa34719ab4861ce3b645,rfb60defb6850959f3c3b,r569bb0b655c028c0fa14,r46df6be12744645d6780;-;e931:T9:appElim:x9e056103386ad05d9d9f,x942e3b1b8ce4b70c0845,i14,r07c41680d17703d7171f;-;e1148:T11:convert:x3bab1b502735210f7920,xfa34719ab4861ce3b645,rcf4324c475a7d556d45d,r5d3ee164d0fd58f61332,rfd386f964cf7ba0adbf9;-;-",
  "-;-;-;-;-;-"
] [
  e369 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ae4e86ba3e26a609c8e8 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ef6e0e4f36d08ea7d9c5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ce5473ba2d9a755014a2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_58fe618fc0a2e1e6f45e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa34719ab4861ce3b645) (replay_f2e3de18fedd0b401227) (replay_94a3b7ece31e420af80f) (replay_cc9da22d864375cad44c) (replay_74ee98dff50bb31e1ba0),
  e390 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b35f427e4a9d98e9180b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38dcfc071d8c128428ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_305ed71e288652e70783) (e369) (replay_9d3083e4a70dd8f83471) (replay_f89a0d3fd4af1bf7786d),
  e402 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a27060780ae3276936d3) (e390) (replay_f89a0d3fd4af1bf7786d) (replay_ab222404a1b298e073e0),
  e672 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_60ec318a62e44b6c9d5f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_355dea50cdf532962853) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7055a000b335b678e2ab) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a29128a05eed32aa34c6) (e644) (replay_ffab124b380a29bf4936) (replay_fda089b4762d15cade6c),
  e674 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e16481ee968b916985a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463cd5d893fe98804d67) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b54ab3d080b4805429a) (e672) (replay_e197ee63c3c9ea3d9b51),
  e683 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (replay_3b2208d0e18866e8bf53) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (replay_40a4e5b94fc0e4e4dda6) (e681),
  e930 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_457e7c1aa2679ed701ee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b4e97c573d939f7572) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d1c89b3700d87ae188dc) (e909) (replay_8f68fd41cbd38b75604c) (replay_a67f9ccff306d3d2dcf4),
  e938 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_41dd040c100b76251cb9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e931) (replay_07c41680d17703d7171f) (replay_38dd6b1b76e4eaa10164),
  e1169 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eb92b847aba15e06319) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7c34b2caceb9e7e9be7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6806caf1582d938d9203) (e1148) (replay_c93a4b141e1ddc8ceb10) (replay_2d2f517e46c62eb7c3ad),
  e1171 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1c424901913a758a932) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f7880e8737675c0efb8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3aae42e08117325f8f16) (e1169) (replay_7fbeba8818273106d8c8),
  e1180 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a91180446b806f62c3ef 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (replay_8dd06e568960d2567ea5) (e1171) (replay_96656f23ea73a7756060),
  e1182 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66455137451fba038b86) (replay_3e07c8af8123696e3523) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23e09003749289e9f868) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0f123abfc5045ff007f) (e938) (e1180),
  e1184 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_beabd34e09ddd5a95e6a) (replay_811c48c79398f6d0dc39) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bfe7411e0715fdc3608) (replay_e197ee63c3c9ea3d9b51) (e1182),
  e1187 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_53047c3473acacee0b84) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (e931) (replay_07c41680d17703d7171f) (replay_38dd6b1b76e4eaa10164),
  e1189 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0d57e3d72177d769f8da) (replay_0432db7c6e4e1e541d38) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23e09003749289e9f868) (replay_3e07c8af8123696e3523) (e1187),
  e1191 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4e574fe3584e51e8790c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50ae59d23a87ac08811b) (replay_f5a306917e0471b25969) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a1c6e27e481b4f8195f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d49b64c606e9a898c42f) (e1184) (e1189)
]

private def e1265 : decoder.Code 5 :=
.declared (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 7)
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩)

private def e1266 : S 5 :=
.root (e1265)

private def e1269 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cc73f94f4b34d929c882 e1266

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1270:C5:single:e1269;e1275:C5:trans:i0,r4830937313ea4cf488f5;e1276:C5:trans:ra0e3e5a9da78a13634a2,i1;e1278:C5:trans:i2,r8a0684e8483dce31a8a5;e1279:C5:trans:r2b689fe7a064363172dc,i3;e1280:C5:trans:r0887753b1784b17c277c,i4"
] [
]

private def e1456 : decoder.Code 10 :=
.declared (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12)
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9]⟩)

private def e1457 : S 10 :=
.root (e1456)

private def e1465 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bd2725ccdb78bd08d6b1 e1457

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1466:C5:single:e1465;e1557:C5:trans:i0,rbe0b7ca6e707b4780d04;e1558:C5:trans:rb244771512ccf5ef79b3,i1;e1560:C5:trans:i2,rb01ac36f4451757febf8;e1561:C5:trans:r32625c81949d69b0e669,i3;e1562:C5:trans:r66aeed55f83a1e24781e,i4;e1563:C5:trans:rdab4c229c38703985ba9,i5;e1564:C5:trans:r8a0684e8483dce31a8a5,i6;e1565:C5:trans:rbfc6b96f31091c0dd37e,i7;e1566:C5:trans:rbfc6b96f31091c0dd37e,i8",
  "e1630:C5:trans:i9,r12b288506e1df0734f0f;e1631:C5:trans:e1280,i10;e1724:C5:trans:i11,redd40f8c0d5fcad305bf;e1725:T5:convert:x9f2af76a03937b47766b,xc04f58e39a6227a57229,e684,e1191,i12;-;e1748:T9:piForm:x08ae2de3ec478e9612f9,xc4be6c23d1c5d52d32e2,r18e264ae7443180c79f8,rb7b0d4f9c05076ab70ae;e1749:T8:piForm:x2006796238039c1078f5,x0b123886a2f1ca52dc20,rb0145ff60fc18bc29654,i15;e1750:T10:cumul:xeca3dc2b6caf4867e1d4,rb7b0d4f9c05076ab70ae;-;e1753:T8:appElim:x974c57d820d6c588f1a1,xbbb562d49f45bcf2e8b9,i14,i18",
  "e1920:T8:convert:x3811d59455ab4b6a664f,xfa34719ab4861ce3b645,i19,r5806ddefcb3b226e7f0d,r872e34ffda820ac88b01;-;-;e2125:T10:convert:x5284155d7283304dd04e,xfa34719ab4861ce3b645,r030ad53cab78c2f5ce25,r269ab6e96ec062014711,rdacb894d07a14d5d404b;-;-;-;-;e2145:T7:piForm:x08ae2de3ec478e9612f9,x66455137451fba038b86,rd46b9e98b3e6a82d2405,i27;e2146:T6:piForm:x08ae2de3ec478e9612f9,x1bfe7411e0715fdc3608,rfb92de9ad2d284eba393,i28",
  "e2147:T5:piForm:x2006796238039c1078f5,xbeabd34e09ddd5a95e6a,rc51a69238051ce6df937,i29;-;e2183:T6:lamIntro:xbeabd34e09ddd5a95e6a,i29,i31;-;-;e2188:T5:appElim:x5a1115c8a32d6f4379a5,xf4571ec60826300f8ca3,i34,r088a7fed4563d6a06e7a;-;-;-;-",
  "-;-;e2305:T0:convert:xe1b4b4f7b84d35a69707,x83f28e98241a6dba6c95,i37,i41,r705202fc4598074b81ca;e2343:C4:trans:rca60108fe6e223d68618,rca60108fe6e223d68618;e2344:C4:trans:r22fcd52f36d27eb68401,i43;e2351:C4:trans:i44,r412ad41ccb6b083dfc2a;e2353:C4:trans:r0165efb3efecf6f9b5cc,re28d47ca058d4a30f082;e2385:C4:trans:r3b9114e3e22667e336ee,r61b63880132a7d929884;e2400:C4:trans:i47,r777728b99bb48d5639d4;e2401:C4:trans:r8624ae8f1896ec0b7635,r8624ae8f1896ec0b7635",
  "e2402:C4:trans:i49,r8624ae8f1896ec0b7635;e2403:C4:trans:i50,r8624ae8f1896ec0b7635;e2404:C4:trans:i51,r8624ae8f1896ec0b7635;e2405:C4:trans:i48,i52;e2418:C4:trans:i53,r16529f17a5de5d3877bf;e2419:C4:trans:ra3b60ba0f451de1c571d,i54;e2420:C4:trans:i46,i55;e2421:C4:trans:re28d47ca058d4a30f082,i56;e2422:C4:trans:re28d47ca058d4a30f082,i57;e2424:C4:trans:r7a65cf82fe56d9c57a0a,r6e788303dab2203fc3cc",
  "e2447:C4:trans:i59,r5b44aa3019758da7b6a5;e2448:C4:trans:r6e788303dab2203fc3cc,i60;e2449:C4:trans:i58,i61;e2450:C4:trans:i45,i62;e2451:S4:head:x182c33fe793f56022840,x182c33fe793f56022840;e2452:S4:congPiDom:i64,xc4927d7ed31f637c42bd;e2453:C4:single:i65;e2454:C4:trans:rf4d774c5fbc1c3c8e18a,rf4d774c5fbc1c3c8e18a;e2455:C4:trans:i67,rf4d774c5fbc1c3c8e18a;e2456:S8:head:x182c33fe793f56022840,x182c33fe793f56022840",
  "e2457:S8:congPiDom:i69,x23593caaab521d12b976"
] [
  e1747 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_137a942b1dc8259c04cb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ebe6539c4b4eb6ba35d4) (replay_6bde1c8708a73cc59d36) (replay_534aece673191f529e08),
  e1752 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e1749) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e1748) (e1750),
  e1931 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2bee62be30b000b35585) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_88f3e18569e9aec00e82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_463cd5d893fe98804d67) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be389dbc5eda1c6d5196) (e1920) (replay_44f53bd0f56deec4a2f1) (replay_4274047860a68880aa02),
  e1933 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d605eaa8fe553c607b85) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7bd2623d7ade2c187ee) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b6a95e83b1cd167429c) (e1931) (replay_534aece673191f529e08),
  e2136 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dc66c4550ea05fa8a82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a165307c13c5e80f57a2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_307e4da5e86f9f55da07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0f453802f734e64d2ba4) (e2125) (replay_71189f869dd37629b9df) (replay_3031b8e5abe007233bf8),
  e2138 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c3236b8af09bfef25606) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4973f6eacdd028898bc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fce151a8c88fcceb10d2) (e2136) (replay_8dd06e568960d2567ea5),
  e2143 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a91180446b806f62c3ef 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b8578195b133fac70a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (replay_07c41680d17703d7171f) (e2138) (replay_7c17c9803ae92cfc6233),
  e2144 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_966b5ef0fda36d625109 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23e09003749289e9f868) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0f123abfc5045ff007f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e1933) (replay_6377a49faab46f0b3589) (e2143),
  e2182 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bfe7411e0715fdc3608) (e2145) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66455137451fba038b86) (e2144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f0f123abfc5045ff007f) (e2143) (replay_3576616afa384b522fba),
  e2185 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_43f60a4b386d316184b1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e28b8cd3edb21ddf07be) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c78ddb585b6e3fe140e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e96b57042c0d5ac2631d) (e1725) (replay_d98992c096b08e859a8b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a1c6e27e481b4f8195f) (e2147) (e2183),
  e2187 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5331ca9ad2f18da19b3f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77159c477520381e6977) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b49da9474e79700b6957) (e2185) (replay_088a7fed4563d6a06e7a),
  e2191 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d49b64c606e9a898c42f) (e404) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0d57e3d72177d769f8da) (e403) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23e09003749289e9f868) (e402) (e2188),
  e2193 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a01eeb0864f95e605a1b 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83f28e98241a6dba6c95) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7390df4c139c4a2ad89) (replay_7a268c731e7a9afff236) (e405) (e2191),
  e2206 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b35f427e4a9d98e9180b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38dcfc071d8c128428ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_305ed71e288652e70783) (e369) (replay_342a3e5c9d201e37271a) (replay_f89a0d3fd4af1bf7786d),
  e2208 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a27060780ae3276936d3) (e2206) (replay_f89a0d3fd4af1bf7786d) (replay_ab222404a1b298e073e0),
  e2210 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0d57e3d72177d769f8da) (replay_2a0decba183f967a7699) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23e09003749289e9f868) (replay_be261adb759aa3486f8c) (e2208),
  e2212 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7390df4c139c4a2ad89) (replay_7a268c731e7a9afff236) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd68df30b6526d2aba98) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d49b64c606e9a898c42f) (replay_2ec113d8b40f7f163a79) (e2210)
]

private def e2460 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e2457

private def e2463 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f131332e9602635aa429 e2460

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2464:C4:single:e2463;e2465:S9:head:x182c33fe793f56022840,x182c33fe793f56022840;e2466:S8:congPiCod:xe8d9cb5ddbad2ec36aaf,i1"
] [
]

private def e2469 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e2466

private def e2471 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f131332e9602635aa429 e2469

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2472:C4:single:e2471;e2473:C4:trans:e2464,i0;e2474:C4:trans:e2455,i1;e2475:C4:trans:rf4d774c5fbc1c3c8e18a,i2;e2476:C4:trans:rf4d774c5fbc1c3c8e18a,i3"
] [
]

private def e2478 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_72cd11a01ff044a474c9 e2456

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2479:S5:congPiCod:x76cbbd042a63e503c23a,e2478;e2480:S4:congPiCod:xb85ac78fceba4809d7ed,i0;e2481:C4:single:i1;e2482:C4:trans:e2455,i2;e2483:C4:trans:rf4d774c5fbc1c3c8e18a,i3;e2484:C4:trans:e2476,i4;e2485:C4:trans:e2453,i5;e2486:C4:trans:e2455,e2454;e2487:C4:trans:rf4d774c5fbc1c3c8e18a,i7;e2488:C4:trans:rf4d774c5fbc1c3c8e18a,i8",
  "e2489:C4:trans:e2455,rf4d774c5fbc1c3c8e18a;e2490:C4:trans:rf4d774c5fbc1c3c8e18a,i10;e2491:C4:trans:i9,i11;e2492:C4:trans:rf4d774c5fbc1c3c8e18a,i12;e2493:C4:symm:i13;e2494:C4:trans:i6,i14;e2495:C4:trans:e2450,i15;-;-;-",
  "e2508:T4:lamIntro:xfafdfa0063130741b0e7,rca42dd954d17dc8bcc9a,i19;-;-;e2513:T3:piForm:x08ae2de3ec478e9612f9,x897db4146fa986a8835c,rbe261adb759aa3486f8c,i22;e2514:T2:piForm:x2006796238039c1078f5,x8ff6182553f1ec326b3b,r2a0decba183f967a7699,i23;e2515:T1:piForm:xfd68df30b6526d2aba98,x51eec7f52bc4a38ae682,r2ec113d8b40f7f163a79,i24;e2554:C7:trans:r3b99f7bed1c0f6f7b413,r3b99f7bed1c0f6f7b413;e2555:C7:trans:r14cccbd52fde40349f1e,i26;e2562:C7:trans:i27,rb2aa3a7671ed45a37066;e2564:C7:trans:rc1a9e997e55ba00f9cb7,r05e9a3e6048cffcd49ca",
  "e2596:C7:trans:r8df455f94ca42b2cd447,re3f696a43616d6542540;e2611:C7:trans:i30,ra42a42dddcc11030523b;e2612:C7:trans:rb0b5e70f4c3c548a5304,rb0b5e70f4c3c548a5304;e2613:C7:trans:i32,rb0b5e70f4c3c548a5304;e2614:C7:trans:i33,rb0b5e70f4c3c548a5304;e2615:C7:trans:i34,rb0b5e70f4c3c548a5304;e2616:C7:trans:i31,i35;e2629:C7:trans:i36,re5d66ab7f12349712d6a;e2630:C7:trans:rafa165c5d4e2317f1151,i37;e2631:C7:trans:i29,i38",
  "e2632:C7:trans:r05e9a3e6048cffcd49ca,i39;e2633:C7:trans:r05e9a3e6048cffcd49ca,i40;e2635:C7:trans:rdfdab3486e22e4e9f326,r802339c4a77ba7f6b8b5;e2658:C7:trans:i42,r9c83f75934ef70c96f23;e2659:C7:trans:r802339c4a77ba7f6b8b5,i43;e2660:C7:trans:i41,i44;e2661:C7:trans:i28,i45;e2662:S7:head:x182c33fe793f56022840,x182c33fe793f56022840;e2663:S7:congPiDom:i47,xe43db659e3238c828d2a;e2664:C7:single:i48",
  "e2665:C7:trans:r9ab9d18a394622a6d49c,r9ab9d18a394622a6d49c;e2666:C7:trans:i50,r9ab9d18a394622a6d49c;e2667:S11:head:x182c33fe793f56022840,x182c33fe793f56022840;e2668:S11:congPiDom:i52,xb02738bed1f938162bff"
] [
  e2497 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ae4e86ba3e26a609c8e8 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b85ac78fceba4809d7ed) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4927d7ed31f637c42bd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_401061806bcf8f317749) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_404b5de2e790e15a378c) (replay_96641d66eb368f59f29a) (replay_b41d017dd3808b1d0a20) (e2495) (replay_74ee98dff50bb31e1ba0),
  e2504 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a73411227240aec8ed52 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (replay_534aece673191f529e08) (replay_07c41680d17703d7171f),
  e2507 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (replay_3d0880162e3671a4b59b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (replay_9673219d6998fe9a6a18) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (replay_4c4f4414acb960b7a430) (e2504),
  e2510 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7626e99262c9e21ec07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a08b915b3440d750f218) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_637e2208361746e72f13) (e2497) (e2508) (replay_f89a0d3fd4af1bf7786d),
  e2512 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_cbd16c449718d7a707d4 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c070633b7877d5417c64) (e2510) (replay_f89a0d3fd4af1bf7786d) (replay_ab222404a1b298e073e0)
]

private def e2674 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a33d3999bc27d6ad7f6b e2668

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2675:C7:single:e2674;e2676:S12:head:x182c33fe793f56022840,x182c33fe793f56022840;e2677:S11:congPiCod:xdf96c216643bb607dff9,i1"
] [
]

private def e2682 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a33d3999bc27d6ad7f6b e2677

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2683:C7:single:e2682;e2684:C7:trans:e2675,i0;e2685:C7:trans:e2666,i1;e2686:C7:trans:r9ab9d18a394622a6d49c,i2;e2687:C7:trans:r9ab9d18a394622a6d49c,i3"
] [
]

private def e2691 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9ce77d5ac6c126370add e2667

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2692:C7:single:e2691;e2693:C7:trans:e2666,i0;e2694:C7:trans:r9ab9d18a394622a6d49c,i1;e2695:C7:trans:e2687,i2;e2696:C7:trans:e2664,i3;e2697:C7:trans:e2666,e2665;e2698:C7:trans:r9ab9d18a394622a6d49c,i5;e2699:C7:trans:r9ab9d18a394622a6d49c,i6;e2700:C7:trans:e2666,r9ab9d18a394622a6d49c;e2701:C7:trans:r9ab9d18a394622a6d49c,i8",
  "e2702:C7:trans:i7,i9;e2703:C7:trans:r9ab9d18a394622a6d49c,i10;e2704:C7:symm:i11;e2705:C7:trans:i4,i12;e2706:C7:trans:e2661,i13;e2707:T7:convert:x8b4750ea4865a31225d0,x404b5de2e790e15a378c,r0c98ca10692a8e74c78f,r65e0c8e88a962c4e90ce,i14;-;-;e2722:T7:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i17,rac6edf2f011575ef77cc;e2723:T7:cumul:x897db4146fa986a8835c,i18",
  "-;e2726:T5:appElim:xdf0f30f1ec3dce3eb86a,xd9b222a9ccd79e463a7a,r6b2965139ed23ce2e3db,i20;e2760:C9:trans:r84b74d269795e684261a,r84b74d269795e684261a;e2761:C9:trans:r3dcaa86edfae438ca9bc,i22;e2768:C9:trans:i23,r27b532003e453a9d684f;e2770:C9:trans:r8957f970f71be6da7c27,r786bd379cbaa7ded4b1e;e2802:C9:trans:rbe6161fedb8057b37a20,rfa54c921a2e1c7de3179;e2816:C9:trans:i26,r8d521c0487b569c98dea;e2817:C9:trans:r687507273d8c682192f9,r687507273d8c682192f9;e2818:C9:trans:i28,r687507273d8c682192f9",
  "e2819:C9:trans:i29,r687507273d8c682192f9;e2820:C9:trans:i30,r687507273d8c682192f9;e2821:C9:trans:i27,i31;e2834:C9:trans:i32,rcc60bec2bf616356f0cf;e2835:C9:trans:racb9325c2083574f6bee,i33;e2836:C9:trans:i25,i34;e2837:C9:trans:r786bd379cbaa7ded4b1e,i35;e2838:C9:trans:r786bd379cbaa7ded4b1e,i36;e2840:C9:trans:ra786a0c3073074f4802a,rb7708d30c6d4c4cda7a9;e2863:C9:trans:i38,rb9181b891b8253fe6ce1",
  "e2864:C9:trans:rb7708d30c6d4c4cda7a9,i39;e2865:C9:trans:i37,i40;e2866:C9:trans:i24,i41;e2867:S9:congPiDom:e2465,x662c3dd4cd3b98ff3a2f;e2868:C9:single:i43;e2869:C9:trans:rcf451debd08fef0d077a,rcf451debd08fef0d077a;e2870:C9:trans:i45,rcf451debd08fef0d077a;e2871:S13:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
  e2719 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3c0bc581b5c76103a008) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_25754ce3a95bf2ac1065) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0f4a08c893ea38d53fb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e43db659e3238c828d2a) (e2707) (replay_ffab124b380a29bf4936) (replay_33e2254c77bb5c3a755e),
  e2721 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e16481ee968b916985a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8d9cb5ddbad2ec36aaf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ac24a0a340e807ff46d1) (e2719) (replay_e197ee63c3c9ea3d9b51),
  e2725 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (replay_3b2208d0e18866e8bf53) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (replay_40a4e5b94fc0e4e4dda6) (e2723)
]

private def e2878 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_63d20f48f7afdf836c6a e2871

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2879:C9:single:e2878;e2880:S14:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
]

private def e2886 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e8fd493b1ebe1720c820 e2880

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2887:C9:single:e2886;e2888:C9:trans:e2879,i0;e2889:C9:trans:e2870,i1;e2890:C9:trans:rcf451debd08fef0d077a,i2;e2891:C9:trans:rcf451debd08fef0d077a,i3"
] [
]

private def e2895 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f641afabd99a7f0460e e2871

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2896:C9:single:e2895;e2897:C9:trans:e2870,i0;e2898:C9:trans:rcf451debd08fef0d077a,i1;e2899:C9:trans:e2891,i2;e2900:C9:trans:e2868,i3;e2901:C9:trans:e2870,e2869;e2902:C9:trans:rcf451debd08fef0d077a,i5;e2903:C9:trans:rcf451debd08fef0d077a,i6;e2904:C9:trans:e2870,rcf451debd08fef0d077a;e2905:C9:trans:rcf451debd08fef0d077a,i8",
  "e2906:C9:trans:i7,i9;e2907:C9:trans:rcf451debd08fef0d077a,i10;e2908:C9:symm:i11;e2909:C9:trans:i4,i12;e2910:C9:trans:e2866,i13;e2911:T9:convert:x91feb772ae723aed1602,x404b5de2e790e15a378c,r8f43a735b842cb7523bc,r719e93de639617d1a169,i14;-;-;-;e2924:T9:appElim:x9e056103386ad05d9d9f,x74f9490a4cec0739cd11,i18,r07c41680d17703d7171f",
  "-;e2954:C11:trans:r45c243bec42b79b7e1ab,r45c243bec42b79b7e1ab;e2955:C11:trans:reac1540dcf5ad6d5167f,i21;e2962:C11:trans:i22,r75bd5a977e40c3f5df67;e2964:C11:trans:r3a4d40d4ce9e8bf1e889,r98a799e5f3813e126e74;e2996:C11:trans:rb4e3a8ac0319e82d697e,rb4df30bc953cdc3c4df3;e3010:C11:trans:i25,rd7ea25231f6a375a951b;e3011:C11:trans:rd766709ca1ca376223d4,rd766709ca1ca376223d4;e3012:C11:trans:i27,rd766709ca1ca376223d4;e3013:C11:trans:i28,rd766709ca1ca376223d4",
  "e3014:C11:trans:i29,rd766709ca1ca376223d4;e3015:C11:trans:i26,i30;e3028:C11:trans:i31,r43d4700812b0fd930f55;e3029:C11:trans:rc3e3c5edef01e56dcc1c,i32;e3030:C11:trans:i24,i33;e3031:C11:trans:r98a799e5f3813e126e74,i34;e3032:C11:trans:r98a799e5f3813e126e74,i35;e3034:C11:trans:r90a20fdd78891b2cea94,rc56d8bc91436750863bf;e3057:C11:trans:i37,re53df1d2e25dd78a6aaa;e3058:C11:trans:rc56d8bc91436750863bf,i38",
  "e3059:C11:trans:i36,i39;e3060:C11:trans:i23,i40;e3061:S11:congPiDom:e2667,x96b9158510328928b39b;e3062:C11:single:i42;e3063:C11:trans:rcc681c77d3378ef56658,rcc681c77d3378ef56658;e3064:C11:trans:i44,rcc681c77d3378ef56658;e3065:S15:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
  e2918 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a73411227240aec8ed52 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (replay_8dab544be16d5febf71b) (replay_730a0c3ead453f836005),
  e2921 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (replay_13b3cc3ae79611258bfb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (replay_fe796ff5aeef66f8dc35) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (replay_0dfcd936da11ba5961d0) (e2918),
  e2923 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_20047ddd1d4fe86023f6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2031aba0209be2a5cb64) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_662c3dd4cd3b98ff3a2f) (e2911) (replay_8f68fd41cbd38b75604c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (replay_8478c25f21b5e72000e4) (e2921),
  e2926 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_cbd16c449718d7a707d4 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_41dd040c100b76251cb9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (e2924) (replay_07c41680d17703d7171f) (replay_38dd6b1b76e4eaa10164)
]

private def e3072 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5463c6bca6b2998825f1 e3065

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3073:C11:single:e3072;e3074:S16:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
]

private def e3080 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_40d974d0bb78f202a3c6 e3074

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3081:C11:single:e3080;e3082:C11:trans:e3073,i0;e3083:C11:trans:e3064,i1;e3084:C11:trans:rcc681c77d3378ef56658,i2;e3085:C11:trans:rcc681c77d3378ef56658,i3"
] [
]

private def e3089 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4516070be27ea5beef78 e3065

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3090:C11:single:e3089;e3091:C11:trans:e3064,i0;e3092:C11:trans:rcc681c77d3378ef56658,i1;e3093:C11:trans:e3085,i2;e3094:C11:trans:e3062,i3;e3095:C11:trans:e3064,e3063;e3096:C11:trans:rcc681c77d3378ef56658,i5;e3097:C11:trans:rcc681c77d3378ef56658,i6;e3098:C11:trans:e3064,rcc681c77d3378ef56658;e3099:C11:trans:rcc681c77d3378ef56658,i8",
  "e3100:C11:trans:i7,i9;e3101:C11:trans:rcc681c77d3378ef56658,i10;e3102:C11:symm:i11;e3103:C11:trans:i4,i12;e3104:C11:trans:e3060,i13;e3105:T11:convert:x79bf2d9bd7c77e1823c3,x404b5de2e790e15a378c,r481a9aa371614c927569,rc478c8a8b5798b38a1c5,i14;-;-;-;-",
  "e3120:T10:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,r8dd06e568960d2567ea5,i19;e3121:T10:piForm:x50d54f6ca4190fd6bc72,x9dcfb49953f0cbf1e6dd,i20,r96656f23ea73a7756060;-;-;e3126:T9:appElim:x53047c3473acacee0b84,x683a421a2ec88ad82286,e2924,r07c41680d17703d7171f;-;e3129:T7:piForm:x2006796238039c1078f5,x8ff6182553f1ec326b3b,r0432db7c6e4e1e541d38,i25;-;e3138:S7:congAppArg:x0fd1ab2c612ba05dfde8,ra7166dcc5716894cac92"
] [
  e3112 : T 15 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a73411227240aec8ed52 15 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (replay_2c304eb7e4ba83000148) (replay_7bbd6a1783772f9a6990),
  e3115 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (replay_8f8519791580d44d907d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (replay_39fd35ec10b3c1d27b07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (replay_1fd3900629d98a711342) (e3112),
  e3117 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bbbfb819dfb20b145875) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ddf13902f33d10b9278) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_96b9158510328928b39b) (e3105) (replay_c93a4b141e1ddc8ceb10) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (replay_141202d8fcfac7fb06cd) (e3115),
  e3119 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1c424901913a758a932) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b02738bed1f938162bff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_815ef5d05c8514ec459c) (e3117) (replay_7fbeba8818273106d8c8),
  e3123 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e739772b6969f56d5a19) (replay_3e07c8af8123696e3523) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3113b23543c4066f3ea8) (e2926) (e3121),
  e3125 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e39390df5491d175ad39) (replay_811c48c79398f6d0dc39) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_512bcf58ddc7c9e66ce6) (replay_e197ee63c3c9ea3d9b51) (e3123),
  e3128 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (replay_3e07c8af8123696e3523) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e3126) (replay_38dd6b1b76e4eaa10164),
  e3131 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4e574fe3584e51e8790c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_67fb8ebf2fd6a553e857) (replay_f5a306917e0471b25969) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62ce3f6e3cb9391001b3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51eec7f52bc4a38ae682) (e3125) (e3129)
]

private def e3140 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2de7fa9b035b4e255e9a e3138

private def e3141 : S 7 :=
.congPiDom (e3140) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2888923966a4d4f05402)

private def e3145 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9b17c88364a2e04c900c e3141

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3147:S5:congPiDom:e3145,x02650a2f1a5c4254ec3a;e3162:S5:betaPi:xaa6e286003837724b7d0,x10a09856ff4a49f9d49f;e3163:S5:congAppFun:i1,x673e4ecc26f1f0b1d4b3;e3164:S5:congPiDom:i2,x02650a2f1a5c4254ec3a;e3180:S5:betaPi:x1b8af5f6aedf76943d1c,x673e4ecc26f1f0b1d4b3;e3181:S5:congPiDom:i4,x02650a2f1a5c4254ec3a"
] [
]

private def e3192 : decoder.Code 5 :=
.declared (.inl ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 7)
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4]⟩)

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3193:S5:root:e3192;e3194:S5:congPiDom:i0,xe588931236a24b22cb84;e3195:S5:congPiDom:i1,x02650a2f1a5c4254ec3a;e3209:S11:congAppArg:x71a063c10e6e7dac9080,rf8fdfa6d753c6546dd68"
] [
]

private def e3211 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cdd44c8b4cce6bbfe196 e3209

private def e3212 : S 11 :=
.congPiDom (e3211) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_15bb065e2297b32ae942)

private def e3214 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_538d98d3a783141c3145 e3212

private def e3216 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b808939710aa4128aab5 e3214

private def e3218 : S 9 :=
.congPiDom (e3216) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5bb14551c26d604bb7ba)

private def e3224 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_99cc859a5b4fc477cbba e3218

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3239:S9:betaPi:xb25a9976144614fdfa10,x6ec5fb851516271acc72;e3240:S9:congAppFun:i0,x46822c41966942c14476;e3241:S9:congPiDom:i1,x5bb14551c26d604bb7ba"
] [
]

private def e3246 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_99cc859a5b4fc477cbba e3241

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3262:S9:betaPi:xbfc8cd772055f91c51cc,x46822c41966942c14476;e3263:S9:congPiDom:i0,x5bb14551c26d604bb7ba"
] [
]

private def e3268 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_99cc859a5b4fc477cbba e3263

private def e3284 : S 12 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77439998c1ea258aa6a7) (replay_7f179bd421058f0c5720)

private def e3286 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6e08ba02a3e98eac0c7d e3284

private def e3287 : S 12 :=
.congPiDom (e3286) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32b44b8a971d084bc791)

private def e3291 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3052631186b117517a6a e3287

private def e3292 : S 9 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_32d7363bbdbfcfe1ca44) (e3291)

private def e3297 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_99cc859a5b4fc477cbba e3292

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3312:S10:betaPi:xdf8be4d84f7b358aba0c,x29e6362be00331af1526;e3313:S10:congAppFun:i0,xfd8f671c52437c194141;e3314:S9:congPiCod:x32d7363bbdbfcfe1ca44,i1"
] [
]

private def e3319 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_99cc859a5b4fc477cbba e3314

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3338:S10:betaPi:xca548d26943b7f7a8aae,xfd8f671c52437c194141;e3339:S9:congPiCod:x32d7363bbdbfcfe1ca44,i0"
] [
]

private def e3344 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_99cc859a5b4fc477cbba e3339


private def e3357 : decoder.Code 10 :=
.declared (.inl ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 12)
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
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 9]⟩)

private def e3358 : S 10 :=
.root (e3357)

private def e3365 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1de4d387616e8d459a5a e3358

private def e3372 : S 10 :=
.congAppFun (replay_38be617160f7961c96f0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_682b315439e5d7928d4f)

private def e3379 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1de4d387616e8d459a5a e3372

private def e3387 : S 10 :=
.congAppFun (replay_79a11045a45411335904) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_682b315439e5d7928d4f)

private def e3394 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1de4d387616e8d459a5a e3387

private def e3402 : S 10 :=
.congAppFun (replay_cd5863f9d0cc42ba0adf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_682b315439e5d7928d4f)

private def e3409 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1de4d387616e8d459a5a e3402

private def e3423 : S 10 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_434c2b4d730eca9e660b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_682b315439e5d7928d4f)

private def e3430 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1de4d387616e8d459a5a e3423


private def e3458 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8843c0b0c7952f281bc4 e3214

private def e3460 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_854bbd2e9591b3621be9 e3458

private def e3474 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b25a9976144614fdfa10) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcc403caa19d1550c37)

private def e3477 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfbd3b0df1143ac672b1 e3474

private def e3479 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_854bbd2e9591b3621be9 e3477

private def e3495 : S 9 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78e57016293ecccd25c5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_46822c41966942c14476)

private def e3497 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e39639aceda0a011f6f8 e3495

private def e3499 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_854bbd2e9591b3621be9 e3497


private def e3522 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_be660c67e52c567436fe e2667

private def e3524 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b808939710aa4128aab5 e3522

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3525:S9:congPiDom:e3524,x216b01e81b09dd3c4a3a;e3527:S9:congPiDom:i0,xfd6c9ed057b7518797aa"
] [
]

private def e3530 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_435979cda34283230632 e3527

private def e3533 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cfd25c50fbe5892b76ac e3530


private def e3548 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d763a24c026fd86e50a2 e2871

private def e3550 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfed9793403326fbdc4b e3548

private def e3553 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_435979cda34283230632 e3550

private def e3555 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cfd25c50fbe5892b76ac e3553


private def e3570 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5dc1ff5555d7cf650440 e3522

private def e3571 : S 9 :=
.congPiDom (e3570) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_20256922919292dab9e2)

private def e3573 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e39639aceda0a011f6f8 e3571

private def e3575 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_854bbd2e9591b3621be9 e3573

private def e3599 : C 5 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_ab284f8f6b742779fff4
    ⟨#[
      (e3147),
      (e3164),
      (e3181),
      (e3195),
      (e3224),
      (e3246),
      (e3268),
      (e3297),
      (e3319),
      (e3344),
      (e3365),
      (e3379),
      (e3394),
      (e3409),
      (e3430),
      (e3460),
      (e3479),
      (e3499),
      (e3533),
      (e3555),
      (e3575)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d67cfcb07287039b7d1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e43d05fd9270db6f85e6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8bd98f7656b7241c834a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ef4e9f6a88f73d610bec),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d69ad532c87328c963d4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dcbbd7a36afcc221fc2d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ad888a838d2e04c10098),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d67f067b5c9237ee0c38),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62cf78336494e73250c6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e2421ff6cceaf61875f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_87634c48e75f3f484cf7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_55cd9130d63378310cf6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ecd84fa96d7db328c838),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f55e9499755ce9855999),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fbeb361cdd347dafb879),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_33ac2b9d30a2bfc3e6f1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6de73c1e7d04e9432a38),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_108e9efefede7d29761d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7f4606974fe540cad20)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3600:T5:convert:x5d67cfcb07287039b7d1,x653c0268351a89d140f5,e2726,e3131,e3599;-;e3607:T8:appElim:x974c57d820d6c588f1a1,xbbb562d49f45bcf2e8b9,e1747,i1;-;-;e3614:S8:betaPi:xae5f11a052ebd24548e7,xebb2efb119c00b5515c4"
] [
  e3606 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7c74dd6d73ced3b4686) (e1749) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0b123886a2f1ca52dc20) (e1748) (replay_b7b0d4f9c05076ab70ae),
  e3609 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d299427678534d5d57c) (replay_eefbc4c5a14843258e0d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (replay_cb03996b2dc3b9d2f1d4) (replay_bbeadd6fb074304dde2a),
  e3611 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b4f93e456b4620d589d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6aabb8dd5a1429128d77) (replay_364e906c32a1fece265a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_196d73933a2b663cb491) (replay_8478c25f21b5e72000e4) (e3609)
]

private def e3617 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cc3be089fc8af3adfa4d e3614

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3625:S8:betaPi:x23593caaab521d12b976,xc8d46f627f24dac493a4;e3626:S8:congPiDom:i0,xe3b2551c732f9e0a5e08;e3634:S12:betaPi:x53c1d43eac36ac100e78,xa36b44bb92e10ccaf8b4"
] [
]

private def e3637 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ce26bd544b5ee64d811f e3634

private def e3643 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e3637

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3650:S12:betaPi:x7fc116f81de1ab38c052,xf6020bec2f79974210d6;e3651:S12:congPiDom:i0,x73f995e3d5728ec5fa67"
] [
]

private def e3656 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e3651

private def e3664 : S 13 :=
.betaPi (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7da9e387767e5c47303) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_da372274329b48c552e1)

private def e3666 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_aefbf283d068eae9da33 e3664

private def e3671 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e3666

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3682:S13:betaPi:x1755ffb068082f657e2d,xadda655474ce61997111;e3683:S12:congPiCod:xb02738bed1f938162bff,i0"
] [
]

private def e3688 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_306d36e94c5b8cc89155 e3683

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3700:S12:betaPi:x53c1d43eac36ac100e78,x2f252033ccef6a6a834a;e3701:S12:congAppFun:i0,xf6020bec2f79974210d6"
] [
]

private def e3705 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e3701


private def e3715 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e3650

private def e3725 : S 8 :=
.congPiDom (e2456) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66c79b412540cefedf76)

private def e3734 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_007bf533829560530540 e2676


private def e3741 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_782910e8eb1b0fca5af6 e2871


private def e3750 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fe8de8df716ad6c12e0f e2676

private def e3765 : C 8 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e3617),
      (e3626),
      (e3643),
      (e3656),
      (e3671),
      (e3688),
      (e3705),
      (e3715),
      (e3725),
      (e3734),
      (e3741),
      (e3750)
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
  "e3766:T8:convert:x9bd29f86e1463753a9b8,x404b5de2e790e15a378c,e3607,e3611,e3765;-;-;-;-;e3777:T8:piForm:x182c33fe793f56022840,x9dcfb49953f0cbf1e6dd,i4,r6377a49faab46f0b3589;e3800:C10:trans:ra71959968da9f2810ccc,ra71959968da9f2810ccc;e3801:C10:trans:r3b68318621758ff2b007,i6;e3808:C10:trans:i7,r93ee2d65f1164b786699;e3810:C10:trans:rd51b8a93840e28515fcb,r64fa7d30378ce9e1c860",
  "e3840:C10:trans:rd2b07b59ff2ac67624a1,r2ccbd0a8acf33a57e275;e3853:C10:trans:i10,r188e8232d1c2f98c8249;e3854:C10:trans:r0e09bd84c2fb65b02d16,r0e09bd84c2fb65b02d16;e3855:C10:trans:i12,r0e09bd84c2fb65b02d16;e3856:C10:trans:i13,r0e09bd84c2fb65b02d16;e3857:C10:trans:i14,r0e09bd84c2fb65b02d16;e3858:C10:trans:i11,i15;e3870:C10:trans:i16,r6de0a5f2b6ea51206750;e3871:C10:trans:r478420457564b488b7bb,i17;e3872:C10:trans:i9,i18",
  "e3873:C10:trans:r64fa7d30378ce9e1c860,i19;e3874:C10:trans:r64fa7d30378ce9e1c860,i20;e3876:C10:trans:rddcb087a9214823a6531,r4f2aa86a55eb734ba868;e3898:C10:trans:i22,r14743da4db237c9360ec;e3899:C10:trans:r4f2aa86a55eb734ba868,i23;e3900:C10:trans:i21,i24;e3901:C10:trans:i8,i25;e3902:S10:head:x182c33fe793f56022840,x182c33fe793f56022840;e3903:S10:congPiDom:i27,x5d3bf7bc4937b4a8d675;e3904:C10:single:i28",
  "e3905:C10:trans:r847a0844b4a9dc6e9de0,r847a0844b4a9dc6e9de0;e3906:C10:trans:i30,r847a0844b4a9dc6e9de0"
] [
  e3769 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a73411227240aec8ed52 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (replay_c1e92b3aeffe2c000a2a) (replay_8dab544be16d5febf71b),
  e3772 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (replay_fea732b0351ba1443978) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (replay_3fd2a33de6868b69da98) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (replay_3ca4f3b8d8be70e10845) (e3769),
  e3774 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f754c0a8c2983401ae9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_955610250762c76cd28b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8d9cb5ddbad2ec36aaf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_66c79b412540cefedf76) (e3766) (replay_44f53bd0f56deec4a2f1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (replay_c3eae77756129d4ef012) (e3772),
  e3776 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d605eaa8fe553c607b85) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23593caaab521d12b976) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d66039ffdcdc7807553a) (e3774) (replay_534aece673191f529e08)
]

private def e3912 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d0fa58d55c8a0da5a81d e2880

private def e3913 : C 10 :=
.single (e3912)

private def e3917 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0e9a392ea7a73c1576a1 e3065

private def e3919 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_09d4d5b801e53c8f878c e3917

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3920:C10:single:e3919;e3921:C10:trans:e3913,i0;e3922:C10:trans:e3906,i1;e3923:C10:trans:r847a0844b4a9dc6e9de0,i2;e3924:C10:trans:r847a0844b4a9dc6e9de0,i3"
] [
]

private def e3928 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_331c1f98e789e3789696 e2880

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3929:C10:single:e3928;e3930:C10:trans:e3906,i0;e3931:C10:trans:r847a0844b4a9dc6e9de0,i1;e3932:C10:trans:e3924,i2;e3933:C10:trans:e3904,i3;e3934:C10:trans:e3906,e3905;e3935:C10:trans:r847a0844b4a9dc6e9de0,i5;e3936:C10:trans:r847a0844b4a9dc6e9de0,i6;e3937:C10:trans:e3906,r847a0844b4a9dc6e9de0;e3938:C10:trans:r847a0844b4a9dc6e9de0,i8",
  "e3939:C10:trans:i7,i9;e3940:C10:trans:r847a0844b4a9dc6e9de0,i10;e3941:C10:symm:i11;e3942:C10:trans:i4,i12;e3943:C10:trans:e3901,i13;e3944:T10:convert:xc0ad6a36182aa22d8a29,x404b5de2e790e15a378c,r0987acba82150fea5c56,rbf5cf61dc7256686b556,i14;-;-;-;-",
  "e3955:T9:sigmaForm:x5d3e7b0e50ed7249e009,x182c33fe793f56022840,r07c41680d17703d7171f,i19;e3956:T9:piForm:x50d54f6ca4190fd6bc72,x9dcfb49953f0cbf1e6dd,i20,r7c17c9803ae92cfc6233;e3957:T8:piForm:x897db4146fa986a8835c,x3113b23543c4066f3ea8,e3777,i21;e3958:T7:piForm:x08ae2de3ec478e9612f9,xe739772b6969f56d5a19,rd46b9e98b3e6a82d2405,i22;e3959:T6:piForm:x08ae2de3ec478e9612f9,x512bcf58ddc7c9e66ce6,rfb92de9ad2d284eba393,i23;e3960:T5:piForm:x2006796238039c1078f5,xe39390df5491d175ad39,rc51a69238051ce6df937,i24;e3962:T10:fstElim:x820c34225e9d60a32629,r8dd06e568960d2567ea5;e3965:T10:sndElim:x1e48b53379ef509db2cd,x820c34225e9d60a32629,r8dd06e568960d2567ea5;-;-",
  "e3971:T6:lamIntro:xe39390df5491d175ad39,i24,i29;-;-;e3976:T5:appElim:xf5c3bd75e17f3214ec31,xf4571ec60826300f8ca3,i32,r088a7fed4563d6a06e7a;-;-;-;e3990:T4:appElim:x5d2fe1eb531662373187,xc070633b7877d5417c64,i36,rf89a0d3fd4af1bf7786d;-;-",
  "e3995:T0:piForm:xd9099ae41a1c6a1cb998,x7aa05895bba95790d433,r7a268c731e7a9afff236,i39;e4010:S0:congPiDom:rd3fdf373d646bc19b901,x3c77fca7b098952471ac;e4013:S1:congPiDom:r17e09b6a3292f2cd311a,x5ac8c579832a903da892;e4014:S0:congPiCod:x003f1c1bfee893c3d4f3,i42;e4016:S6:head:x182c33fe793f56022840,x182c33fe793f56022840"
] [
  e3947 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a73411227240aec8ed52 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_50d54f6ca4190fd6bc72) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3e7b0e50ed7249e009) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (replay_730a0c3ead453f836005) (replay_2c304eb7e4ba83000148),
  e3950 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45e80a32c899dfd6b11b) (replay_8cb9fc469614bc44e21f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c6b51e3ba4892036cdb0) (replay_90a1a7c7eb898d3f1698) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3bc479f5fb249b99ac2) (replay_026903513c8aa1a3c0ec) (e3947),
  e3952 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b294f6f5b0947f91e7dc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2edfeff78e8f848ef00f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_683a421a2ec88ad82286) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d3bf7bc4937b4a8d675) (e3944) (replay_71189f869dd37629b9df) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fafdfa0063130741b0e7) (replay_f08d0c1b4df9c93cc0d2) (e3950),
  e3954 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c3236b8af09bfef25606) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_df96c216643bb607dff9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_14a8f79d091054a49f83) (e3952) (replay_8dd06e568960d2567ea5),
  e3967 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_378c9b2c799750967bc0 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_35cc5c0060a5b11aa27a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0caddad9b77b64a17c02) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e48b53379ef509db2cd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f9849721da21d03191ab) (replay_b9c16285c0fa5ea2d735) (e3962) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_71f3ac45fade371952a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6db39553166bf19e0983) (replay_8dd06e568960d2567ea5) (e3965),
  e3970 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_512bcf58ddc7c9e66ce6) (e3958) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e739772b6969f56d5a19) (e3957) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3113b23543c4066f3ea8) (e3956) (e3967),
  e3973 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_68c070c046e0fe5477fe) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7a955b4d1a5d84d8476d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c78ddb585b6e3fe140e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8296eafeb6f0918a723b) (e3600) (replay_d98992c096b08e859a8b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62ce3f6e3cb9391001b3) (e3960) (e3971),
  e3975 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5331ca9ad2f18da19b3f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c791e4fc8875589c325c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51edde6d5d40db7bdbb3) (e3973) (replay_088a7fed4563d6a06e7a),
  e3979 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51eec7f52bc4a38ae682) (e2514) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8ff6182553f1ec326b3b) (e2513) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (e2512) (e3976),
  e3981 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a01eeb0864f95e605a1b 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd72d6a3055c3dc99790) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7aa05895bba95790d433) (replay_7a268c731e7a9afff236) (e2515) (e3979),
  e3989 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7626e99262c9e21ec07) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a08b915b3440d750f218) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_637e2208361746e72f13) (e2497) (replay_93519d0d617524026cb7) (replay_f89a0d3fd4af1bf7786d),
  e3992 : T 3 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 3 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_897db4146fa986a8835c) (replay_be261adb759aa3486f8c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_182c33fe793f56022840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9dcfb49953f0cbf1e6dd) (e3990) (replay_ab222404a1b298e073e0),
  e3994 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd68df30b6526d2aba98) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51eec7f52bc4a38ae682) (replay_2ec113d8b40f7f163a79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8ff6182553f1ec326b3b) (replay_2a0decba183f967a7699) (e3992)
]

private def e4020 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_49dbd768d4678d959c8e e4016

private def e4021 : S 4 :=
.congAppFun (e4020) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_96187348bc88f0750c79)

private def e4028 : S 0 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2feebfe69abf5a1512ab e4021

private def e4047 : S 4 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c27e553ab59740a5b8fe) (replay_076dc27a5d647e2567a7)

private def e4054 : S 0 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2feebfe69abf5a1512ab e4047

private def e4069 : C 0 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_ae06eb3cd1462ce30943
    ⟨#[
      (e4010),
      (e4014),
      (e4028),
      (e4054)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5afdb78e79672b3f70ab),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8a78b561c3c5c96b43a5)
    ], rfl⟩

private def e4070 : T 0 :=
.convert (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5afdb78e79672b3f70ab) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd72d6a3055c3dc99790) (e3981) (e3995) (e4069)

def lowerSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 0 :=
{ context := replay_844b001091b2055dfd9d, term := e2305 }

def upperSubmission : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 0 :=
{ context := replay_844b001091b2055dfd9d, term := e4070 }


end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAllCommonRecursorProfile.Projection.Evidence
