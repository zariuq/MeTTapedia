module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeNaturalVectorPrograms
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts

/-! Generated finite evidence. Validated by NativeNaturalVectorProgramChecking. -/


public section

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeNaturalVectorFamilies.Programs

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head decoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head decoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e32:T4:appElim:x7090374f1485408a1741,x5978e1f6d4b31cb31598,r6388868db1a317dbf7f9,rf89a0d3fd4af1bf7786d;e53:T0:piForm:x2006796238039c1078f5,x017bc65b1991d6854c11,r1b7dac95974c4b697fe6,r2ec113d8b40f7f163a79;e65:T3:appElim:x91ed245f3db3b637097a,x590b9d34857438c4b1f6,r8ac3920e24449662ac7d,r8ac3920e24449662ac7d;e71:T4:appElim:x7090374f1485408a1741,xcb3e2cc4e841f82b5b17,rf89a0d3fd4af1bf7786d,rdebc2b2cb09aa2c256b8;-;e75:T4:appElim:x7090374f1485408a1741,xcb3e2cc4e841f82b5b17,rf89a0d3fd4af1bf7786d,rf89a0d3fd4af1bf7786d;e76:T3:piForm:x2006796238039c1078f5,x475cc188dde9cb0db997,rd6d38e78195867038cfc,i5;-;e79:T0:piForm:x823241bb2c72caf72907,xae90898dea198488293c,i1,i7;-",
  "e92:T7:piForm:x2006796238039c1078f5,x2006796238039c1078f5,r0432db7c6e4e1e541d38,rb0145ff60fc18bc29654;e93:T6:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,r811c48c79398f6d0dc39,i10;-;e99:S5:betaPi:x545fb4a3c03c82a175c1,x10a09856ff4a49f9d49f;e101:S5:congPiDom:i13,x7ade60e7310d6ee6c486;e110:S7:betaPi:x56760c9c60918cbf3d6f,x0a6554b81c57291f8b68;e112:S7:congPiDom:i15,xa5d17b319635b0c45f34"
] [
  e73 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8518bb6c140b39f37956) (replay_2a0decba183f967a7699) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_475cc188dde9cb0db997) (e65) (e71),
  e78 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_74d197e0f7817bd809e1 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_475cc188dde9cb0db997) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5a710737cc588f2969c7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_335242b771a931d18c5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f0c544fe181823a37fb) (replay_579b334deaab55db1c09) (replay_0b7339842f6102ce302b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_41cfc94949527c102185) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4df52baa16cbc4e6d506) (e73) (e76),
  e87 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_040dfca8646d0f847645 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b081eceac28683e0e43e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79b2c0a215c00a27def9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6f487dd2db98c294074c) (e79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_823241bb2c72caf72907) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_017bc65b1991d6854c11) (replay_c51a69238051ce6df937) (replay_ff33acd87c5b03c2f11e) (replay_811c48c79398f6d0dc39),
  e95 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b2f06bb8d514e9e49fca) (replay_c51a69238051ce6df937) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e93) (e92)
]

private def e116 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_afb1726471905bf3c976 e112

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e127:S8:betaPi:x9e056103386ad05d9d9f,xc08e4012520cd72c5ad7;e128:S7:congPiCod:x9f9a03288a6b4e36d75e,i0"
] [
]

private def e131 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_afb1726471905bf3c976 e128

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e142:S8:betaPi:x9e056103386ad05d9d9f,x9c4e10a7ef594a772e44;e143:S7:congPiCod:x9f9a03288a6b4e36d75e,i0;e144:S6:congPiCod:x772a1a19733627e763a3,i1;e145:S5:congPiCod:x02c898a5fa9dca7e390e,i2"
] [
]

private def e160 : C 5 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_fcba83cb3bc2161b930f
    ⟨#[
      (e101),
      (e116),
      (e131),
      (e145)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcaa86ed8e9b874e4c40),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76eb6bf12b18b23df304),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_abd8c06f1b102785d4b9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1cb904b9faa040313a10),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d25ba7f122d7c88402f1)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e161:T5:convert:xbcaa86ed8e9b874e4c40,x252c6f1ad6a1115e38a6,e87,e95,e160;e163:T6:piForm:x2006796238039c1078f5,x2006796238039c1078f5,r811c48c79398f6d0dc39,r0432db7c6e4e1e541d38;e164:T5:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,rc51a69238051ce6df937,i1;e168:T6:lamIntro:x2ff527e667e033dd20bc,i1,rc7c8c241dc8829eb3368;-;-;e173:T4:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e32,i5;e174:T3:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,rbe261adb759aa3486f8c,i6;e175:T2:piForm:x2006796238039c1078f5,x4c32bd4102c8f968b76a,r2a0decba183f967a7699,i7;e176:T1:piForm:x2006796238039c1078f5,xf2fe31c8ad7fb9f469ad,r5a68ee9128a498498c58,i8",
  "-;-;e231:T6:appElim:x545fb4a3c03c82a175c1,x76415f19ac300cd36e5e,rfb92de9ad2d284eba393,rfb92de9ad2d284eba393;e232:T6:appElim:x5b5fbd485bc823ecfe93,x31075591d3aa7302b989,i12,rfb92de9ad2d284eba393;-;-;-;e263:T6:appElim:xea1e125d0ec89812d6af,x31075591d3aa7302b989,i12,rfb92de9ad2d284eba393;-;e266:T3:piForm:xaea319fa2f10645757f2,xd2553ce2428507cb918d,i16,i18",
  "e267:T2:piForm:x475cc188dde9cb0db997,x23830f5dd0e598a5292a,i11,i19;-;e270:T5:const:xb39ff4333e8d18d8e19d,i21;e277:T6:piForm:x08ae2de3ec478e9612f9,x017bc65b1991d6854c11,r629e69ece1b1fb7e3753,r4ec057243fb248f73891;e278:T5:piForm:x2006796238039c1078f5,x7e01ea339efc70be3dc0,rc51a69238051ce6df937,i23;-;e297:T9:piForm:x2006796238039c1078f5,x2006796238039c1078f5,rccd89ba91d77b76699f4,reefbc4c5a14843258e0d;e298:T8:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,rb0145ff60fc18bc29654,i26;-;e304:S7:betaPi:x56760c9c60918cbf3d6f,x2ce2edb4b4eedb8ccc70",
  "e306:S7:congPiDom:i29,x7e0c54172abff62bfcec;e315:S9:betaPi:xffbcdddae5a4ba50f754,x46822c41966942c14476;e317:S9:congPiDom:i31,x9dcf26573d8a98b24642"
] [
  e170 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fbb801f9ae8e6de8235d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_86fd8d059d96ec2e54bb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77b478a4f0566f5335b3) (e161) (replay_088a7fed4563d6a06e7a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (e164) (e168),
  e172 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_45f2190696e076c4a4d3 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (replay_95b6c6db6eda026d8e24) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (e170) (replay_088a7fed4563d6a06e7a),
  e204 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7e01ea339efc70be3dc0) (replay_5a68ee9128a498498c58) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_017bc65b1991d6854c11) (replay_e0b4cd7d4f5470728848) (replay_87427d3bb5db02e83042),
  e221 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e12ca69c4e9e56abe06b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_672f9e7d2edea644a135) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7afc61b162c474cee28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08cbdb93fef460d728ac) (replay_67648559da2b4f1cdeb2) (replay_0f2dd1205a90f8a9be11) (replay_06e957bf163fa838af72),
  e255 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02622304141c4f3f2ef4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8e62d06b6eb6233cc66d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a6979d08019301405ee5) (replay_e197ee63c3c9ea3d9b51) (replay_c7c8c241dc8829eb3368) (replay_7d06d2df84b8bc22b63d),
  e257 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8518bb6c140b39f37956) (replay_bf3f7acfa265bdb54010) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_475cc188dde9cb0db997) (e232) (e255),
  e259 : T 3 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 3 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7238124eb9de4db6769) (replay_d6d38e78195867038cfc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e7fa93173d464f7937e) (replay_f89a0d3fd4af1bf7786d) (e257),
  e265 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f61ffbfd2b9a53719944) (replay_909a1aacbbe83fd007eb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_475cc188dde9cb0db997) (replay_bf3f7acfa265bdb54010) (e263),
  e269 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_74092e28de722fcec957) (replay_7a268c731e7a9afff236) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_299c42c756092ba1784e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bc843f47c054bd72ac61) (e204) (e267),
  e294 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_040dfca8646d0f847645 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f38f83a832d840f15b9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_42f71a0234929a6bac73) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6f487dd2db98c294074c) (e79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_823241bb2c72caf72907) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_017bc65b1991d6854c11) (replay_0432db7c6e4e1e541d38) (replay_364e906c32a1fece265a) (replay_b0145ff60fc18bc29654),
  e300 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b2f06bb8d514e9e49fca) (replay_0432db7c6e4e1e541d38) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e298) (e297)
]

private def e321 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_53ef3ce671639346d587 e317

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e331:S10:betaPi:x1bed53fd97751c172144,x84ce0d63496d2a2aa0ca;e332:S9:congPiCod:x9e056103386ad05d9d9f,i0"
] [
]

private def e335 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_53ef3ce671639346d587 e332

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e346:S10:betaPi:x1bed53fd97751c172144,xb6263f8b29eb9d152bde;e347:S9:congPiCod:x9e056103386ad05d9d9f,i0;e348:S8:congPiCod:x4c5f2638c0d891683036,i1;e349:S7:congPiCod:x9f9a03288a6b4e36d75e,i2"
] [
]

private def e364 : C 7 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_fcba83cb3bc2161b930f
    ⟨#[
      (e306),
      (e321),
      (e335),
      (e349)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ec550968a4b76f2f6cc9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_16e79220e731ba759633),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_49388ea15989454b5d3a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cdacb7236c635a0d009a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78f55a52bd8d2423d85b)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e365:T7:convert:xec550968a4b76f2f6cc9,x252c6f1ad6a1115e38a6,e294,e300,e364;e367:T8:piForm:x2006796238039c1078f5,x2006796238039c1078f5,rb0145ff60fc18bc29654,rccd89ba91d77b76699f4;e368:T7:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,r0432db7c6e4e1e541d38,i1;e372:T8:lamIntro:x2ff527e667e033dd20bc,i1,r7943c3e0fd7c8e285c77;-;-;-;-;-;e409:T11:piForm:x2006796238039c1078f5,x2006796238039c1078f5,re695289ae2171e34556e,r6c2a7f095fb66b85019c",
  "e410:T10:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,reefbc4c5a14843258e0d,i9;-;e416:S9:betaPi:xffbcdddae5a4ba50f754,x9087af0e9d12aeec4897;e418:S9:congPiDom:i12,xc5687b1e1e0c3c012f60;e427:S11:betaPi:x76bf2a76d66e1cc66026,x59c08ee6f014bf50278f;e429:S11:congPiDom:i14,x288edb466d6fd274be9f"
] [
  e374 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_850602de0dbd6cd7ff84) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8730d6377edb05e2b54e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_af92201975c4baf9ebdb) (e365) (replay_e197ee63c3c9ea3d9b51) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (e368) (e372),
  e376 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_45f2190696e076c4a4d3 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (replay_eae6756ff2133819e90a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (e374) (replay_e197ee63c3c9ea3d9b51),
  e378 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_2e319dea3ae00cbdfc4c 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7e01ea339efc70be3dc0) (e277) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e376),
  e380 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5a66d5bd79b236083bca) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9b222a9ccd79e463a7a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_aab7a42aa28952742dae) (e270) (replay_088a7fed4563d6a06e7a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_299c42c756092ba1784e) (e278) (e378),
  e406 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_040dfca8646d0f847645 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_75d6f562f44919358fc0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d78bb703797b758217e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6f487dd2db98c294074c) (e79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_823241bb2c72caf72907) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_017bc65b1991d6854c11) (replay_ccd89ba91d77b76699f4) (replay_b7b0d4f9c05076ab70ae) (replay_eefbc4c5a14843258e0d),
  e412 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b2f06bb8d514e9e49fca) (replay_ccd89ba91d77b76699f4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e410) (e409)
]

private def e433 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31cb647e213ddf6bcf24 e429

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e443:S12:betaPi:xc2c7c8a4e5915c01ed88,x68a98e2039d9ac3921ee;e444:S11:congPiCod:x1bed53fd97751c172144,i0"
] [
]

private def e447 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31cb647e213ddf6bcf24 e444

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e458:S12:betaPi:xc2c7c8a4e5915c01ed88,xf6020bec2f79974210d6;e459:S11:congPiCod:x1bed53fd97751c172144,i0;e460:S10:congPiCod:xe07974ad18a4bb34aeb5,i1;e461:S9:congPiCod:x9e056103386ad05d9d9f,i2"
] [
]

private def e476 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_fcba83cb3bc2161b930f
    ⟨#[
      (e418),
      (e433),
      (e447),
      (e461)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91053121e77f107b4261),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c3dd74d3151cdf985e00),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8e4a11756b268bd67a4f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8c3832247c987d16ef94),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_742c2640878d5c85117a)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e477:T9:convert:x91053121e77f107b4261,x252c6f1ad6a1115e38a6,e406,e412,e476;e479:T10:piForm:x2006796238039c1078f5,x2006796238039c1078f5,reefbc4c5a14843258e0d,re695289ae2171e34556e;e480:T9:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,rccd89ba91d77b76699f4,i1;e484:T10:lamIntro:x2ff527e667e033dd20bc,i1,re2d6d709dff69f4a3cef;-;e487:T9:appElim:x9e056103386ad05d9d9f,xffbcdddae5a4ba50f754,i4,r07c41680d17703d7171f;e488:T9:appElim:x9e056103386ad05d9d9f,x1b74e03acbfc24aeb10e,rd8fb6d1ae999dfe154dc,i5;-;e507:T12:piForm:x2006796238039c1078f5,x2006796238039c1078f5,r6c2a7f095fb66b85019c,r727588f81155df155235;e508:T11:piForm:x2006796238039c1078f5,x2ff527e667e033dd20bc,re695289ae2171e34556e,i8",
  "-;e514:S10:betaPi:x1bed53fd97751c172144,x475c000db9bd199af6df;e516:S10:congPiDom:i11,x16f65faaf514f865be85;e524:S12:congPiDom:e458,x3883130995f1b01e05a8"
] [
  e486 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ccea2c32775b7bc93e13) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5814e79a571f20e6de6a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e64ee2d2c52c17fafeaf) (e477) (replay_07c41680d17703d7171f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (e480) (e484),
  e505 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_040dfca8646d0f847645 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_37ea410c1897f7a8ace4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffd13c8256917cc42f4c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6f487dd2db98c294074c) (e79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_823241bb2c72caf72907) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_017bc65b1991d6854c11) (replay_eefbc4c5a14843258e0d) (replay_e78213c920befa21e944) (replay_e695289ae2171e34556e),
  e510 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b2f06bb8d514e9e49fca) (replay_eefbc4c5a14843258e0d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e508) (e507)
]

private def e528 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_342fcb768b623b39b4a6 e524

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e538:S13:betaPi:xd7f6d5bd6ff0bc695995,xa647875b5618722cda6d;e539:S12:congPiCod:x76bf2a76d66e1cc66026,i0"
] [
]

private def e542 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_342fcb768b623b39b4a6 e539

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e553:S13:betaPi:xd7f6d5bd6ff0bc695995,x6a8a7e2188ee7fa75bc7;e554:S12:congPiCod:x76bf2a76d66e1cc66026,i0;e555:S11:congPiCod:xc4ca410dad61d8df5fe3,i1;e556:S10:congPiCod:xffbcdddae5a4ba50f754,i2"
] [
]

private def e571 : C 10 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_fcba83cb3bc2161b930f
    ⟨#[
      (e516),
      (e528),
      (e542),
      (e556)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb98b26645a4637193d3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_59c0fcc4562743adb2d6),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bdaaa824c56345ae38fd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cd416dfaab549c07adf3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3182634da8ae3d25f85f)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e572:T10:convert:xfb98b26645a4637193d3,x252c6f1ad6a1115e38a6,e505,e510,e571;e577:T11:lamIntro:x2ff527e667e033dd20bc,e409,r5e73c6d8d007958b70e4;-;e580:T10:appElim:xffbcdddae5a4ba50f754,x1bed53fd97751c172144,i2,r8dd06e568960d2567ea5;-;-;-;-;-;e591:C5:refl:xe102d048897a3a84fe64",
  "e592:C5:trans:i9,i9;e593:C5:trans:i10,i9;e594:C5:trans:i11,i10;e595:C5:trans:i12,i9;e596:C5:trans:i10,i13;e597:C5:trans:i14,i9;e599:S5:betaPi:xcf40fd78e72dfe231f8b,x10a09856ff4a49f9d49f"
] [
  e579 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e07974ad18a4bb34aeb5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dc5a266fa7a11745e917) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bea671488972acb2abff) (e572) (replay_8dd06e568960d2567ea5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (e410) (e577),
  e582 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_45f2190696e076c4a4d3 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (replay_92074caf839781e03760) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (replay_5a056588bf3ff393ae5a) (e580),
  e584 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4815d32b20faf96e21c1 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (replay_3e07c8af8123696e3523) (e488) (e582),
  e586 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_946dc3150b84a1d0455f) (replay_811c48c79398f6d0dc39) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (replay_e197ee63c3c9ea3d9b51) (e584),
  e588 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (replay_0432db7c6e4e1e541d38) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (replay_3e07c8af8123696e3523) (e488),
  e590 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_52f33713c79ede08db2c) (replay_bf3f7acfa265bdb54010) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7644c40c6bd06b273f4d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e3a893c7a843e5ac2bb2) (e586) (e588)
]

private def e603 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3a0a880a0241a8179cec e599

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e604:C5:single:e603;e606:C5:refl:xe4d53b3ce96fde98bf8b;e607:C5:trans:i1,i1;e608:C5:trans:i2,i1;e609:C5:trans:i3,i2;e610:C5:trans:i4,i1"
] [
]

private def e612 : decoder.Code 6 :=
.declared ⟨0, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.succ)
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)]⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e613:S6:root:e612;e614:S6:congAppArg:x2f4903672a78731c7f9b,i0;e615:S5:congLam:i1"
] [
]

private def e617 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3a0a880a0241a8179cec e615

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e618:C5:single:e617;e620:C5:refl:x1433fdd14211fad36aaf;e621:C5:trans:i0,i1;e622:C5:trans:e610,i2;e623:C5:trans:e607,i3;e624:C5:trans:e604,i4;e625:C5:trans:e597,i5;e626:C5:trans:i1,i1;e627:C5:trans:i6,i7;e629:S5:betaPi:xe6851e249f1934297284,x673e4ecc26f1f0b1d4b3",
  "e630:S5:congPiDom:i9,x432a52fc0e019c1fac8b;e631:C5:single:i10;e633:C5:refl:xe5aab21a596d62ea484d;e634:C5:trans:i12,i12;e635:C5:trans:i13,i12;e636:C5:trans:i11,i14;e637:C5:trans:i8,i15;e638:C5:trans:i14,i13;e639:C5:trans:i17,i12;e640:C5:trans:i13,i18",
  "e641:C5:trans:i19,i12;e645:S9:betaPi:x8c0feabfd97ffeded2a6,x6ec5fb851516271acc72;e646:S9:congAppFun:i21,x46822c41966942c14476"
] [
]

private def e654 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ced429154e87736c2671 e646

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e655:C5:single:e654;e657:C5:refl:x0b5529e26e40fd8f918a;e658:C5:trans:i1,i1;e659:C5:trans:i2,i1;e660:C5:trans:i3,i2;e661:C5:trans:i4,i1;e662:C5:trans:i2,i5;e663:C5:trans:i0,i6;e664:C5:trans:e641,i7;e665:C5:trans:i8,i1",
  "e667:S9:betaPi:x8e0f0bb7af95c524e696,x46822c41966942c14476"
] [
]

private def e673 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ced429154e87736c2671 e667

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e674:C5:single:e673;e676:C5:refl:xf77706a63160c8bb132a;e677:C5:trans:i1,i1;e678:C5:trans:i2,i1;e679:C5:trans:i3,i2;e680:C5:trans:i4,i1;e681:C5:trans:i2,i5;e682:C5:trans:i0,i6;e683:C5:trans:e665,i7;e684:C5:trans:i6,i2",
  "e688:S10:betaPi:xe7392690ab8449e2ba70,x29e6362be00331af1526;e690:S10:congAppFun:i10,xfd8f671c52437c194141"
] [
]

private def e696 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4509b7ea5d9a17f7e927 e690

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e697:C5:single:e696;e699:C5:refl:xeeeb67e19807f0d83202;e700:C5:trans:i1,i1;e701:C5:trans:i2,i1;e702:C5:trans:i3,i2;e703:C5:trans:i4,i2"
] [
]

private def e705 : decoder.Code 11 :=
.declared ⟨1, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 4,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.app
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.succ)
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 0))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)]⟩

private def e706 : S 11 :=
.root (e705)

private def e709 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d2133510b3ac4ce1ed70 e706

private def e715 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4509b7ea5d9a17f7e927 e709

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e716:C5:single:e715;e718:C5:refl:x50dfd6dce80e77f987e1;e719:C5:trans:i1,i1;e720:C5:trans:i2,i1;e723:S11:betaPi:xacdaa5533a1bfcf23a09,xe50870c897935008ae22;e725:S11:congAppFun:i4,x7a9319932a511b1c3411"
] [
]

private def e728 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d2133510b3ac4ce1ed70 e725

private def e734 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4509b7ea5d9a17f7e927 e728

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e735:C5:single:e734;e737:C5:refl:x565dc10e0b29630c2817;e738:C5:trans:i1,i1;e739:C5:trans:i0,i2;e740:C5:trans:e720,i3;e741:C5:trans:i2,i1;e742:C5:trans:i5,i2;e743:C5:trans:i6,i1;e744:C5:trans:i4,i7;e746:S11:betaPi:x852147091027d3e5551f,x7a9319932a511b1c3411"
] [
]

private def e749 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d2133510b3ac4ce1ed70 e746

private def e755 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4509b7ea5d9a17f7e927 e749

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e756:C5:single:e755;e758:C5:refl:xfb016d62391d9c19afcc;e759:C5:trans:i1,i1;e760:C5:trans:i2,i1;e761:C5:trans:i3,i2;e762:C5:trans:i4,i1;e763:C5:trans:i1,i5;e764:C5:trans:i0,i6;e765:C5:trans:e744,i7;e766:C5:trans:e716,i8",
  "e767:C5:trans:e703,i9;e768:C5:trans:e700,i10;e769:C5:trans:e697,i11;e770:C5:trans:e684,i12;e771:C5:trans:i3,i1;e772:C5:trans:i14,i1;e773:C5:trans:i13,i15;e775:S10:betaPi:x9c287edfd1fe13e2aed8,xfd8f671c52437c194141"
] [
]

private def e781 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4509b7ea5d9a17f7e927 e775

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e782:C5:single:e781;e784:C5:refl:x6d6a9de75d64733b0d98;e785:C5:trans:i1,i1;e786:C5:trans:i2,i1;e787:C5:trans:i3,i2;e788:C5:trans:i4,i1;e789:C5:trans:i1,i5;e790:C5:trans:i2,i6;e791:C5:trans:i0,i7;e792:C5:trans:e773,i8",
  "e793:C5:trans:e683,i9;e794:C5:trans:e635,i10;e795:C5:trans:e633,i11;e796:C5:trans:e633,i12;e797:C5:trans:i2,i5;e798:C5:trans:i14,i1;e802:S9:betaPi:x8c0feabfd97ffeded2a6,x9dcc403caa19d1550c37"
] [
]

private def e805 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfbd3b0df1143ac672b1 e802

private def e807 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fecd536d29cb3190f352 e805

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e808:C5:single:e807;e810:C5:refl:x1636c122b607553b99de;e811:C5:trans:i1,i1;e812:C5:trans:i2,i1;e813:C5:trans:i3,i2;e814:C5:trans:i4,i1;e815:C5:trans:i2,i5;e816:C5:trans:i0,i6;e817:C5:trans:e798,i7;e818:C5:trans:i8,i1",
  "e820:S9:betaPi:x15d65b9f68ad9df86456,x46822c41966942c14476"
] [
]

private def e822 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e39639aceda0a011f6f8 e820

private def e824 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_fecd536d29cb3190f352 e822

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e825:C5:single:e824;e827:C5:refl:x2f588a21c3528f42d3f9;e828:C5:trans:i1,i1;e829:C5:trans:i2,i1;e830:C5:trans:i3,i2;e831:C5:trans:i4,i1;e832:C5:trans:i2,i5;e833:C5:trans:i0,i6;e834:C5:trans:e818,i7;e835:C5:trans:e786,i8",
  "e836:C5:trans:e784,i9;e837:C5:trans:e796,i10;e838:C5:trans:e637,i11;e839:C5:trans:i1,i5;e840:C5:trans:i2,i13;e841:C5:trans:i6,i14;e842:C5:trans:i3,i15;e843:C5:trans:i1,i16;e844:C5:trans:i1,i17;e845:C5:trans:i3,i6",
  "e846:C5:trans:i1,i19;e847:C5:trans:i18,i20;e848:C5:trans:i3,i21;e849:C5:symm:i22;e850:C5:trans:i22,i23;e851:C5:trans:i12,i24;e852:T5:convert:xe102d048897a3a84fe64,xdfa43ea006f906b3c030,e380,e590,i25;-;-;e871:S8:betaPi:x9e056103386ad05d9d9f,xebb2efb119c00b5515c4",
  "e873:S8:congPiDom:i29,x0a88913d9e4c2c44b588;e881:S10:congPiDom:e346,x90bcee372fce9d894e43"
] [
  e865 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_040dfca8646d0f847645 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_221cd527c9f2928c6f9c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6137eb9f4a0a66cbc2a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6f487dd2db98c294074c) (e79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_823241bb2c72caf72907) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_017bc65b1991d6854c11) (replay_b0145ff60fc18bc29654) (replay_cf26163fe59a0dbcc31b) (replay_ccd89ba91d77b76699f4),
  e867 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b2f06bb8d514e9e49fca) (replay_b0145ff60fc18bc29654) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e480) (e479)
]

private def e885 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_547e02ee5132e5f6bfb5 e881

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e894:S11:betaPi:x76bf2a76d66e1cc66026,xa8877b105ccf53cad41f;e895:S10:congPiCod:xffbcdddae5a4ba50f754,i0"
] [
]

private def e898 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_547e02ee5132e5f6bfb5 e895

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e907:S10:congPiCod:xffbcdddae5a4ba50f754,e427;e908:S9:congPiCod:xccea2c32775b7bc93e13,i0;e909:S8:congPiCod:x56760c9c60918cbf3d6f,i1"
] [
]

private def e924 : C 8 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_fcba83cb3bc2161b930f
    ⟨#[
      (e873),
      (e885),
      (e898),
      (e909)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8b27bf413c40acf7e08),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3bda4407ac9e84f4c3a5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cd5b18c2efe328701f19),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c7de1013bdda48ce77cc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8739c36c21f7e291745)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e925:T8:convert:xe8b27bf413c40acf7e08,x252c6f1ad6a1115e38a6,e865,e867,e924;e928:T9:lamIntro:x2ff527e667e033dd20bc,e297,ra8671cad3b05ce34b140;-;-;-;e935:T8:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i3,i4;e936:T7:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,rd46b9e98b3e6a82d2405,i5;e937:T6:piForm:x08ae2de3ec478e9612f9,x4c32bd4102c8f968b76a,rfb92de9ad2d284eba393,i6;e938:T5:piForm:x2006796238039c1078f5,x946dc3150b84a1d0455f,rc51a69238051ce6df937,i7;-",
  "e949:T9:appElim:xc154b2f11981b7dcb9da,x838f15a33fd2aacab306,i9,r07c41680d17703d7171f;-;-;-;-;-"
] [
  e930 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c5f2638c0d891683036) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4da5c39c1e82e9c675f0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5572e76b4eb5d1972c8d) (e925) (replay_534aece673191f529e08) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5ae7465c228bce87551) (e298) (e928),
  e932 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_45f2190696e076c4a4d3 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (replay_fe52262025ab400d072e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (e930) (replay_534aece673191f529e08),
  e934 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_45f2190696e076c4a4d3 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (replay_d8fb6d1ae999dfe154dc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (replay_ea55129c730f57ac668d) (e487),
  e948 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62e2c1e2e15bb0cda87a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b6f408724dec27ab89d6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bde16b11ff66bda5c8d7) (replay_1f73f335c703f4e1292a) (e487) (replay_07c41680d17703d7171f),
  e952 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_946dc3150b84a1d0455f) (e937) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e936) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e935) (e949),
  e954 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fb1fd2e51609254bb7f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2e0bff73b240722df3cd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5331ca9ad2f18da19b3f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ab5b3efc000362fd0453) (e852) (replay_088a7fed4563d6a06e7a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7644c40c6bd06b273f4d) (e938) (e952),
  e956 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c223052065f8906a62c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_053eaec2937037437432) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a22f6a6a2607418a59ce) (e954) (replay_088a7fed4563d6a06e7a),
  e959 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e175) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e174) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e173) (e956),
  e961 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a01eeb0864f95e605a1b 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77522502c50ac51738c0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_25cbf2e2c2c5726aeb57) (replay_7a268c731e7a9afff236) (e176) (e959)
]

def appendEvidence : FormationSensitiveElaboration.Submission Tower.Head decoder.Code 0 :=
{ context := replay_844b001091b2055dfd9d, term := e961 }

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeNaturalVectorFamilies.Programs
