module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes
public import Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeGuest
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts

/-! Generated candidate evidence, independently replayed by the source-fold consumer. -/


public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
namespace Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeGuest.ResultFold
open Presentation Declaration
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head checkingDecoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head checkingDecoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e0:X0:nil:;e4:T0:headType:;e8:T1:const:xd9099ae41a1c6a1cb998,i1;e9:T2:var:;e10:T1:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i2,i3;e15:T2:const:x604561302f0133e1fa78,i1;e22:T1:const:x604561302f0133e1fa78,i1;e23:T2:headType:;e24:T1:piForm:x2006796238039c1078f5,xd9099ae41a1c6a1cb998,i6,i7;e25:T0:piForm:xd9099ae41a1c6a1cb998,x24003e1ddc25825cf2b3,i1,i8",
  "e26:T3:const:xefcf5258f7ac1893910c,i9;e27:T3:const:xd9099ae41a1c6a1cb998,i1;e29:T3:var:;-;e34:T4:const:xefcf5258f7ac1893910c,i9;e35:T4:var:;e36:T4:appElim:x0c7cb76ff373981f8647,x9980f8597757656a7bcd,i14,i15;e38:T5:var:;-;-",
  "e42:T3:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i11,i15;e43:T2:piForm:xf2fe31c8ad7fb9f469ad,x773364d509161a7cfc0c,i19,i20;e44:T1:piForm:x773364d509161a7cfc0c,xcaa0d60aafab8cfbed82,i4,i21;e45:T0:piForm:xd9099ae41a1c6a1cb998,x98028e4175e80d618ad2,i1,i22;e57:T0:const:xd9099ae41a1c6a1cb998,i1;e58:T1:headType:;e59:T0:piForm:x08ae2de3ec478e9612f9,xd9099ae41a1c6a1cb998,i24,i25;e63:T0:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i24,i2;-;-",
  "e86:T2:const:xefcf5258f7ac1893910c,i9;-;e89:T3:headType:;-;e96:T0:const:x604561302f0133e1fa78,i1;e97:T2:const:x2006796238039c1078f5,i34;e98:T2:appElim:xe7afc61b162c474cee28,xf27530831649330ef53a,i3,i35;e104:T1:const:xefcf5258f7ac1893910c,i9;e105:T1:var:;e106:T1:appElim:x51057c62b6697d24bc8b,xd7877835337389544bbc,i37,i38",
  "e107:T1:const:x2006796238039c1078f5,i34;e108:T1:appElim:x335242b771a931d18c5a,x393305a5fb0280dd5557,i39,i40;e109:T0:piForm:xd9099ae41a1c6a1cb998,x08ae2de3ec478e9612f9,i1,i41;-;e116:T3:const:x604561302f0133e1fa78,i1;e122:T5:const:xefcf5258f7ac1893910c,i9;-;e129:T6:var:;e130:T6:appElim:x545fb4a3c03c82a175c1,xa1b0b0b3b0ddf0f66dc0,i47,i47;e131:T6:appElim:x5b5fbd485bc823ecfe93,xa00b8c8444bea058b778,i48,i47",
  "e136:T7:var:;e139:T0:piForm:x2006796238039c1078f5,x2006796238039c1078f5,i34,i6;-;e142:T7:appElim:x9f9a03288a6b4e36d75e,x1b2c38f14d55661a483f,i50,i52;-;-;-;-;e159:T0:piForm:xd9099ae41a1c6a1cb998,xf2fe31c8ad7fb9f469ad,i1,i57;e160:T7:const:x533cc6ec801233d934bf,i58",
  "-;-;e165:T7:appElim:x02622304141c4f3f2ef4,x84694f68cb6df114afa7,i53,i61;-;-;e170:T4:const:x604561302f0133e1fa78,i1;e172:T6:appElim:xea1e125d0ec89812d6af,xa00b8c8444bea058b778,i48,i47;-;-;-",
  "e179:T4:const:xa5f313e17bf6f92fda5d,i69;e180:T4:const:xd9099ae41a1c6a1cb998,i1;e182:T5:const:xd9099ae41a1c6a1cb998,i1;-;e185:T6:headType:;e186:T5:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,i73,i74;e187:T4:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,i65,i75;e188:T5:lamIntro:xa8a040a7dc522e2a057b,i75,i74;-;e191:T4:headType:",
  "e192:T5:const:x604561302f0133e1fa78,i1;e193:T6:const:xd9099ae41a1c6a1cb998,i1;e196:T7:const:xefcf5258f7ac1893910c,i9;e197:T7:const:xd9099ae41a1c6a1cb998,i1;-;e200:T8:headType:;e201:T9:headType:;e202:T8:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i85,i86;e203:T7:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i84,i87;-",
  "e206:T6:const:x604561302f0133e1fa78,i1;-;-;e215:S4:betaPi:x6eb023f151e9373cf9ce,x82a2893d012540d0191a;e217:S4:congAppFun:i93,x578d6cb7c7ba757fbf1f;e219:S4:congPiDom:i94,xd23cefb6a7ef21a6a5cd;e227:S4:betaPi:x5978e1f6d4b31cb31598,x578d6cb7c7ba757fbf1f;e228:S4:congPiDom:i96,xd23cefb6a7ef21a6a5cd;e240:S8:betaPi:x6eb2ca94a69500429c03,xe93106dbc2bfff46a368;e242:S8:congAppFun:i98,x9c4e10a7ef594a772e44",
  "e244:S8:congPiDom:i99,x503b3aa7e11165cbe3c9"
] [
  e30 : T 3 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 3 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91ed245f3db3b637097a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04aeab44f3773c0fe12b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f9d3007e7f9f1651c30) (e26) (e27) (e29),
  e39 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (e36) (e35) (e38),
  e41 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e15) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e30) (e39),
  e65 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ade9e0ee0de96569dd73) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0dd8dba47cca59a7060d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e63) (e9),
  e67 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_59cd27e918c022ddb054 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_44694fe5181300a9cf99) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04aeab44f3773c0fe12b) (e9) (e65),
  e88 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7afc61b162c474cee28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04aeab44f3773c0fe12b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_393305a5fb0280dd5557) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b7772273e98bbeb426e5) (e86) (e9),
  e91 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8a040a7dc522e2a057b) (e22) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d3b434f6728366c60c60) (e88) (e89),
  e111 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_393305a5fb0280dd5557) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_919cc98a3d9e483f7cc8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cbf15d421a0ecd2260a1) (e109) (e9),
  e124 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_29a7d6b9bc23429813f3) (e122) (e38),
  e141 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e139) (e136),
  e152 : T 3 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 3 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_91ed245f3db3b637097a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04aeab44f3773c0fe12b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f9d3007e7f9f1651c30) (e26) (e29),
  e154 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2ff527e667e033dd20bc) (e139) (e35),
  e156 : T 3 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_59cd27e918c022ddb054 3 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e152) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (e36) (e154),
  e158 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e22) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e9) (e156),
  e162 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c44731ad96e2746277d2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4cbe43a0a127e9394a51) (e160) (e136),
  e164 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c8e19a09c3d5fbe75654) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7fa212ebc80f7fe757a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3531df46ccfd426e0cca) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3e55b1ff9532df185a5e) (e162) (e136),
  e167 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e124) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e131) (e165),
  e169 : T 3 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 3 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e116) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e35) (e167),
  e174 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e170) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e124) (e172),
  e176 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_74d197e0f7817bd809e1 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e12ca69c4e9e56abe06b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c11f892d8ff03ba1dddc) (e98) (e111) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e169) (e174),
  e178 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_061870f2805e00b0bc08) (e4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4119145459c228af2ee2) (e91) (e176),
  e184 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_29a7d6b9bc23429813f3) (e122) (e182) (e38),
  e190 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1ce31414de2b09f24a6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2e13f2fe70f1ff23bba4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_134b6fb901b45973d3cc) (e179) (e180) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e187) (e188),
  e199 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a0ab55d78e9a771cb801) (e196) (e197) (e136),
  e205 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e192) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e193) (e203),
  e208 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e206) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e199) (e200),
  e210 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e191) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e205) (e208)
]

private def e250 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae4312cb3a8953543291 e244

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e258:S8:betaPi:xc537445f28d8d4cca5c8,x9c4e10a7ef594a772e44;e259:S8:congPiDom:i0,x503b3aa7e11165cbe3c9"
] [
]

private def e264 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae4312cb3a8953543291 e259

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e274:S9:betaPi:x5b15989a49ccca91be68,x44030ca211a2a92d0431;e276:S9:congAppFun:i0,x994d447e1eb39a8e993e;e277:S8:congPiCod:x83774d5525e9e22ed9e1,i1"
] [
]

private def e282 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae4312cb3a8953543291 e277

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e294:S9:betaPi:x1b74e03acbfc24aeb10e,x994d447e1eb39a8e993e;e295:S8:congPiCod:x83774d5525e9e22ed9e1,i0"
] [
]

private def e300 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ae4312cb3a8953543291 e295

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e315:S8:betaPi:x6eb2ca94a69500429c03,xf53fa47f7bbcf2b1a226;e316:S8:congAppFun:i0,x9c4e10a7ef594a772e44"
] [
]

private def e320 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_891d09513ed25836481a e316


private def e330 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_891d09513ed25836481a e258

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e340:S4:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e341:S4:congPiDom:i0,xb2dbf43f166cbfea2b22;e345:S8:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e346:S8:congPiDom:i2,xc537445f28d8d4cca5c8;e347:S7:congPiCod:x2dd7959c9c70a2b60a65,i3"
] [
]

private def e352 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1d87a96f2b7c06711d1a e347

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e354:S9:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e355:S8:congPiCod:x83774d5525e9e22ed9e1,i0;e356:S7:congPiCod:x2dd7959c9c70a2b60a65,i1"
] [
]

private def e360 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1d87a96f2b7c06711d1a e356


private def e369 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_891d09513ed25836481a e345

private def e384 : C 4 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e219),
      (e228),
      (e250),
      (e264),
      (e282),
      (e300),
      (e320),
      (e330),
      (e341),
      (e352),
      (e360),
      (e369)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_97b563172a2576259a9d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1130d986cdaa8ae543ee),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eaa393174e56d9d67fbe),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1c61a751d19fccbe9f25),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_49fba7b6c5e8b5262b60),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0cb7ec6fdb0f3ce1da8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_10a95161234be4137cb8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_23c295714063f000f778),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3cabd4940dfef6fad2dc)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e385:T4:convert:x97b563172a2576259a9d,x4119145459c228af2ee2,e190,e210,e384;e386:T4:const:x2006796238039c1078f5,e96;-;e391:T6:const:xefcf5258f7ac1893910c,e25;-;e394:T7:headType:;e395:T7:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i5,e200;e396:T6:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i4,i6;e397:T5:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e182,i7;e398:T4:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e170,i8",
  "e400:T8:var:;e401:T8:appElim:x8166ac455c0299126a55,xc537445f28d8d4cca5c8,i10,i10;e402:T9:var:;-;-;-;-;-;e418:T2:const:xd9099ae41a1c6a1cb998,e4;-",
  "e421:T5:const:xe3a893c7a843e5ac2bb2,i19;-;e424:T5:appElim:x4d3777bf319162c8167c,x39e100ccd2d3487475a1,e38,i21;e425:T4:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i16,i22;-;e428:T4:appElim:x253e56f88dcd44442e69,x5978e1f6d4b31cb31598,e35,e35;e429:T3:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e27,i25;e430:T2:piForm:xf2fe31c8ad7fb9f469ad,x773364d509161a7cfc0c,i24,i26;e431:T1:piForm:x773364d509161a7cfc0c,xcaa0d60aafab8cfbed82,e67,i27;e432:T0:piForm:x98d997835633e79202d9,x98028e4175e80d618ad2,e59,i28",
  "e434:T5:headType:;e435:T4:piForm:x08ae2de3ec478e9612f9,xd9099ae41a1c6a1cb998,e180,i30;-;e438:T4:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e180,e38;e447:T7:const:xa5f313e17bf6f92fda5d,e178;e449:T7:const:x604561302f0133e1fa78,e4;e451:T8:const:xefcf5258f7ac1893910c,e25;e452:T8:const:xd9099ae41a1c6a1cb998,e4;-;e455:T8:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,i38,e201",
  "e456:T7:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,i35,i39;e457:T8:lamIntro:xa8a040a7dc522e2a057b,i39,e201;-;e460:T8:const:x604561302f0133e1fa78,e4;e461:T9:const:xd9099ae41a1c6a1cb998,e4;e465:T10:const:xefcf5258f7ac1893910c,e25;e466:T10:const:xd9099ae41a1c6a1cb998,e4;e468:T10:var:;-;e470:T11:headType:",
  "e471:T12:headType:;e472:T11:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i49,i50;e473:T10:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i48,i51;e474:T9:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,i44,i52;e475:T8:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,i43,i53;e476:T9:const:x604561302f0133e1fa78,e4;-;-;e485:S7:betaPi:x6b8d1f60247d09005906,x2ce2edb4b4eedb8ccc70;e487:S7:congAppFun:i58,xcbf4e6c067473462d568",
  "e489:S7:congPiDom:i59,x1203c13d1887ce14099e;e497:S7:betaPi:x83774d5525e9e22ed9e1,xcbf4e6c067473462d568;e498:S7:congPiDom:i61,x1203c13d1887ce14099e;e510:S11:betaPi:x45c272d730f0d3958625,x45d62506e29fc638d0e0;e512:S11:congAppFun:i63,x59c08ee6f014bf50278f;e514:S11:congPiDom:i64,x10ee28f2198586a17486"
] [
  e388 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e170) (e386),
  e393 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a106cca66cedc9381f50) (e391) (e193) (e129),
  e404 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e401) (e402),
  e407 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e397) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e396) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e395) (e404),
  e409 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_829d34ed055491fc8049) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17e3225bd029e7954e69) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b2dbf43f166cbfea2b22) (e385) (e388) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e398) (e407),
  e411 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dc0a1ecca750ac550875) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7a613ef5ed8ed9189b26) (e409) (e35),
  e417 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_335242b771a931d18c5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_393305a5fb0280dd5557) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51057c62b6697d24bc8b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7877835337389544bbc) (e104) (e8) (e105),
  e420 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e96) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e417) (e418),
  e423 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d461a1d55d8dc5dbf48) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d5fa589a3479690f03fb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5aaee9d3e109177bbd8a) (e421) (e38),
  e427 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e15) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e30) (e425),
  e437 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_2d4461adb9d9d143309c 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83f6947922d32f6956b9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea6b374ede229d1c9ecf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_862456ee5c66cb024ed3) (e432) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e435) (e38),
  e454 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_080b3e8054ab88f6d427) (e451) (e452) (e400),
  e459 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_934d44f2c69c932c812c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6d1b1f43795bea026c0b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f8988b4fd8ce91cc6b6) (e447) (e197) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e456) (e457),
  e469 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_569df5ffff6700b41c37) (e465) (e466) (e468),
  e478 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e476) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e469) (e470),
  e480 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e394) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e475) (e478)
]

private def e520 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f89a04e9e55903ca034 e514

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e528:S11:betaPi:xdd4fc597f6a31798810d,x59c08ee6f014bf50278f;e529:S11:congPiDom:i0,x10ee28f2198586a17486"
] [
]

private def e534 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f89a04e9e55903ca034 e529

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e544:S12:betaPi:x49692e1c97df42c1bff3,x529046b42afab1ece74c;e546:S12:congAppFun:i0,x113e70a999abdfc8af82;e547:S11:congPiCod:x9528e48ce4f30ad868d8,i1"
] [
]

private def e552 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f89a04e9e55903ca034 e547

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e564:S12:betaPi:x7231169b8e7902d80314,x113e70a999abdfc8af82;e565:S11:congPiCod:x9528e48ce4f30ad868d8,i0"
] [
]

private def e570 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8f89a04e9e55903ca034 e565

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e586:S11:betaPi:x45c272d730f0d3958625,xabb7c7809fdccfdb450a;e587:S11:congAppFun:i0,x59c08ee6f014bf50278f"
] [
]

private def e591 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2fbd0f5f0a461768be99 e587


private def e601 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2fbd0f5f0a461768be99 e528

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e611:S7:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e612:S7:congPiDom:i0,xf7d548e0d1225ad9a487;e616:S11:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e617:S11:congPiDom:i2,xdd4fc597f6a31798810d"
] [
]

private def e620 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8b8a36e30e42b2eb5ee0 e617

private def e623 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dc3ba067c99f147889c5 e620

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e625:S12:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e626:S11:congPiCod:x9528e48ce4f30ad868d8,i0"
] [
]

private def e629 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8b8a36e30e42b2eb5ee0 e626

private def e631 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_dc3ba067c99f147889c5 e629


private def e640 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2fbd0f5f0a461768be99 e616

private def e655 : C 7 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e489),
      (e498),
      (e520),
      (e534),
      (e552),
      (e570),
      (e591),
      (e601),
      (e612),
      (e623),
      (e631),
      (e640)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a26ccbc43c62e9db86fa),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b0966d24d9214572e492),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_691a387d8bc815ed489d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a7027a83b80349e42818),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b84d72c2cce2694efc8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f29c17c840b5e5d4b60e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d60765672e81af45c05b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e8cb99bcdb2be85e0580),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4656384c22ee34ec5b6e)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e656:T7:convert:xa26ccbc43c62e9db86fa,x4119145459c228af2ee2,e459,e480,e655;e657:T7:const:x2006796238039c1078f5,e96;-;e660:T7:appElim:xd064c25dd26291905510,xf7d548e0d1225ad9a487,i0,i2;e662:T9:const:xefcf5258f7ac1893910c,e25;-;e665:T10:headType:;e666:T10:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i6,e470;e667:T9:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i5,i7;e668:T8:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e452,i8",
  "e669:T7:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e449,i9;e670:T11:var:;e671:T12:var:;-;-;e677:T7:lamIntro:x0a4c305bb1a5f667cf5a,i10,i14;-;-;e682:T6:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,e393,i17;e683:T5:piForm:x2006796238039c1078f5,x4c32bd4102c8f968b76a,e192,i18",
  "-;e686:T4:piForm:x773364d509161a7cfc0c,xcaa0d60aafab8cfbed82,e438,i20;e693:S5:betaPi:x987df36b061ff751f22f,xdf2b87470273901ca1be;e694:S4:congPiCod:xec32d668b8fa593f5c7b,i22;e696:S4:congPiDom:i23,x45c451439c89fe05394e;e710:S11:betaPi:x4ec2bf2a0236f1f4057c,x45d62506e29fc638d0e0;e712:S11:congSigmaDom:i25,x2f252033ccef6a6a834a"
] [
  e659 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e449) (e657),
  e664 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9acdc2547d221cd0d3fb) (e662) (e461) (e402),
  e673 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e670) (e671),
  e676 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e668) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e667) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e666) (e673),
  e679 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_12aafd3fb84d68eb5e35) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bb960f2613413e2bb082) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8fbebfcf326ba38e09cf) (e660) (e677) (e136),
  e681 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2dd7959c9c70a2b60a65) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (e679) (e136) (e400),
  e685 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e683) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e193) (e136)
]

private def e714 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_538d98d3a783141c3145 e712

private def e716 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cba7812ddc4a6f73e332 e714

private def e717 : S 7 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ecbf7cb3d7af9015ebfe) (e716)

private def e721 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2de7fa9b035b4e255e9a e717

private def e723 : S 7 :=
.congPiDom (e721) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0da5f01f0d39cb93bf5b)

private def e725 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4ddb1dffbfee801c13a8 e723

private def e728 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e3e65a231345908556b6 e725

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e744:S8:betaPi:x62e2c1e2e15bb0cda87a,x7b65a744163c056afd68;e745:S7:congPiCod:xb330d28c60b2071a7718,i0"
] [
]

private def e747 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4ddb1dffbfee801c13a8 e745

private def e749 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e3e65a231345908556b6 e747

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e761:S7:betaPi:xed88dce83fa3ae5d4c4a,x0a6554b81c57291f8b68;e762:S6:congPiCod:xd5fa589a3479690f03fb,i0;e763:S5:congPiCod:xdf5eab41788405863a3f,i1;e764:S4:congPiCod:x34be248bb535307ccc8f,i2"
] [
]

private def e777 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cba7812ddc4a6f73e332 e354

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e778:S7:congAppArg:x217f2116daf73b047b46,e777;e780:S7:congAppFun:i0,x22ad77ffd963c8335143;e782:S7:congAppFun:i1,xfe49995ad40e7fe41f4b"
] [
]

private def e784 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2de7fa9b035b4e255e9a e782

private def e785 : S 7 :=
.congPiDom (e784) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed88dce83fa3ae5d4c4a)

private def e787 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4ddb1dffbfee801c13a8 e785

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e789:S5:congPiDom:e787,x60598547ea1cb0eff57b;e790:S4:congPiCod:x34be248bb535307ccc8f,i0"
] [
]

private def e814 : C 4 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_598622703bafe79d0336
    ⟨#[
      (e696),
      (e728),
      (e749),
      (e764),
      (e790)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d0908c2be375c792a003),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b1070f0dd9bc08cd305b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1951d055dbde099fd477),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62552b4b242e344dc80c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_244f565cf9d68bf8ba33)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e815:T4:convert:xd0908c2be375c792a003,x98028e4175e80d618ad2,e437,e686,e814;e817:T5:appElim:x66831804f12017f8d9be,x987df36b061ff751f22f,e38,e38;e818:T4:lamIntro:x773364d509161a7cfc0c,e438,i1;e829:T6:const:xa5f313e17bf6f92fda5d,e178;e831:T7:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e199,e200;e832:T6:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e206,i4;e833:T7:lamIntro:xa8a040a7dc522e2a057b,i4,e200;-;-;-",
  "e844:S6:betaPi:xacd8c169f2e16d899549,x07a1d7b4a030d2d416f2;e846:S6:congAppFun:i10,xbde69173c4419f8ae739;e848:S6:congPiDom:i11,xefe83866804137d57c9a;e856:S6:betaPi:xd064c25dd26291905510,xbde69173c4419f8ae739;e857:S6:congPiDom:i13,xefe83866804137d57c9a;e868:S10:betaPi:xc1e8e1937ad893e05b3d,x05b075e7750afd998d8f;e870:S10:congAppFun:i15,xb6263f8b29eb9d152bde;e872:S10:congPiDom:i16,xc13f73b8e0ab8e0e344d"
] [
  e835 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_10a7446c0d8f0ebaa64d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e14821be2ed377dbf162) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_909ac403a7f3c146592b) (e829) (e193) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e832) (e833),
  e837 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e460) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e664) (e665),
  e839 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e185) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e669) (e837)
]

private def e878 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b4846281a088335b7df0 e872

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e885:S10:betaPi:x9528e48ce4f30ad868d8,xb6263f8b29eb9d152bde;e886:S10:congPiDom:i0,xc13f73b8e0ab8e0e344d"
] [
]

private def e891 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b4846281a088335b7df0 e886

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e900:S11:betaPi:x45c272d730f0d3958625,x1c1bdd3d0533bd5ac753;e902:S11:congAppFun:i0,x8f78989b8fc24f9becfc;e903:S10:congPiCod:x1b74e03acbfc24aeb10e,i1"
] [
]

private def e908 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b4846281a088335b7df0 e903

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e919:S11:betaPi:xdd4fc597f6a31798810d,x8f78989b8fc24f9becfc;e920:S10:congPiCod:x1b74e03acbfc24aeb10e,i0"
] [
]

private def e925 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b4846281a088335b7df0 e920

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e939:S10:betaPi:xc1e8e1937ad893e05b3d,x2c3a73b45b381f28af93;e940:S10:congAppFun:i0,xb6263f8b29eb9d152bde"
] [
]

private def e944 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f9cfb738c8fc19a975b e940


private def e954 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f9cfb738c8fc19a975b e885

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e964:S6:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e965:S6:congPiDom:i0,xb0bc6e0f7eb537607b14;e969:S10:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e970:S10:congPiDom:i2,x9528e48ce4f30ad868d8"
] [
]

private def e973 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e6541c90da06f467a65 e970

private def e975 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_943bd68fde80089171f3 e973

private def e977 : S 10 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (e616)

private def e980 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2e6541c90da06f467a65 e977

private def e982 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_943bd68fde80089171f3 e980


private def e991 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7f9cfb738c8fc19a975b e969

private def e1006 : C 6 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e848),
      (e857),
      (e878),
      (e891),
      (e908),
      (e925),
      (e944),
      (e954),
      (e965),
      (e975),
      (e982),
      (e991)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cc42122f21eb5817db67),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2045e79e7249a5399fc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_34aa7ce849737253b609),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83b33ce63e21ac84235e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_078d5db99c3080789ec4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ec70f146113bc672cd2c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f43127d26b61d99af11),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7c696c3540caa183e745),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a7075c16b3d065c9a190)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1007:T6:convert:xcc42122f21eb5817db67,x4119145459c228af2ee2,e835,e839,e1006;e1008:T6:const:x2006796238039c1078f5,e96;-;e1012:T9:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,e201,e665;e1013:T8:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,e454,i3;e1014:T7:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e197,i4;e1015:T6:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e206,i5;-;-;-",
  "-;e1025:T6:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i10,e136;e1026:T5:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,e184,i11;e1027:T4:piForm:x2006796238039c1078f5,x4c32bd4102c8f968b76a,e170,i12;-;e1051:T5:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e124,e185;e1052:T4:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e170,i15;e1053:T5:lamIntro:xa8a040a7dc522e2a057b,i15,e185;-;-",
  "e1058:T7:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i19,e202;-;-;-;e1068:S4:congAppFun:e215,x9c85be851750b97e18c4;e1070:S4:congPiDom:i24,xd8ca52afad2c41f0f5b6;e1078:S4:betaPi:x5978e1f6d4b31cb31598,x9c85be851750b97e18c4;e1079:S4:congPiDom:i26,xd8ca52afad2c41f0f5b6;e1089:S8:congPiDom:e242,xc4424e1bf70b466bc36b"
] [
  e1010 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e206) (e1008),
  e1017 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e468) (e670),
  e1020 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1014) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e1013) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e1012) (e1017),
  e1022 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3d6b467f5f5beac73941) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4eb4a452c334c2615b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b0bc6e0f7eb537607b14) (e1007) (e1010) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e1015) (e1020),
  e1024 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c0baa311465ed40bd5d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8184db7ce80ef02cc7e3) (e1022) (e129),
  e1033 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_c5746b0a816bb8bed278 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a9c4706e444f706d09ae) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fa6cce38c7d6acc47bb6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_081e4a2c9d6cb281bd08) (e136),
  e1055 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5b33b9fe7931fd8258ae) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76dc3e2382c3319235d6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_134b6fb901b45973d3cc) (e179) (e35) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e1052) (e1053),
  e1057 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a0ab55d78e9a771cb801) (e196) (e136),
  e1060 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e192) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e129) (e1058),
  e1062 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e206) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e1057) (e200),
  e1064 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e191) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e1060) (e1062)
]

private def e1095 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0061690cdbd6d0e48503 e1089

private def e1102 : S 8 :=
.congPiDom (e258) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c4424e1bf70b466bc36b)

private def e1107 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0061690cdbd6d0e48503 e1102

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1116:S9:congAppFun:e274,x93ab7058ba75994f43b7;e1117:S8:congPiCod:x83774d5525e9e22ed9e1,i0"
] [
]

private def e1122 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0061690cdbd6d0e48503 e1117

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1133:S9:betaPi:x1b74e03acbfc24aeb10e,x93ab7058ba75994f43b7;e1134:S8:congPiCod:x83774d5525e9e22ed9e1,i0"
] [
]

private def e1139 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0061690cdbd6d0e48503 e1134


private def e1156 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4550138b484ebc0def3d e316


private def e1166 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4550138b484ebc0def3d e258

private def e1176 : S 4 :=
.congPiDom (e340) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8285f5653fa68f00f7c1)

private def e1182 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e346

private def e1185 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a5e8eec2671e57dc5e40 e1182


private def e1189 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_229e35cff670fc723ba7 e355

private def e1191 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a5e8eec2671e57dc5e40 e1189


private def e1200 : S 4 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4550138b484ebc0def3d e345

private def e1215 : C 4 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e1070),
      (e1079),
      (e1095),
      (e1107),
      (e1122),
      (e1139),
      (e1156),
      (e1166),
      (e1176),
      (e1185),
      (e1191),
      (e1200)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9725e8a1d7cc252e4b48),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_03110f5c19bf7d6858ca),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c7e1957e491aa7700d3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e338820d8be943fbdcc1),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1123f76cb4ba10c4458b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_73d02ebce0a649ec1c82),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f546828750150b3e63cb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7f8f78d08d7ee16ea1f3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_45d871966da4c8500660)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1216:T4:convert:x9725e8a1d7cc252e4b48,x4119145459c228af2ee2,e1055,e1064,e1215;-;e1220:T6:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i1,e395;e1221:T5:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e38,i2;e1222:T4:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e170,i3;-;-;-;-;-",
  "e1235:T4:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i9,e124;-;-;e1240:T7:const:x985b848bba9a614cf854,i12;-;e1253:T11:const:xa5f313e17bf6f92fda5d,e178;e1255:T11:const:x604561302f0133e1fa78,e4;e1258:T12:const:xefcf5258f7ac1893910c,e25;-;e1261:T13:headType:",
  "e1262:T12:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,i18,i19;e1263:T11:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,i16,i20;e1264:T12:lamIntro:xa8a040a7dc522e2a057b,i20,i19;-;e1267:T12:const:x604561302f0133e1fa78,e4;e1268:T13:var:;e1273:T14:const:xefcf5258f7ac1893910c,e25;e1274:T14:var:;-;e1277:T15:headType:",
  "e1278:T16:headType:;e1279:T15:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i29,i30;e1280:T14:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i28,i31;e1281:T13:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,i25,i32;e1282:T12:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,i24,i33;e1283:T13:const:x604561302f0133e1fa78,e4;-;-;e1291:S11:betaPi:x45c272d730f0d3958625,x2eaee24c6d721e8df837;e1293:S11:congAppFun:i38,xbf0b42ff6dcf2ec7c357",
  "e1295:S11:congPiDom:i39,x41ec8ad9af135629075a;e1303:S11:betaPi:xdd4fc597f6a31798810d,xbf0b42ff6dcf2ec7c357;e1304:S11:congPiDom:i41,x41ec8ad9af135629075a;e1316:S15:betaPi:xe0c3f703fd96386a505a,x04a708e769f1cada2490;e1318:S15:congAppFun:i43,x5bd042cad00d92762eeb;e1320:S15:congPiDom:i44,xb11c4a0e38541eea8a3d"
] [
  e1219 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_545fb4a3c03c82a175c1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a106cca66cedc9381f50) (e391) (e129),
  e1225 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d03516a29f94fe310e7a 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ed88dce83fa3ae5d4c4a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e400) (e201) (e402),
  e1227 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1225) (e402),
  e1230 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1221) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e1220) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e395) (e1227),
  e1232 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1307b628e74cbf939cd4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fd75b7ede071eab44538) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8285f5653fa68f00f7c1) (e1216) (e388) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e1222) (e1230),
  e1234 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d2fe1eb531662373187) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3f8fd0cbbad6bfbc5baa) (e1232) (e35),
  e1237 : T 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 2 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e15) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e152) (e1235),
  e1239 : T 0 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 0 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_533cc6ec801233d934bf) (e4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e58) (e1237),
  e1242 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_569df5ffff6700b41c37) (e465) (e468),
  e1260 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76bf2a76d66e1cc66026) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61fc3a8b3c78d09a4d74) (e1258) (e671),
  e1266 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_64af5b445444686a5c1b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1a925027c30c7aa0f08e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a07dc1b333728044d11) (e1253) (e670) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e1263) (e1264),
  e1276 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7f6d5bd6ff0bc695995) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4161bc0bf24be3a461cb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c25088a06a13e54f031) (e1273) (e1274),
  e1285 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1283) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e1276) (e1277),
  e1287 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e470) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e1282) (e1285)
]

private def e1326 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4e4c2212e28383de0578 e1320

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1334:S15:betaPi:xfba61bf6e440845f7d28,x5bd042cad00d92762eeb;e1335:S15:congPiDom:i0,xb11c4a0e38541eea8a3d"
] [
]

private def e1340 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4e4c2212e28383de0578 e1335

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1350:S16:betaPi:x2827ee87c9cc3299d863,xdba10e79403fd13bc086;e1352:S16:congAppFun:i0,xf7cfa46f7db76f57a934;e1353:S15:congPiCod:x4161bc0bf24be3a461cb,i1"
] [
]

private def e1358 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4e4c2212e28383de0578 e1353

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1370:S16:betaPi:x582026b840a4a110fd09,xf7cfa46f7db76f57a934;e1371:S15:congPiCod:x4161bc0bf24be3a461cb,i0"
] [
]

private def e1376 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4e4c2212e28383de0578 e1371

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1392:S15:betaPi:xe0c3f703fd96386a505a,xcf6e488ca34133c21eec;e1393:S15:congAppFun:i0,x5bd042cad00d92762eeb"
] [
]

private def e1397 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3873d7fdbd922fa59bc1 e1393


private def e1407 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3873d7fdbd922fa59bc1 e1334

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1417:S11:congPiDom:e616,xae737ddffd302ed08e4b;e1421:S15:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e1422:S15:congPiDom:i1,xfba61bf6e440845f7d28"
] [
]

private def e1425 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_27440d7006e8e39c0ef0 e1422

private def e1428 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a066ab855802fa8251e e1425

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1430:S16:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e1431:S15:congPiCod:x4161bc0bf24be3a461cb,i0"
] [
]

private def e1434 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_27440d7006e8e39c0ef0 e1431

private def e1436 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6a066ab855802fa8251e e1434


private def e1445 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_3873d7fdbd922fa59bc1 e1421

private def e1460 : C 11 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e1295),
      (e1304),
      (e1326),
      (e1340),
      (e1358),
      (e1376),
      (e1397),
      (e1407),
      (e1417),
      (e1428),
      (e1436),
      (e1445)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b31fb8624571d1dbdf51),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_38c1bd6ff605c4962218),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ae3b5b38047dc61c577a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_13719a1c840214b42c1d),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_70490404d3333cb01311),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2a0cb1749a0799bead47),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_52e5c1de326864717292),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e43b9586a96899386b64),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1162139f9d51ac139563)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1461:T11:convert:xb31fb8624571d1dbdf51,x4119145459c228af2ee2,e1266,e1287,e1460;e1462:T11:const:x2006796238039c1078f5,e96;-;e1467:T13:const:xefcf5258f7ac1893910c,e25;-;e1470:T14:headType:;e1471:T14:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i5,e1277;e1472:T13:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i4,i6;e1473:T12:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e671,i7;e1474:T11:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e1255,i8",
  "e1475:T15:var:;e1476:T16:var:;-;-;-;-;e1486:T11:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i15,e1260;-;-;e1491:C7:refl:x4ad3369e214479b5de33",
  "e1492:C7:trans:i19,i19;e1493:C7:trans:i20,i19;e1494:C7:trans:i19,i20;e1495:C7:trans:i21,i22;e1499:S15:betaPi:x54dc23dc5e413d05a15a,x04a708e769f1cada2490"
] [
  e1464 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1255) (e1462),
  e1469 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2c7c8a4e5915c01ed88) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3908f8f49c168ed1366f) (e1467) (e1268),
  e1479 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_31719a6a14642750acdf 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e1471) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1475) (e1476),
  e1481 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1473) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e1472) (e1479),
  e1483 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e14fcdffd0f53534840) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62dd8bcf06ca111ab014) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ae737ddffd302ed08e4b) (e1461) (e1464) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e1474) (e1481),
  e1485 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_07be0ac46db11bdb1955) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98a1ce91c3d017104b16) (e1483) (e670),
  e1488 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e476) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e1242) (e1486),
  e1490 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_533cc6ec801233d934bf) (e394) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e200) (e1488)
]

private def e1505 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f718df0689a929ddfd46 e1499

private def e1506 : S 11 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_191afbc9f0ddb3d3b560) (e1505)

private def e1514 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_97aaeca0552493099608 e1506

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1515:C7:single:e1514;e1517:C7:refl:x36e39d84177ab80bd8dc;e1518:C7:trans:i0,i1;e1519:C7:trans:e1492,i2;e1520:C7:trans:i3,i1;e1521:C7:trans:e1495,i4;e1522:C7:trans:i5,i1;e1523:C7:trans:i6,i1;e1524:C7:trans:i1,i1;e1525:C7:trans:i8,i1",
  "e1526:C7:trans:i7,i9;e1527:C7:trans:e1493,i10;e1528:C7:trans:e1491,i11;e1529:C7:trans:e1491,i12;e1530:C7:trans:e1491,i13;e1531:S7:congPiDom:e611,x4b719c62ac4945a9a9fd;e1532:C7:single:i15;e1534:S8:congPiDom:e345,x8674e067976a706b153f;e1535:S7:congPiCod:xd064c25dd26291905510,i17;e1536:C7:single:i18",
  "e1538:S13:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9"
] [
]

private def e1540 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_972ce58c16e6699d959f e1538

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1541:S11:congAppArg:x41ad664cc9d0bc8d3f71,e1540;e1543:S11:congAppFun:i0,x9d932d644cf8fb9a7056;e1545:S11:congAppFun:i1,x4b1e71c3ed47088b16c9"
] [
]

private def e1552 : S 7 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_97aaeca0552493099608 e1545

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1553:C7:single:e1552;e1554:C7:trans:e1524,i0;e1555:C7:trans:e1517,e1524;e1556:C7:trans:i1,i2;e1557:C7:trans:i3,e1524;e1558:C7:trans:i4,e1517;e1559:C7:trans:i5,e1517;e1560:C7:trans:i6,e1525;e1561:C7:trans:e1525,i7;e1562:C7:trans:e1517,i8",
  "e1563:C7:trans:e1536,i9;e1564:C7:trans:e1532,i10;e1565:C7:trans:e1525,i2;e1566:C7:trans:i12,e1524;e1567:C7:trans:i13,e1517;e1568:C7:trans:i14,e1517;e1569:C7:trans:i15,e1525;e1570:C7:trans:e1525,i16;e1571:C7:trans:e1517,i17;e1572:C7:trans:e1517,i18",
  "e1573:C7:trans:e1517,i19;e1574:C7:symm:i20;e1575:C7:trans:i11,i21;e1576:C7:trans:e1530,i22;-;-;-;e1583:T7:appElim:x61babc0a06ef8aba8578,xed88dce83fa3ae5d4c4a,e1033,i26;-;-",
  "e1588:T4:appElim:x253e56f88dcd44442e69,xf76f44da44e23bb59ec9,i29,e35;-;e1592:T0:lamIntro:xc54e092a531a52cb9d31,e45,i31;-;-;-;e1599:X5:snoc:i34,x08ae2de3ec478e9612f9,i35;-;e1613:T8:const:x985b848bba9a614cf854,e1239;e1614:T10:const:x604561302f0133e1fa78,e4",
  "e1616:T11:const:xefcf5258f7ac1893910c,e25;-;e1628:T12:const:xa5f313e17bf6f92fda5d,e178;e1630:T13:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e1469,e1470;e1631:T12:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e1267,i43;e1632:T13:lamIntro:xa8a040a7dc522e2a057b,i43,e1470;-;e1637:T15:const:xefcf5258f7ac1893910c,e25;-;e1640:T17:headType:",
  "e1641:T16:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,e1278,i49;e1642:T15:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i48,i50;-;e1645:T14:const:x604561302f0133e1fa78,e4;-;-;e1653:S12:betaPi:x49692e1c97df42c1bff3,x5b8c833c31857d92fb59;e1655:S12:congAppFun:i56,x261b0a7e977e2c3c4659;e1657:S12:congPiDom:i57,x99ea5294be2f884453f0;e1665:S12:betaPi:x7231169b8e7902d80314,x261b0a7e977e2c3c4659",
  "e1666:S12:congPiDom:i59,x99ea5294be2f884453f0;e1677:S16:betaPi:x2827ee87c9cc3299d863,xb627d578e3c1e4e7e178;e1679:S16:congAppFun:i61,x4e3d7c1c1006f25751d7;e1681:S16:congPiDom:i62,x80d68258e583e1a9e367"
] [
  e1578 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ae4e86ba3e26a609c8e8 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4b719c62ac4945a9a9fd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4ad3369e214479b5de33) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_985b848bba9a614cf854) (e1240) (e1490) (e1576) (e197),
  e1580 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e862023f6427f8ee078d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_930fae39187e68e35805) (e1578) (e136),
  e1582 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f1aa4221da18ed3b0e04) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6164f46507e2b2c8afe0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a9c4706e444f706d09ae) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a6332aa2ce7a9469ad39) (e1580) (e136),
  e1585 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e1026) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e1025) (e1583),
  e1587 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f4cafb3b94c46d5d0f7e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d4fbfb61e55d7ad86d8e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_34be248bb535307ccc8f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb4f9a77b87f0c0b7) (e815) (e818) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e1027) (e1585),
  e1591 : T 1 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 1 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98028e4175e80d618ad2) (e44) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_caa0d60aafab8cfbed82) (e43) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e42) (e1588),
  e1594 : X 2 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_26391316ca27450931a7 0 (e0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e4) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e10),
  e1596 : X 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_26391316ca27450931a7 2 (e1594) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e41) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e116),
  e1598 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7090374f1485408a1741) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9980f8597757656a7bcd) (e34) (e180) (e35),
  e1605 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_c5746b0a816bb8bed278 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17ca19ca31c56aa1fa4b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_97884200b2b44ca92ef2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fcc4d0dd5b01c8644d2d) (e400),
  e1618 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2d3fa913461328c6fb13) (e1616) (e670),
  e1634 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dc77b7f58c08d7b303bd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_04735f7d68b59599a9d0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d6c55cfafd1b4e332ac7) (e1628) (e671) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e1631) (e1632),
  e1639 : T 15 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 15 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_870fc886e617ceca93bb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fba61bf6e440845f7d28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4161bc0bf24be3a461cb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a70f9a7b0df5dea21e7a) (e1637) (e1475),
  e1644 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1283) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e1274) (e1642),
  e1647 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1645) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e1639) (e1278),
  e1649 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e471) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e1644) (e1647)
]

private def e1687 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6600559170545587de4a e1681

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1694:S16:betaPi:x582026b840a4a110fd09,x4e3d7c1c1006f25751d7;e1695:S16:congPiDom:i0,x80d68258e583e1a9e367"
] [
]

private def e1700 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6600559170545587de4a e1695

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1710:S17:betaPi:xab39fa0a8aeb48aedc88,xc72564271bc81f108c48;e1712:S17:congAppFun:i0,xe753821a3bd9abba644a;e1713:S16:congPiCod:xfba61bf6e440845f7d28,i1"
] [
]

private def e1718 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6600559170545587de4a e1713

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1730:S17:betaPi:xfc3d478d0b3b56c9493c,xe753821a3bd9abba644a;e1731:S16:congPiCod:xfba61bf6e440845f7d28,i0"
] [
]

private def e1736 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6600559170545587de4a e1731

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1750:S16:betaPi:x2827ee87c9cc3299d863,x7ceed96ddd00a86f3b1f;e1751:S16:congAppFun:i0,x4e3d7c1c1006f25751d7"
] [
]

private def e1755 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_43d28a0acd53f5e1e628 e1751


private def e1765 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_43d28a0acd53f5e1e628 e1694

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1775:S12:congPiDom:e625,x484c678202d280223441;e1779:S16:congPiDom:e1430,x582026b840a4a110fd09"
] [
]

private def e1782 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0da367f9f18a8d6d42c6 e1779

private def e1785 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_52848050702c3f8f9ffe e1782

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1787:S17:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e1788:S16:congPiCod:xfba61bf6e440845f7d28,i0"
] [
]

private def e1791 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0da367f9f18a8d6d42c6 e1788

private def e1793 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_52848050702c3f8f9ffe e1791


private def e1802 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_43d28a0acd53f5e1e628 e1430

private def e1817 : C 12 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e1657),
      (e1666),
      (e1687),
      (e1700),
      (e1718),
      (e1736),
      (e1755),
      (e1765),
      (e1775),
      (e1785),
      (e1793),
      (e1802)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f63c10547cd51f202509),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e0ee76c49cbd9bed067),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_724c3ac97afbb2cab5b3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_65004c83f9e4c55a6e91),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9ab4ca1207224df5fefc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_921d10e4f27e89c13ebe),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_88b8c6479a011f0c71cc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_301fe0d95776243efd0a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcf869e19e664db2b6f8)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1818:T12:convert:xf63c10547cd51f202509,x4119145459c228af2ee2,e1634,e1649,e1817;e1819:T12:const:x2006796238039c1078f5,e96;-;e1823:T17:var:;-;-;-;-;e1833:T12:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i7,e1469;-",
  "-;e1838:C8:refl:xc5ba7a4778f22ff82536;e1839:C8:trans:i11,i11;e1840:C8:trans:i12,i11;e1841:C8:trans:i11,i12;e1842:C8:trans:i13,i14;e1846:S16:betaPi:x49be194a4dc8412ec4c3,xb627d578e3c1e4e7e178"
] [
  e1821 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1267) (e1819),
  e1826 : T 15 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_31719a6a14642750acdf 15 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e1279) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1476) (e1823),
  e1828 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1281) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e1280) (e1826),
  e1830 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d5e8be3735e3ce13cfc6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4934f69173f66062b0cf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_484c678202d280223441) (e1818) (e1821) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e1282) (e1828),
  e1832 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9ada5de9eed082d6fa2b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76bf2a76d66e1cc66026) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f87135c92b23769ae4cd) (e1830) (e671),
  e1835 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e1614) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e1618) (e1833),
  e1837 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_533cc6ec801233d934bf) (e200) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e201) (e1835)
]

private def e1852 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0c3f45c8e24618f7b5da e1846

private def e1853 : S 12 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_29aa7421e78a39247954) (e1852)

private def e1862 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a6946f2aff16be3786e3 e1853

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1863:C8:single:e1862;e1865:C8:refl:x33ede9a21babbb4ebb2b;e1866:C8:trans:i0,i1;e1867:C8:trans:e1839,i2;e1868:C8:trans:i3,i1;e1869:C8:trans:e1842,i4;e1870:C8:trans:i5,i1;e1871:C8:trans:i6,i1;e1872:C8:trans:i1,i1;e1873:C8:trans:i8,i1",
  "e1874:C8:trans:i7,i9;e1875:C8:trans:e1840,i10;e1876:C8:trans:e1838,i11;e1877:C8:trans:e1838,i12;e1878:C8:trans:e1838,i13;e1879:S8:congPiDom:e345,x85b22219c981ce04d3cb;e1880:C8:single:i15;e1882:S9:congPiDom:e354,x791c1b2aa321da11197f;e1883:S8:congPiCod:x83774d5525e9e22ed9e1,i17;e1884:C8:single:i18",
  "e1886:S14:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e1887:S13:congLam:i20;e1888:S12:congLam:i21;e1889:S12:congAppArg:x162e88e528008ba459e3,i22;e1891:S12:congAppFun:i23,xd23c1d437690dc3f73f8;e1893:S12:congAppFun:i24,x229a891f7ffca8d34e88"
] [
]

private def e1900 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a6946f2aff16be3786e3 e1893

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e1901:C8:single:e1900;e1902:C8:trans:e1872,i0;e1903:C8:trans:e1865,e1872;e1904:C8:trans:i1,i2;e1905:C8:trans:i3,e1872;e1906:C8:trans:i4,e1865;e1907:C8:trans:i5,e1865;e1908:C8:trans:i6,e1873;e1909:C8:trans:e1873,i7;e1910:C8:trans:e1865,i8",
  "e1911:C8:trans:e1884,i9;e1912:C8:trans:e1880,i10;e1913:C8:trans:e1873,i2;e1914:C8:trans:i12,e1872;e1915:C8:trans:i13,e1865;e1916:C8:trans:i14,e1865;e1917:C8:trans:i15,e1873;e1918:C8:trans:e1873,i16;e1919:C8:trans:e1865,i17;e1920:C8:trans:e1865,i18",
  "e1921:C8:trans:e1865,i19;e1922:C8:symm:i20;e1923:C8:trans:i11,i21;e1924:C8:trans:e1878,i22;-;-;-;e1931:T8:appElim:xd605eaa8fe553c607b85,x62e2c1e2e15bb0cda87a,e1605,i26;-;e1936:T11:const:xd9099ae41a1c6a1cb998,e4",
  "-;e1939:T11:appElim:x1be12aa05ec73bb85bd6,xdd4fc597f6a31798810d,i30,e670;-;-;e1945:T7:lamIntro:x0a4c305bb1a5f667cf5a,e669,i33;-;e1948:T7:appElim:x2dd7959c9c70a2b60a65,x83774d5525e9e22ed9e1,i35,e136;-;e1952:T8:const:xe3a893c7a843e5ac2bb2,e420;-",
  "-;-;e1959:C5:refl:xdf5eab41788405863a3f;e1960:C5:trans:i42,i42;e1961:C5:trans:i43,i42;e1962:C5:trans:i42,i43;e1963:C5:trans:i44,i45;e1964:C5:trans:i46,i43;e1965:C5:trans:i47,i42;e1966:C5:trans:i48,i42",
  "e1967:C5:trans:i49,i42;e1968:C5:trans:i44,i50;e1969:C5:trans:i42,i51;e1970:C5:single:e787;e1971:C5:trans:i43,i53;e1972:C5:trans:i54,i45;e1973:C5:trans:i55,i43;e1974:C5:trans:i56,i42;e1975:C5:trans:i57,i42;e1976:C5:trans:i58,i42",
  "e1977:C5:trans:i44,i59;e1978:C5:trans:i42,i60;e1980:C5:refl:x7c0c89ad0b017fadde47;e1981:C5:trans:i62,i62;e1982:C5:trans:i63,i62;e1983:C5:trans:i62,i63;e1984:C5:trans:i64,i65;e1985:C5:single:e725;e1987:C5:refl:x0ecba793d67340ee8669;e1988:C5:trans:i67,i68",
  "e1989:C5:trans:i63,i69;e1990:C5:trans:i70,i68;e1991:C5:trans:i66,i71;e1992:C5:trans:i72,i68;e1993:C5:trans:i73,i68;e1994:C5:trans:i68,i68;e1995:C5:trans:i75,i68;e1996:C5:trans:i68,i76;e1997:C5:single:e747;e1998:C5:trans:i78,i42",
  "e1999:C5:trans:i77,i79;e2000:C5:trans:i74,i80;e2001:C5:trans:i64,i81;e2002:C5:trans:i62,i82;e2003:C5:symm:i83;e2004:C5:trans:i61,i84;e2005:C5:trans:i52,i85;e2006:T5:convert:xdf5eab41788405863a3f,xf2fe31c8ad7fb9f469ad,i28,i41,i86;e2008:T5:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e182,e129;e2010:T6:appElim:x228c025175311fa31532,x3531df46ccfd426e0cca,e129,e129",
  "e2011:T5:lamIntro:x773364d509161a7cfc0c,i88,i89;-;-;-;e2019:C5:refl:xd437a127d0f7445243e9;e2020:C5:trans:i94,i94;e2022:C5:refl:x3a9ff2bec2f61b2f3ad4;e2023:C5:trans:i96,i96;e2024:C5:trans:i96,i97;e2026:S6:betaPi:x3531df46ccfd426e0cca,xe626b99f2ebcd044a331",
  "e2027:S5:congPiCod:x66831804f12017f8d9be,i99;e2028:C5:single:i100;e2029:C5:trans:i101,i94;e2030:C5:trans:i98,i102;e2031:C5:trans:i96,i103;e2032:C5:symm:i104;e2033:C5:trans:i95,i105;e2034:C5:trans:i95,i106;e2035:T5:convert:xd437a127d0f7445243e9,x773364d509161a7cfc0c,i90,i93,i107;-",
  "e2042:T5:appElim:x02c898a5fa9dca7e390e,xe0fc01b050238480a19c,e38,e38;e2050:T5:const:x985b848bba9a614cf854,e1239;-;e2062:T9:const:xa5f313e17bf6f92fda5d,e178;e2064:T10:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e1242,e470;e2065:T9:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e476,i114;e2066:T10:lamIntro:xa8a040a7dc522e2a057b,i114,e470;-;e2069:T13:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,e1261,e1470;e2070:T12:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,e1260,i118",
  "-;-;-;e2080:S9:betaPi:x5b15989a49ccca91be68,x9087af0e9d12aeec4897;e2082:S9:congAppFun:i123,x735ef1d9ff6596715241;e2084:S9:congPiDom:i124,x5ea488d80119d85fb11e;e2092:S9:betaPi:x1b74e03acbfc24aeb10e,x735ef1d9ff6596715241;e2093:S9:congPiDom:i126,x5ea488d80119d85fb11e"
] [
  e1926 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ae4e86ba3e26a609c8e8 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_85b22219c981ce04d3cb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c5ba7a4778f22ff82536) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_985b848bba9a614cf854) (e1613) (e1837) (e1924) (e452),
  e1928 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0188ae0dbcbf0ff20c0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98db67d507a1fd809b97) (e1926) (e400),
  e1930 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5c4dce489cb4d00a4a4a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e27d476541af3f543f0a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17ca19ca31c56aa1fa4b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6143b944aa0e33383a48) (e1928) (e400),
  e1934 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e683) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e682) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e681) (e1931),
  e1938 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_9ba4a5499b7761fa6764 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e1936) (e471) (e671),
  e1941 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1939) (e671),
  e1944 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e668) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e667) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e666) (e1941),
  e1947 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f9a03288a6b4e36d75e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_12aafd3fb84d68eb5e35) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bb960f2613413e2bb082) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8fbebfcf326ba38e09cf) (e660) (e1945) (e136),
  e1950 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_9ba4a5499b7761fa6764 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e452) (e201) (e402),
  e1954 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17ca19ca31c56aa1fa4b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_70f7ef556acd5c416422) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_97c2d1eebbbbc9b917d6) (e1952) (e400),
  e1956 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_59cd27e918c022ddb054 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1948) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8166ac455c0299126a55) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (e1950) (e1954),
  e1958 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e192) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e393) (e1956),
  e2013 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_9ba4a5499b7761fa6764 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e193) (e394) (e136),
  e2016 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_228c025175311fa31532) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5b278ab30204b8ec9708) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e63) (e129),
  e2018 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_59cd27e918c022ddb054 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e182) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d5fa589a3479690f03fb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (e2013) (e2016),
  e2037 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_9ba4a5499b7761fa6764 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e182) (e185) (e129),
  e2052 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_080b3e8054ab88f6d427) (e451) (e400),
  e2068 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f641cc0f9405458deb29) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f97843ba14fd1183e030) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a05d6e3c3a2642274834) (e2062) (e402) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e2065) (e2066),
  e2072 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1614) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e670) (e2070),
  e2074 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1255) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e1260) (e1261),
  e2076 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e201) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e2072) (e2074)
]

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2105:S13:betaPi:x95611ca681a21a51e857,xb1aa410e8bf1de9533c9;e2107:S13:congAppFun:i0,x6a8a7e2188ee7fa75bc7;e2109:S13:congPiDom:i1,x127c4ac5fa0f45047240"
] [
]

private def e2115 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_23391bd9f1fc45882749 e2109

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2122:S13:betaPi:xdea29f7c5b98576419ec,x6a8a7e2188ee7fa75bc7;e2123:S13:congPiDom:i0,x127c4ac5fa0f45047240"
] [
]

private def e2128 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_23391bd9f1fc45882749 e2123

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2138:S14:betaPi:xc5d79548c01c8a3a3b58,x64fc559da80cee27871e;e2140:S14:congAppFun:i0,xe01460434abc65b4405d;e2141:S13:congPiCod:x7231169b8e7902d80314,i1"
] [
]

private def e2146 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_23391bd9f1fc45882749 e2141

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2157:S14:betaPi:x4161bc0bf24be3a461cb,xe01460434abc65b4405d;e2158:S13:congPiCod:x7231169b8e7902d80314,i0"
] [
]

private def e2163 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_23391bd9f1fc45882749 e2158

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2178:S13:betaPi:x95611ca681a21a51e857,xd70922f920fc16383e18;e2179:S13:congAppFun:i0,x6a8a7e2188ee7fa75bc7"
] [
]

private def e2183 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_79f1931a446b99e0f0a5 e2179


private def e2193 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_79f1931a446b99e0f0a5 e2122

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2203:S9:congPiDom:e354,xf20a6d81f8e720069564;e2207:S13:congPiDom:e1538,xdea29f7c5b98576419ec;e2208:S12:congPiCod:xcffb21ceac07a1eabacf,i1"
] [
]

private def e2213 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e808daf2beeadc4a8a54 e2208

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2215:S13:congPiCod:x7231169b8e7902d80314,e1886;e2216:S12:congPiCod:xcffb21ceac07a1eabacf,i0"
] [
]

private def e2220 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e808daf2beeadc4a8a54 e2216


private def e2229 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_79f1931a446b99e0f0a5 e1538

private def e2244 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2084),
      (e2093),
      (e2115),
      (e2128),
      (e2146),
      (e2163),
      (e2183),
      (e2193),
      (e2203),
      (e2213),
      (e2220),
      (e2229)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_87d54a37eb97586c054a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_627152127aa5a1d3ed09),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ceaabdd4f07b6ead22f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_74f7fac71c5c1ed9748e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eff79e4619f36cfef651),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_647447e52d438994c23a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bcbe4218c71e18515d48),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_78785fcc4def66caa811),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_72eb35264d6e47b87e2f)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2245:T9:convert:x87d54a37eb97586c054a,x4119145459c228af2ee2,e2068,e2076,e2244;e2246:T9:const:x2006796238039c1078f5,e96;-;e2250:T12:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,e471,e1261;e2251:T11:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,e1618,i3;e2252:T10:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e468,i4;e2253:T9:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e476,i5;-;-;-",
  "-;e2263:T9:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i10,e1242;-;-;e2268:C5:refl:x461e8cee6b1373d9e951;e2269:C5:trans:i14,i14;e2270:C5:trans:i15,i14;e2271:C5:trans:i14,i15;e2272:C5:trans:i16,i17;e2276:S13:betaPi:xc8638f278f80e5d97b6d,xb1aa410e8bf1de9533c9",
  "e2278:S13:congSigmaDom:i19,x61f6c306fcb0ca95d8bd"
] [
  e2248 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e476) (e2246),
  e2256 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_31719a6a14642750acdf 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e2250) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1268) (e1274),
  e2258 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e2252) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e2251) (e2256),
  e2260 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c695eb54b7cc8e9c75ac) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5c79f831ff6780d97e6a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f20a6d81f8e720069564) (e2245) (e2248) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e2253) (e2258),
  e2262 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ea1e3fac1bfec3c93c52) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e056103386ad05d9d9f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fdb774c933f510e82df2) (e2260) (e402),
  e2265 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e449) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e2052) (e2263),
  e2267 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_533cc6ec801233d934bf) (e434) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e185) (e2265)
]

private def e2280 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_972ce58c16e6699d959f e2278

private def e2282 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_538d98d3a783141c3145 e2280

private def e2283 : S 9 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_40a22d627d794fdea332) (e2282)

private def e2293 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7564b6fd02b1976a0ca0 e2283

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2294:C5:single:e2293;e2296:C5:refl:x26ee3f209c1876b5f825;e2297:C5:trans:i0,i1;e2298:C5:trans:e2269,i2;e2299:C5:trans:i3,i1;e2300:C5:trans:e2272,i4;e2301:C5:trans:i5,i1;e2302:C5:trans:i6,i1;e2303:C5:trans:i1,i1;e2304:C5:trans:i8,i1",
  "e2305:C5:trans:i7,i9;e2306:C5:trans:e2270,i10;e2307:C5:trans:e2268,i11;e2308:C5:trans:e2268,i12;e2309:C5:trans:e2268,i13;e2310:S5:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e2311:S5:congPiDom:i15,x9fcf0ff59459b690f63c;e2312:C5:single:i16;e2314:S6:congPiDom:e964,xa7fda13cee0405dc6acc;e2315:S5:congPiCod:x5978e1f6d4b31cb31598,i18",
  "e2316:C5:single:i19"
] [
]

private def e2319 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_538d98d3a783141c3145 e616

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2320:S9:congAppArg:xcffd3e046792f065c8fc,e2319;e2322:S9:congAppFun:i0,xb922f34162f17a4b8f47;e2324:S9:congAppFun:i1,xde5d77193b5d46534d17"
] [
]

private def e2331 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7564b6fd02b1976a0ca0 e2324

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2332:C5:single:e2331;e2333:C5:trans:e2303,i0;e2334:C5:trans:e2296,e2303;e2335:C5:trans:i1,i2;e2336:C5:trans:i3,e2303;e2337:C5:trans:i4,e2296;e2338:C5:trans:i5,e2296;e2339:C5:trans:i6,e2304;e2340:C5:trans:e2304,i7;e2341:C5:trans:e2296,i8",
  "e2342:C5:trans:e2316,i9;e2343:C5:trans:e2312,i10;e2344:C5:trans:e2304,i2;e2345:C5:trans:i12,e2303;e2346:C5:trans:i13,e2296;e2347:C5:trans:i14,e2296;e2348:C5:trans:i15,e2304;e2349:C5:trans:e2304,i16;e2350:C5:trans:e2296,i17;e2351:C5:trans:e2296,i18",
  "e2352:C5:trans:e2296,i19;e2353:C5:symm:i20;e2354:C5:trans:i11,i21;e2355:C5:trans:e2309,i22;-;-;e2360:T5:appElim:x239f353501371dc9d8d5,xaed4d1d7a8829a0d2003,i25,e38;e2372:T5:const:xa5f313e17bf6f92fda5d,e178;e2374:T6:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e393,e394;e2375:T5:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e192,i28",
  "-;-;e2381:T5:const:x2006796238039c1078f5,e96;e2382:T5:idForm:x2006796238039c1078f5,e192,i32,i32;e2395:T10:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e469,e470;e2396:T9:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e476,i34;e2397:T10:lamIntro:xa8a040a7dc522e2a057b,i34,e470;-;e2400:T12:const:xd9099ae41a1c6a1cb998,e4;-",
  "e2403:T12:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i39,e2069;e2404:T11:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e1936,i40;e2405:T10:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e1614,i41;-;-;e2413:S9:congAppFun:e2080,xee4b4bc2b1b457aa2b69;e2415:S9:congPiDom:i45,x64a86bb6eb266f06b65c;e2423:S9:betaPi:x1b74e03acbfc24aeb10e,xee4b4bc2b1b457aa2b69;e2424:S9:congPiDom:i47,x64a86bb6eb266f06b65c;e2434:S13:congPiDom:e2107,xc58455b5ba0a53dacf80"
] [
  e2357 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ae4e86ba3e26a609c8e8 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9fcf0ff59459b690f63c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_461e8cee6b1373d9e951) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_985b848bba9a614cf854) (e2050) (e2267) (e2355) (e182),
  e2359 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7eeedd0811a95e719cf0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3c96f92eef446f5a21f0) (e2357) (e38),
  e2377 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_2e319dea3ae00cbdfc4c 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a8a040a7dc522e2a057b) (e2374) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1948),
  e2379 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e3448fcfbfc15df845eb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7b56f50a9e2725fcd6bd) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8bdce492097ea624b89b) (e2372) (e182) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e2375) (e2377),
  e2399 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_751bfde0b4260891da38) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9b240d35d80d4a4fe3e7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a05d6e3c3a2642274834) (e2062) (e461) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e2396) (e2397),
  e2402 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76bf2a76d66e1cc66026) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_61fc3a8b3c78d09a4d74) (e1258) (e2400) (e671),
  e2407 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1255) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e2402) (e1261),
  e2409 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e201) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e2405) (e2407)
]

private def e2440 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6cbb727ebce228e10c62 e2434

private def e2447 : S 13 :=
.congPiDom (e2122) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c58455b5ba0a53dacf80)

private def e2452 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6cbb727ebce228e10c62 e2447

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2461:S14:congAppFun:e2138,x665a3e380d3a2d899c9c;e2462:S13:congPiCod:x7231169b8e7902d80314,i0"
] [
]

private def e2467 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6cbb727ebce228e10c62 e2462

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2478:S14:betaPi:x4161bc0bf24be3a461cb,x665a3e380d3a2d899c9c;e2479:S13:congPiCod:x7231169b8e7902d80314,i0"
] [
]

private def e2484 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6cbb727ebce228e10c62 e2479


private def e2501 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6c43c7d7b6ed41dd786 e2179


private def e2511 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6c43c7d7b6ed41dd786 e2122

private def e2521 : S 9 :=
.congPiDom (e354) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_710a59007b7542d7678d)

private def e2527 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31947c65a2a6495c4727 e2207

private def e2530 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f9a2f730bdb47a92c67 e2527


private def e2534 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_31947c65a2a6495c4727 e2215

private def e2536 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4f9a2f730bdb47a92c67 e2534


private def e2545 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c6c43c7d7b6ed41dd786 e1538

private def e2560 : C 9 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2415),
      (e2424),
      (e2440),
      (e2452),
      (e2467),
      (e2484),
      (e2501),
      (e2511),
      (e2521),
      (e2530),
      (e2536),
      (e2545)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_663971c431f7b9343b85),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a556a65906f8126b760),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_883211e94de1c26c1d8f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79fdbb684ac481d255b0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_007b8e0efd2ebb6dd7f7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4b8d4cd82f979827b6cd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e60fdf7a394802c067a7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77647c00fe475f7789af),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9accc4e79a3e2ff37a37)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2561:T9:convert:x663971c431f7b9343b85,x4119145459c228af2ee2,e2399,e2409,e2560;-;e2565:T11:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i1,e2250;e2566:T10:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e466,i2;e2567:T9:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e476,i3;-;-;e2572:T9:appElim:x9e056103386ad05d9d9f,xe1af6e7edc413b12fa5e,i6,e402;e2573:T9:appElim:xfbbb0e4b0a564785241a,x1b74e03acbfc24aeb10e,i7,e402;e2583:T12:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e2402,e1261",
  "e2584:T11:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e1255,i9;e2585:T12:lamIntro:xa8a040a7dc522e2a057b,i9,e1261;-;e2588:T13:const:xd9099ae41a1c6a1cb998,e4;e2589:T14:const:xd9099ae41a1c6a1cb998,e4;-;e2592:T14:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i15,e1279;e2593:T13:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,i13,i16;e2594:T12:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e1267,i17;-",
  "-;e2602:S11:congAppFun:e1291,x5bdd1e17673ce0f75bdf;e2604:S11:congPiDom:i21,x92bba17c87e4b41321b1;e2612:S11:betaPi:xdd4fc597f6a31798810d,x5bdd1e17673ce0f75bdf;e2613:S11:congPiDom:i23,x92bba17c87e4b41321b1;e2624:S15:congPiDom:e1318,xbe5942e5bb6da3088f9a"
] [
  e2564 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2d3fa913461328c6fb13) (e1616) (e1936) (e670),
  e2569 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e2566) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e2565) (e2256),
  e2571 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_88676061acefbc8ddbc3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b6ce7161b08760328ab3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_710a59007b7542d7678d) (e2561) (e2248) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e2567) (e2569),
  e2587 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_666879a68435b8f3af1e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6742237bedff94982b1a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9a07dc1b333728044d11) (e1253) (e1936) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e2584) (e2585),
  e2591 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d7f6d5bd6ff0bc695995) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4161bc0bf24be3a461cb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c25088a06a13e54f031) (e1273) (e2589) (e1274),
  e2596 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1283) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e2591) (e1277),
  e2598 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e470) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e2594) (e2596)
]

private def e2630 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfef8750d51f8becb75a e2624

private def e2637 : S 15 :=
.congPiDom (e1334) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_be5942e5bb6da3088f9a)

private def e2642 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfef8750d51f8becb75a e2637

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2651:S16:congAppFun:e1350,x964c5aee82e7e9b0ab8b;e2652:S15:congPiCod:x4161bc0bf24be3a461cb,i0"
] [
]

private def e2657 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfef8750d51f8becb75a e2652

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2668:S16:betaPi:x582026b840a4a110fd09,x964c5aee82e7e9b0ab8b;e2669:S15:congPiCod:x4161bc0bf24be3a461cb,i0"
] [
]

private def e2674 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_bfef8750d51f8becb75a e2669


private def e2691 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0fcc1be863734a8d69ce e1393


private def e2701 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0fcc1be863734a8d69ce e1334

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2711:S11:congPiDom:e616,x16fb9b9234d0921c511a;e2715:S14:congPiCod:x884e16e956dc1f1d6b73,e1422"
] [
]

private def e2720 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_18404aa47dac930111fb e2715

private def e2722 : S 14 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_884e16e956dc1f1d6b73) (e1431)

private def e2726 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_18404aa47dac930111fb e2722


private def e2735 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0fcc1be863734a8d69ce e1421

private def e2750 : C 11 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e2604),
      (e2613),
      (e2630),
      (e2642),
      (e2657),
      (e2674),
      (e2691),
      (e2701),
      (e2711),
      (e2720),
      (e2726),
      (e2735)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e366c07a048a04d3ec25),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_778b199b0011fe8e6451),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_adcc274ab8dbca979d3a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f5445c957250517348f0),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b9821285862b0bda658a),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_745b16ee83aeae689326),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_234bf4a8dbc5a4f3840f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fbbaae831bb747be74fd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e6425eecefd6582ea0f)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2751:T11:convert:xe366c07a048a04d3ec25,x4119145459c228af2ee2,e2587,e2598,e2750;-;e2755:T13:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i1,e1471;e2756:T12:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e2400,i2;e2757:T11:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e1255,i3;-;-;-;e2764:T10:sigmaForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e468,i7;-",
  "-;e2769:T9:appElim:xc0a8059ef18533e64de8,x1b74e03acbfc24aeb10e,e2572,e402;-;e2772:T6:piForm:x4a10d05001729d7b3c6c,xe3a893c7a843e5ac2bb2,i10,i12;e2773:T5:piForm:x2006796238039c1078f5,x5a51f25a7a3963dd1f51,e2382,i13;e2774:C5:refl:x26efdef18799a1de1c80;e2775:C5:trans:i15,i15;e2776:C5:trans:i16,i15;e2777:C5:trans:i15,i16;e2778:C5:trans:i17,i18",
  "e2779:S6:congLam:e721;e2780:S5:congLam:i20;e2782:S5:congAppFun:i21,x10a09856ff4a49f9d49f"
] [
  e2754 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2c7c8a4e5915c01ed88) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3908f8f49c168ed1366f) (e1467) (e2588) (e1268),
  e2759 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e2756) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e2755) (e1479),
  e2761 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_edcb38e2634ea786954c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_496e5090309a24e2fa02) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_16fb9b9234d0921c511a) (e2751) (e1464) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e2757) (e2759),
  e2763 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83b9f0793c77d3bea448) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1bed53fd97751c172144) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9abc6b284815d2deb6d8) (e2761) (e670),
  e2766 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e454) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e2573) (e2764),
  e2768 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf8070e9d113728028a7) (e206) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_946dc3150b84a1d0455f) (e197) (e2766),
  e2771 : T 7 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 7 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e449) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e454) (e2769)
]

private def e2786 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7553238cdcf15bb24f82 e2782

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2787:C5:single:e2786;e2789:C5:refl:x7a1ba31949d671fdfabb;e2790:C5:trans:i0,i1;e2791:C5:trans:e2775,i2;e2792:C5:trans:i3,i1;e2793:C5:trans:e2778,i4;e2794:C5:trans:i5,i1;e2795:C5:trans:i6,i1;e2796:C5:trans:i7,i1;e2798:S5:betaPi:x609ac3ff646e706686bf,x10a09856ff4a49f9d49f"
] [
]

private def e2800 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7553238cdcf15bb24f82 e2798

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2801:C5:single:e2800;e2803:C5:refl:xcf95ba5c6801766bcbbe;e2804:C5:trans:i1,i1;e2805:C5:trans:i2,i1;e2806:C5:trans:i1,i2;e2807:C5:trans:i3,i4;e2808:C5:trans:i5,i2;e2809:C5:trans:i6,i1;e2810:C5:trans:i7,i1;e2811:C5:trans:i0,i8",
  "e2812:C5:trans:e2796,i9;e2813:C5:trans:i10,i2;e2815:S5:betaPi:xc756d1dfe529f1390b67,x218f8a3f63c144b68e0e;e2816:S5:congPiDom:i12,x590e22d9754db26b510b;e2817:C5:single:i13;e2819:C5:refl:xb53c810006d25564efd4;e2820:C5:trans:i15,i15;e2821:C5:trans:i16,i15;e2822:C5:trans:i15,i16;e2823:C5:trans:i17,i18",
  "e2824:C5:trans:i19,i16;e2825:C5:trans:i20,i15;e2826:C5:trans:i21,i16"
] [
]

private def e2827 : checkingDecoder.Code 5 :=
.inherited (.declared ⟨2, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 8)
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `Generated.VectorTree]⟩)

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2828:S5:root:e2827;e2829:S5:congPiDom:i0,x590e22d9754db26b510b;e2830:C5:single:i1;e2832:C5:refl:xe35e4380317e2c3a8573;e2833:C5:trans:i3,i3;e2834:C5:trans:i3,i4;e2835:C5:trans:i2,i5;e2836:C5:trans:e2826,i6;e2837:C5:trans:e2817,i7;e2838:C5:trans:e2813,i8",
  "e2839:C5:trans:i4,i3;e2840:C5:trans:i10,i5;e2844:S15:betaPi:x594743e84f53f26f38d9,x04a708e769f1cada2490"
] [
]

private def e2849 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f718df0689a929ddfd46 e2844

private def e2850 : S 11 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_89580daa48d31b02a998) (e2849)

private def e2852 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_cdd44c8b4cce6bbfe196 e2850

private def e2854 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_538d98d3a783141c3145 e2852

private def e2857 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b808939710aa4128aab5 e2854

private def e2859 : S 9 :=
.congPiDom (e2857) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3fc8d476f3d1cdbed7b2)

private def e2865 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35318920bc841333723b e2859

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2866:C5:single:e2865;e2868:C5:refl:xd3b4543cd697ec854ea4;e2869:C5:trans:i0,i1;e2870:C5:trans:e2833,i2;e2871:C5:trans:i3,i1;e2872:C5:trans:e2840,i4;e2873:C5:trans:i5,i1;e2874:C5:trans:i6,i1;e2875:C5:trans:i7,i1;e2877:S9:betaPi:x27464905b7c9e25b5808,x6ec5fb851516271acc72",
  "e2878:S9:congAppFun:i9,x46822c41966942c14476;e2879:S9:congPiDom:i10,x3fc8d476f3d1cdbed7b2"
] [
]

private def e2884 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35318920bc841333723b e2879

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2885:C5:single:e2884;e2887:C5:refl:x9255fd935307a604ca1b;e2888:C5:trans:i1,i1;e2889:C5:trans:i2,i1;e2890:C5:trans:i1,i2;e2891:C5:trans:i3,i4;e2892:C5:trans:i5,i2;e2893:C5:trans:i6,i1;e2894:C5:trans:i7,i1;e2895:C5:trans:i0,i8",
  "e2896:C5:trans:e2875,i9;e2897:C5:trans:i10,i1;e2899:S9:betaPi:x5adfc8eb7bed50da2637,x46822c41966942c14476;e2900:S9:congPiDom:i12,x3fc8d476f3d1cdbed7b2"
] [
]

private def e2905 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35318920bc841333723b e2900

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2906:C5:single:e2905;e2908:C5:refl:x4c7609df0e397fe651db;e2909:C5:trans:i1,i1;e2910:C5:trans:i2,i1;e2911:C5:trans:i1,i2;e2912:C5:trans:i3,i4;e2913:C5:trans:i5,i2;e2914:C5:trans:i6,i1;e2915:C5:trans:i7,i1;e2916:C5:trans:i0,i8",
  "e2917:C5:trans:e2897,i9;e2921:S16:betaPi:x39306cadb49099a47204,xb627d578e3c1e4e7e178"
] [
]

private def e2926 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0c3f45c8e24618f7b5da e2921

private def e2927 : S 12 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_029f9f6fb964ef1b224d) (e2926)

private def e2929 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_6e08ba02a3e98eac0c7d e2927

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2930:S11:congLam:e2929;e2931:S10:congLam:i0;e2933:S10:congAppFun:i1,x29e6362be00331af1526"
] [
]

private def e2936 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f61ed449d0aac85a48d2 e2933

private def e2941 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35318920bc841333723b e2936

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2942:C5:single:e2941;e2944:C5:refl:x17586771862154019ed3;e2945:C5:trans:i0,i1;e2946:C5:trans:e2909,i2;e2947:C5:trans:i3,i1;e2948:C5:trans:e2912,i4;e2949:C5:trans:i5,i1;e2950:C5:trans:i6,i1;e2951:C5:trans:i1,i1;e2952:C5:trans:i7,i8",
  "e2954:S10:betaPi:x3e99e1224e0d3eeedb75,x29e6362be00331af1526"
] [
]

private def e2956 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f61ed449d0aac85a48d2 e2954

private def e2961 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_35318920bc841333723b e2956

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2962:C5:single:e2961;e2964:C5:refl:xf6a644c0dec798c7b10d;e2965:C5:trans:i1,i1;e2966:C5:trans:i2,i1;e2967:C5:trans:i1,i2;e2968:C5:trans:i3,i4;e2969:C5:trans:i5,i2;e2970:C5:trans:i6,i2;e2971:C5:trans:i7,i1;e2972:C5:trans:i0,i8",
  "e2973:C5:trans:e2952,i9;e2974:C5:trans:i3,i1;e2975:C5:trans:i11,i1;e2976:C5:trans:i10,i12;e2978:S10:betaPi:xe2996380163014b61aad,xea88a7740a9a37ab967b"
] [
]

private def e2984 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_462348ee9140dbb88a9f e2978

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e2985:C5:single:e2984;e2987:C5:refl:xfd5866b3444065396781;e2988:C5:trans:i1,i1;e2989:C5:trans:i2,i1;e2990:C5:trans:i1,i2;e2991:C5:trans:i3,i4;e2992:C5:trans:i5,i2;e2993:C5:trans:i6,i2;e2994:C5:trans:i3,i1;e2995:C5:trans:i8,i1",
  "e2996:C5:trans:i7,i9"
] [
]

private def e2997 : checkingDecoder.Code 10 :=
.inherited (.declared ⟨3, [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 2,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 3,
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
         (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.sigma
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 13)
           (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.var 1))))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.id
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero)
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `CumulativeTower.Nat.zero),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
   (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.lam
     (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.head
       (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower.Head.sort
         (Mettapedia.TypeTheory.UniverseLevel.LevelExpr.param 0)))),
 Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.const `Generated.VectorTree]⟩)

private def e2998 : S 10 :=
.root (e2997)

private def e3004 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_462348ee9140dbb88a9f e2998

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3005:C5:single:e3004;e3007:C5:refl:x25009a4c2fb538234601;e3008:C5:trans:i1,i1;e3009:C5:trans:i2,i1;e3012:S10:betaPi:x6cbfa5d3ff61ebec5de7,x4a335c7ece839d5c562e;e3013:S10:congAppFun:i4,x05b075e7750afd998d8f"
] [
]

private def e3016 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9e22d29f9f9385c7f280 e3013

private def e3022 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_462348ee9140dbb88a9f e3016

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3023:C5:single:e3022;e3025:C5:refl:x6ac97d2ff5af659ad965;e3026:C5:trans:i1,i1;e3027:C5:trans:i0,i2;e3028:C5:trans:e3009,i3;e3029:C5:trans:i4,i1;e3031:S10:betaPi:x75c73bddaf7354128cd3,x05b075e7750afd998d8f"
] [
]

private def e3033 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_9e22d29f9f9385c7f280 e3031

private def e3039 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_462348ee9140dbb88a9f e3033

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3040:C5:single:e3039;e3042:C5:refl:x9431f8f78f88afb776ee;e3043:C5:trans:i1,i1;e3044:C5:trans:i0,i2;e3045:C5:trans:e3029,i3;e3046:C5:trans:i4,i1;e3048:S10:betaPi:xaf8ad7f9086ca6aeae35,x2c3a73b45b381f28af93;e3049:S10:congAppFun:i6,x240a2c2eaf38b3fbd963"
] [
]

private def e3055 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_462348ee9140dbb88a9f e3049

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3056:C5:single:e3055;e3058:C5:refl:x9b43daa231c19a528ed6;e3059:C5:trans:i1,i1;e3060:C5:trans:i0,i2;e3061:C5:trans:e3046,i3;e3062:C5:trans:i2,i1;e3063:C5:trans:i1,i2;e3064:C5:trans:i5,i6;e3065:C5:trans:i7,i2;e3066:C5:trans:i8,i1",
  "e3067:C5:trans:i9,i1;e3068:C5:trans:i4,i10;e3070:S10:betaPi:x70e1b7a570a480b07790,x240a2c2eaf38b3fbd963"
] [
]

private def e3076 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_462348ee9140dbb88a9f e3070

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3077:C5:single:e3076;e3079:C5:refl:xc9875f31c0596b2c3e56;e3080:C5:trans:i1,i1;e3081:C5:trans:i2,i1;e3082:C5:trans:i1,i2;e3083:C5:trans:i3,i4;e3084:C5:trans:i5,i2;e3085:C5:trans:i6,i1;e3086:C5:trans:i7,i1;e3087:C5:trans:i1,i8",
  "e3088:C5:trans:i0,i9;e3089:C5:trans:e3068,i10;e3090:C5:trans:e3005,i11;e3091:C5:trans:e2996,i12;e3092:C5:trans:e2985,i13;e3093:C5:trans:e2976,i14;e3094:C5:trans:e2917,i15;e3095:C5:trans:e2839,i16;e3096:C5:trans:e2832,i17;e3097:C5:trans:e2832,i18",
  "e3100:S9:congAppFun:e2854,x9dcc403caa19d1550c37"
] [
]

private def e3105 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1579588d0e095b1b3315 e3100

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3106:C5:single:e3105;e3108:C5:refl:xa5e31dabb2db3b85ec88;e3109:C5:trans:i0,i1;e3110:C5:trans:e3080,i2;e3111:C5:trans:i3,i1;e3112:C5:trans:e3083,i4;e3113:C5:trans:i5,i1;e3114:C5:trans:i6,i1;e3115:C5:trans:i7,i1;e3116:S9:betaPi:x27464905b7c9e25b5808,x9dcc403caa19d1550c37"
] [
]

private def e3121 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1579588d0e095b1b3315 e3116

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3122:C5:single:e3121;e3124:C5:refl:xcd3cb68d774f500269e6;e3125:C5:trans:i1,i1;e3126:C5:trans:i2,i1;e3127:C5:trans:i1,i2;e3128:C5:trans:i3,i4;e3129:C5:trans:i5,i2;e3130:C5:trans:i6,i1;e3131:C5:trans:i7,i1;e3132:C5:trans:i0,i8",
  "e3133:C5:trans:e3115,i9;e3134:C5:trans:i10,i1;e3136:S9:betaPi:x172996fa501b9c5b9ab2,x46822c41966942c14476;e3137:S8:congPiCod:x2d821023292d61e4b929,i12;e3138:S7:congPiCod:x9f9a03288a6b4e36d75e,i13;e3139:S6:congPiCod:x48e78ba2c6a07ecc60f9,i14;e3140:S5:congPiCod:xa2fa25f72f21de9dabb3,i15;e3141:C5:single:i16;e3143:C5:refl:x77fa287af0ca7b3d7c47;e3144:C5:trans:i18,i18",
  "e3145:C5:trans:i19,i18;e3146:C5:trans:i18,i19;e3147:C5:trans:i20,i21;e3148:C5:trans:i22,i19;e3149:C5:trans:i23,i18;e3150:C5:trans:i24,i18;e3151:C5:trans:i17,i25;e3152:C5:trans:i11,i26;e3153:C5:trans:e3081,i27;e3154:C5:trans:e3079,i28",
  "e3155:C5:trans:e3097,i29;e3156:C5:trans:e2838,i30;e3158:S9:congAppArg:xc2101a0c5c5a338f5e24,e2319;e3159:S9:congAppFun:i32,xb922f34162f17a4b8f47;e3161:S9:congAppFun:i33,xf38171862015ad15d033"
] [
]

private def e3163 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b808939710aa4128aab5 e3161

private def e3165 : S 9 :=
.congPiDom (e3163) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_62ac27bfc614b636c73b)

private def e3168 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_33543812b031d5f70109 e3165

private def e3171 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_de60c4e916d7e5972ca9 e3168

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3172:C5:single:e3171;e3173:C5:trans:e3144,i0;e3174:C5:trans:i1,e3146;e3175:C5:trans:i2,e3144;e3176:C5:trans:i3,e3143;e3177:C5:trans:i4,e3143;e3180:S11:congAppArg:x074f72df425d4ea94ed8,e1540;e3181:S11:congAppFun:i6,x9d932d644cf8fb9a7056;e3183:S11:congAppFun:i7,xb2e98c310ace530d7b1e;e3185:S11:congAppFun:i8,xe50870c897935008ae22",
  "e3186:S11:congAppFun:i9,x45d62506e29fc638d0e0;e3187:S10:congSigmaCod:x43d55c8961861bb41778,i10;e3188:S9:congPiCod:x2019ca921611949efbf1,i11"
] [
]

private def e3191 : S 6 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_33543812b031d5f70109 e3188

private def e3193 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_de60c4e916d7e5972ca9 e3191

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3194:C5:single:e3193;e3195:C5:trans:e3144,i0;e3196:C5:trans:i1,e3146;e3197:C5:trans:i2,e3144;e3198:C5:trans:i3,e3143;e3199:C5:trans:i4,e3143;e3200:C5:trans:e3143,i5;e3201:C5:trans:e3177,i6;e3202:C5:trans:e3145,i7;e3203:C5:trans:e3143,i8",
  "e3204:C5:trans:e3143,i9;e3205:S9:congAppFun:e3161,x9dcc403caa19d1550c37"
] [
]

private def e3210 : S 5 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_1579588d0e095b1b3315 e3205

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3211:C5:single:e3210;e3212:C5:trans:e3144,i0;e3213:C5:trans:i1,e3146;e3214:C5:trans:i2,e3144;e3215:C5:trans:i3,e3143;e3216:C5:trans:i4,e3143;e3217:C5:trans:e3145,i5;e3218:C5:trans:e3143,i6;e3219:C5:trans:e3204,i7;e3220:C5:trans:e3146,i8",
  "e3221:C5:trans:e3143,e3150;e3222:C5:trans:e3150,i10;e3223:C5:trans:e3145,i11;e3224:C5:trans:e3143,i12;e3225:C5:trans:e3143,i13;e3226:C5:trans:e3145,e3150;e3227:C5:trans:e3143,i15;e3228:C5:trans:i14,i16;e3229:C5:trans:e3146,i17;e3230:C5:symm:i18",
  "e3231:C5:trans:i9,i19;e3232:C5:trans:e3156,i20;e3233:T5:convert:x26efdef18799a1de1c80,x7ccd745a41bbc1827aa4,e2379,e2773,i21;e3234:T5:reflIntro:x02c898a5fa9dca7e390e,e2381;e3242:T8:const:xa5f313e17bf6f92fda5d,e178;e3244:T9:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e664,e665;e3245:T8:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e460,i25;e3246:T9:lamIntro:xa8a040a7dc522e2a057b,i25,e665;-;-",
  "-;e3256:S8:betaPi:x6eb2ca94a69500429c03,xebb2efb119c00b5515c4;e3258:S8:congAppFun:i31,x5e4187b6ae11019c045a;e3260:S8:congPiDom:i32,x090197a922e5d135a645;e3268:S8:betaPi:xc537445f28d8d4cca5c8,x5e4187b6ae11019c045a;e3269:S8:congPiDom:i34,x090197a922e5d135a645;e3280:S12:betaPi:x49692e1c97df42c1bff3,xa36b44bb92e10ccaf8b4;e3281:S12:congAppFun:i36,xf6020bec2f79974210d6;e3283:S12:congPiDom:i37,xf05f7775c7a8c9e813db"
] [
  e3248 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51a16fbd357feb0bb555) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3a31d3f5031c0cd7fa0a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1e1d71faa71cbb4597f8) (e3242) (e452) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e3245) (e3246),
  e3250 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1614) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e2564) (e471),
  e3252 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e200) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e2567) (e3250)
]

private def e3289 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_60473db6cd13fb19b9fe e3283

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3296:S12:betaPi:x7231169b8e7902d80314,xf6020bec2f79974210d6;e3297:S12:congPiDom:i0,xf05f7775c7a8c9e813db"
] [
]

private def e3302 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_60473db6cd13fb19b9fe e3297

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3311:S13:betaPi:x95611ca681a21a51e857,xda372274329b48c552e1;e3313:S13:congAppFun:i0,x6e2b120da71e46883188;e3314:S12:congPiCod:xdd4fc597f6a31798810d,i1"
] [
]

private def e3319 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_60473db6cd13fb19b9fe e3314

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3330:S13:betaPi:xdea29f7c5b98576419ec,x6e2b120da71e46883188;e3331:S12:congPiCod:xdd4fc597f6a31798810d,i0"
] [
]

private def e3336 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_60473db6cd13fb19b9fe e3331

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3349:S12:betaPi:x49692e1c97df42c1bff3,x2f252033ccef6a6a834a;e3350:S12:congAppFun:i0,xf6020bec2f79974210d6"
] [
]

private def e3354 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af9d5c59a0d8fe150de8 e3350


private def e3364 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af9d5c59a0d8fe150de8 e3296

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3374:S8:congPiDom:e345,xdfdf455e38503becb560;e3378:S12:congPiDom:e625,x7231169b8e7902d80314"
] [
]

private def e3381 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f5a06ee344fa4e99c2b5 e3378

private def e3383 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4c0bd1eb469139dbba34 e3381

private def e3385 : S 12 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (e1538)

private def e3388 : S 9 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_f5a06ee344fa4e99c2b5 e3385

private def e3390 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4c0bd1eb469139dbba34 e3388


private def e3399 : S 8 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_af9d5c59a0d8fe150de8 e625

private def e3414 : C 8 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e3260),
      (e3269),
      (e3289),
      (e3302),
      (e3319),
      (e3336),
      (e3354),
      (e3364),
      (e3374),
      (e3383),
      (e3390),
      (e3399)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56fafa026901ebac9e76),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6d5be9c973e5abd3e94c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_77c2646d94c82fbe9de4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0755e16de360665a9f33),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17dd8e846d38d1cc0627),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_01fa207391d3216d34e9),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9d97a12c1e75665f0875),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c39bda9b659c247d599f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f3a3633d9f6982f86a70)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3415:T8:convert:x56fafa026901ebac9e76,x4119145459c228af2ee2,e3248,e3252,e3414;e3416:T8:const:x2006796238039c1078f5,e96;-;-;-;-;-;e3436:T10:const:xa5f313e17bf6f92fda5d,e178;e3438:T11:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e2564,e471;e3439:T10:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e1614,i8",
  "e3440:T11:lamIntro:xa8a040a7dc522e2a057b,i8,e471;-;-;-;e3450:S10:betaPi:xc1e8e1937ad893e05b3d,x475c000db9bd199af6df;e3452:S10:congAppFun:i14,x0384bd9c2984ccdc121b;e3454:S10:congPiDom:i15,x743a86f3521784c2aa31;e3462:S10:betaPi:x9528e48ce4f30ad868d8,x0384bd9c2984ccdc121b;e3463:S10:congPiDom:i17,x743a86f3521784c2aa31;e3474:S14:betaPi:xc5d79548c01c8a3a3b58,x9da7ed4482c448caf80e",
  "e3476:S14:congAppFun:i19,xaf376959c7b0218ec3fe;e3478:S14:congPiDom:i20,xb1749be98e01e8716302"
] [
  e3418 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e460) (e3416),
  e3421 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e671) (e1268),
  e3424 : T 9 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 9 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e474) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e473) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e472) (e3421),
  e3426 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c1b1d72453d26bf31a26) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2d806ce13d6e928f99d0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_83774d5525e9e22ed9e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dfdf455e38503becb560) (e3415) (e3418) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e475) (e3424),
  e3428 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_17ca19ca31c56aa1fa4b) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c537445f28d8d4cca5c8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56760c9c60918cbf3d6f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7d89de430959ee903f4e) (e3426) (e400),
  e3442 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ba54b24c38ec05326af0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_714296f687c9714122c0) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f8323529301b12ea3057) (e3436) (e466) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e3439) (e3440),
  e3444 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1267) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e2754) (e1470),
  e3446 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e665) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e2757) (e3444)
]

private def e3484 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2a1ad2aca12ec183002a e3478

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3491:S14:betaPi:x4161bc0bf24be3a461cb,xaf376959c7b0218ec3fe;e3492:S14:congPiDom:i0,xb1749be98e01e8716302"
] [
]

private def e3497 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2a1ad2aca12ec183002a e3492

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3506:S15:betaPi:xe0c3f703fd96386a505a,x5276658f04e13382bd2a;e3508:S15:congAppFun:i0,xd61d47bfbf5e6b7325fc;e3509:S14:congPiCod:xdea29f7c5b98576419ec,i1"
] [
]

private def e3514 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2a1ad2aca12ec183002a e3509

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3525:S15:betaPi:xfba61bf6e440845f7d28,xd61d47bfbf5e6b7325fc;e3526:S14:congPiCod:xdea29f7c5b98576419ec,i0"
] [
]

private def e3531 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_2a1ad2aca12ec183002a e3526

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3544:S14:betaPi:xc5d79548c01c8a3a3b58,x61f6c306fcb0ca95d8bd;e3545:S14:congAppFun:i0,xaf376959c7b0218ec3fe"
] [
]

private def e3549 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_59f1416e9e261bc962d6 e3545


private def e3559 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_59f1416e9e261bc962d6 e3491

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3569:S10:congPiDom:e969,x3d5a82ef3a6b614fcca2;e3573:S14:congPiDom:e1886,x4161bc0bf24be3a461cb"
] [
]

private def e3576 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_30db431737b45a72b897 e3573

private def e3578 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149f7459abbc85fc142b e3576

private def e3580 : S 14 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (e1421)

private def e3583 : S 11 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_30db431737b45a72b897 e3580

private def e3585 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_149f7459abbc85fc142b e3583


private def e3594 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_59f1416e9e261bc962d6 e1886

private def e3609 : C 10 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e3454),
      (e3463),
      (e3484),
      (e3497),
      (e3514),
      (e3531),
      (e3549),
      (e3559),
      (e3569),
      (e3578),
      (e3585),
      (e3594)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a2c29f44de92af69b431),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_225c0682fbd5ed6cbeae),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5cd5b9623be519756262),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5efb945f7389aa68ae0f),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0ddd1776c68892408296),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_90b6f3e21ffad3e9f7cc),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_93685aef51719815c30e),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cae6f11ddbf7f0e58fcf),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a860bb576ef447b1ef90)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3610:T10:convert:xa2c29f44de92af69b431,x4119145459c228af2ee2,e3442,e3446,e3609;e3611:T10:const:x2006796238039c1078f5,e96;-;-;-;-;-;e3624:T9:sigmaForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e402,i6;e3625:T8:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,e3428,i7;e3626:T7:piForm:x08ae2de3ec478e9612f9,x4c32bd4102c8f968b76a,e199,i8",
  "e3627:T6:piForm:x08ae2de3ec478e9612f9,x946dc3150b84a1d0455f,e193,i9;e3628:T5:piForm:x2006796238039c1078f5,xcf8070e9d113728028a7,e192,i10;e3629:T9:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e461,e468;e3639:T10:piForm:x08ae2de3ec478e9612f9,xd9099ae41a1c6a1cb998,e466,e470;-;e3642:T10:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e466,e670;e3651:T13:const:xa5f313e17bf6f92fda5d,e178;e3653:T14:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e2591,e1277;e3654:T13:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e1283,i17;e3655:T14:lamIntro:xa8a040a7dc522e2a057b,i17,e1277",
  "-;e3658:T15:const:xd9099ae41a1c6a1cb998,e4;e3661:T16:const:xefcf5258f7ac1893910c,e25;e3662:T16:const:xd9099ae41a1c6a1cb998,e4;-;e3665:T18:headType:;-;-;e3670:T15:const:x604561302f0133e1fa78,e4;-",
  "-;e3678:S13:betaPi:x95611ca681a21a51e857,x838dbc8b1f4615034d02;e3680:S13:congAppFun:i31,x74715bf8864e1ace36a1;e3682:S13:congPiDom:i32,x984db2490b0d9cea903b;e3690:S13:betaPi:xdea29f7c5b98576419ec,x74715bf8864e1ace36a1;e3691:S13:congPiDom:i34,x984db2490b0d9cea903b;e3702:S17:betaPi:xab39fa0a8aeb48aedc88,x9cb14673139d77eced7f;e3704:S17:congAppFun:i36,x0e73df66a6106d6aead9;e3706:S17:congPiDom:i37,xbe23116ef4c5737a42f6"
] [
  e3613 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1614) (e3611),
  e3616 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1274) (e1475),
  e3619 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e2404) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e2403) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e2069) (e3616),
  e3621 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_51b5765ce3dcd83b9b5d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d749ef28e28e5ec0fdc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1b74e03acbfc24aeb10e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3d5a82ef3a6b614fcca2) (e3610) (e3613) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e2405) (e3619),
  e3623 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_20010f24b66060f7a598) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9528e48ce4f30ad868d8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ffbcdddae5a4ba50f754) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_eafe7a884e078304499b) (e3621) (e468),
  e3641 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_2d4461adb9d9d143309c 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_48b88d34da9210a9d2c3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2f30005a745d8184904e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_862456ee5c66cb024ed3) (e432) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e3639) (e670),
  e3657 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f8a1f9813c41f60e1320) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8d95cd282bc39291a51d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5bcfc83f91f39be6cba) (e3651) (e2588) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e3654) (e3655),
  e3664 : T 16 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 16 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2304dbc82a75fffb47ff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582026b840a4a110fd09) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fba61bf6e440845f7d28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_167458897e2068f28f1c) (e3661) (e3662) (e1476),
  e3667 : T 16 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_958149842244f9e10772 16 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e3664) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e1640) (e3665),
  e3669 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e1645) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e3658) (e3667),
  e3672 : T 15 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 15 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e3670) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e3664) (e1640),
  e3674 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e1261) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e3669) (e3672)
]

private def e3712 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ded59f2c5b19679e8985 e3706

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3719:S17:betaPi:xfc3d478d0b3b56c9493c,x0e73df66a6106d6aead9;e3720:S17:congPiDom:i0,xbe23116ef4c5737a42f6"
] [
]

private def e3725 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ded59f2c5b19679e8985 e3720

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3735:S18:betaPi:x80f56cb54ae21c4d55f3,x34ba38eeeeb648b11734;e3737:S18:congAppFun:i0,xa8bf6033a63d836b9d22;e3738:S17:congPiCod:x582026b840a4a110fd09,i1"
] [
]

private def e3743 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ded59f2c5b19679e8985 e3738

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3755:S18:betaPi:xe5b3d7b8e9d93028fa82,xa8bf6033a63d836b9d22;e3756:S17:congPiCod:x582026b840a4a110fd09,i0"
] [
]

private def e3761 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_ded59f2c5b19679e8985 e3756

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3775:S17:betaPi:xab39fa0a8aeb48aedc88,x1e2b23caf1c1f3d37ac4;e3776:S17:congAppFun:i0,x0e73df66a6106d6aead9"
] [
]

private def e3780 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5070bb0bcfda07c14719 e3776


private def e3790 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5070bb0bcfda07c14719 e3719

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3800:S13:congPiDom:e1538,xa5ae1ac6ad6ca2e2783c;e3804:S17:congPiDom:e1787,xfc3d478d0b3b56c9493c"
] [
]

private def e3807 : S 14 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4c4e7d1823a71a80c943 e3804

private def e3810 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d87f3c1e9e11deae24ab e3807

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3812:S18:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e3813:S17:congPiCod:x582026b840a4a110fd09,i0"
] [
]

private def e3816 : S 14 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_4c4e7d1823a71a80c943 e3813

private def e3818 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_d87f3c1e9e11deae24ab e3816


private def e3827 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5070bb0bcfda07c14719 e1787

private def e3842 : C 13 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e3682),
      (e3691),
      (e3712),
      (e3725),
      (e3743),
      (e3761),
      (e3780),
      (e3790),
      (e3800),
      (e3810),
      (e3818),
      (e3827)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d686c79cacd8fe287caa),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6c851e652a86e37fe6e5),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3be1f432f6652411f2e3),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c522f34db8847c1e827),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_1f8b234c542ca4b54035),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e549c796bb97b07393f4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e9d72bfaa15f0f77584),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_13d2ada4e6643bd57fba),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0e9cfc4107ba50721c80)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3843:T13:convert:xd686c79cacd8fe287caa,x4119145459c228af2ee2,e3657,e3674,e3842;e3844:T13:const:x2006796238039c1078f5,e96;-;-;e3850:T15:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i3,e1641;e3851:T14:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e2589,i4;e3852:T13:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e1283,i5;e3853:T18:var:;-;-",
  "-;-;e3863:T13:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i11,e1274;-;e3866:T12:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,e2400,e1268;e3867:T11:piForm:xf2fe31c8ad7fb9f469ad,x773364d509161a7cfc0c,i13,i14;e3868:T10:piForm:x773364d509161a7cfc0c,xcaa0d60aafab8cfbed82,e3642,i15;e3874:S11:betaPi:x4ec2bf2a0236f1f4057c,xdb3726416f9de83a3e11;e3875:S10:congPiCod:x5085219c463c01fdcce3,i17;e3877:S10:congPiDom:i18,x7acb353bbdc17d4b179f",
  "e3890:S17:betaPi:x9adfb05bcce9e542c0e6,x9cb14673139d77eced7f;e3892:S17:congSigmaDom:i20,xae699424170cd7cd8c57;e3893:S16:congLam:i21;e3894:S15:congLam:i22"
] [
  e3846 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e1283) (e3844),
  e3849 : T 15 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_abc997f471525f0ec2c2 15 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_870fc886e617ceca93bb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fba61bf6e440845f7d28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4161bc0bf24be3a461cb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a70f9a7b0df5dea21e7a) (e1637) (e3658) (e1475),
  e3855 : T 17 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 17 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e1823) (e3853),
  e3858 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e3851) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e3850) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e1641) (e3855),
  e3860 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e2c11f61f346b1d1fc91) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f77c4617338450632893) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a5ae1ac6ad6ca2e2783c) (e3843) (e3846) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e3852) (e3858),
  e3862 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3d28f145b5896f9ed478) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dea29f7c5b98576419ec) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2c7c8a4e5915c01ed88) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_461500535f7af36801d3) (e3860) (e1268),
  e3865 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e1255) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e2402) (e3863)
]

private def e3896 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_80cfe6a3634e5407b671 e3894

private def e3897 : S 13 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d562360ad426a33ad0be) (e3896)

private def e3899 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b061739991d0232cdda5 e3897

private def e3901 : S 13 :=
.congPiDom (e3899) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b74b1c8a57ffce6e2f30)

private def e3906 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_400a969e914961417aea e3901

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3922:S14:betaPi:x1dcab4068fe977ee55c8,x7f4a33d275c781f56137;e3923:S13:congPiCod:x41f00d05c89f97e1a5a2,i0"
] [
]

private def e3927 : S 10 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_400a969e914961417aea e3923

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3939:S13:betaPi:xce2c4836dd8e02f7720c,x6a8a7e2188ee7fa75bc7;e3940:S12:congPiCod:x115b3735e9b7256c4128,i0;e3941:S11:congPiCod:x459bccf4ce64450d05da,i1;e3942:S10:congPiCod:x7d18a239a157caa7198e,i2"
] [
]

private def e3955 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_80cfe6a3634e5407b671 e1421

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3956:S13:congAppArg:x24a0fb559a774c1ea9ad,e3955;e3958:S13:congAppFun:i0,x4998422000c1f2cddcd6;e3960:S13:congAppFun:i1,x9c2358969d10bb4e6cfc"
] [
]

private def e3962 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b061739991d0232cdda5 e3960

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3963:S13:congPiDom:e3962,xce2c4836dd8e02f7720c;e3964:S12:congPiCod:x426c96c79e1d685751f7,i0;e3965:S11:congPiCod:x1bed53fd97751c172144,i1;e3967:S11:congPiDom:i2,xee661d2909b00ac46e22;e3968:S10:congPiCod:x7d18a239a157caa7198e,i3"
] [
]

private def e3992 : C 10 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe_598622703bafe79d0336
    ⟨#[
      (e3877),
      (e3906),
      (e3927),
      (e3942),
      (e3968)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f57f1141b4160ae451e7),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c91edc9bcc65a7a5c182),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7c54448a6d5e4af3c16b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_74d5999315ca252421f4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_db2b698958fac0368980)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e3993:T10:convert:xf57f1141b4160ae451e7,x98028e4175e80d618ad2,e3641,e3868,e3992;e3995:T11:appElim:x68c55e1fd0d88d5b494f,x4ec2bf2a0236f1f4057c,e670,e670;e3996:T10:lamIntro:x773364d509161a7cfc0c,e3642,i1;e4004:T13:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,e2754,e1470;e4005:T12:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,e1267,i3;e4006:T13:lamIntro:xa8a040a7dc522e2a057b,i3,e1470;-;-;-;e4016:S12:congAppFun:e1653,x572140e9197ec4b39d39",
  "e4018:S12:congPiDom:i9,xc760cfb677066ce6d668;e4026:S12:betaPi:x7231169b8e7902d80314,x572140e9197ec4b39d39;e4027:S12:congPiDom:i11,xc760cfb677066ce6d668;e4038:S16:congPiDom:e1679,x3dede7f00872da3a00a1"
] [
  e4008 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7368a35e0084c2ff3afa) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5d182e0aaa8d2fed1419) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d6c55cfafd1b4e332ac7) (e1628) (e2400) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e4005) (e4006),
  e4010 : T 14 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 14 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_98d997835633e79202d9) (e1645) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (e3849) (e1278),
  e4012 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e471) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e3852) (e4010)
]

private def e4044 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0d86ed5b4ee969eeb620 e4038

private def e4051 : S 16 :=
.congPiDom (e1694) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3dede7f00872da3a00a1)

private def e4056 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0d86ed5b4ee969eeb620 e4051

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4065:S17:congAppFun:e1710,xe79461b35c31e419caee;e4066:S16:congPiCod:xfba61bf6e440845f7d28,i0"
] [
]

private def e4071 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0d86ed5b4ee969eeb620 e4066

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4082:S17:betaPi:xfc3d478d0b3b56c9493c,xe79461b35c31e419caee;e4083:S16:congPiCod:xfba61bf6e440845f7d28,i0"
] [
]

private def e4088 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_0d86ed5b4ee969eeb620 e4083


private def e4104 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_15280249fe6176a16cd4 e1751


private def e4114 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_15280249fe6176a16cd4 e1694

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4124:S12:congPiDom:e625,xf1c35e2baf7c50e87f53;e4128:S15:congPiCod:x9c91451c9bf096844042,e1779"
] [
]

private def e4132 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b9bfe439d7f76516e0e4 e4128

private def e4134 : S 15 :=
.congPiCod (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c91451c9bf096844042) (e1788)

private def e4138 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_b9bfe439d7f76516e0e4 e4134


private def e4147 : S 12 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_15280249fe6176a16cd4 e1430

private def e4162 : C 12 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e4018),
      (e4027),
      (e4044),
      (e4056),
      (e4071),
      (e4088),
      (e4104),
      (e4114),
      (e4124),
      (e4132),
      (e4138),
      (e4147)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9839adc05030343af578),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_8f43343ec972c4ec59cf),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3ee722373ce282658834),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9f454e13f6015b9c2b4c),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ddd0021686b10c46a8cb),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_faaca15a18b8db3709fd),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9803724a2213d0515a42),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bf3bf94a4bb70b10508b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_80f3cdfee5d7c5825f20)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4163:T12:convert:x9839adc05030343af578,x4119145459c228af2ee2,e4008,e4012,e4162;-;-;-;e4171:T12:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i3,e1268;e4172:T11:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,e2564,i4;e4173:T10:piForm:x2006796238039c1078f5,x4c32bd4102c8f968b76a,e1614,i5;-;e4187:T13:const:x985b848bba9a614cf854,e1239;-",
  "e4200:T17:const:xa5f313e17bf6f92fda5d,e178;e4202:T17:const:x604561302f0133e1fa78,e4;e4205:T18:const:xefcf5258f7ac1893910c,e25;-;e4208:T19:headType:;e4209:T18:piForm:x08ae2de3ec478e9612f9,xd3b434f6728366c60c60,i13,i14;e4210:T17:piForm:x2006796238039c1078f5,xa8a040a7dc522e2a057b,i11,i15;e4211:T18:lamIntro:xa8a040a7dc522e2a057b,i15,i14;-;e4214:T18:const:x604561302f0133e1fa78,e4",
  "e4215:T19:var:;e4220:T20:const:xefcf5258f7ac1893910c,e25;e4221:T20:var:;-;e4224:T21:headType:;e4225:T22:headType:;e4226:T21:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i24,i25;-;e4229:T18:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,i19,i27;e4230:T19:const:x604561302f0133e1fa78,e4",
  "e4231:T20:piForm:x08ae2de3ec478e9612f9,xd9099ae41a1c6a1cb998,i23,i24;e4232:T19:piForm:x2006796238039c1078f5,x98d997835633e79202d9,i29,i30;-;e4238:S17:betaPi:xab39fa0a8aeb48aedc88,xc4f20f352f4098261cb7;e4240:S17:congAppFun:i33,xbd3b19df100ce70a51bd;e4242:S17:congPiDom:i34,xbc34e10e8dbfea29fa88;e4250:S17:betaPi:xfc3d478d0b3b56c9493c,xbd3b19df100ce70a51bd;e4251:S17:congPiDom:i36,xbc34e10e8dbfea29fa88;e4263:S21:betaPi:x637c4b9813a9f1d8b682,x604d1ad9d52dccd2c839;e4265:S21:congAppFun:i38,xe7905630ca5b8010cc2d",
  "e4267:S21:congPiDom:i39,x7dd74c03ee8dea7f9783"
] [
  e4166 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e2593) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e2592) (e1826),
  e4168 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7d4789e6896449e391e1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3beb74154108a343602c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd4fc597f6a31798810d) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f1c35e2baf7c50e87f53) (e4163) (e1821) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e2594) (e4166),
  e4170 : T 12 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 12 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9927c49b0bf3ff4916dc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76bf2a76d66e1cc66026) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cdc7749ba94d3b9c3f81) (e4168) (e671),
  e4179 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_c5746b0a816bb8bed278 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_384cef95dc7ffc7c950c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dd7fb6eac2f3328ad2af) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2c7c8a4e5915c01ed88) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9b833b30272c8e3d18a2) (e1268),
  e4189 : T 16 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 16 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2304dbc82a75fffb47ff) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582026b840a4a110fd09) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fba61bf6e440845f7d28) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_167458897e2068f28f1c) (e3661) (e1476),
  e4207 : T 18 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 18 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0ade2bbbc3d0227375bf) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e5b3d7b8e9d93028fa82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc3d478d0b3b56c9493c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d4ee99a7ee05904e24dd) (e4205) (e3853),
  e4213 : T 17 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 17 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_bc52fbf606b2bbbee3fc) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_dfb3350f237e88d6ee23) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582026b840a4a110fd09) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_10b413ef617a6705c617) (e4200) (e1823) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3b69fc5965686a991caa) (e4210) (e4211),
  e4223 : T 20 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 20 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ff77b78dfccf15cead5f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_aba989bfa5c233cee7e2) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_068d374fff0fb9e65697) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4f0db74f755b607d0bc0) (e4220) (e4221),
  e4228 : T 19 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 19 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e4215) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e4223) (e4226),
  e4234 : T 17 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 17 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_145482549cab95f9be25) (e1640) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_b5fcf8a047e56612b09d) (e4229) (e4232)
]

private def e4273 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a602b2218c045254e6cf e4267

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4281:S21:betaPi:xc7284d8561daf4a29a5f,xe7905630ca5b8010cc2d;e4282:S21:congPiDom:i0,x7dd74c03ee8dea7f9783"
] [
]

private def e4287 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a602b2218c045254e6cf e4282

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4297:S22:betaPi:xcca86c32a6373401c5ee,x595a98a6c8a6c6acf91b;e4299:S22:congAppFun:i0,x995f4665223949f103aa;e4300:S21:congPiCod:xaba989bfa5c233cee7e2,i1"
] [
]

private def e4305 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a602b2218c045254e6cf e4300

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4317:S22:betaPi:xb5bbfc88a2820b509048,x995f4665223949f103aa;e4318:S21:congPiCod:xaba989bfa5c233cee7e2,i0"
] [
]

private def e4323 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_a602b2218c045254e6cf e4318

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4339:S21:betaPi:x637c4b9813a9f1d8b682,x3ef3ccf72f2d8aa4b022;e4340:S21:congAppFun:i0,xe7905630ca5b8010cc2d"
] [
]

private def e4344 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8dbf72a0280b91e8e30c e4340


private def e4354 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8dbf72a0280b91e8e30c e4281

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4364:S17:congPiDom:e1787,x3cdd74dc544850a026ce;e4368:S21:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e4369:S21:congPiDom:i1,xc7284d8561daf4a29a5f"
] [
]

private def e4372 : S 18 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7b9507064cb92fde06da e4369

private def e4375 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e31d9af7e24b307782e2 e4372

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4377:S22:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9;e4378:S21:congPiCod:xaba989bfa5c233cee7e2,i0"
] [
]

private def e4381 : S 18 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_7b9507064cb92fde06da e4378

private def e4383 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_e31d9af7e24b307782e2 e4381


private def e4392 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_8dbf72a0280b91e8e30c e4368

private def e4407 : C 17 :=
  Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorConversionRecipes.recipe1
    ⟨#[
      (e4242),
      (e4251),
      (e4273),
      (e4287),
      (e4305),
      (e4323),
      (e4344),
      (e4354),
      (e4364),
      (e4375),
      (e4383),
      (e4392)
    ], rfl⟩
    ⟨#[
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7476721c71924963ddd4),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9e30aea83c8df24e087b),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c98ff4b4c39e6fbe02c8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_363c2506a1c8bc771c56),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f61d7bebade455ff76df),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0da48978acbb92ca5392),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2d5a3b69753b774f81d2),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_56be308843005a9859d8),
      (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_06227a767b9999f182ea)
    ], rfl⟩

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4408:T17:convert:x7476721c71924963ddd4,x4119145459c228af2ee2,e4213,e4234,e4407;e4409:T17:const:x2006796238039c1078f5,e96;-;e4414:T19:const:xefcf5258f7ac1893910c,e25;-;e4417:T20:headType:;e4418:T20:piForm:xd9099ae41a1c6a1cb998,xd9099ae41a1c6a1cb998,i5,e4224;e4419:T19:piForm:x08ae2de3ec478e9612f9,x9293fa3cbe0cc12a361b,i4,i6;e4420:T18:piForm:x08ae2de3ec478e9612f9,x926d1059d18a7acb855f,e3853,i7;e4421:T17:piForm:x2006796238039c1078f5,x338d0b8a48f1a43dbe00,e4202,i8",
  "e4422:T21:var:;e4423:T22:var:;-;-;-;-;e4433:T17:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i15,e4207;-;-;e4438:C13:refl:x12481de4361000ed4932",
  "e4439:C13:trans:i19,i19;e4440:C13:trans:i20,i19;e4441:C13:trans:i19,i20;e4442:C13:trans:i21,i22;e4446:S21:betaPi:x8446277e9ec2b76c02e6,x604d1ad9d52dccd2c839;e4448:S21:congSigmaDom:i24,xe932eb7c712a509a8c00;e4449:S20:congLam:i25;e4450:S19:congLam:i26"
] [
  e4411 : T 17 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ccbda2594895a2260e59 17 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (e4202) (e4409),
  e4416 : T 19 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 19 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e1cde45422e5daab3ab3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_068d374fff0fb9e65697) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e5b3d7b8e9d93028fa82) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4642e100371bad92d758) (e4414) (e4215),
  e4425 : T 21 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 21 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (e4422) (e4423),
  e4428 : T 18 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 18 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (e4420) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (e4419) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (e4418) (e4425),
  e4430 : T 17 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 17 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c1e9ce6a86e426da9226) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_132229cb237d12911f8f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_582026b840a4a110fd09) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3cdd74dc544850a026ce) (e4408) (e4411) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (e4421) (e4428),
  e4432 : T 17 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 17 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_76c41fade7605b2aeee7) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_fc3d478d0b3b56c9493c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6948a3c6b94ba94929d1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_6580fa62487b480a494d) (e4430) (e1823),
  e4435 : T 15 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_8704404f73c273f28b55 15 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2006796238039c1078f5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e3670) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e4189) (e4433),
  e4437 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_d01135a657f050a2df2d 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d9099ae41a1c6a1cb998) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_533cc6ec801233d934bf) (e1261) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e1470) (e4435)
]

private def e4452 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5c214a90d6fe73ef5639 e4450

private def e4453 : S 17 :=
.congAppArg (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_79e6130b63ba240b225c) (e4452)

private def e4461 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c13079ece3141f4ee733 e4453

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4462:C13:single:e4461;e4464:C13:refl:xbfb77a988118b58596b1;e4465:C13:trans:i0,i1;e4466:C13:trans:e4439,i2;e4467:C13:trans:i3,i1;e4468:C13:trans:e4442,i4;e4469:C13:trans:i5,i1;e4470:C13:trans:i6,i1;e4471:C13:trans:i1,i1;e4472:C13:trans:i8,i1",
  "e4473:C13:trans:i7,i9;e4474:C13:trans:e4440,i10;e4475:C13:trans:e4438,i11;e4476:C13:trans:e4438,i12;e4477:C13:trans:e4438,i13;e4478:S13:congPiDom:e1538,x2c7f0dd8a7ae408a3b7f;e4479:C13:single:i15;e4481:S14:congPiDom:e1886,xe71196b3f417a6bf9865;e4482:S13:congPiCod:x7231169b8e7902d80314,i17;e4483:C13:single:i18",
  "e4485:S19:head:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9"
] [
]

private def e4487 : S 17 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_5c214a90d6fe73ef5639 e4485

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4488:S17:congAppArg:xc4ae27b9d7d16298e240,e4487;e4490:S17:congAppFun:i0,xe359f6382b4b278c5c95;e4492:S17:congAppFun:i1,x7f43f5a53befb96c9d79"
] [
]

private def e4499 : S 13 :=
Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorStepContexts.place_c13079ece3141f4ee733 e4492

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e4500:C13:single:e4499;e4501:C13:trans:e4471,i0;e4502:C13:trans:e4464,e4471;e4503:C13:trans:i1,i2;e4504:C13:trans:i3,e4471;e4505:C13:trans:i4,e4464;e4506:C13:trans:i5,e4464;e4507:C13:trans:i6,e4472;e4508:C13:trans:e4472,i7;e4509:C13:trans:e4464,i8",
  "e4510:C13:trans:e4483,i9;e4511:C13:trans:e4479,i10;e4512:C13:trans:e4472,i2;e4513:C13:trans:i12,e4471;e4514:C13:trans:i13,e4464;e4515:C13:trans:i14,e4464;e4516:C13:trans:i15,e4472;e4517:C13:trans:e4472,i16;e4518:C13:trans:e4464,i17;e4519:C13:trans:e4464,i18",
  "e4520:C13:trans:e4464,i19;e4521:C13:symm:i20;e4522:C13:trans:i11,i21;e4523:C13:trans:e4477,i22;-;-;-;e4530:T13:appElim:x4403613b501dc0b421b6,xce2c4836dd8e02f7720c,e4179,i26;-;-",
  "e4535:T10:appElim:x64996de5753d7a1bd28e,xc8943244e8541c6bb939,i29,e468;e4536:T9:lamIntro:x773364d509161a7cfc0c,e3629,i30;e4537:T9:appElim:x70f7ef556acd5c416422,x43d55c8961861bb41778,i31,e402;e4538:T9:pairIntro:x773364d509161a7cfc0c,e3624,i32,e402;-;-;-;-"
] [
  e4525 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_ae4e86ba3e26a609c8e8 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2c7f0dd8a7ae408a3b7f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_12481de4361000ed4932) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_985b848bba9a614cf854) (e4187) (e4437) (e4523) (e2588),
  e4527 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c2c7c8a4e5915c01ed88) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7c6585f2e4294605fdeb) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7231169b8e7902d80314) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e62ba4129034728dd318) (e4525) (e1268),
  e4529 : T 13 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 13 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_2e1150290177325cec60) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_3fbc0c8c2d1e8d03f84a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_384cef95dc7ffc7c950c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_952e10a0eab71c12ade6) (e4527) (e1268),
  e4532 : T 11 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 11 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e4172) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (e4171) (e4530),
  e4534 : T 10 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 10 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7b2f9e4e26fb46ddfa58) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cda9fa4bfa198e538d36) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_7d18a239a157caa7198e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_24757db0f84a162c81b4) (e3993) (e3996) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f2fe31c8ad7fb9f469ad) (e4173) (e4532),
  e4541 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_3d4333af0ad21e3b2bf8 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_cf8070e9d113728028a7) (e3627) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_946dc3150b84a1d0455f) (e3626) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e3625) (e4538),
  e4543 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d09937eb1e83b46216b6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9c62fb0d05d5d3753052) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a2fa25f72f21de9dabb3) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0ef46172b2422d024131) (e3233) (e3234) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4a10d05001729d7b3c6c) (e3628) (e4541),
  e4545 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_239f353501371dc9d8d5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0e78f44d8314b645245c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_02c898a5fa9dca7e390e) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_ee07019986ded6375787) (e4543) (e38),
  e4547 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_378c9b2c799750967bc0 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_954c51aacad4d5852c3a) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_987df36b061ff751f22f) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_239f353501371dc9d8d5) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_30dbd68da6191d5ee763) (e2042) (e38) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c98bbae05e8d3250a922) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5b5fbd485bc823ecfe93) (e2360) (e4545)
]

def foldSubmission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 0 :=
  ⟨e0, e1592⟩

def slot0Submission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ⟨e1599, e38⟩

def slot1Submission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ⟨e1599, e38⟩

def slot2Submission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ⟨e1599, e2006⟩

def slot3Submission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ⟨e1599, e2035⟩

def slot4Submission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ⟨e1599, e2037⟩

def targetSubmission : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ⟨e1599, e4547⟩

def slotSubmission (index : Fin 5) : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 5 :=
  ([slot0Submission, slot1Submission, slot2Submission, slot3Submission, slot4Submission] : List _).get index

end Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeGuest.ResultFold
