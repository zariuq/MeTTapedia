module

public import Mettapedia.GSLT.LanguageDef.IndexedPositiveContainerListResultAdapter
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts

/-! Generated finite evidence; independently replayed by the checking companion. -/

public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
namespace Mettapedia.GSLT.LanguageDef.IndexedPositiveContainerListResultAdapter.Registered.Evidence
open Presentation Declaration
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head NativeListResultView.decoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head NativeListResultView.decoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e20:T2:piForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,r299e9bd44642ab0eecc2,r8ac3920e24449662ac7d;e21:X3:snoc:r2b923eba459954dceaf0,x773364d509161a7cfc0c,i0;e32:T5:appElim:xf76f44da44e23bb59ec9,x39e100ccd2d3487475a1,r088a7fed4563d6a06e7a,r088a7fed4563d6a06e7a;-;e38:T5:appElim:xa6fe26126980406902cc,x987df36b061ff751f22f,r088a7fed4563d6a06e7a,r088a7fed4563d6a06e7a;e39:T5:appElim:xf76f44da44e23bb59ec9,x39e100ccd2d3487475a1,r088a7fed4563d6a06e7a,i4;-;e41:T3:piForm:x08ae2de3ec478e9612f9,x773364d509161a7cfc0c,r696e8605658be2c7d3cc,i6;-;e48:T6:appElim:x987df36b061ff751f22f,xd064c25dd26291905510,rfb92de9ad2d284eba393,rfb92de9ad2d284eba393",
  "-;e51:T5:appElim:x5978e1f6d4b31cb31598,x39e100ccd2d3487475a1,rea03df5e9090f26d7b4c,i10;-;e77:T7:appElim:x3531df46ccfd426e0cca,x83774d5525e9e22ed9e1,re197ee63c3c9ea3d9b51,re197ee63c3c9ea3d9b51;-;e87:T7:sigmaForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,re197ee63c3c9ea3d9b51,r9bb95864b7a437c86ef2;e89:T7:piForm:x773364d509161a7cfc0c,xd9099ae41a1c6a1cb998,i15,r364e906c32a1fece265a;e90:T6:piForm:x08ae2de3ec478e9612f9,x4a70ce54e90dfc48e41a,rfb92de9ad2d284eba393,i16;e92:T8:fstElim:x22682f9b384afd6b7a4b,r534aece673191f529e08;e93:T8:idForm:x08ae2de3ec478e9612f9,r534aece673191f529e08,r534aece673191f529e08,i18",
  "e94:T7:lamIntro:x4a70ce54e90dfc48e41a,i16,i19;-;-;e99:T5:sigmaForm:x08ae2de3ec478e9612f9,x08ae2de3ec478e9612f9,i11,i22;e100:T5:cumul:x773364d509161a7cfc0c,i23;e103:T6:appElim:x39e100ccd2d3487475a1,xd064c25dd26291905510,r460a4220a9fcc7c0d868,i14;e104:T5:piForm:x773364d509161a7cfc0c,x08ae2de3ec478e9612f9,i23,i25;e106:T6:fstElim:xec50f34016ec8280fb9f,rfb92de9ad2d284eba393;e107:T5:lamIntro:x13f420e1e571ce9bd69e,i26,i27"
] [
  e34 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (replay_f89a0d3fd4af1bf7786d) (e32),
  e40 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_96c410b2c04018d2df28 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0c7cb76ff373981f8647) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5978e1f6d4b31cb31598) (replay_930ee4101ae7d78aa002) (e34) (e39),
  e44 : X 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_26391316ca27450931a7 3 (e21) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4c32bd4102c8f968b76a) (e41) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (replay_f059f9ff8dbaa5e901c0),
  e50 : T 5 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 5 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (replay_088a7fed4563d6a06e7a) (e48),
  e73 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_bd03b1613e47bc49ec0e 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5dbc6a76af559c7810d6) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_a25d4330ec9e9add9d7e) (replay_d4bf3b6c78ab8c6058a3) (replay_fb92de9ad2d284eba393),
  e79 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (replay_fb92de9ad2d284eba393) (e77),
  e96 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_17a6b16386a9978ede13 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_e7758507d65ddc35ec56) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_452abcb4bbe62145dcb8) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_39e100ccd2d3487475a1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_4961c632f4bd94f13082) (e73) (e79) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_375428fd4a96a04ec864) (e90) (e94),
  e98 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_4d5f04684bb1c9672070 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_5f1b36d0b3d0d568a048) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_d064c25dd26291905510) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_c22d63e04d0c04fdfb6c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_f49d3fdc4d191d00c048) (e96) (replay_fb92de9ad2d284eba393)
]

def inputSubmission : FormationSensitiveElaboration.Submission Tower.Head NativeListResultView.decoder.Code 5 :=
{ context := e44, term := e100 }

def outputSubmission : FormationSensitiveElaboration.Submission Tower.Head NativeListResultView.decoder.Code 5 :=
{ context := e44, term := e51 }

def projectionSubmission : FormationSensitiveElaboration.Submission Tower.Head NativeListResultView.decoder.Code 5 :=
{ context := e44, term := e107 }

def resultSubmission : FormationSensitiveElaboration.Submission Tower.Head NativeListResultView.decoder.Code 5 :=
{ context := e44, term := e39 }


end Mettapedia.GSLT.LanguageDef.IndexedPositiveContainerListResultAdapter.Registered.Evidence
