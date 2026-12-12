module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAll
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralReplayRows
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts

/-! Generated finite evidence; independently replayed by the checking companion. -/


public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.TypeFormation
open Presentation Declaration
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorReplayTemplates

private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head NativeVectorAll.decoder.Code n
private abbrev C (n : Nat) := StructuralConversionCode.Code Tower.Head NativeVectorAll.decoder.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

declare_packed_private_replay Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax [
  "e13:X3:snoc:r2b923eba459954dceaf0,x2006796238039c1078f5,r2a0decba183f967a7699;e27:X4:snoc:i0,x08ae2de3ec478e9612f9,rbe261adb759aa3486f8c;-;-;-;e371:T4:appElim:x1307b628e74cbf939cd4,xfd75b7ede071eab44538,r6c7163c1b19e471e9892,i4;e372:T4:appElim:x7090374f1485408a1741,x3f8fd0cbbad6bfbc5baa,i5,rf89a0d3fd4af1bf7786d;e373:T4:appElim:x5d2fe1eb531662373187,x5978e1f6d4b31cb31598,i6,rf89a0d3fd4af1bf7786d"
] [
  e366 : T 8 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_6562d93d6c87394cce14 8 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_773364d509161a7cfc0c) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_08ae2de3ec478e9612f9) (replay_9bb95864b7a437c86ef2) (replay_07c41680d17703d7171f),
  e368 : T 6 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 6 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_926d1059d18a7acb855f) (replay_46d87b945667e8b9c6f9) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_9293fa3cbe0cc12a361b) (replay_0263d1c79861444bbc2b) (e366),
  e370 : T 4 := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorTypingContexts.assemble_a951cfdc4e886c32b0c9 4 (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_0a4c305bb1a5f667cf5a) (replay_3dba47e0d66dd5881da1) (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeVectorEvidenceSyntax.syntax_338d0b8a48f1a43dbe00) (replay_b7955d87d66cc2356da8) (e368)
]

def submission : FormationSensitiveElaboration.Submission Tower.Head NativeVectorAll.decoder.Code 4 :=
{ context := e27, term := e373 }


end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.TypeFormation
