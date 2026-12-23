module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteQuestions

/-!
# The support of an authored question

A generated diagram starts with the stages named by the questions.
The first occurrence determines the position of the leg for that
stage. Later occurrences need the same leg, even when they occur in
a different kind of question. A quoted term cannot add a stage.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

/-- Read the occurrences in one question. The caller of a sequent
comes first, followed by its assumptions in their written order. -/
def questionSites (q : Atom) : Decode (List Vertex) := do
  match q with
  | .expression [.symbol "cover",_,_,s,_] => return [← vertex s]
  | .expression [.symbol "modal-question",_,p,_,_] =>
    return [← vertex (← TypedDiagram.Part.pointAt p).site]
  | .expression [.symbol "observe",_,_,x,y] =>
    return [← vertex (← TypedDiagram.Part.pointAt x).site,← vertex (← TypedDiagram.Part.pointAt y).site]
  | _ =>
    let form ← TypedDiagram.InquiryForm.parse q
    form.pieces.mapM fun p => vertex p.site

def ownStages (question : Atom) : Decode (List Vertex) := do
  let groups ← (TypedDiagram.questions question).mapM questionSites
  return groups.flatten.eraseDups

/-- The order A, B, A asks for a leg from A before the leg from B.
The term at A contains the syntax of a third stage. -/
example :
    let a := Atom.expression [.symbol "stage",text "M",text "A"]
    let b := Atom.expression [.symbol "stage",text "M",text "B"]
    let x := Atom.expression [.symbol "at",a,text "T",
      .expression [.symbol "stage",text "M",text "C"]]
    let y := Atom.expression [.symbol "at",b,text "T",text "y"]
    ownStages (.expression [.symbol "together",
      .expression [.symbol "observe",.symbol "declared",.symbol "step",x,y],
      .expression [.symbol "modal-question",.symbol "declared",x,.symbol "yes",.symbol "top"]]) =
      .ok [⟨[],⟨"M","A",.symbol "relations"⟩⟩,⟨[],⟨"M","B",.symbol "relations"⟩⟩] := by
  simp [ownStages,TypedDiagram.questions]
  rfl

example (term : Atom) :
    (ownStages (.expression [.symbol "cover",.symbol "declared",.symbol "presentation",
      .symbol "missing",term])).isOk = false := by
  rw [ownStages,TypedDiagram.questions]
  · rfl
  · simp

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
