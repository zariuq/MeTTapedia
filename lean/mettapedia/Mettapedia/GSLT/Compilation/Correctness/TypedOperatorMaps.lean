module

public import Mettapedia.GSLT.Compilation.Correctness.InterpretedPaths
public import Mettapedia.GSLT.Compilation.Correctness.StageReadings
public import Mettapedia.GSLT.Control.InterpretedCarriers

/-!
# Typed operation images in a selected source presentation

At a fixed interpretation of the sorts, checking a constructor
supplies a term operation at all ambient contexts. Carrying the
typed declarations of the collection algebras then supplies their
primitive equations. The rule and law checks compare operational
images as before. Both the strict and the path observation can use
the same static evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.WellSorted (HasType)
open Structural (Event)
open Structural.Table (unrestricted)

variable {A B : Stage} {f : Specification}

structure Sorted (A B : Stage) (f : Specification) : Prop where
  signature : Control.OperatorTemplates.Typing.signature A.definition B.definition f.images
  carriers : Control.OperatorTemplates.Typing.carriers A.definition B.definition f.images

namespace Sorted

variable (valid : Sorted A B f)

include valid in
theorem typed {F Γ x t} (ok : HasType A.definition F Γ x t) :
    HasType B.definition F Γ (f.image x) t :=
  Control.OperatorTemplates.Typing.typed valid.signature ok

include valid in
theorem structurePreserved : Carriers f.images A.definition B.definition :=
  fun _ _ h => Control.OperatorTemplates.Typing.structural valid.signature valid.carriers h

include valid in
theorem occurrence (direct : Checked A B f)
    (request : A.Visit) {n : Nat} (ok : request.verify n) :
    ∃ event, f.event B.definition request.event = some event ∧ Event.program B event ∧
      event.start = f.image request.before ∧ event.finish = f.image request.after ∧
      HasType B.definition request.question.free request.question.ambient event.start request.question.input ∧
      HasType B.definition request.question.free request.question.ambient event.finish request.question.output := by
  obtain ⟨received,_,_,left,right⟩ := request.checked ok
  have act : Interpretations.Generated A B (.interpreted B f) := .operation direct
  obtain ⟨event,read,done,first,last⟩ := act.program _ received
  exact ⟨event,read,done,first,last,first.symm ▸ valid.typed left,last.symm ▸ valid.typed right⟩

end Sorted

namespace Specification

variable (f)

/-- Collection laws are checked at their declared carriers. -/
def sorted (l k : Syntax.LanguageDef.Source) :=
  Control.OperatorTemplates.Typing.signature l k f.images &&
    Control.OperatorTemplates.Typing.carriers l k f.images

theorem sorted_iff (A B : Stage) : f.sorted A.definition B.definition ↔ Sorted A B f := by
  rw [sorted,Bool.and_eq_true]
  exact ⟨fun p => ⟨p.1,p.2⟩,fun p => ⟨p.signature,p.carriers⟩⟩

def exactImage (A B : Stage) : Option {d : Specification //
    Sorted (unrestricted A) (unrestricted B) d ∧ Checked (unrestricted A) (unrestricted B) d} :=
  if ok : f.sorted A.definition B.definition && f.images.all Control.OperatorTemplates.linear &&
      f.groups A.definition B.definition && reads f.images f.positions A.definition B.definition &&
      laws f.images f.equations A.definition B.definition then
    some ⟨f,by
      simp only [Bool.and_eq_true] at ok
      have typed : Sorted (unrestricted A) (unrestricted B) f :=
        (f.sorted_iff _ _).mp ok.1.1.1.1
      exact ⟨typed,f.permissions _ _ ok.1.1.1.2 ok.1.1.2,ok.1.2,ok.2,typed.structurePreserved⟩⟩
  else none

def copiedImage (A B : Stage) : Option {d : Specification //
    Sorted (unrestricted A) (unrestricted B) d ∧ Copies (unrestricted A) (unrestricted B) d} :=
  if ok : f.sorted A.definition B.definition && f.images.all Control.OperatorTemplates.Repetition.complete &&
      f.groups A.definition B.definition && reads f.images f.positions A.definition B.definition &&
      laws f.images f.equations A.definition B.definition then
    some ⟨f,by
      simp only [Bool.and_eq_true] at ok
      have typed : Sorted (unrestricted A) (unrestricted B) f :=
        (f.sorted_iff _ _).mp ok.1.1.1.1
      exact ⟨typed,ok.1.1.1.2,⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,
        f.cuts _ _ ok.1.1.2,ok.1.2,ok.2,typed.structurePreserved⟩⟩
  else none

end Specification

#print axioms Sorted.typed
#print axioms Sorted.occurrence
#print axioms Specification.exactImage
#print axioms Specification.copiedImage

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
