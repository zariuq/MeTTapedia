module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
public import Mathlib.Data.List.Flatten

/-!
# Selection at a private premise return

A caller can use different replies at two ports that ask the same question.
The selection sees the replies already accepted on this branch, most
recent first. The shared provider supplies its original occurrence list
to every caller.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open EvaluationPremiseMachine (Answers Table)

abbrev ReplyHistory := List (Pattern × Answer)

def selectReplies (permit : ReplyHistory → Pattern → Answer → Bool) :
    Code → ReplyHistory → Code
  | .invoke question resume, accepted =>
    .invoke question fun answer =>
      if permit accepted question answer then
        selectReplies permit (resume answer) ((question, answer) :: accepted)
      else .refuse
  | body, _ => body

theorem bodyAnswers_selectReplies_sublist (call : Pattern → Answers)
    (permit : ReplyHistory → Pattern → Answer → Bool) (body : Code) (accepted : ReplyHistory) :
    List.Sublist (bodyAnswers call (selectReplies permit body accepted))
      (bodyAnswers call body) := by
  induction body generalizing accepted with
  | invoke question resume ih =>
    simp only [selectReplies, bodyAnswers]
    apply List.Sublist.flatMap_right
    intro answer _
    split
    · exact ih answer _
    · exact List.nil_sublist _
  | refuse | yield | check | fresh => exact List.Sublist.refl _

@[simp] theorem selectReplies_all (body : Code) (accepted : ReplyHistory) :
    selectReplies (fun _ _ _ => true) body accepted = body := by
  induction body generalizing accepted with
  | invoke question resume ih =>
    simp [selectReplies, ih]
  | refuse | yield | check | fresh => rfl

def scanSelecting (code : Table) (call : Pattern → Answers)
    (permit : RuleId → ReplyHistory → Pattern → Answer → Bool) (source : Pattern) : Answers :=
  (entries code source).flatMap fun (id, body) =>
    bodyAnswers call (selectReplies (permit id) body [])

theorem scanSelecting_sublist (code : Table) (call : Pattern → Answers)
    (permit : RuleId → ReplyHistory → Pattern → Answer → Bool) (source : Pattern) :
    List.Sublist (scanSelecting code call permit source) (scan code call source) := by
  unfold scanSelecting scan
  apply List.Sublist.flatMap_right
  rintro ⟨id, body⟩ _
  exact bodyAnswers_selectReplies_sublist call (permit id) body []

@[simp] theorem scanSelecting_all (code : Table) (call : Pattern → Answers) (source : Pattern) :
    scanSelecting code call (fun _ _ _ _ => true) source = scan code call source := by
  simp [scanSelecting, scan]

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
