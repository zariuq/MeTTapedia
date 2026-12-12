module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
public import Mettapedia.GSLT.Control.LocalStrategyOccurrences

@[expose] public section

/-! # Source occurrence slots at the private root return

A completed root producer uses the very same menu positions as the
local-strategy machine. Its answer index therefore survives private
return even when another occurrence has an equal reply.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.SourceOccurrences

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Machines.Refocusing (Configuration)
open PrivateCalls.Source.Controller (RuleId Reply rootReplies rootReplies_empty_iff)
open PrivateCalls.Source.RootCalls (completedAt completedAt_iff)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open Control.LocalStrategy (Stack)
open Control.LocalStrategy.Occurrences (next)

theorem root_slot {p : EvaluationLocalWords.Program} (qualified : ClosedPremises.Program p.presentation)
    {subject : Pattern} {depth slot : Nat} {answer : Witness × Pattern} :
    (RuleId.hit slot,Reply.reduct answer) ∈ rootReplies qualified depth subject ↔
      sourceHeight subject ≤ depth ∧ (p.interface.roots subject)[slot]? = some answer := by
  by_cases enough : sourceHeight subject ≤ depth
  · have complete : completedAt qualified depth subject = some (p.interface.roots subject) :=
      (completedAt_iff qualified).mpr ⟨enough,p.source.roots.run_eq_ordinary qualified.admitted subject⟩
    rw [rootReplies,complete]
    cases menu : p.interface.roots subject with
    | nil => simp [enough]
    | cons first more =>
      simp only [enough,true_and,List.mem_map]
      constructor
      · rintro ⟨⟨item,i⟩,found,equal⟩
        have same := Prod.mk.inj equal
        have ordinal : i = slot := RuleId.hit.inj same.1
        have payload : item = answer := Reply.reduct.inj same.2
        subst i
        subst item
        exact List.mk_mem_zipIdx_iff_getElem?.mp found
      · intro found
        exact ⟨(answer,slot),List.mk_mem_zipIdx_iff_getElem?.mpr found,rfl⟩
  · have empty := (rootReplies_empty_iff qualified depth subject).mpr (Nat.lt_of_not_ge enough)
    simp [empty,enough]

theorem focus_slot {p : EvaluationLocalWords.Program} {root mode : String}
    (ctx : Stack Pattern String String Witness root mode) {subject : Pattern}
    {first answer : Witness × Pattern} {more : List (Witness × Pattern)} {slot : Nat} :
    (some slot,Configuration.attempt ctx (subject,first,more) answer) ∈
        next p.interface (.focus ctx (subject,first,more)) ↔
      (first :: more)[slot]? = some answer := by
  change (some slot,Configuration.attempt ctx (subject,first,more) answer) ∈
    (((first :: more).map (Configuration.attempt ctx (subject,first,more))).zipIdx.map
      (fun entry => (some entry.2,entry.1))) ↔ _
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨state,i⟩,found,equal⟩
    have same := Prod.mk.inj equal
    have ordinal := Option.some.inj same.1
    change i = slot at ordinal
    subst i
    have matched : state = Configuration.attempt ctx (subject,first,more) answer := same.2
    subst state
    have selected := List.mk_mem_zipIdx_iff_getElem?.mp found
    rw [List.getElem?_map] at selected
    cases read : (first :: more)[slot]? with
    | none => simp [read] at selected
    | some actual =>
      have equal : Configuration.attempt ctx (subject,first,more) actual =
          Configuration.attempt ctx (subject,first,more) answer := by simpa [read] using selected
      exact congrArg (fun state => match state with
        | Configuration.attempt _ _ candidate => some candidate
        | _ => none) equal
  · intro selected
    refine ⟨(Configuration.attempt ctx (subject,first,more) answer,slot),?_,rfl⟩
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_map,selected]
    rfl

/-- A guest slot in the focused source state and the derived controller's
completed private root menu have the same occurrence identity. -/
theorem selects_iff_returns {p : EvaluationLocalWords.Program} {root mode : String}
    (qualified : ClosedPremises.Program p.presentation) (ctx : Stack Pattern String String Witness root mode)
    {subject : Pattern} {first answer : Witness × Pattern} {more : List (Witness × Pattern)} {depth slot : Nat}
    (menu : p.interface.roots subject = first :: more) (enough : sourceHeight subject ≤ depth) :
    (some slot,Configuration.attempt ctx (subject,first,more) answer) ∈
        next p.interface (.focus ctx (subject,first,more)) ↔
      (RuleId.hit slot,Reply.reduct answer) ∈ rootReplies qualified depth subject := by
  rw [focus_slot,root_slot,menu]
  exact (and_iff_right enough).symm

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.SourceOccurrences
