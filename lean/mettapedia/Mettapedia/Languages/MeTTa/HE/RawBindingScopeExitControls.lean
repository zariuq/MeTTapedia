import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

/-!
# Scope exit controls

Visible names remain authored occurrences in the delivered term. A removed
alias can expose a live name without reopening the returned expression.
Detachment order can change a later read even when the delivered term is
literally identical.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit.Controls

open Spec.Eval.Entry (Value)

private def live (name : String) : Bool := name == "keep"
private def held : Value := .expression .held [.symbol "Value"]
private def before : Frame :=
  [⟨["old", "keep"], "old", none⟩, ⟨["temporary"], "temporary", some held⟩]
private def priority : List String := ["old", "keep", "temporary"]
private def order : Schedule := ⟨priority, [⟨"old", priority⟩, ⟨"temporary", priority⟩]⟩
private def incoming : Value := .expression .held [.symbol "Result", .var "old", .var "temporary", .var "keep"]
private def delivered : Value := .expression .held [.symbol "Result", .var "keep", held, .var "keep"]
private def after : Frame := [⟨["keep"], "keep", none⟩]

theorem exposing_locals_reselects_the_alias_without_reopening_its_parent :
    Exits before live order incoming delivered after := by
  apply (exit_exact ..).mpr
  cbv

theorem the_parent_has_exactly_its_visible_members :
    ∀ name, name ∈ names after ↔ name ∈ names before ∧ live name = true :=
  exposing_locals_reselects_the_alias_without_reopening_its_parent.visible_members (by decide +kernel)

private def missingRemoval : Schedule := ⟨priority, [⟨"old", priority⟩]⟩

theorem skipping_one_departing_name_is_not_a_completed_exit :
    ¬ ∃ out kept, Exits before live missingRemoval incoming out kept := by
  rintro ⟨out, kept, exited⟩
  have checked := (exit_exact ..).mp exited
  have incomplete : exit before live missingRemoval incoming = none := by cbv
  rw [incomplete] at checked
  cases checked

private def multi : Frame := [⟨["old", "left", "right"], "old", none⟩]
private def both (name : String) : Bool := name != "old"
private def leftFirst : List String := ["old", "left", "right"]
private def rightFirst : List String := ["old", "right", "left"]
private def removeOld (names : List String) : Schedule := ⟨names, [⟨"old", names⟩]⟩

theorem two_eligible_surviving_aliases_are_not_a_single_spelling :
    Exits multi both (removeOld leftFirst) (.var "old") (.var "left")
        [⟨["left", "right"], "left", none⟩] ∧
      Exits multi both (removeOld rightFirst) (.var "old") (.var "right")
        [⟨["left", "right"], "right", none⟩] ∧
      Value.erase (.var "left") ≠ Value.erase (.var "right") := by
  refine ⟨(exit_exact ..).mpr ?_, (exit_exact ..).mpr ?_, ?_⟩
  · cbv
  · cbv
  · simpa only [Value.erase] using (show OSLFCore.Atom.var "left" ≠ OSLFCore.Atom.var "right" by decide +kernel)

private def waiting : Value := .expression .held [.symbol "Wrap", .var "a"]
private def rewritten : Value := .expression .active [.symbol "Wrap", .symbol "Found"]
private def mixed : Frame :=
  [⟨["keep"], "keep", some waiting⟩, ⟨["a", "b"], "a", some (.symbol "Found")⟩]
private def closes (first second : String) : Schedule :=
  let all := ["keep", "a", "b"]
  ⟨all, [⟨first, all⟩, ⟨second, all⟩]⟩
private def firstAfter : Frame := [⟨["keep"], "keep", some waiting⟩]
private def secondAfter : Frame := [⟨["keep"], "keep", some rewritten⟩]

/-- Both executions return `$keep` unchanged. The first deposits `Found`
under `$b` and the second under `$a`. Only the second revises `$keep`'s
stored term and opens that term's mark. -/
theorem last_departing_alias_changes_a_later_read :
    Exits mixed live (closes "a" "b") (.var "keep") (.var "keep") firstAfter ∧
      Exits mixed live (closes "b" "a") (.var "keep") (.var "keep") secondAfter ∧
      RawBindingReadout.Resolves (graph firstAfter) ⟨[], "keep"⟩ (.value waiting) ∧
      RawBindingReadout.Resolves (graph secondAfter) ⟨[], "keep"⟩ (.value rewritten) := by
  refine ⟨(exit_exact ..).mpr ?_, (exit_exact ..).mpr ?_,
    (RawBindingReadout.resolves_iff ..).mpr ?_, (RawBindingReadout.resolves_iff ..).mpr ?_⟩ <;> cbv

theorem the_legal_schedule_has_a_source_run :
    ∃ out kept, Exits mixed live (closes "a" "b") (.var "keep") out kept := by
  apply exit_exists
  · decide +kernel
  · decide +kernel
  · intro edit present name member
    simp only [closes, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> exact member

private def linkedNames : Frame := [⟨["exiting","retained"],"exiting",none⟩]
private def retainedName : Frame := [⟨["retained"],"retained",none⟩]
private def heldName (name : String) : Value := .expression .held [.symbol "Reply",.var name]
private def firstExit : Schedule := ⟨["exiting","retained"],[⟨"exiting",["retained"]⟩]⟩
private def lastExit : Schedule := ⟨["retained"],[⟨"retained",[]⟩]⟩
private def oneExit : Schedule := ⟨["exiting","retained"],[⟨"exiting",["retained"]⟩,⟨"retained",[]⟩]⟩

/-- Both routes discard the same names, but the intermediate handler
can select an alias that is no longer available at the outer handler. -/
theorem omitting_an_intermediate_scope_can_change_the_returned_name :
    Exits linkedNames (· == "retained") firstExit (heldName "exiting") (heldName "retained") retainedName ∧
    Exits retainedName (fun _ => false) lastExit (heldName "retained") (heldName "retained") [] ∧
    Exits linkedNames (fun _ => false) oneExit (heldName "exiting") (heldName "exiting") [] ∧
    (heldName "retained").erase ≠ (heldName "exiting").erase := by
  refine ⟨(exit_exact ..).mpr ?_,(exit_exact ..).mpr ?_,(exit_exact ..).mpr ?_,?_⟩
  · cbv
  · cbv
  · cbv
  · intro same
    have erased (name : String) : (heldName name).erase = .expression [.symbol "Reply",.var name] := by
      simp only [heldName,Value.erase,List.map_cons,List.map_nil]
    rw [erased,erased] at same
    have name := OSLFCore.Atom.var.inj (List.cons.inj (List.cons.inj (OSLFCore.Atom.expression.inj same)).2).1
    exact (by decide : ("retained" : String) ≠ "exiting") name

#print axioms exposing_locals_reselects_the_alias_without_reopening_its_parent
#print axioms the_parent_has_exactly_its_visible_members
#print axioms skipping_one_departing_name_is_not_a_completed_exit
#print axioms two_eligible_surviving_aliases_are_not_a_single_spelling
#print axioms last_departing_alias_changes_a_later_read
#print axioms the_legal_schedule_has_a_source_run
#print axioms omitting_an_intermediate_scope_can_change_the_returned_name

end Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit.Controls
