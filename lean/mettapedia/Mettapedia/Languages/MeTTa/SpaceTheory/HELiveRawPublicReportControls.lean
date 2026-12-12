module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

/-!
# Controls for the live HE public report

The same fresh name can survive in successive answers after a real binding
read. Reading and then numbering the whole word keeps that sharing visible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Result Frame)
open HECanonicalReports (Report)
open HELiveRawBodies (Answer)
open HELiveRawPublicReports (RenamedAnswer presentRaw canonicalWord)
open Mettapedia.Machines.FirstAppearanceOrdinal (Coordinate)

protected def stored : Value := .expression .held [.symbol "stored"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (stored)
protected def frame : RawBindingScopeExit.Frame := [⟨["captured"], "captured", some stored⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (frame)
protected def marked (name : String) : Value := .expression .held [.var "captured", .var name]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (marked)
protected def first : HERawEquationEntry.Result := (marked "private-a", frame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (first)
protected def following : Result := (.var "private-a", Frame.empty)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (following)
protected def names : Equiv.Perm String := Equiv.swap "private-a" "private-b"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (names)

private theorem captured_is_fixed : names "captured" = "captured" := by
  unfold names
  exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private theorem same_lookup : RawBindingReadout.RenamesLookups names
    (RawBindingScopeExit.graph frame) (RawBindingScopeExit.graph frame) := by
  have same : RawBindingReadout.renamedGraph names (RawBindingScopeExit.graph frame) =
      RawBindingScopeExit.graph frame := by
    change [(names "captured", RawBindingReadout.Slot.assigned (stored.rename names))] =
      [("captured", RawBindingReadout.Slot.assigned stored)]
    simp only [captured_is_fixed, stored, Value.rename_expression, Value.rename_symbol, List.map_cons, List.map_nil]
  have transported := RawBindingReadout.renamedGraph_has_renamed_lookups names (RawBindingScopeExit.graph frame)
  rw [same] at transported
  exact transported

protected def renamed (occurrence : HERawEquationEntry.Result) : HERawEquationEntry.Result :=
  (occurrence.1.rename names, frame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (renamed)

theorem one_read_reopens_the_parent_and_keeps_the_child_held :
    presentRaw ["captured"] first =
      (.expression .active [stored, .var "private-a"], [("captured", stored)]) := by cbv

protected def renderedStored : HECanonicalReports.RenderedAtom := .expression .held [.symbol "stored"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (renderedStored)

theorem mixed_word_uses_the_same_fresh_ordinal_twice :
    canonicalWord .ready ["captured"] ["captured"] [.raw first, .ordinary following] =
      [[⟨.expression .active [renderedStored, .var (.fresh 0)], [(.authored "captured", renderedStored)]⟩],
       [⟨.var (.fresh 0), [(.authored "captured", .var (.authored "captured"))]⟩]] := by cbv

theorem live_bindings_and_shared_names_survive_a_coherent_renaming :
    canonicalWord .ready ["captured"] ["captured"] [.raw (renamed first), .ordinary (following.rename names)] =
      canonicalWord .ready ["captured"] ["captured"] [.raw first, .ordinary following] := by
  have fixed : MachineReports.UpToRenaming.Fixes (↑(["captured"].toFinset) : Set String) names := by
    intro name present
    have only : name = "captured" := by simpa using present
    subst name
    exact captured_is_fixed
  have paired : List.Forall₂ (RenamedAnswer names) [.raw first, .ordinary following]
      [.raw (renamed first), .ordinary (following.rename names)] :=
    .cons (.raw ⟨rfl, same_lookup⟩) (.cons (.ordinary following) .nil)
  have exactReports := HELiveRawPublicReports.coherent_word_gets_the_same_ordinals
    .ready ["captured"] ["captured"] names fixed paired
  simpa only [List.map_cons, List.map_nil, captured_is_fixed] using exactReports

protected def unfixed (name : String) : Answer := .raw (.var name, [])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls (unfixed)

theorem whole_word_distinguishes_sharing_from_two_names :
    canonicalWord .ready [] [] [unfixed "a", unfixed "a"] ≠
      canonicalWord .ready [] [] [unfixed "b", unfixed "c"] := by
  have shared : canonicalWord .ready [] [] [unfixed "a", unfixed "a"] =
      [[⟨.var (.fresh 0), []⟩], [⟨.var (.fresh 0), []⟩]] := by cbv
  have separate : canonicalWord .ready [] [] [unfixed "b", unfixed "c"] =
      [[⟨.var (.fresh 0), []⟩], [⟨.var (.fresh 1), []⟩]] := by cbv
  rw [shared, separate]
  intro impossible
  have tail := (List.cons.inj impossible).2
  have batch := (List.cons.inj tail).1
  have value := congrArg Report.value (List.cons.inj batch).1
  have distinct := HECanonicalReports.RenderedAtom.var.inj value
  exact Nat.noConfusion (Coordinate.fresh.inj distinct)

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReportControls
