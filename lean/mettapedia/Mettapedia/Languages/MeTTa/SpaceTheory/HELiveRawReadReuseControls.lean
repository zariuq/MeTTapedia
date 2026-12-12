module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuse
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# What a retained live HE selection must protect

An unrelated imported assignment permits reuse. Filling a previously
empty imported lookup or changing dependency order changes the selected
arrow. A depth edit can change a cast even with identical declarations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program run)
open Mettapedia.Machines.VersionedValidation (RetainedDecision record resolve resolve_exact use use_recomputed_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads Presents)
open HELiveRawBodies
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open HEImportedSymbolTypes.Examples (afterOneEdit editVersion edit_is_versioning)
open TypeReadSupply (Supply)

protected def head : Value := .symbol "measure"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (head)
protected def arrow (result : String) : SelectedTypePolicy :=
  ⟨.expression [.symbol "->",.symbol result],[],.symbol result,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (arrow)
protected def declaration (subject : Value) (result : String) : Atom :=
  .expression [.symbol ":",subject.erase,(arrow result).functionType]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (declaration)

protected abbrev TypeSnapshot := HEImportedSymbolTypes.Snapshot
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (TypeSnapshot)

protected def imported (order : List ModId) (first : List Atom) : TypeSnapshot :=
  ⟨⟨⟨Space.empty,order⟩,fun origin =>
    if origin = 7 then Space.ofList first else if origin = 9 then Space.ofList [declaration head "Later"] else Space.empty⟩,2⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (imported)
protected def initial := imported [7,9] []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (initial)
protected def unrelated := imported [7,9] [declaration (.symbol "other") "Earlier"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (unrelated)
protected def inserted := imported [7,9] [declaration head "Earlier"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (inserted)
protected def reversed := imported [9,7] [declaration head "Earlier"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (reversed)
protected def source := HEImportedPullControls.source
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (source)
protected def limits : HEPullRawCast.Limits := ⟨8,10⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (limits)
protected def supply : Supply := ⟨[],0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (supply)
protected def authored : HERawTypedPreparation.Site := ⟨[],[],.active,head,[],Atom.undefinedType⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (authored)
protected def request := applicability authored [] Bindings.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (request)
protected def budget := 40
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (budget)
protected def selectPlan := HEPullRawApplicability.plan source limits request budget supply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (selectPlan)
protected def chosen (result : String) : HEPullRawApplicability.Offer := .invoke (arrow result) Bindings.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (chosen)
protected def history (earlier later : TypeSnapshot) (time : Cut 1) := (afterOneEdit earlier later time).read
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (history)

protected def saved (earlier later : TypeSnapshot) {A : Type} (query : Program HEPullRawCast.Key HEPullRawCast.Reply A) (time : Cut 1) :
    RetainedDecision (history earlier later) id (editVersion earlier later) query time :=
  RetainedDecision.save (history earlier later) id (editVersion earlier later) query (earlier := 0) (Fin.zero_le _)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (saved)

protected def serve (earlier later : TypeSnapshot) {A : Type} (query : Program HEPullRawCast.Key HEPullRawCast.Reply A) :=
  resolve query 1 (some (saved earlier later query 1))

private theorem served_fresh (earlier later : TypeSnapshot) {A : Type}
    (query : Program HEPullRawCast.Key HEPullRawCast.Reply A) :
    (HELiveRawReadReuseControls.serve earlier later query).1.observation = run later.read query := by
  have exactAnswer := resolve_exact (edit_is_versioning earlier later) query 1 (some (saved earlier later query 1))
  exact congrArg Mettapedia.Machines.VersionedValidation.Decision.observation exactAnswer

private theorem changed_read_recomputes (earlier later : TypeSnapshot) {A : Type}
    (query : Program HEPullRawCast.Key HEPullRawCast.Reply A) {key : HEPullRawCast.Key} {reply : HEPullRawCast.Reply}
    (read : (key,reply) ∈ (run earlier.read query).reads) (changed : later.read key ≠ reply) :
    (HELiveRawReadReuseControls.serve earlier later query).2 = .recomputed := by
  change (use id (editVersion earlier later) (history earlier later) query 1
    (record id (editVersion earlier later) (history earlier later) query 0)).2 = .recomputed
  apply (use_recomputed_iff (edit_is_versioning earlier later) query (show (0 : Cut 1) ≤ 1 from Fin.zero_le _)).mpr
  intro agrees
  exact changed (agrees _ read)

protected def reads (earlier later : TypeSnapshot) : Unit → CastReads (Cut 1) := fun _ =>
  CastReads.versioned source limits (history earlier later) id id (editVersion earlier later)
    (edit_is_versioning earlier later) (fun time query => some (saved earlier later query time))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (reads)

protected def env : Environment Unit (Cut 1) where
  view _ _ := Space.empty
  services := {contextPayload := fun _ => .custom "Space" "module", nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (env)

protected def site : Site Unit Nat := ⟨0,.head ⟨authored,arrow "Later"⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (site)
protected def state : Session (Cut 1) Nat := {ambient := 1,names := supply,parentScope := fun _ => some []}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (state)
private theorem empty_record : Presents Bindings.empty [] := by
  refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
  intro _ member
  cases member

protected def afterSelection (later : TypeSnapshot) : Session (Cut 1) Nat :=
  {state with names := (run later.read selectPlan).answer.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (afterSelection)

private theorem selects_live (earlier later : TypeSnapshot) (result : String)
    (selected : (run later.read selectPlan).answer.1 = .decided [chosen result]) :
    Instruction env .ready (reads earlier later) 10 (.select site authored []) state
      [.pending (.offer site authored [] (chosen result))] (afterSelection later) := by
  have allowed : (reads earlier later ()).Selects 1 request supply (afterSelection later).names [chosen result] := by
    refine ⟨budget,?_⟩
    change (HELiveRawReadReuseControls.serve earlier later selectPlan).1.observation.answer = _
    rw [served_fresh]
    exact Prod.ext selected rfl
  exact Instruction.select (env := env) (policy := .ready) (casts := reads earlier later) (bounds := 10)
    (site := site) (written := authored) (before := state) (record := Bindings.empty) (visible := [])
    rfl empty_record allowed

theorem unrelated_import_edit_reuses_the_live_selection :
    (HELiveRawReadReuseControls.serve initial unrelated selectPlan).2 = .reused ∧
    Instruction env .ready (reads initial unrelated) 10 (.select site authored []) state
      [.pending (.offer site authored [] (chosen "Later"))] (afterSelection unrelated) :=
  ⟨by cbv,selects_live initial unrelated "Later" (by cbv)⟩

theorem the_empty_read_is_in_the_actual_selection_trace :
    (.annotation (.importedAssignment 7 head.erase),.annotation (.annotations [])) ∈ (run initial.read selectPlan).reads := by
  cbv
  exact List.Mem.tail _ (List.Mem.tail _ (.head _))

theorem filling_an_empty_imported_read_changes_live_selection :
    (HELiveRawReadReuseControls.serve initial inserted selectPlan).2 = .recomputed ∧
    Instruction env .ready (reads initial inserted) 10 (.select site authored []) state
      [.pending (.offer site authored [] (chosen "Earlier"))] (afterSelection inserted) :=
  ⟨changed_read_recomputes initial inserted selectPlan the_empty_read_is_in_the_actual_selection_trace (by cbv; simp),
    selects_live initial inserted "Earlier" (by cbv)⟩

theorem ignoring_dependency_order_would_pick_the_wrong_arrow :
    (HELiveRawReadReuseControls.serve inserted reversed selectPlan).2 = .recomputed ∧
    (run inserted.read selectPlan).answer.1 = .decided [chosen "Earlier"] ∧
    Instruction env .ready (reads inserted reversed) 10 (.select site authored []) state
      [.pending (.offer site authored [] (chosen "Later"))] (afterSelection reversed) := by
  have readOrder : (.annotation .dependencyOrder,.annotation (.order [7,9])) ∈ (run inserted.read selectPlan).reads := by
    cbv
    exact List.Mem.tail _ (.head _)
  have different : reversed.read (.annotation .dependencyOrder) ≠ .annotation (.order [7,9]) := by
    change (.annotation (.order [9,7]) : HEPullRawCast.Reply) ≠ .annotation (.order [7,9])
    decide
  exact ⟨changed_read_recomputes inserted reversed selectPlan readOrder different,
    by cbv,selects_live inserted reversed "Later" (by cbv)⟩

theorem an_agreeing_stamp_does_not_complete_a_different_plan :
    (HELiveRawReadReuseControls.serve initial unrelated selectPlan).2 = .reused ∧
    (run unrelated.read (HEPullRawApplicability.plan source limits request 0 supply)).answer.1 = .paused :=
  ⟨unrelated_import_edit_reuses_the_live_selection.1,by cbv⟩

open HEImportedPullControls (x a b c upper)

protected def subtypeView (limit : Nat) := HEImportedPullControls.snapshot b limit [upper a b,upper b c]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (subtypeView)
protected def castRequest : HEPullRawCast.Request := ⟨[],[],.ofAtom x,c,Bindings.empty⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (castRequest)
protected def castPlan := HEPullRawCast.plan source limits castRequest budget supply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls (castPlan)

theorem changing_only_the_depth_policy_recomputes_a_cast :
    (HELiveRawReadReuseControls.serve (subtypeView 1) (subtypeView 2) castPlan).2 = .recomputed ∧
    (run (subtypeView 1).read castPlan).answer.1 =
      .decided (.selected (.limit (HESubtypeDemands.depthError x 1))) ∧
    (HELiveRawReadReuseControls.serve (subtypeView 1) (subtypeView 2) castPlan).1.observation.answer.1 =
      .decided (.selected (.matched c Bindings.empty [])) := by cbv

#print axioms unrelated_import_edit_reuses_the_live_selection
#print axioms filling_an_empty_imported_read_changes_live_selection
#print axioms ignoring_dependency_order_would_pick_the_wrong_arrow
#print axioms the_empty_read_is_in_the_actual_selection_trace
#print axioms an_agreeing_stamp_does_not_complete_a_different_plan
#print axioms changing_only_the_depth_policy_recomputes_a_cast

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuseControls
