module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeResumeRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls
-- Kernel cbv/decide reduction needs Nat.repr from Init.Data.Repr.
import all Init.Data.Repr

/-!
# Separating examples at the reached range return

A reached scope can add a name after installation. The parent exit
may keep the same returned value while changing the representative
or the refreshed payload left for the next operation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open HERawEquationEntry (Call)
open HERawFunctionFrames (Chain SharedScopes)
open RawBindingScopeExit (Class Frame Schedule)
open HELiveRawBodies (PendingRange ReturnDemand Work resumeRange)
open HELiveRawReturns (Session)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (base site payload)

protected def held : Value := .expression .held [.symbol "kept-outline"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (held)
protected def call : Call := ⟨.symbol "caller",Atom.atomType,[],[],[]⟩
protected def space : GroundedValue := .custom "Space" "module"
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (space)
protected def token : GroundedValue := .custom "Native" "return"
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (token)
protected def saved : Chain := chain ⟨"result","returned"⟩ RenamingControls.call space token ["entry"]
protected def live : SharedScopes := [["earlier"],["late"]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (live)
protected def moveName : Equiv.Perm String := Equiv.swap "late" "moved-late"
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (moveName)

protected def received (name : String) (word : Option (Resumption × ReturnLayout)) : Option (Value × Bool × Bool) :=
  word.map fun (resumed,layout) => (resumed.args.received,
    layout.functionScope.contains name,layout.nativeScope.contains name)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (received)

theorem the_renamed_return_reads_the_live_address_without_changing_the_held_value :
    received "late" (reachedReadback RenamingControls.saved live 1 held) = some (held,true,false) ∧
      received "moved-late" (reachedReadback (RenamingControls.saved.rename moveName) (live.map (List.map moveName)) 1
        (held.rename moveName)) = some (held,true,false) ∧
      reachedReadback (RenamingControls.saved.rename moveName) (live.map (List.map moveName)) 2 (held.rename moveName) = none := by cbv

theorem a_cyclic_filled_slot_stays_a_variable_under_renaming :
    let cycle := Value.expression .held [.symbol "Loop",.var "late"]
    resultSlot "late" cycle = .var "late" ∧
      resultSlot (moveName "late") (cycle.rename moveName) = .var "moved-late" := by cbv

protected def twoSurvivors : Frame := [⟨["gone","a","b"],"gone",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (twoSurvivors)
protected def lookHere := (["a","b"] : List String).contains
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (lookHere)
protected def scheduleA : Schedule := ⟨["gone","a","b"],[⟨"gone",["a","b"]⟩]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (scheduleA)
protected def scheduleB : Schedule := ⟨["gone","a","b"],[⟨"gone",["b","a"]⟩]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (scheduleB)

theorem the_same_projected_value_can_leave_different_surviving_aliases :
    RawBindingScopeExit.exit twoSurvivors lookHere scheduleA (.var "gone") =
      some (.var "a", [⟨["a","b"],"a",none⟩]) ∧
    RawBindingScopeExit.exit twoSurvivors lookHere scheduleB (.var "gone") =
      some (.var "a", [⟨["a","b"],"b",none⟩]) := by cbv

protected def hiddenValue : Class := ⟨["gone"],"gone",some held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (hiddenValue)
protected def survivingValue : Class := ⟨["keep"],"keep",some (.expression .held [.symbol "Wrap",.var "gone"])⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (survivingValue)
protected def projected : Value := .expression .held [.symbol "Look",held]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (projected)
protected def kept : Frame := [⟨["keep"],"keep",some (.expression .active [.symbol "Wrap",held])⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (kept)
protected def source : Reply := ⟨.expression .held [.symbol "Look",.var "gone"],[hiddenValue,survivingValue]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (source)
private def leaving : Schedule := ⟨["gone","keep"],[⟨"gone",["keep"]⟩]⟩

private theorem actualRead : Readback [.expose ["keep"]] source (projected,kept) := by
  apply Readback.expose (schedule := leaving)
  · exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  · exact .done _

theorem the_renamed_readback_keeps_the_refreshed_frame_and_nested_mark :
    Readback ([.expose ["keep"]].map (ReturnAction.rename (Equiv.swap "gone" "renamed-gone")))
      (renameReturned (Equiv.swap "gone" "renamed-gone") source)
      (renameReturned (Equiv.swap "gone" "renamed-gone") (projected,kept)) :=
  actualRead.renamed _

protected def fenceFrame (representative : String) : Frame := [⟨["alias"],representative,none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (fenceFrame)
protected def oldSupply : Supply := ⟨[],0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (oldSupply)
protected def layout : ReturnLayout := ⟨⟨"waiting",returnAtom (.var "waiting"),[],.active⟩,[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (layout)

theorem both_allocations_avoid_a_raw_representative_absent_from_its_members :
    let initial := allocate oldSupply (protectedNames [] {RenamingControls.call with frame := fenceFrame "result#0"})
    let checked := allocateCheck oldSupply layout (fenceFrame "ret#0")
    (initial.names.result == "result#0") = false ∧ initial.supply.used.contains "result#0" = true ∧
      (checked.binder == "ret#0") = false ∧ checked.supply.used.contains "ret#0" = true := by cbv

protected def pending : PendingRange :=
  ⟨⟨RenamingControls.call.reduced,held,.ofAtom Atom.atomType,space⟩,["late"],some 9,[.expose ["late"]]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (pending)

theorem the_checked_range_keeps_its_atom_demand_and_numeric_guard :
    HERawInvocationSyntax.mettaEntryAction .reuse (pending.rename moveName).args.received.status
      (pending.rename moveName).args.received.erase (pending.rename moveName).args.range.erase = .deliver ∧
    (pending.rename moveName).guard 9 = .overflow ∧
    (pending.rename moveName).guard 10 = .enter ∧
    ({pending with depth := none}.rename moveName).guard 9 = .unlocated := by cbv

protected def before : Session Unit Nat :=
  {ambient := (), names := oldSupply, parentScope := fun _ => some [],
    sharedScopes := live, parentSourceDepth := fun _ => some 4}
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (before)
protected def named : Chain := chain ⟨"result","returned"⟩ RenamingControls.call (payload true) token ["entry"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (named)
protected def demand := ReturnDemand.ofCall RenamingControls.call RenamingControls.call.range

protected def handoff (result : Option (Work Bool Nat × Session Unit Nat)) : Option (String × Nat × Value) :=
  result.bind fun (work,state) => match work with
  | .rangeCheck _ _ pending _ => some ("check",state.names.next,pending.args.received)
  | .rangeReadback _ _ value _ => some ("return",state.names.next,value)
  | _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls (handoff)

theorem the_reached_named_range_checks_once_but_the_stopped_operand_does_not_allocate :
    handoff (resumeRange (base 0) (site.withTypeContext true) RenamingControls.demand named 1 held [] before) = some ("check",1,held) ∧
      handoff (resumeRange (base 0) (site.withTypeContext true) RenamingControls.demand named 1
        (.ofAtom Atom.notReducible) [] before) = some ("return",0,RenamingControls.call.reduced) ∧
      resumeRange (base 0) (site.withTypeContext false) RenamingControls.demand named 1 held [] before = none := by cbv

#print axioms the_renamed_return_reads_the_live_address_without_changing_the_held_value
#print axioms a_cyclic_filled_slot_stays_a_variable_under_renaming
#print axioms the_same_projected_value_can_leave_different_surviving_aliases
#print axioms the_renamed_readback_keeps_the_refreshed_frame_and_nested_mark
#print axioms both_allocations_avoid_a_raw_representative_absent_from_its_members
#print axioms the_checked_range_keeps_its_atom_demand_and_numeric_guard
#print axioms the_reached_named_range_checks_once_but_the_stopped_operand_does_not_allocate

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.RenamingControls
