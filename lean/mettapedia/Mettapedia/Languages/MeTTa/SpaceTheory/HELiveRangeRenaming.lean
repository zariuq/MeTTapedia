module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeScopeRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeSchedule

/-!
# Corresponding work at the reached HE range handler

The primitive entry action depends on the demand and the original
marks. A name change cannot affect stack depth, location, or the
decision to enter the range. The overflow term still names the actual
annotated instruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Status ReentryPolicy)
open Spec.Type.RuntimeRefinement (renameTypeVars getMetaType_renameTypeVars)
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_injective)

theorem mettaEntryAction_renamed (p : Equiv.Perm String) (policy : ReentryPolicy)
    (status : Status) (term expected : Atom) :
    mettaEntryAction policy status (renameTypeVars p term) (renameTypeVars p expected) =
      mettaEntryAction policy status term expected := by
  have kind : renameTypeVars p (getMetaType term) = getMetaType term := by
    cases term <;> simp [getMetaType, Atom.symbolType, Atom.variableType, Atom.groundedType,
      Atom.expressionType]
  have atom : renameTypeVars p Atom.atomType = Atom.atomType := by simp only [Atom.atomType, renameTypeVars]
  have preserves (demand : Atom) (fixed : renameTypeVars p demand = demand) :
      renameTypeVars p expected = demand ↔ expected = demand :=
    ⟨fun same => renameTypeVars_perm_injective p (same.trans fixed.symm),
      fun same => (congrArg (renameTypeVars p) same).trans fixed⟩
  simp only [mettaEntryAction, getMetaType_renameTypeVars, preserves Atom.atomType atom, preserves (getMetaType term) kind]
  split
  · rfl
  · cases term <;> simp only [renameTypeVars, List.isEmpty_map]

#print axioms mettaEntryAction_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open HERawRangeContinuation (Args ReturnAction mettaInstruction_renamed)
open HELiveRawReturns (Site)
open Spec.Eval.Entry (Value ReentryPolicy)
open HERawInvocationSyntax (mettaEntryAction mettaEntryAction_renamed)
open RawBindingScopeExit (Frame renameFrame)

def PendingRange.rename (p : Equiv.Perm String) (range : PendingRange) : PendingRange :=
  ⟨range.args.rename p,range.scope.map p,range.depth,range.readback.map (ReturnAction.rename p)⟩

theorem PendingRange.guard_renamed (p : Equiv.Perm String) (range : PendingRange) (maximum : Nat) :
    (range.rename p).guard maximum = range.guard maximum := rfl

theorem PendingRange.enter_action_renamed (p : Equiv.Perm String) (range : PendingRange) (policy : ReentryPolicy) :
    mettaEntryAction policy (range.rename p).args.received.status (range.rename p).args.received.erase
        (range.rename p).args.range.erase =
      mettaEntryAction policy range.args.received.status range.args.received.erase range.args.range.erase := by
  simp only [PendingRange.rename, Args.rename, Value.rename_status, Value.rename_erase, mettaEntryAction_renamed]

protected theorem diagnostic_renamed (p : Equiv.Perm String) (term : Value) :
    HERawStackDepth.diagnostic (term.rename p) = (HERawStackDepth.diagnostic term).rename p := by
  simp only [HERawStackDepth.diagnostic, Value.rename_expression, List.map_cons, List.map_nil, Value.rename_symbol]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (diagnostic_renamed)

/-- Local work produced by this handler. The two surrounding sites and
demands remain parameters: moving this step does not replace either
caller or choose its eventual outer return. -/
inductive RelatedRangeWork {Context Parent : Type} (p : Equiv.Perm String)
    (left right : Site Context Parent) (firstDemand secondDemand : ReturnDemand) :
    Work Context Parent → Work Context Parent → Prop where
  | checked (pending : PendingRange) (bindings : Frame) :
      RelatedRangeWork p left right firstDemand secondDemand
        (.rangeCheck left firstDemand pending bindings)
        (.rangeCheck right secondDemand (pending.rename p) (renameFrame p bindings))
  | entered (pending : PendingRange) (bindings : Frame) :
      RelatedRangeWork p left right firstDemand secondDemand
        (pending.enter left firstDemand bindings) ((pending.rename p).enter right secondDemand (renameFrame p bindings))
  | readback (word : List ReturnAction) (value : Value) (bindings : Frame) :
      RelatedRangeWork p left right firstDemand secondDemand (.rangeReadback left word value bindings)
        (.rangeReadback right (word.map (ReturnAction.rename p)) (value.rename p) (renameFrame p bindings))

theorem PendingRange.afterGuard_related {Context Parent : Type} (p : Equiv.Perm String) (range : PendingRange)
    (maximum : Nat) (left right : Site Context Parent) (firstDemand secondDemand : ReturnDemand) (frame : Frame) :
    let first := range.afterGuard maximum left firstDemand frame
    let second := (range.rename p).afterGuard maximum right secondDemand (renameFrame p frame)
    (first = none ∧ second = none) ∨ ∃ a b, first = some a ∧ second = some b ∧
      RelatedRangeWork p left right firstDemand secondDemand a b := by
  dsimp only [PendingRange.afterGuard]
  rw [range.guard_renamed p maximum]
  cases range.guard maximum with
  | enter => exact .inr ⟨_,_,rfl,rfl,.entered range frame⟩
  | overflow =>
    refine .inr ⟨_,_,rfl,?_,.readback range.readback (HERawStackDepth.diagnostic range.args.mettaInstruction) frame⟩
    change some (Work.rangeReadback right (range.readback.map (ReturnAction.rename p))
      (HERawStackDepth.diagnostic (range.args.rename p).mettaInstruction) (renameFrame p frame)) = _
    rw [mettaInstruction_renamed, diagnostic_renamed]
  | emptyHeadAbort | unlocated => exact .inl ⟨rfl,rfl⟩

#print axioms PendingRange.enter_action_renamed
#print axioms PendingRange.afterGuard_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
