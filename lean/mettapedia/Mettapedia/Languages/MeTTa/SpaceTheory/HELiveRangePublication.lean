module

public import Mathlib.Data.List.Forall2
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeArrival
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

/-!
# The range word closes in the outer caller's scope

The range frame's copy of its inner scope is not the final visibility
read. At the outer site the reached parent determines the final
marked readout and surviving bindings. The agenda appends that
occurrence only at a publication boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns

theorem Site.visible_related {Context World Parent : Type} (p : Equiv.Perm String)
    (left right : Site Context Parent) (first second : Session World Parent)
    (parents : second.parentScope right.parent = (first.parentScope left.parent).map (List.map p))
    (copies : right.savedScope = left.savedScope.map (List.map p))
    (locals : right.localScope = left.localScope.map p) :
    right.visible second = (left.visible first).map (List.map p) := by
  have base : right.baseScope second = (left.baseScope first).map (List.map p) := by
    unfold Site.baseScope
    rw [copies]
    cases left.savedScope with
    | none => exact parents
    | some names => rfl
  rw [Site.visible_eq, Site.visible_eq, base, locals]
  cases left.baseScope first with
  | none => rfl
  | some names => simp only [Option.map_some, List.map_append]

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Reply Readback ReturnAction renameReturned scope_contains_renamed)
open RawBindingScopeExit (Frame Schedule renameFrame)
open HELiveRawPublicReports (RenamedAnswer canonicalWord coherent_word_gets_the_same_ordinals)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (Offer SourceStep EvalWork)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem return_value_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent}
    {before reached : Session World Parent} {value : Value} {frame : Frame}
    {offers : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.returnValue site value frame) before offers reached ↔
      ∃ (visible : List String) (schedule : Schedule) (out : Value) (kept : Frame),
        site.visible before = some visible ∧ RawBindingScopeExit.Exits frame visible.contains schedule value out kept ∧
        reached = before ∧ offers = [.finished (.raw (out,kept))] := by
  constructor
  · intro step
    cases step with
    | returnValue visible exits => exact ⟨_,_,_,_,visible,exits,rfl,rfl⟩
  · rintro ⟨_,_,_,_,visible,exits,rfl,rfl⟩
    exact .returnValue visible exits

theorem completed_return_value_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent}
    {before reached : Session World Parent} {value : Value} {frame : Frame} {reports : List Answer} :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.returnValue site value frame)) reports reached ↔
      ∃ (visible : List String) (schedule : Schedule) (out : Value) (kept : Frame),
        site.visible before = some visible ∧ RawBindingScopeExit.Exits frame visible.contains schedule value out kept ∧
        reached = before ∧ reports = [.raw (out,kept)] := by
  constructor
  · intro ran
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter impossible => cases impossible
      | ordinary step =>
        obtain ⟨_,_,_,_,visible,exits,rfl,rfl⟩ := return_value_step_iff.mp step
        cases pending
        exact ⟨_,_,_,_,visible,exits,rfl,rfl⟩
  · rintro ⟨_,_,_,_,visible,exits,rfl,rfl⟩
    exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary (Instruction.returnValue visible exits)) (.empty _)

/-- No completion can bypass the reached outer visibility read, even
when the private readback word is empty. -/
theorem completed_range_publication_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent}
    {before reached : Session World Parent} {word : List ReturnAction} {source : Reply} {reports : List Answer} :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeReadback site word source.1 source.2))
      reports reached ↔
      ∃ (inner : Reply) (visible : List String) (schedule : Schedule) (out : Value) (kept : Frame),
        Readback word source inner ∧ site.visible before = some visible ∧
        RawBindingScopeExit.Exits inner.2 visible.contains schedule inner.1 out kept ∧
        reached = before ∧ reports = [.raw (out,kept)] := by
  rw [completed_range_readback_iff]
  constructor
  · rintro ⟨inner,read,rest⟩
    obtain ⟨visible,schedule,out,kept,found,exits,same,reports⟩ := completed_return_value_iff.mp rest
    exact ⟨inner,visible,schedule,out,kept,read,found,exits,same,reports⟩
  · rintro ⟨inner,visible,schedule,out,kept,read,found,exits,same,reports⟩
    exact ⟨inner,read,completed_return_value_iff.mpr ⟨visible,schedule,out,kept,found,exits,same,reports⟩⟩

theorem completed_range_publication_related {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {word : List ReturnAction} {source : Reply}
    {left right : Site Context Parent} {first firstEnd second : Session World Parent} {firstWord : List Answer}
    (p : Equiv.Perm String)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (ran : EvalWork (machineInstruction env policy casts bounds) first (.ordinary (.rangeReadback left word source.1 source.2))
      firstWord firstEnd) :
    firstEnd = first ∧ ∃ secondWord,
      EvalWork (machineInstruction env policy casts bounds) second
        (.ordinary (.rangeReadback right (word.map (ReturnAction.rename p)) (renameReturned p source).1 (renameReturned p source).2))
        secondWord second ∧ List.Forall₂ (RenamedAnswer p) firstWord secondWord := by
  obtain ⟨inner,visible,schedule,out,kept,read,found,exits,same,rfl⟩ := completed_range_publication_iff.mp ran
  refine ⟨same,[.raw (out.rename p,renameFrame p kept)],?_,.cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p kept⟩) .nil⟩
  refine completed_range_publication_iff.mpr ⟨renameReturned p inner,visible.map p,schedule.rename p,_,_,read.renamed p,
    by rw [caller,found]; rfl,?_,rfl,rfl⟩
  rw [scope_contains_renamed]
  exact exits.renamed p

/-- From related public prefixes, a completed outer return appends one
occurrence in each run, leaving earlier jobs waiting. The canonical
ordinal book still covers the old and new occurrences together. -/
theorem range_appends_canonical_report {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {word : List ReturnAction} {source : Reply}
    {left right : Site Context Parent} {first firstEnd second : Session World Parent} {firstWord : List Answer}
    (p : Equiv.Perm String) (authored keys : List String)
    (fixed : MachineReports.UpToRenaming.Fixes (↑authored.toFinset : Set String) p)
    (waitingRight : List (ExpressionCollection.Job (Work Context Parent) Atom Answer))
    {pastLeft pastRight : List Answer} (earlier : List.Forall₂ (RenamedAnswer p) pastLeft pastRight)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (ran : EvalWork (machineInstruction env policy casts bounds) first (.ordinary (.rangeReadback left word source.1 source.2))
      firstWord firstEnd) :
    ∃ secondWord,
      Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
        ⟨second,waitingRight ++ [.ordinary (.rangeReadback right (word.map (ReturnAction.rename p))
          (renameReturned p source).1 (renameReturned p source).2)],pastRight⟩
        ⟨second,waitingRight,pastRight ++ secondWord⟩ ∧
      canonicalWord policy authored (keys.map p) (pastRight ++ secondWord) =
        canonicalWord policy authored keys (pastLeft ++ firstWord) := by
  obtain ⟨_,secondWord,completed,paired⟩ := completed_range_publication_related p caller ran
  exact ⟨secondWord,completed.to_source_run waitingRight pastRight,
    coherent_word_gets_the_same_ordinals policy authored keys p fixed (List.rel_append earlier paired)⟩

/-- The same outer projection inside a private child agenda adds its
occurrence to the collector, not to the public word. -/
theorem return_to_collector {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent}
    {before : Session World Parent} {value out : Value} {frame kept : Frame}
    {visible : List String} {schedule : Schedule}
    (waiting inside : List (ExpressionCollection.Job (Work Context Parent) Atom Answer))
    (original : Atom) (retained reports : List Answer)
    (resume : Option (Answer → Work Context Parent))
    (found : site.visible before = some visible)
    (exits : RawBindingScopeExit.Exits frame visible.contains schedule value out kept) :
    SourceStep (machineInstruction env policy casts bounds)
      ⟨before,waiting ++ [.collect original (inside ++ [.ordinary (.returnValue site value frame)]) retained
        (.selected resume)],reports⟩
      ⟨before,waiting ++ [.collect original inside (retained ++ [.raw (out,kept)]) (.selected resume)],reports⟩ :=
  SourceStep.pop (instruction := machineInstruction env policy casts bounds) (waiting := waiting) (past := reports)
    (ExpressionCollection.Instruction.child (completion := .selected resume)
      (ExpressionCollection.Instruction.ordinary (Instruction.returnValue found exits)))

#print axioms HELiveRawReturns.Site.visible_related
#print axioms return_value_step_iff
#print axioms completed_return_value_iff
#print axioms completed_range_publication_iff
#print axioms completed_range_publication_related
#print axioms range_appends_canonical_report
#print axioms return_to_collector

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
