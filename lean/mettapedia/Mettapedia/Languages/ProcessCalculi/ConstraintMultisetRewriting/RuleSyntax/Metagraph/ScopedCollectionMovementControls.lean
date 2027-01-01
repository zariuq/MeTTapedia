module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionPruning
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedSlotWeightPublication

/-!
# A move under binders shifts a reference, not a copied spelling

The selected member contains an inner lambda. Its reference to the
source room's parameter is passed to the destination room's
corresponding outer parameter, past one extra binder. The other
occurrences of the same payload do not move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open RuleDomains.Interchange (state Ready)
open CollectionMovement ContextualMemberTransfer

protected def A : TypeExpr := .base "A"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (A)
protected def B : TypeExpr := .base "B"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (B)
protected def element : TypeExpr := .arrow B A
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (element)
protected def bagType : TypeExpr := .collection .hashBag element
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (bagType)
protected def seqType : TypeExpr := .collection .vec element
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (seqType)
protected def sourceType : TypeExpr := .arrow A bagType
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (sourceType)
protected def targetType : TypeExpr := .arrow A (.arrow B seqType)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (targetType)
protected def building : TypeExpr := .base "Building"
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (building)

protected def buildingRule : GrammarRule :=
  { label := "building", category := "Building",
    params := [.simple "source" sourceType,.simple "target" targetType,.simple "sibling" sourceType],
    syntaxPattern := [] }
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (buildingRule)

protected def lang : LanguageDef.Source := { LanguageDef.Source.empty "two binding rooms" with terms := [buildingRule] }
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (lang)
protected def free : FreeTypeContext := .empty
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (free)
protected def mode : OperationalPermissions := .all
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (mode)

protected def payload : Pattern := .lambda none (.bvar 1)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (payload)
protected def shifted : Pattern := .lambda none (.bvar 2)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (shifted)
protected def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (bag)
protected def seq_ (xs : List Pattern) : Pattern := .collection .vec xs none
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (seq_)
protected def source := bag [payload,payload]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (source)
protected def target := seq_ [shifted]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (target)
protected def args (a b : Pattern) : List Pattern :=
  [.lambda none a,.lambda none (.lambda none b),.lambda none source]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (args)
protected def root (a b : Pattern) := Pattern.apply "building" (args a b)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (root)
protected def entry := root source target
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (entry)
protected def atSource := ((SiteData.here [A] bagType source).wrapLambda none A).wrapApplication
  0 "building" (args source target) 0
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (atSource)
protected def atTarget := (((SiteData.here [B,A] seqType target).wrapLambda none B).wrapLambda
  none A).wrapApplication 0 "building" (args source target) 1
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (atTarget)

protected def tr : Transport := ⟨[A],[.bvar 0],[.bvar 1]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (tr)
protected def missing : Transport := ⟨[],[],[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (missing)
protected def wrong : Transport := ⟨[A],[.bvar 0],[.bvar 0]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (wrong)
protected def permit (_ _ _ _ : Pattern) := true
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (permit)
protected def choices (spec : Transport) :=
  proposals lang free spec permit atSource atTarget (.member payload) (.gap 1)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (choices)

protected def move (i : Nat) : Move :=
  ⟨.slot i,payload,shifted,bag [payload],seq_ [shifted,shifted]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (move)

theorem crossing_binder_keeps_two_source_choices :
    choices tr = [move 0,move 1] := by
  decide_cbv

theorem implicit_or_incompatible_bindings_refuse :
    carry missing 1 1 payload = none ∧
    choices missing = [] ∧ choices wrong = [] := by
  decide_cbv

theorem the_shift_is_not_a_raw_copy :
    payload ≠ shifted ∧ carry tr 1 2 payload = some shifted :=
  ⟨by decide_cbv,by decide_cbv⟩

protected def store : Store Nat := ⟨{0},fun _ => wire entry⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (store)
protected def host : TypedRestFiring.Host := ⟨[],building,entry⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (host)

protected theorem left_exists : Licensed lang free mode [] building entry atSource :=
  (generate_spec ..).mp (by decide_cbv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (left_exists)

protected theorem right_exists : Licensed lang free mode [] building entry atTarget :=
  (generate_spec ..).mp (by decide_cbv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (right_exists)

protected def left : Port lang free mode store :=
  ⟨0,host,atSource,left_exists,(CollectionWire.resolve entry atSource.address).getD [],rfl,
    Finset.mem_singleton_self _,rfl⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (left)

protected def right : Port lang free mode store :=
  ⟨0,host,atTarget,right_exists,(CollectionWire.resolve entry atTarget.address).getD [],rfl,
    Finset.mem_singleton_self _,rfl⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (right)

protected def allowBoth : Write Nat → Bool := fun _ => true
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (allowBoth)
protected def onlySource : Write Nat → Bool := fun w => w.address == left.address
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (onlySource)
protected def edits := writes left right (move 0)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (edits)
protected def after := (stage allowBoth store edits).getD store
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (after)
protected def known := [(wire source,wire source),(wire target,wire target)]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (known)

theorem nested_binder_move_reaches_one_expected_root :
    Fires (E:=PairPublication.E) (.parts anywhere (CollectionMovement.Addressing.program
        (transferAt tr atSource atTarget) permit (.member payload) (.gap 1))) ground
      (state () [] store) (state () known after) allowBoth ∧
    after.live = store.live ∧
    after.label 0 = wire (root (bag [payload]) (seq_ [shifted,shifted])) ∧
    HasType lang free [] (root (bag [payload]) (seq_ [shifted,shifted])) building := by
  have authorized : move 0 ∈ choices tr := by rw [crossing_binder_keeps_two_source_choices]; exact .head _
  have staged : Batch allowBoth store edits after := (batch_exact ..).mp (by rfl)
  have published := publish left right tr permit (.member payload) (.gap 1) authorized rfl []
    (by intro a member; cases member) staged
  exact ⟨published.2.2.2,rfl,rfl,checkHasType_sound (by decide_cbv)⟩

theorem denied_destination_beneath_binders :
    onlySource (.put left.address (wire (move 0).remaining)) = true ∧
    onlySource (.put right.address (wire (move 0).destination)) = false ∧
    stage onlySource store edits = none :=
  ⟨rfl,rfl,rfl⟩

theorem licensed_pruning_preserves_both_choices :
    ScopedCollectionPruning.proposalsAt left right tr permit (.member payload) (.gap 1) = [move 0,move 1] :=
  (ScopedCollectionPruning.same_proposals ..).trans crossing_binder_keeps_two_source_choices

protected def badSequenceType : TypeExpr := .collection .vec (.arrow B B)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (badSequenceType)
protected def badTarget :=
  ((SiteData.here [B,A] badSequenceType (seq_ [])).wrapLambda none B).wrapLambda none A
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (badTarget)

/-- The selected destination is itself licit, and transfer has the
right scope. Inserting a value of the wrong element sort still fails. -/
theorem destination_sort_check_is_not_redundant :
    Licensed lang free mode [] (.arrow A (.arrow B badSequenceType))
      (.lambda none (.lambda none (seq_ []))) badTarget ∧
    (contextualMoves lang free tr permit atSource badTarget (.member payload) (.gap 0)).length = 2 ∧
    proposals lang free tr permit atSource badTarget (.member payload) (.gap 0) = [] :=
  ⟨(generate_spec ..).mp (by decide_cbv),by decide_cbv,by decide_cbv⟩

section Weights

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open LiveAddressed.Weighted

protected def selected (i : Bool) : Move := move (if i then 1 else 0)

protected theorem selected_here (i : Bool) :
    Controls.selected i ∈ proposals lang free tr permit left.point right.point (.member payload) (.gap 0) := by
  have known : Controls.selected i ∈ choices tr := by
    rw [crossing_binder_keeps_two_source_choices]
    cases i <;> simp [Controls.selected]
  obtain ⟨capture,supply,old,srcOK,dstOK⟩ := (proposals_exact ..).mp known
  obtain ⟨used,carried,allowed,_⟩ := (moves_exact ..).mp old
  exact (proposals_exact ..).mpr ⟨capture,supply,(moves_exact ..).mpr
    ⟨used,carried,allowed,by cases i <;> rfl⟩,srcOK,dstOK⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (selected_here)

protected def policy : TracedFiringPolicy.Strategy Nat Unit where
  config := .pure ()
  descend := fun _ _ _ _ => .pure true
  contracts := fun _ _ _ => .pure true
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (policy)

protected def pickedWeightMove (allowed : Bool) (i : Bool) :
    LiveAddressed.Checked.Item (CollectionMovement.Addressing.program
      (transferAt tr left.point right.point) permit (.member payload) (.gap 0)) Unit :=
  SlotMoves.scopedItem left right tr permit (.member payload) (.gap 0) (selected_here i) rfl policy
    (fun w => .pure (allowed || onlySource w))
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (pickedWeightMove)

protected def leftSlot := GradeKey.slot left.address
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (leftSlot)
protected def rightSlot := GradeKey.slot right.address
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (rightSlot)
protected def startWeights : Space Nat GradeKey :=
  patch 0 [(leftSlot 0,2),(leftSlot 1,5),(rightSlot 0,7)]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (startWeights)

protected def startGraded : LiveAddressed.Weighted.World Bool GradeKey Nat := ⟨⟨[],store,[]⟩,startWeights,[]⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (startGraded)

protected def slotPlan (i : Bool) : SlotMoves.Plan :=
  SlotMoves.plan left.address right.address (if i then 1 else 0) [payload,payload] [shifted] (.gap 0)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (slotPlan)

protected def ask (i : Bool) : Query GradeKey Nat := (slotPlan i).query 1
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (ask)

protected def weightedRun (allows i : Bool) := perform (pickedWeightMove allows) ask startGraded i
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls (weightedRun)

private theorem physical_edits (permits i : Bool) :
    (pickedWeightMove permits i).plan.edits = edits := by
  cases i <;> rfl

private def baseAfter (i : Bool) : LiveAddressed.Checked.World Bool :=
  ⟨LiveAddressed.delta store (pickedWeightMove true i),after,
    [(i,LiveAddressed.reads store (pickedWeightMove true i))]⟩

private theorem structural_ready (i : Bool) :
    Ready ground (LiveAddressed.policyAt store (pickedWeightMove true i)) [] store
      (pickedWeightMove true i).plan := by
  have authorized := ((proposals_exact ..).mp (selected_here i)).2.2.1
  change Ready ground anywhere [] store (CollectionMovement.Addressing.stagedMove
    authorized left.site right.site rfl)
  exact PairPublication.ready anywhere [] store left.address right.address (wire source) (wire target)
    (wire (Controls.selected i).remaining) (wire (Controls.selected i).destination) rfl
    (CollectionMovement.Addressing.in_program authorized) (by intro a member; cases member)
    left.live right.live left.site.read right.site.read

private theorem base_runs (i : Bool) :
    LiveAddressed.Checked.perform (pickedWeightMove true) startGraded.data i = some (baseAfter i) := by
  apply (LiveAddressed.Checked.fire_exact ..).mpr
  refine ⟨⟨?_,?_,structural_ready i,?_⟩,rfl,rfl⟩
  · exact List.mem_cons_self
  · rfl
  · change Batch (fun _ => true) store (pickedWeightMove true i).plan.edits after
    rw [physical_edits]
    exact (batch_exact ..).mp rfl

private theorem run_published (i : Bool) :
    weightedRun true i = some ⟨baseAfter i,SlotMoves.moved startWeights (slotPlan i) 1,
      [(i,(slotPlan i).reads (⇑startWeights))]⟩ := by
  apply (perform_exact ..).mpr
  refine ⟨(slotPlan i).writes (⇑startWeights) 1,?_,base_runs i,rfl,?_⟩
  · change (Mettapedia.Machines.ReadOnlyQuery.run startWeights ((slotPlan i).query 1)).answer = _
    rw [SlotMoves.Plan.query_exact]
  · change [(i,(slotPlan i).reads (⇑startWeights))] =
      [(i,(Mettapedia.Machines.ReadOnlyQuery.run startWeights ((slotPlan i).query 1)).reads)]
    rw [SlotMoves.Plan.query_exact]

private theorem denied_runs : weightedRun false false = none := by
  cases at_ : weightedRun false false with
  | none => rfl
  | some output =>
    obtain ⟨_,_,base,_,_⟩ := (perform_exact ..).mp at_
    have batch := ((LiveAddressed.Checked.fire_exact ..).mp base).commit.writes
    rw [physical_edits] at batch
    have denied : LiveAddressed.grant store (pickedWeightMove false false)
        (.put right.address (wire (move 0).destination)) = false := rfl
    exact (CollectionMovement.Addressing.denied_destination denied batch).elim

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

protected def observation (w : LiveAddressed.Weighted.World Bool GradeKey Nat) : Bool × Nat × Nat × Nat × Nat :=
  (decide (w.data.storage.label 0 = wire (root (bag [payload]) (seq_ [shifted,shifted]))),
    w.grades (leftSlot 0),w.grades (leftSlot 1),w.grades (rightSlot 0),w.grades (rightSlot 1))

/-- The selected occurrence carries its weight through the same scope
change. The source tail is cleared and the old target weight shifts. -/
theorem equal_open_atoms_carry_distinct_weights :
    (weightedRun true false).map Controls.observation = some (true,5,0,2,7) ∧
    (weightedRun true true).map Controls.observation = some (true,2,0,5,7) := by
  rw [run_published,run_published]
  simp only [Option.map_some,Controls.observation,baseAfter,nested_binder_move_reaches_one_expected_root.2.2.1]
  decide +kernel

/-- The forward transfer reads each old weight before any overlapping
slot assignment. Selecting the last source copy avoids a prefix scan. -/
theorem reads_only_shifted_suffixes :
    (Mettapedia.Machines.ReadOnlyQuery.run startWeights (ask false)).reads =
      [(leftSlot 0,2),(leftSlot 1,5),(rightSlot 0,7)] ∧
    (Mettapedia.Machines.ReadOnlyQuery.run startWeights (ask true)).reads =
      [(leftSlot 1,5),(rightSlot 0,7)] := by decide +kernel

/-- Moving through an extra binder does not grant a destination write.
A refused pair has no successor with either reindexing applied. -/
theorem refuses_partial_weighted_binder_move :
    (Mettapedia.Machines.ReadOnlyQuery.run startWeights (ask false)).answer.isSome = true ∧
    (weightedRun false false).isNone = true ∧
    startWeights (leftSlot 0) = 2 ∧ startWeights (rightSlot 0) = 7 := by
  rw [denied_runs]
  decide +kernel

end Weights

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement.Controls
