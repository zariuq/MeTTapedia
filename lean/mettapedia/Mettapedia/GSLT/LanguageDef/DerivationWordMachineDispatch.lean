module

public import Mettapedia.Data.List.OrderedPrefilter
public import Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation

/-! # Dispatch on a decoded word-machine record

The lift of a consuming rule checks its head record before its original
premises. Once the decoder returns an instruction, its constructor and arity
select the candidate rows. The selected rows produce the same ordered list
of successors for every recursive-step interpretation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DerivationWordMachineDispatch

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RelationQueryAdmission
open Mettapedia.GSLT.LanguageDef.DerivationCheckMachine
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineLanguageDef
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineRelationEnv
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation

variable {Formula Rule Evidence Provenance Obligation ServiceState : Type}
variable [DecidableEq Formula] [DecidableEq Rule] [DecidableEq Evidence]
  [DecidableEq Provenance] [DecidableEq Obligation]
  [DecidableEq ServiceState]

/-- A successful constructor match preserves every binding supplied by its first
argument, regardless of which matches of the remaining arguments succeeded. -/
private theorem constructor_head_binding {name label : String} {value p t : Pattern}
    {ps ts : List Pattern} {bindings : Bindings}
    (head : ∀ b, MatchSpec.MatchRel p t b → b.find? (·.1 == name) = some (name, value))
    (matched : MatchSpec.MatchRel (.apply label (p :: ps)) (.apply label (t :: ts)) bindings) :
    bindings.find? (·.1 == name) = some (name, value) := by
  cases matched with
  | apply args _ =>
    cases args with
    | cons h _ merged => exact MatchSpec.mergeBindings_subsumed_left merged (head _ h)

/-- Lifting a consuming instruction always captures the head record at the
same two constructor positions. The encoding of the tail can constrain its
shape, including an empty tail or a required next record. -/
theorem liftLeft_cons_record (expected tail nodeSchema indexSchema rootSchema stateSchema : Pattern) :
    ∃ tailSchema, liftLeft (DerivationCheckMachineLanguageDef.run
      (DerivationCheckMachineLanguageDef.instructionsCons expected tail) nodeSchema indexSchema rootSchema stateSchema) =
      run (recordsCons (v "record") tailSchema) (liftPattern nodeSchema) (liftPattern indexSchema)
        (liftPattern rootSchema) (liftPattern stateSchema) := by
  unfold DerivationCheckMachineLanguageDef.run DerivationCheckMachineLanguageDef.instructionsCons
    DerivationCheckMachineLanguageDef.a liftLeft
  split
  · rename_i h
    simp at h
  next h => cases h; exact ⟨_, rfl⟩
  next h => cases h; exact ⟨_, rfl⟩
  next h => cases h; exact ⟨_, rfl⟩
  · rename_i excluded
    exact False.elim (excluded expected tail nodeSchema indexSchema rootSchema stateSchema rfl)

/-- Dispatch may rule out a consuming transition from the record alone.
Its matched tail, root, node store and subsequent premises are arbitrary. -/
theorem consuming_rule_rejects_mismatched_record
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState) (rule : RewriteRule)
    {expected tail nodeSchema indexSchema rootSchema stateSchema : Pattern}
    (consumes : rule.left = DerivationCheckMachineLanguageDef.run
      (DerivationCheckMachineLanguageDef.instructionsCons expected tail) nodeSchema indexSchema rootSchema stateSchema)
    (unannotated : rule.bindings = none) (recur : Pattern → List Pattern)
    {record rest nodes nextId root serviceState actual : Pattern}
    (read : decodeDecision host record = decoded actual)
    (apart : matchPattern expected actual = []) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language recur
      (liftRewrite rule unannotated) (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  have firstPremise : (liftRewrite rule unannotated).premises =
      query "DWMDecodeRecord" [v "record", decoded expected] :: rule.premises.map liftPremise := by
    have accepts : sourceInstruction? rule.left = some expected := by rw [consumes]; rfl
    simp only [liftRewrite, accepts, List.singleton_append]
  obtain ⟨tailSchema, left⟩ := liftLeft_cons_record expected tail nodeSchema indexSchema rootSchema stateSchema
  unfold applyRuleUsing
  apply List.flatMap_eq_nil_iff.mpr
  intro bindings member
  change bindings ∈ matchPattern (liftLeft rule.left) _ at member
  rw [consumes, left] at member
  have selected : bindings.find? (·.1 == "record") = some ("record", record) := by
    apply constructor_head_binding (matched := MatchSpec.matchPattern_sound member)
    intro b h
    apply constructor_head_binding (matched := h)
    intro b h
    cases h
    rfl
  have wrapped : matchPattern (decoded expected) (decoded actual) = [] := by
    change matchPattern (.apply "dwm:decoded" [expected]) (.apply "dwm:decoded" [actual]) = []
    simp [matchPattern, matchArgs, apart]
  have rejected := decode_query_empty_of_mismatch host bindings record expected actual
    (by simp only [Bindings.lookup, selected, Option.map_some]) read wrapped
  rw [firstPremise]
  have plan : PremisePlan (engineBasePremises (relationEnv host)) language recur bindings
      (query "DWMDecodeRecord" [v "record", decoded expected] :: rule.premises.map liftPremise) none :=
    .reject rejected
  simp only [plan.evaluate, Option.toList_none, List.map_nil]

/-- Constructor names and arities can rule out a match without touching its payload. -/
def compatibleHeads : Pattern → Pattern → Bool
  | .apply op args, .apply tag values => op == tag && args.length == values.length
  | _, _ => true

theorem match_nil_of_incompatible {expected actual : Pattern}
    (apart : compatibleHeads expected actual = false) : matchPattern expected actual = [] := by
  cases expected <;> cases actual <;> simp only [compatibleHeads, Bool.true_eq_false] at apart
  simp only [matchPattern, apart, Bool.false_eq_true, ite_false]

/-- Keep unknown rule shapes and prune only a recognized consuming schema.
A root variable can match any opcode. -/
def keepForRecord (actual : Pattern) (rule : RewriteRule) : Bool :=
  match rule.left with
  | .apply "dcm:run" [.apply "dcm:instructions-cons" [expected, _], _, _, _, _] =>
    compatibleHeads expected actual
  | .apply "dcm:run" [.apply "dcm:instructions-nil" [], _, _, _, _] => false
  | _ => true

theorem pruned_row_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState) (rule : RewriteRule)
    (unannotated : rule.bindings = none) (recur : Pattern → List Pattern)
    {record rest nodes nextId root serviceState actual : Pattern}
    (read : decodeDecision host record = decoded actual) (pruned : keepForRecord actual rule = false) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language recur (liftRewrite rule unannotated)
      (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  unfold keepForRecord at pruned
  split at pruned
  · rename_i h
    exact consuming_rule_rejects_mismatched_record host rule h unannotated recur read
      (match_nil_of_incompatible pruned)
  · rename_i left
    have empty : ReflectiveCanonical.matchPatternForRule language (liftRewrite rule unannotated)
        (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
      change matchPattern (liftLeft rule.left) _ = []
      rw [left]
      simp [liftLeft, run, recordsCons, recordsNil, DerivationWordMachineLanguageDef.a, matchPattern, matchArgs]
    simp only [applyRuleUsing, empty, List.flatMap_nil]
  · contradiction

/-- The selected word-machine rows, in the order of the supplied source table.
Annotated source rows still pass through the original lifting boundary. -/
def selectRows (actual : Pattern) (rows : List RewriteRule) : List RewriteRule :=
  (rows.filter (keepForRecord actual)).filterMap liftRewrite?

/-- Selection commutes with the exact ordered production of successors. This
applies to repeated source rows and to any recursive-step interpretation. -/
theorem selectRows_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState) (rows : List RewriteRule)
    (recur : Pattern → List Pattern) (record rest nodes nextId root serviceState actual : Pattern)
    (read : decodeDecision host record = decoded actual) :
    let emit := fun rule => applyRuleUsing (engineBasePremises (relationEnv host)) language recur rule
      (run (recordsCons record rest) nodes nextId root serviceState)
    (selectRows actual rows).flatMap emit = (rows.filterMap liftRewrite?).flatMap emit := by
  dsimp only
  simp only [selectRows, List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  apply (Mettapedia.Data.List.OrderedPrefilter.filter_flatMap_eq_iff _ _ _).mpr
  intro row _ emits
  cases keep : keepForRecord actual row with
  | true => rfl
  | false =>
    apply False.elim
    apply emits
    cases annotation : row.bindings with
    | none =>
      simpa only [liftRewrite?_of_unannotated row annotation, Option.toList_some, List.flatMap_singleton] using
        pruned_row_empty host row annotation recur read keep
    | some spec =>
      simp only [liftRewrite?_annotated_rejected row spec annotation, Option.toList_none, List.flatMap_nil]

def dispatchRows (actual : Pattern) : List RewriteRule :=
  selectRows actual DerivationCheckMachineLanguageDef.transitions

theorem dispatchRows_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (fuel : Nat) (record rest nodes nextId root serviceState actual : Pattern)
    (read : decodeDecision host record = decoded actual) :
    let base := engineBasePremises (relationEnv host)
    let term := run (recordsCons record rest) nodes nextId root serviceState
    rewriteAt base language (fuel + 1) term =
      (dispatchRows actual).flatMap (fun rule => applyRuleUsing base language (rewriteAt base language fuel) rule term) := by
  dsimp only
  let base := engineBasePremises (relationEnv host)
  let recur := rewriteAt base language fuel
  let term := run (recordsCons record rest) nodes nextId root serviceState
  let emit := fun rule => applyRuleUsing base language recur rule term
  change (malformedRecordTransition :: liftedTransitions).flatMap emit = _
  rw [List.flatMap_cons, show emit malformedRecordTransition = [] from
    malformed_record_applyRule_empty host record rest nodes nextId root serviceState actual read,
    List.nil_append]
  exact (selectRows_exact host _ recur record rest nodes nextId root serviceState actual read).symm

section
open DerivationCheckMachineLanguageDef (
  inputIndexFaultTransition inputRelevanceFaultTransition inputDecisionFaultTransition inputAcceptTransition
  inferIndexFaultTransition inferRelevanceFaultTransition inferParentFaultTransition inferRuleFaultTransition inferAcceptTransition
  dropFaultTransition dropAcceptTransition
  duplicateRootTransition rootFaultTransition rootAcceptTransition
  finishTrailingTransition finishMissingRootTransition finishRelevanceFaultTransition finishRootFaultTransition finishVerifiedTransition)

theorem dispatchRows_input (id formula provenance relevance : Pattern) :
    dispatchRows (DerivationCheckMachineLanguageDef.a "dcm:input" [id, formula, provenance, relevance]) =
      [liftRewrite inputIndexFaultTransition, liftRewrite inputRelevanceFaultTransition,
       liftRewrite inputDecisionFaultTransition, liftRewrite inputAcceptTransition] := rfl

theorem dispatchRows_infer (id rule parents evidence conclusion relevance : Pattern) :
    dispatchRows (DerivationCheckMachineLanguageDef.a "dcm:infer" [id, rule, parents, evidence, conclusion, relevance]) =
      [liftRewrite inferIndexFaultTransition, liftRewrite inferRelevanceFaultTransition,
       liftRewrite inferParentFaultTransition, liftRewrite inferRuleFaultTransition,
       liftRewrite inferAcceptTransition] := rfl

theorem dispatchRows_drop (id : Pattern) :
    dispatchRows (DerivationCheckMachineLanguageDef.a "dcm:drop" [id]) =
      [liftRewrite dropFaultTransition, liftRewrite dropAcceptTransition] := rfl

theorem dispatchRows_root (id obligation : Pattern) :
    dispatchRows (DerivationCheckMachineLanguageDef.a "dcm:root" [id, obligation]) =
      [liftRewrite duplicateRootTransition, liftRewrite rootFaultTransition,
       liftRewrite rootAcceptTransition] := rfl

theorem dispatchRows_finish :
    dispatchRows (DerivationCheckMachineLanguageDef.a "dcm:finish") =
      [liftRewrite finishTrailingTransition, liftRewrite finishMissingRootTransition,
       liftRewrite finishRelevanceFaultTransition, liftRewrite finishRootFaultTransition,
       liftRewrite finishVerifiedTransition] := rfl

/-- The selected list retains two separate occurrences of the same rule. -/
example (id : Pattern) :
    (selectRows (.apply "dcm:drop" [id])
      [dropAcceptTransition, inputAcceptTransition, dropAcceptTransition]).map RewriteRule.name =
        ["dwm:lift:dcm:drop-accept", "dwm:lift:dcm:drop-accept"] := rfl

end

/-- Variable schemas may read any actual instruction. -/
example (name tag : String) (values : List Pattern) :
    compatibleHeads (.fvar name) (.apply tag values) = true := rfl

/-- Sharing a label alone cannot repair an arity mismatch. -/
example : compatibleHeads (.apply "op" []) (.apply "op" [.fvar "x"]) = false := rfl

#print axioms dispatchRows_exact
end Mettapedia.GSLT.LanguageDef.DerivationWordMachineDispatch
