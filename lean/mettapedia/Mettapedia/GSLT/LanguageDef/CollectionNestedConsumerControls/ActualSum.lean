import Mettapedia.Languages.ProcessCalculi.OrientedRho.CoreView
import Mettapedia.OSLF.Framework.GeneralReferenceAgreement
import Mettapedia.OSLF.MeTTaIL.GeneralExecutionTotalAdmission
import Mettapedia.OSLF.MeTTaIL.StructuralDescentScheduledReadout
import Mettapedia.OSLF.MeTTaIL.RecursiveCollectionHandoff
import Mettapedia.OSLF.MeTTaIL.RecursiveCollectionTraceAccounting

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The actual oriented-process module supplies this conditional sum rule. The
controls use its lowered language and canonical collection matching. They
check the child-rule history, failed child search, insufficient premise depth,
canonical observations and exact retention across resumption. -/

namespace Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum

open Mettapedia.OSLF.MeTTaIL Syntax GeneralPremise RuleBinding ScopedRuleMatching
open StructuralDescent.Scheduled

/-- The full core, certified against the selected OrientedRho module. -/
def language : LanguageDef := Mettapedia.Languages.ProcessCalculi.OrientedRho.CoreView.language

theorem core_loaded : Mettapedia.Languages.ProcessCalculi.OrientedRho.core = some language :=
  Mettapedia.Languages.ProcessCalculi.OrientedRho.CoreView.core_loaded

def environment : Environment where
  language := language
  free := fun _ => none
  provider := { signatures := [], rows := [] }
  specifications := language.rewrites.zipIdx.map fun (rule, index) =>
    (index, GeneralRuleBindingInference.inferredSpec rule)

def chaos : Pattern := .apply "PChaos" []
def zero : Pattern := .apply "PZero" []
def sum (items : List Pattern) : Pattern :=
  .collection .hashSet items none

def goal (depth : Nat) (element : Pattern) : Goal :=
  .root depth [] (.base "Proc") (sum [element]) 1

def result (depth : Nat) (element : Pattern) (fuel : Nat) :
    State environment (goal depth element) RecursiveCollectionHandoff.canonicalMatchingExecution :=
  run environment (goal depth element) fuel
    (start environment (goal depth element) RecursiveCollectionHandoff.canonicalMatchingExecution)

#guard (language.rewrites[1]?).map (fun rule => (rule.name, rule.premises)) ==
  some ("RSum", [.congruence (.fvar "S") (.fvar "T")])

def targets {depth : Nat} {element : Pattern}
    (search : State environment (goal depth element)
      RecursiveCollectionHandoff.canonicalMatchingExecution) : List Pattern :=
  search.answers.map fun answer =>
    match answer with
    | .root _ _ _ _ target _ => CanonicalBags.canon target

def usedChild {Choice : Type} (history : List (Event Choice)) (index : Nat) : Bool :=
  history.any fun event =>
    match event with
    | .child _ _ actual .. => actual == index
    | _ => false

#guard
  let search := result 2 chaos 500
  let reached := targets search
  (search.answers.length,search.agenda.length,search.unresolved.length,reached.eraseDups,
    search.answers.all (fun answer => match answer with | .root _ _ _ history _ _ => usedChild history 2),
    reached.contains (sum [zero])) == (2,0,0,[sum [chaos]],true,false)
#guard
  let search := result 2 zero 500
  (search.answers.length,search.agenda.length,search.unresolved.length) == (0,0,0)
#guard
  let search := result 1 chaos 500
  search.answers.isEmpty && !search.unresolved.isEmpty

theorem resumed_receipt_account :
    run environment (goal 2 chaos) 200
      (run environment (goal 2 chaos) 300
        (start environment (goal 2 chaos) RecursiveCollectionHandoff.canonicalMatchingExecution)) =
      result 2 chaos 500 :=
  (run_add environment (goal 2 chaos) 300 200
    (start environment (goal 2 chaos) RecursiveCollectionHandoff.canonicalMatchingExecution)).symm

#print axioms resumed_receipt_account

end Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum

namespace Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum

open Mettapedia.OSLF.MeTTaIL Syntax GeneralPremise RuleBinding ScopedRuleMatching
open Mettapedia.GSLT.LanguageDef.WellSorted

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 3000000

open Mettapedia.GSLT.LanguageDef.ModuleSource

@[local cbv_eval] private theorem source_origin_eq_fields (first second : Origin) :
    (first = second) =
      (first.inst = second.inst ∧ first.kind = second.kind ∧ first.name = second.name) := by
  cases first
  cases second
  simp

@[local cbv_eval] private theorem source_label_eq_fields (first second : Label) :
    (first = second) = (first.1 = second.1 ∧ first.2 = second.2) := by
  cases first
  cases second
  simp

open Lean Meta in
local cbv_simproc cbv_eval sumSourceStringDecidable (String.decEq _ _) := fun e => do
  let_expr String.decEq first second := e | return .rfl
  let some firstValue := Sym.getStringValue? first | return .rfl
  let some secondValue := Sym.getStringValue? second | return .rfl
  let literalProof ← if firstValue == secondValue then mkEqRefl first
    else mkStringLitNeProof firstValue secondValue
  let decidableConstructor := if firstValue == secondValue then ``Decidable.isTrue else ``Decidable.isFalse
  let result ← mkAppM decidableConstructor #[literalProof]
  let result ← Sym.share result
  let proof ← mkAppM ``Subsingleton.elim #[e,result]
  return .step result proof

@[local cbv_eval] private theorem sum_constructor_refs_nullary (label : String) :
    Pattern.constructorRefs (.apply label []) = [(label,0)] := by
  simp only [Pattern.constructorRefs,Pattern.constructorRefsList]
  rfl





private theorem source_constructor_refs_regular (label : String) (arguments : List Pattern)
    (notZip : label ≠ "$zip") (notMap : label ≠ "$map") (notEval : label ≠ "$eval") :
    Pattern.constructorRefs (.apply label arguments) = (label,arguments.length) :: Pattern.constructorRefsList arguments := by
  simp only [Pattern.constructorRefs]
  split <;> simp_all

open Lean Meta in
local cbv_simproc cbv_eval sourceRegularConstructorRefs (Pattern.constructorRefs (.apply _ _)) := fun e => do
  let_expr Pattern.constructorRefs pattern := e | return .rfl
  let_expr Pattern.apply label arguments := pattern | return .rfl
  let some constructorName := Sym.getStringValue? label | return .rfl
  if constructorName == "$zip" || constructorName == "$map" || constructorName == "$eval" then return .rfl
  let notZip ← mkStringLitNeProof constructorName "$zip"
  let notMap ← mkStringLitNeProof constructorName "$map"
  let notEval ← mkStringLitNeProof constructorName "$eval"
  let proof ← mkAppM ``source_constructor_refs_regular #[label,arguments,notZip,notMap,notEval]
  let proofType ← inferType proof
  let_expr Eq _ _ result := proofType | return .rfl
  return .step (← Sym.share result) proof

attribute [local cbv_opaque] String.decEq

/-- The certificate reads the actual lowered sum rule. Its selected source
is the captured element S, not the residual set or a provider output. -/
theorem lowered_sum_source :
    (language.rewrites[1]?).map (fun rule => (rule.left,rule.premises)) =
      some (.collection .hashSet [.fvar "S"] (some "rest"),[.congruence (.fvar "S") (.fvar "T")]) := by
  cbv

theorem lowered_parallel_source :
    (language.rewrites[0]?).map (fun rule => (rule.left,rule.premises)) =
      some (.collection .hashBag [.fvar "S"] (some "rest"),[.congruence (.fvar "S") (.fvar "T")]) := by cbv

private theorem profile_rule_premises : language.rewrites.map (·.premises) =
    [[.congruence (.fvar "S") (.fvar "T")],[.congruence (.fvar "S") (.fvar "T")],[],[]] := by cbv


/-- The existing generic ordinal checker refuses this recursive source.
In particular RDiv is a later declaration than RSum. -/
theorem ordinal_stratification_refused : GeneralPremise.checkStepStratification language = false := by
  cbv

/-- The actual foundation compiler retains its stratification obligation.
No claim of overall compilation success is made by the native sum controls. -/
theorem compiled_stratification_obligation :
    GeneralExecutionAdmission.Obligation.childStratification ∈
      (GeneralExecutionAdmission.compile
        ⟨language,[],environment.provider⟩ {}).obligations := by
  have rejected : GeneralPremise.checkStepStratification
      (GeneralExecutionAdmission.executionLanguage ⟨language,[],environment.provider⟩ {}) = false := by cbv
  simp only [GeneralExecutionAdmission.compile,List.mem_append,rejected,Bool.false_eq_true,
    ite_false,List.mem_singleton,or_true,true_or]

/-- Structural descent is checked from the actual lowered LHS, occurrence
specification and child schema; this is independent of declaration order. -/
theorem sum_source_certificate :
    (language.rewrites[1]?).map (fun rule => StructuralDescent.checkSource rule
      (GeneralRuleBindingInference.inferredSpec rule) 0 0 0 (.fvar "S")) = some true := by
  cbv

/-- The ordinary structural source certificate is valid for every lowered
row, including the binder-bearing communication declaration. -/
theorem ordinary_structural_environment : StructuralDescent.checkEnvironment environment = true := by
  cbv

/-- Any actual ordinary capture and premise instantiation on the selected
sum row strictly decreases raw source nodes. The theorem is about exact raw
representatives, not size invariance across equations or canonical matching. -/
theorem ordinary_sum_child_smaller {rule : RewriteRule} {ambient : Nat}
    {captured assignment : Assignment} {parent child : Pattern}
    (declared : language.rewrites[1]? = some rule)
    (matched : GeneralScopedMatch.Matches rule (GeneralRuleBindingInference.inferredSpec rule)
      ambient .left [] 0 [] rule.left parent captured)
    (extension : GeneralScopedMatch.Extends captured assignment)
    (instantiated : instantiateAt? rule (GeneralRuleBindingInference.inferredSpec rule) ambient
      (.premise 0 0 0) [] 0 assignment (.fvar "S") = some child) :
    PatternTreeSize.nodes child < PatternTreeSize.nodes parent := by
  have checked : StructuralDescent.checkSource rule
      (GeneralRuleBindingInference.inferredSpec rule) 0 0 0 (.fvar "S") = true := by
    simpa only [declared,Option.map_some,Option.some.injEq] using sum_source_certificate
  exact StructuralDescent.actual_source_decreases checked matched extension instantiated

/-- The already-proved structural theorem supplies the per-state ordinary
source depth bound for every actual raw receipt. It is not automatically a
bound for the separate canonical collection interpretation. -/
theorem ordinary_source_depth_bound (source : Pattern) (bound : List TypeExpr) (type : TypeExpr)
    (answer : StructuralDescent.Execution.RootAnswer environment bound type source) :
    answer.requiredDepth ≤ PatternTreeSize.nodes source :=
  StructuralDescent.firing_depth_bound environment ordinary_structural_environment source bound type answer

/-- The existing shared ordinary scheduler covers every such receipt at its
proved source-size budget, retaining its full tuple of origins and histories. -/
theorem ordinary_complete_receipts (bound : List TypeExpr) (type : TypeExpr) (source : Pattern)
    (index : Nat) (trace : List GeneralScopedMatchMachine.BagChoice) (captured completed : Assignment)
    (history : List Event) (target : Pattern) :
    (∃ answer ∈ StructuralDescent.Scheduled.receipts
        (StructuralDescent.Scheduled.finishSource environment bound type source),
      answer.index = index ∧ answer.trace = trace ∧ answer.captured = captured ∧
      answer.completed = completed ∧ answer.history = history ∧ answer.target = target) ↔
    RootFiring environment bound type source index trace captured completed history target :=
  StructuralDescent.Scheduled.finishSource_occurrences environment ordinary_structural_environment
    bound type source index trace captured completed history target


#print axioms sum_constructor_refs_nullary
#print axioms source_origin_eq_fields
#print axioms source_label_eq_fields
#print axioms lowered_sum_source
#print axioms ordinal_stratification_refused
#print axioms compiled_stratification_obligation
#print axioms sum_source_certificate
#print axioms ordinary_structural_environment
#print axioms ordinary_sum_child_smaller
#print axioms ordinary_source_depth_bound
#print axioms ordinary_complete_receipts


/-- Singleton collapse is retained as an actual authored row of the core, read from left to right;
it is not an intrinsic CanonicalBags identification. -/
theorem actual_singleton_row :
    (language.equations[3]?).map (fun row => (row.left,row.right,row.premises,ReferenceStep.readsOriented row .forward)) =
      some (.collection .hashSet [.fvar "P"] none,.fvar "P",[],true) := by cbv

/-- The existing independent reference equation judgment realizes the real
singleton row, with its exact raw matching and source substitution. -/
theorem actual_singleton_instance (value : Pattern) :
    ReferenceStep.AuthoredEquation Engine.RelationEnv.empty language (sum [value]) value := by
  obtain ⟨row,declared,shape⟩ := Option.map_eq_some_iff.mp actual_singleton_row
  simp only [Prod.mk.injEq] at shape
  obtain ⟨leftShape,rightShape,premisesShape,read⟩ := shape
  let bindings : Match.Bindings := [("P",value)]
  have matched : bindings ∈ Match.matchPattern row.left (sum [value]) := by
    rw [leftShape]
    cbv
    exact List.mem_singleton_self _
  have premises : ReferenceStep.PremisesValid Engine.RelationEnv.empty language
      (ReferenceStep.captureSitesOf row.left row.premises) bindings row.premises [] bindings := by
    rw [premisesShape]
    exact .nil bindings
  have instantiated : Match.applyBindingsScoped (ReferenceStep.captureSitesOf row.left row.premises) bindings 0 row.right =
      value := by
    rw [leftShape,rightShape,premisesShape]
    simp [Match.applyBindingsScoped,ReferenceStep.captureSitesOf,Match.captureDepth,Match.captureDepthList,
      bindings,Substitution.liftBVars_zero]
  have authoredInstance := ReferenceStep.AuthoredEquation.forward
    (List.mem_of_getElem? declared) read matched premises
  simpa only [instantiated] using authoredInstance

/-- This is the original full-syntax source equivalence, not a new quotient
or a raw equality between the wrapped and unwrapped presentations. -/
theorem actual_singleton_equivalent (value : Pattern) :
    ReferenceStep.Equivalent Engine.RelationEnv.empty language (sum [value]) value :=
  .rel _ _ (.inContext .hole (.inl (actual_singleton_instance value)))

/-- Both sides of the separator inhabit the actual closed process fibre,
so its size discrepancy is not caused by malformed or wrongly sorted data. -/
theorem actual_singleton_well_sorted :
    OpenPatternWellSorted language environment.free [] (.base "Proc") (sum [chaos]) ∧
      OpenPatternWellSorted language environment.free [] (.base "Proc") chaos :=
  ⟨checkOpenPatternWellSorted_sound (by cbv),checkOpenPatternWellSorted_sound (by cbv)⟩

/-- Raw source-node count is not invariant under the actual singleton row.
The ordinary subsource certificate therefore cannot simply be transported
along declared equations to an arbitrary normalized representative. -/
theorem actual_singleton_measure_separator :
    ReferenceStep.Equivalent Engine.RelationEnv.empty language (sum [chaos]) chaos ∧
      PatternTreeSize.nodes (sum [chaos]) = 2 ∧ PatternTreeSize.nodes chaos = 1 ∧
      ¬ CanonicalBags.Same (sum [chaos]) chaos := by
  refine ⟨actual_singleton_equivalent chaos,rfl,rfl,?_⟩
  intro same
  have sameKind := same
  change CanonicalBags.canon (sum [chaos]) = CanonicalBags.canon chaos at sameKind
  have impossible := congrArg (fun pattern => match pattern with
    | .collection .. => true
    | _ => false) sameKind
  simp only [sum,chaos,CanonicalBags.canon_collection,CanonicalBags.canon_apply] at impossible
  cases impossible

#print axioms actual_singleton_row
#print axioms actual_singleton_instance
#print axioms actual_singleton_equivalent
#print axioms actual_singleton_well_sorted
#print axioms actual_singleton_measure_separator

private theorem actual_sum_core :
    (language.rewrites[1]?).map (fun row => (row.left,row.right,row.premises)) =
      some (.collection .hashSet [.fvar "S"] (some "rest"),
        .collection .hashSet [.fvar "T"] (some "rest"),[.congruence (.fvar "S") (.fvar "T")]) := by cbv

private theorem actual_div_core :
    (language.rewrites[2]?).map (fun row => (row.left,row.right,row.premises)) =
      some (chaos,chaos,[]) := by cbv

/-- The sum and division rules are read by the capture convention. -/
private theorem actual_sum_byCapture : (language.rewrites[1]?).map ReferenceStep.readsByCapture = some true := by
  cbv

private theorem actual_div_byCapture : (language.rewrites[2]?).map ReferenceStep.readsByCapture = some true := by
  cbv

/-- The sum and division rules read their left sides by the capture convention. -/
private theorem actual_sum_leftByCapture : (language.rewrites[1]?).map ReferenceStep.leftByCapture = some true := by
  cbv

private theorem actual_div_leftByCapture : (language.rewrites[2]?).map ReferenceStep.leftByCapture = some true := by
  cbv

private def expandedSumWitness : ReferenceStep.Witness :=
  .rule 1 [("rest",sum []),("S",chaos)]
    [.premiseStep (.rule 2 [] []) chaos [("T",chaos)]
      [("T",chaos),("rest",sum []),("S",chaos)]]

/-- An exact original reference witness uses the actual RSum row and its
later RDiv child on the singleton-expanded representative. -/
theorem actual_expanded_sum_reference :
    ReferenceStep.StepValid Engine.RelationEnv.empty language (sum [chaos])
      expandedSumWitness (sum [chaos]) := by
  obtain ⟨sumRule,sumDeclared,sumShape⟩ := Option.map_eq_some_iff.mp actual_sum_core
  obtain ⟨divRule,divDeclared,divShape⟩ := Option.map_eq_some_iff.mp actual_div_core
  simp only [Prod.mk.injEq] at sumShape divShape
  obtain ⟨sumLeft,sumRight,sumPremises⟩ := sumShape
  obtain ⟨divLeft,divRight,divPremises⟩ := divShape
  let initial : Match.Bindings := [("rest",sum []),("S",chaos)]
  let final : Match.Bindings := [("T",chaos),("rest",sum []),("S",chaos)]
  have sumSites : ReferenceStep.captureSites sumRule =
      ReferenceStep.captureSitesOf (.collection .hashSet [.fvar "S"] (some "rest"))
        [.congruence (.fvar "S") (.fvar "T")] := by
    simp only [ReferenceStep.captureSites,sumLeft,sumPremises]
  have divLeftReads : ReferenceStep.leftByCapture divRule = true := by
    have read := actual_div_leftByCapture
    rw [divDeclared] at read
    exact Option.some.inj read
  have sumLeftReads : ReferenceStep.leftByCapture sumRule = true := by
    have read := actual_sum_leftByCapture
    rw [sumDeclared] at read
    exact Option.some.inj read
  have divMatched : ([] : Match.Bindings) ∈ ReferenceStep.matchRule divRule chaos := by
    rw [ReferenceStep.matchRule_eq_matchPattern divLeftReads,divLeft]
    decide +kernel
  have divBodies : ReferenceStep.PremisesValid Engine.RelationEnv.empty language
      (ReferenceStep.captureSites divRule) [] divRule.premises [] [] := by
    rw [divPremises]
    exact .nil []
  have divTarget : Match.applyBindingsScoped (ReferenceStep.captureSites divRule) [] 0 divRule.right = chaos := by
    rw [divRight]
    rfl
  have divReads : ReferenceStep.readsByCapture divRule = true := by
    have read := actual_div_byCapture
    rw [divDeclared] at read
    exact Option.some.inj read
  have sumReads : ReferenceStep.readsByCapture sumRule = true := by
    have read := actual_sum_byCapture
    rw [sumDeclared] at read
    exact Option.some.inj read
  have child : ReferenceStep.StepValid Engine.RelationEnv.empty language chaos (.rule 2 [] []) chaos :=
    ReferenceStep.StepValid.rule divDeclared divMatched divBodies
      (by rw [ReferenceStep.ruleReduct?_of_readsByCapture divReads, divTarget])
  have sourceRead : Match.applyBindingsScoped (ReferenceStep.captureSites sumRule) initial
      (ReferenceStep.stepDepth (ReferenceStep.captureSites sumRule) (.congruence (.fvar "S") (.fvar "T")))
      (.fvar "S") = chaos := by
    rw [sumSites]
    decide +kernel
  have childAt : ReferenceStep.StepValid Engine.RelationEnv.empty language
      (Match.applyBindingsScoped (ReferenceStep.captureSites sumRule) initial
        (ReferenceStep.stepDepth (ReferenceStep.captureSites sumRule) (.congruence (.fvar "S") (.fvar "T")))
        (.fvar "S")) (.rule 2 [] []) chaos := by
    rw [sourceRead]
    exact child
  have targetMatched : [("T",chaos)] ∈ Match.matchPattern (.fvar "T") chaos := by decide +kernel
  have merged : Match.mergeBindings initial [("T",chaos)] = some final := by decide +kernel
  have premise : ReferenceStep.PremiseValid Engine.RelationEnv.empty language (ReferenceStep.captureSites sumRule)
      initial (.congruence (.fvar "S") (.fvar "T"))
      (.premiseStep (.rule 2 [] []) chaos [("T",chaos)] final) final :=
    .step rfl childAt targetMatched merged
  have premises : ReferenceStep.PremisesValid Engine.RelationEnv.empty language
      (ReferenceStep.captureSites sumRule) initial sumRule.premises
      [.premiseStep (.rule 2 [] []) chaos [("T",chaos)] final] final := by
    rw [sumPremises]
    exact .cons premise (.nil final)
  have matched : initial ∈ ReferenceStep.matchRule sumRule (sum [chaos]) := by
    rw [ReferenceStep.matchRule_eq_matchPattern sumLeftReads,sumLeft]
    decide +kernel
  have targetRead : Match.applyBindingsScoped (ReferenceStep.captureSites sumRule) final 0 sumRule.right =
      sum [chaos] := by
    rw [sumSites,sumRight]
    decide +kernel
  have root : ReferenceStep.StepValid Engine.RelationEnv.empty language (sum [chaos])
      (.rule 1 initial [.premiseStep (.rule 2 [] []) chaos [("T",chaos)] final]) (sum [chaos]) :=
    ReferenceStep.StepValid.rule sumDeclared matched premises
      (by rw [ReferenceStep.ruleReduct?_of_readsByCapture sumReads, targetRead])
  simpa only [expandedSumWitness,initial,final] using root

/-- The actual authored singleton equation licenses this original source
step modulo equations at the unwrapped process representative. -/
theorem actual_quotient_sum_step :
    ReferenceStep.StepModulo Engine.RelationEnv.empty language chaos chaos :=
  ⟨sum [chaos],sum [chaos],(actual_singleton_equivalent chaos).symm,
    ⟨expandedSumWitness,actual_expanded_sum_reference⟩,actual_singleton_equivalent chaos⟩

/-- The installed canonical matcher does not recover that RSum origin at
bare chaos: intrinsic collection normalization preserves its constructor
head. This does not assert absence of the separate RDiv fact successor. -/
theorem canonical_bare_sum_origin_refused {trace : List EquationalScopedReceipts.Event}
    {captured completed : Assignment} {history : List (Event EquationalScopedReceipts.Event)} {target : Pattern}
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment [] (.base "Proc") chaos 1 trace captured completed history target) : False := by
  cases fired with
  | @fire _ _ _ _ _ rule spec _ _ _ _ declared _ _ _ matched _ _ _ _ =>
      have selected := lowered_sum_source
      change language.rewrites[1]? = some rule at declared
      rw [declared,Option.map_some,Option.some.injEq,Prod.mk.injEq] at selected
      have leftShape := selected.1
      change EquationalScopedReceipts.Matches literalBodyComparison rule spec 0 .left [] 0 []
        rule.left (CanonicalBags.canon chaos) trace captured at matched
      rw [leftShape] at matched
      simp only [chaos,CanonicalBags.canon_apply] at matched
      cases matched

#print axioms actual_sum_core
#print axioms actual_div_core
#print axioms actual_expanded_sum_reference
#print axioms actual_quotient_sum_step
#print axioms canonical_bare_sum_origin_refused



def proc : TypeExpr := .base "Proc"

/-- Only the operational fields are projected. The actual rule binding
packet remains in the original row and is not replaced by this readout. -/
theorem lowered_sum_fields :
    (language.rewrites[1]?).map (fun rule =>
      (rule.name,rule.typeContext,rule.left,rule.right,rule.premises)) =
      some ("RSum",[("S",proc),("rest",.collection .hashSet proc),("T",proc)],
        .collection .hashSet [.fvar "S"] (some "rest"),
        .collection .hashSet [.fvar "T"] (some "rest"),
        [.congruence (.fvar "S") (.fvar "T")]) := by cbv

#print axioms lowered_sum_fields

/-- The independent later child declaration is read at its original
ordinal. Its original binding packet remains in the selected row. -/
theorem lowered_div_fields :
    (language.rewrites[2]?).map (fun rule =>
      (rule.name,rule.typeContext,rule.left,rule.right,rule.premises)) =
      some ("RDiv",[],Pattern.apply "PChaos" [],Pattern.apply "PChaos" [],[]) := by cbv

#print axioms lowered_div_fields

def declaredCollectionRoles : List (String × CollType × TypeExpr) :=
  language.terms.filterMap fun rule =>
    match rule.bareParams with
    | [.simple _ (.collection kind element)] => some (rule.category,kind,element)
    | _ => none

/-- The complete actual grammar has exactly these two bare collection
roles. Other declaration fields remain in the original grammar records. -/
theorem declared_collection_roles : declaredCollectionRoles =
    [("Proc",.hashBag,proc),("Proc",.hashSet,proc)] := by cbv

#print axioms declared_collection_roles

/-- The actual chaos declaration supplies the empty argument spine of
the RDiv source and target. The complete source grammar remains unchanged. -/
theorem chaos_grammar_role :
    (language.terms.find? fun rule => rule.label == "PChaos").map
      (fun rule => (rule.label,rule.category,rule.params,rule.bareParams)) =
      some ("PChaos","Proc",[],[]) := by cbv

#print axioms chaos_grammar_role

/-- The selected core passes the language validator. -/
theorem language_valid : language.validate = [] := by decide +kernel

#print axioms language_valid
open Mettapedia.GSLT.LanguageDef.WellSorted
open _root_.Mettapedia.OSLF.MeTTaIL.Match GeneralFirstOrderProjection
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement QuantifiedReference

attribute [local cbv_opaque] language

/-- The selected actual binding packet is retained as a parameter. -/
def sumRuleWith (binding : Option RuleBindingSpec) : RewriteRule where
  «name» := "RSum"
  typeContext := [("S",proc),("rest",.collection .hashSet proc),("T",proc)]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .collection .hashSet [.fvar "S"] (some "rest")
  right := .collection .hashSet [.fvar "T"] (some "rest")
  bindings := binding

def divRuleWith (binding : Option RuleBindingSpec) : RewriteRule where
  «name» := "RDiv"
  typeContext := []
  premises := []
  left := chaos
  right := chaos
  bindings := binding

theorem actual_sum_template : ∃ binding,language.rewrites[1]? = some (sumRuleWith binding) := by
  obtain ⟨row,declared,shape⟩ := Option.map_eq_some_iff.mp lowered_sum_fields
  rcases row with ⟨ruleName,context,premises,left,right,binding⟩
  simp only [Prod.mk.injEq] at shape
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := shape
  exact ⟨binding,declared⟩

theorem actual_div_template : ∃ binding,language.rewrites[2]? = some (divRuleWith binding) := by
  obtain ⟨row,declared,shape⟩ := Option.map_eq_some_iff.mp lowered_div_fields
  rcases row with ⟨ruleName,context,premises,left,right,binding⟩
  simp only [Prod.mk.injEq] at shape
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := shape
  exact ⟨binding,declared⟩

/-- The original consumer enumerates each actual source row's specification
at the same ordinal. The lookup uses that real enumeration. -/
theorem specification_of_declared {index : Nat} {rule : RewriteRule}
    (declared : language.rewrites[index]? = some rule) :
    GeneralPremise.specification? environment index = some (GeneralRuleBindingInference.inferredSpec rule) := by
  have member : (rule,index) ∈ language.rewrites.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr declared
  have mapped : (index,GeneralRuleBindingInference.inferredSpec rule) ∈ environment.specifications :=
    List.mem_map.mpr ⟨(rule,index),member,rfl⟩
  cases found : environment.specifications.find? (fun entry => entry.1 == index) with
  | none =>
      have rejected := List.find?_eq_none.mp found _ mapped
      exact False.elim (rejected (beq_self_eq_true _))
  | some entry =>
      have chosen := List.mem_of_find?_eq_some found
      change entry ∈ language.rewrites.zipIdx.map (fun (row,ordinal) =>
        (ordinal,GeneralRuleBindingInference.inferredSpec row)) at chosen
      obtain ⟨⟨actual,ordinal⟩,position,rfl⟩ := List.mem_map.mp chosen
      have sameOrdinal : ordinal = index := by simpa only [beq_iff_eq] using List.find?_some found
      subst ordinal
      have actualPosition := List.mk_mem_zipIdx_iff_getElem?.mp position
      have sameRule : actual = rule := Option.some.inj (actualPosition.symm.trans declared)
      subst actual
      simp only [GeneralPremise.specification?,found,Option.map_some]

private theorem collection_element_role {rule : GrammarRule} {parameter : String}
    {kind : CollType} {element : TypeExpr} (member : rule ∈ language.terms)
    (shape : rule.bareParams = [.simple parameter (.collection kind element)]) : element = proc := by
  have present : (rule.category,kind,element) ∈ declaredCollectionRoles :=
    List.mem_filterMap.mpr ⟨rule,member,by simp only [shape]⟩
  rw [declared_collection_roles] at present
  rcases List.mem_cons.mp present with first | rest
  · exact congrArg (fun entry : String × CollType × TypeExpr => entry.2.2) first
  · rcases List.mem_cons.mp rest with second | impossible
    · exact congrArg (fun entry : String × CollType × TypeExpr => entry.2.2) second
    · cases impossible

theorem actual_collection_choices : CollectionChoiceDeterministic language := by
  intro left right leftName rightName kind leftElement rightElement leftMember rightMember leftShape rightShape _
  exact (collection_element_role leftMember leftShape).trans (collection_element_role rightMember rightShape).symm

private theorem actual_set_constructor : ∃ (rule : GrammarRule) (parameter : String),
    rule ∈ language.terms ∧ rule.bareParams = [.simple parameter (.collection .hashSet proc)] ∧
      rule.category = "Proc" := by
  have present : ("Proc",CollType.hashSet,proc) ∈ declaredCollectionRoles := by
    rw [declared_collection_roles]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨rule,member,selected⟩ := List.mem_filterMap.mp present
  split at selected <;> try cases selected
  rename_i parameter kind element shape
  simp only [Option.some.injEq,Prod.mk.injEq] at selected
  obtain ⟨category,rfl,rfl⟩ := selected
  exact ⟨rule,parameter,member,shape,category⟩

private theorem set_schema_role {free : FreeTypeContext} {bound : List TypeExpr}
    {items : List Pattern} {rest : Option String}
    (itemsTyped : Mettapedia.GSLT.LanguageDef.RestAwareTyping.ElementsHaveType language free bound items proc)
    (residual : Mettapedia.GSLT.LanguageDef.RestAwareTyping.RestHasType free .hashSet proc rest) :
    Mettapedia.GSLT.LanguageDef.RestAwareTyping.HasType language free bound (.collection .hashSet items rest) proc := by
  obtain ⟨rule,parameter,member,shape,category⟩ := actual_set_constructor
  have typed := Mettapedia.GSLT.LanguageDef.RestAwareTyping.HasType.collectionConstructor member shape itemsTyped residual
  simpa only [category,proc] using typed

private theorem sum_schema_role {free : FreeTypeContext} {bound : List TypeExpr} {captureName rest : String}
    (value : free captureName = some proc) (residual : free rest = some (.collection .hashSet proc)) :
    Mettapedia.GSLT.LanguageDef.RestAwareTyping.HasType language free bound
      (.collection .hashSet [.fvar captureName] (some rest)) proc :=
  set_schema_role (.cons (.fvar value) (.nil bound proc)) residual

private theorem chaos_schema_role (free : FreeTypeContext) (bound : List TypeExpr) :
    Mettapedia.GSLT.LanguageDef.RestAwareTyping.HasType language free bound chaos proc := by
  obtain ⟨rule,declared,shape⟩ := Option.map_eq_some_iff.mp chaos_grammar_role
  have member : rule ∈ language.terms := List.mem_of_find?_eq_some declared
  simp only [Prod.mk.injEq] at shape
  obtain ⟨label,category,parameterRows,bare⟩ := shape
  have ordinary : ¬ UsesBareCollection rule := by
    rintro ⟨constructorName,kind,element,asCollection⟩
    rw [bare] at asCollection
    cases asCollection
  have arguments : Mettapedia.GSLT.LanguageDef.RestAwareTyping.ArgumentsHaveTypes
      language free bound [] rule.params := by rw [parameterRows]; exact .nil
  have typed := Mettapedia.GSLT.LanguageDef.RestAwareTyping.HasType.constructor member ordinary arguments
  simpa only [label,category,chaos,proc] using typed

theorem sum_inverse_row {binding : Option RuleBindingSpec}
    (declared : language.rewrites[1]? = some (sumRuleWith binding)) :
    DirectedInverseRow (fun schema => binderFree schema = true) environment proc 1
      (sumRuleWith binding) (GeneralRuleBindingInference.inferredSpec (sumRuleWith binding)) := by
  refine ⟨specification_of_declared declared,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cbv
  · cbv
  · change (["S","rest","T"] : List String).Nodup
    decide +kernel
  · cbv
  · cbv
  · exact sum_schema_role (by cbv) (by cbv)
  · exact sum_schema_role (by cbv) (by cbv)
  · intro premise member
    cases (show premise = .congruence (.fvar "S") (.fvar "T") from List.mem_singleton.mp member)
    exact .step rfl rfl
  · intro premise member
    cases (show premise = .congruence (.fvar "S") (.fvar "T") from List.mem_singleton.mp member)
    trivial
  · cbv
  · cbv
  · cbv
  · have read := actual_sum_byCapture
    rw [declared] at read
    exact Option.some.inj read
  · have read := actual_sum_leftByCapture
    rw [declared] at read
    exact Option.some.inj read

theorem div_inverse_row {binding : Option RuleBindingSpec}
    (declared : language.rewrites[2]? = some (divRuleWith binding)) :
    DirectedInverseRow (fun schema => binderFree schema = true) environment proc 2
      (divRuleWith binding) (GeneralRuleBindingInference.inferredSpec (divRuleWith binding)) := by
  refine ⟨specification_of_declared declared,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cbv
  · cbv
  · change ([] : List String).Nodup
    exact .nil
  · cbv
  · cbv
  · exact chaos_schema_role _ _
  · exact chaos_schema_role _ _
  · intro premise member; cases member
  · intro premise member; cases member
  · cbv
  · cbv
  · cbv
  · have read := actual_div_byCapture
    rw [declared] at read
    exact Option.some.inj read
  · have read := actual_div_leftByCapture
    rw [declared] at read
    exact Option.some.inj read

/-- Primitive row and child-source roles establish eligibility for the
existing authored witness; no child firing or target typing is assumed. -/
theorem actual_expanded_sum_eligible :
    DirectedInverseEligibility.Step (fun schema => binderFree schema = true) environment proc
      (.rule 1 [("rest",sum []),("S",chaos)]
        [.premiseStep (.rule 2 [] []) chaos [("T",chaos)]
          [("T",chaos),("rest",sum []),("S",chaos)]]) := by
  obtain ⟨sumBinding,sumDeclared⟩ := actual_sum_template
  obtain ⟨divBinding,divDeclared⟩ := actual_div_template
  apply DirectedInverseEligibility.Step.rule (rule := sumRuleWith sumBinding)
    (spec := GeneralRuleBindingInference.inferredSpec (sumRuleWith sumBinding)) sumDeclared (sum_inverse_row sumDeclared)
  apply DirectedInverseEligibility.Premises.cons
  · apply DirectedInverseEligibility.OnePremise.step (type := proc)
    · cbv
    · exact .rule divDeclared (div_inverse_row divDeclared) .nil
  · exact .nil

#print axioms actual_sum_template
#print axioms actual_div_template
#print axioms specification_of_declared
#print axioms actual_collection_choices
#print axioms sum_inverse_row
#print axioms div_inverse_row
#print axioms actual_expanded_sum_eligible


/-- Source typing is derived from the actual selected constructors and
collection role, independently of the reference step's conclusion. -/
theorem actual_expanded_source_open :
    OpenPatternWellSorted language environment.free [] proc (sum [chaos]) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (set_schema_role (.cons (chaos_schema_role _ _) (.nil [] proc)) (by trivial)).forget
  · decide +kernel
  · decide +kernel
  · change (sum [chaos]).isWellScopedAt 0 = true
    decide +kernel

private theorem actual_provider_closed :
    GeneralPremise.checkProviderClosed language environment.free environment.provider = true := by rfl

/-- The original authored RSum witness and its real later RDiv child now
reconstruct one actual typed firing with complete ordered premise history. -/
theorem actual_expanded_sum_reconstructed : ∃ trace captured completed history,
    GeneralPremise.RootFiring environment [] proc (sum [chaos]) 1 trace captured completed history (sum [chaos]) := by
  obtain ⟨index,initial,children,trace,captured,completed,history,same,fired⟩ :=
    directed_root_fromReference_recursive Engine.RelationEnv.empty (ReadsProvider.empty _)
      language_valid actual_collection_choices actual_provider_closed actual_expanded_sum_eligible
      actual_expanded_source_open actual_expanded_sum_reference
  have ordinal := congrArg (fun witness : ReferenceStep.Witness =>
    match witness with | .rule actual _ _ => actual | _ => 0) same
  change 1 = index at ordinal
  subst index
  exact ⟨trace,captured,completed,history,fired⟩

/-- The same reconstructed source occurrence is published by the existing
ordinary retained scheduler, with every matching and premise field intact. -/
theorem actual_expanded_sum_retained_receipt :
    ∃ trace captured completed history,
      GeneralPremise.RootFiring environment [] proc (sum [chaos]) 1
        trace captured completed history (sum [chaos]) ∧
      ∃ answer ∈ StructuralDescent.Scheduled.receipts
          (StructuralDescent.Scheduled.finishSource environment [] proc (sum [chaos])),
        answer.index = 1 ∧ answer.trace = trace ∧ answer.captured = captured ∧
        answer.completed = completed ∧ answer.history = history ∧ answer.target = sum [chaos] := by
  obtain ⟨trace,captured,completed,history,fired⟩ := actual_expanded_sum_reconstructed
  exact ⟨trace,captured,completed,history,fired,
    (ordinary_complete_receipts [] proc (sum [chaos]) 1 trace captured completed history (sum [chaos])).mpr fired⟩

theorem actual_sum_missing_child_refused : ¬ ReferenceStep.StepValid Engine.RelationEnv.empty language
    (sum [chaos]) (.rule 1 [("rest",sum []),("S",chaos)] []) (sum [chaos]) := by
  have absent : ∀ target,¬ ReferenceStep.StepValid Engine.RelationEnv.empty language
      (sum [chaos]) (.rule 1 [("rest",sum []),("S",chaos)] []) target := by
    intro target held
    obtain ⟨binding,selected⟩ := actual_sum_template
    cases held with
    | @rule _ _ _ rule _ _ _ declared _ premises _ =>
      have same : rule = sumRuleWith binding := Option.some.inj (declared.symm.trans selected)
      subst rule
      cases premises
  exact absent _

theorem actual_sum_wrong_conclusion_refused : ¬ ReferenceStep.StepValid Engine.RelationEnv.empty language
    (sum [chaos])
      (.rule 1 [("rest",sum []),("S",chaos)]
        [.premiseStep (.rule 2 [] []) chaos [("T",chaos)]
          [("T",chaos),("rest",sum []),("S",chaos)]]) (sum [zero]) := by
  intro held
  have wrong := (ReferenceStep.checkStep_eq_some_iff _ _ _).mpr held
  have expected := (ReferenceStep.checkStep_eq_some_iff _ _ _).mpr actual_expanded_sum_reference
  have same := Option.some.inj (expected.symm.trans wrong)
  have distinct : sum [chaos] ≠ sum [zero] := by decide +kernel
  exact distinct same

#print axioms actual_expanded_source_open
#print axioms actual_provider_closed
#print axioms actual_expanded_sum_reconstructed
#print axioms actual_expanded_sum_retained_receipt
#print axioms actual_sum_missing_child_refused
#print axioms actual_sum_wrong_conclusion_refused

end Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum
open Mettapedia.OSLF.MeTTaIL Syntax GeneralPremise RuleBinding ScopedRuleMatching CanonicalBags
open Mettapedia.GSLT.LanguageDef.WellSorted
open CollectionSelection

private theorem profile_member_fixed {kind : CollType} {items : List Pattern} {value : Pattern}
    (member : value ∈ arrange kind (items.map canon)) : canon value = value := by
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp ((arrange_mem value).mp member)
  exact canon_idempotent original

private theorem profile_one_allocation {idempotent : Bool} {items : List Pattern} {allocation : Allocation Pattern}
    (allocated : allocation ∈ tracedAllocations idempotent 1 items) :
    ∃ decision value, allocation.values = [value] ∧ allocation.decisions = [decision] ∧
      items[decision.selected]? = some value ∧
      allocation.residual = if decision.retained then items else items.eraseIdx decision.selected := by
  simp only [tracedAllocations,List.mem_flatMap,List.mem_map] at allocated
  obtain ⟨choice,selected,tail,listed,rfl⟩ := allocated
  have tailShape : tail = ⟨[],choice.residual,[]⟩ := List.mem_singleton.mp listed
  subst tail
  obtain ⟨found,_,residual⟩ := choice_valid selected
  exact ⟨⟨choice.selected,choice.retained⟩,choice.value,rfl,rfl,found,residual⟩

private theorem profile_capture_selection {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {initial final : Assignment} {items : List Pattern} {trace : List EquationalScopedReceipts.Event}
    {metaName restVariable : String} {kind : CollType}
    (unordered : kind ≠ .vec)
    (matched : EquationalScopedReceipts.Matches literalBodyComparison rule spec ambient
      .left [] 0 initial (.collection kind [.fvar metaName] (some restVariable))
      (.collection kind items none) trace final) :
    ∃ allocation selected middle,
      allocation ∈ tracedAllocations (kind == .hashSet) 1 (arrange kind items) ∧
      allocation.values = [selected] ∧
      trace = [⟨[],kind,allocation.decisions⟩] ∧
      capture? rule spec ambient 0 .left [0] initial metaName selected = some middle ∧
      GeneralScopedMatch.Extends middle final := by
  cases matched with
  | vectorRest arguments captured => exact False.elim (unordered rfl)
  | unordered notVector allocated arguments finished =>
    rename_i allocation innerTrace middle
    generalize valuesShape : allocation.values = values at arguments
    cases arguments with
    | cons head tail =>
      cases tail
      cases head with
      | capture captured =>
        refine ⟨allocation,_,middle,allocated,valuesShape,rfl,?_,?_⟩
        · simpa only [List.nil_append,captureWith?_literal] using captured
        · exact GeneralScopedMatch.captureWith_extends finished

private theorem profile_rearrange (kind : CollType) (items : List Pattern) :
    arrange kind (arrange kind items) = arrange kind items := by
  cases kind with
  | vec => rfl
  | hashBag => exact arrange_eq_of_presents (PatternLexOrder.sortLex_perm items)
  | hashSet => exact arrange_eq_of_presents (fun value => arrange_mem value)

private theorem profile_component_source {rule : RewriteRule} {ambient : Nat}
    {captured assignment : Assignment} {source child : Pattern} {kind : CollType}
    {trace : List EquationalScopedReceipts.Event}
    (unordered : kind ≠ .vec)
    (leftShape : rule.left = .collection kind [.fvar "S"] (some "rest"))
    (matched : RecursiveCollectionHandoff.canonicalMatchingInterpretation.Matches
      ⟨rule,GeneralRuleBindingInference.inferredSpec rule,ambient,.left,[],0,[],rule.left,source⟩
      trace captured)
    (extension : GeneralScopedMatch.Extends captured assignment)
    (instantiated : instantiateAt? rule (GeneralRuleBindingInference.inferredSpec rule) ambient
      (.premise 0 0 0) [] 0 assignment (.fvar "S") = some child) :
    ∃ items, canon source = .collection kind items none ∧
      ∃ decision : Decision, trace = [⟨[],kind,[decision]⟩] ∧
        items[decision.selected]? = some child ∧
        PatternTreeSize.nodes (canon child) < PatternTreeSize.nodes (canon source) := by
  change EquationalScopedReceipts.Matches literalBodyComparison rule
    (GeneralRuleBindingInference.inferredSpec rule) ambient .left [] 0 [] rule.left
    (canon source) trace captured at matched
  rw [leftShape] at matched
  have targetShape : ∃ items, canon source = .collection kind items none := by
    generalize targetEq : canon source = actualTarget at matched
    cases matched with
    | vectorRest arguments captured => exact False.elim (unordered rfl)
    | unordered notVector allocated arguments finished => exact ⟨_,rfl⟩
  obtain ⟨items,targetEq⟩ := targetShape
  rw [targetEq] at matched
  obtain ⟨allocation,selected,middle,allocated,valuesShape,traceShape,capturedAt,afterRest⟩ :=
    profile_capture_selection unordered matched
  obtain ⟨decision,value,valuesEq,decisionsEq,found,_⟩ := profile_one_allocation allocated
  have selectedEq : selected = value := (List.cons.inj (valuesShape.symm.trans valuesEq)).1
  subst value
  obtain ⟨contextual,_,_,foundCapture,readSelected⟩ :=
    GeneralRuleBindingInference.inferred_capture_interpretation capturedAt
  have foundAssignment := extension "S" contextual (afterRest "S" contextual foundCapture)
  simp only [instantiateAt?,instantiateWith?,foundAssignment] at instantiated
  change (arguments? rule (GeneralRuleBindingInference.inferredSpec rule) "S"
    (.premise 0 0 0) []).bind (fun arguments =>
      instantiateValue? contextual ambient 0 arguments) = some child at instantiated
  obtain ⟨arguments,occurrence,readChild⟩ := Option.bind_eq_some_iff.mp instantiated
  have argsEmpty := GeneralFirstOrderProjection.inferred_success_arguments_empty occurrence
  subst arguments
  have childEq : child = selected := Option.some.inj (readChild.symm.trans readSelected)
  subst child
  have fixed := canon_idempotent source
  rw [targetEq,canon_collection] at fixed
  have fixedItems : arrange kind (items.map canon) = items := by
    simpa only [Pattern.collection.injEq,true_and,and_true] using fixed
  have arrangedItems : arrange kind items = items := by
    calc
      arrange kind items = arrange kind (arrange kind (items.map canon)) :=
        congrArg (arrange kind) fixedItems.symm
      _ = arrange kind (items.map canon) := profile_rearrange kind _
      _ = items := fixedItems
  rw [arrangedItems] at found
  have foundMember : selected ∈ items := List.mem_of_getElem? found
  have fixedSelected : canon selected = selected :=
    profile_member_fixed (by rw [fixedItems];exact foundMember)
  refine ⟨items,targetEq,decision,?_,found,?_⟩
  · simpa only [decisionsEq] using traceShape
  · rw [fixedSelected,targetEq]
    exact PatternTreeSize.member_nodes_lt_collection foundMember

/-- The exact canonical allocation selects a proper member, for either retention
bit. The source capture and later premise readout refer to that same member. -/
theorem canonical_sum_selected_source {rule : RewriteRule} {ambient : Nat}
    {captured assignment : Assignment} {items : List Pattern} {child : Pattern}
    {trace : List EquationalScopedReceipts.Event}
    (declared : language.rewrites[1]? = some rule)
    (matched : RecursiveCollectionHandoff.canonicalMatchingInterpretation.Matches
      ⟨rule,GeneralRuleBindingInference.inferredSpec rule,ambient,.left,[],0,[],rule.left,sum items⟩
      trace captured)
    (extension : GeneralScopedMatch.Extends captured assignment)
    (instantiated : instantiateAt? rule (GeneralRuleBindingInference.inferredSpec rule) ambient
      (.premise 0 0 0) [] 0 assignment (.fvar "S") = some child) :
    ∃ decision : Decision,
      trace = [⟨[],.hashSet,[decision]⟩] ∧
      (arrange .hashSet (items.map canon))[decision.selected]? = some child ∧
      PatternTreeSize.nodes (canon child) < PatternTreeSize.nodes (canon (sum items)) := by
  have shapes := lowered_sum_source
  rw [declared] at shapes
  simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at shapes
  obtain ⟨canonicalItems,sourceShape,decision,traceShape,found,smaller⟩ :=
    profile_component_source (by decide) shapes.1 matched extension instantiated
  have itemsEq : canonicalItems = arrange .hashSet (items.map canon) := by
    simpa only [sum,canon_collection,Pattern.collection.injEq,true_and,and_true] using sourceShape.symm
  exact ⟨decision,traceShape,by simpa only [itemsEq] using found,smaller⟩

private theorem actual_inferred_spec {index : Nat} {rule : RewriteRule} {spec : RuleBindingSpec}
    (declared : language.rewrites[index]? = some rule)
    (specified : specification? environment index = some spec) :
    spec = GeneralRuleBindingInference.inferredSpec rule := by
  obtain ⟨entry,found,selected⟩ := Option.map_eq_some_iff.mp specified
  have listed := List.mem_of_find?_eq_some found
  obtain ⟨⟨actual,ordinal⟩,position,same⟩ := List.mem_map.mp listed
  cases same
  have ordinalEq : ordinal = index := by
    have accepted := List.find?_some found
    simpa only [beq_iff_eq] using accepted
  subst ordinal
  have actualEq : actual = rule := Option.some.inj
    ((List.mk_mem_zipIdx_iff_getElem?.mp position).symm.trans declared)
  subst actual
  exact selected.symm

/-- Intrinsic collection equality preserves this measure. Declared wrapper,
unit and singleton equations are not part of this assertion. -/
theorem canonical_source_size_same {left right : Pattern} (same : Same left right) :
    PatternTreeSize.nodes (canon left) = PatternTreeSize.nodes (canon right) :=
  congrArg PatternTreeSize.nodes same

/-- The actual interpreted sum firing retains its child event and allocation
origin while its selected child source strictly decreases canonical size. -/
theorem canonical_sum_child_bound {bound : List TypeExpr} {type : TypeExpr}
    {items : List Pattern} {trace : List EquationalScopedReceipts.Event}
    {captured completed : Assignment} {history : List (Event EquationalScopedReceipts.Event)}
    {target : Pattern}
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment bound type (sum items) 1 trace captured completed history target) :
    ∃ childIndex childSource childTarget childTrace targetTrace childCaptured childCompleted childHistory,
      ∃ decision : Decision, ∃ childType : TypeExpr,
      history = [.child 0 0 childIndex bound childSource childTarget childTrace targetTrace
        childCaptured childCompleted childHistory] ∧
      trace = [⟨[],.hashSet,[decision]⟩] ∧
      (arrange .hashSet (items.map canon))[decision.selected]? = some childSource ∧
      Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation environment
        bound childType childSource childIndex childTrace childCaptured childCompleted childHistory childTarget ∧
      PatternTreeSize.nodes (canon childSource) < PatternTreeSize.nodes (canon (sum items)) := by
  cases fired with
  | @fire _ _ _ _ _ rule spec _ _ _ _ declared specified _ _ matched _ premises _ _ =>
    change language.rewrites[1]? = some rule at declared
    have specEq := actual_inferred_spec declared specified
    subst spec
    have shapes := lowered_sum_source
    rw [declared] at shapes
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at shapes
    rw [shapes.2] at premises
    cases premises with
    | cons first rest =>
      cases rest
      cases first with
      | step sourceType instantiated child targetMatched targetTyped =>
        obtain ⟨decision,traceEq,selected,smaller⟩ := canonical_sum_selected_source declared matched
          (GeneralScopedMatch.Extends.refl _) instantiated
        refine ⟨_,_,_,_,_,_,_,_,decision,_,rfl,traceEq,selected,child,smaller⟩

/-- Intrinsic re-presentation changes neither the stored child event nor its
strict bound. This transport does not use authored singleton collapse. -/
theorem canonical_sum_child_event_smaller {bound childBound : List TypeExpr} {type : TypeExpr}
    {source childSource childTarget target : Pattern} {items : List Pattern}
    {trace childTrace targetTrace : List EquationalScopedReceipts.Event}
    {captured completed childCaptured childCompleted : Assignment}
    {history childHistory : List (Event EquationalScopedReceipts.Event)}
    {premiseIndex quantifierDepth childIndex : Nat}
    (same : Same source (sum items))
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment bound type source 1 trace captured completed history target)
    (recorded : Event.child premiseIndex quantifierDepth childIndex childBound
      childSource childTarget childTrace targetTrace childCaptured childCompleted childHistory ∈ history) :
    PatternTreeSize.nodes (canon childSource) < PatternTreeSize.nodes (canon source) := by
  have presented := RecursiveCollectionHandoff.canonical_firing_same_source same fired
  obtain ⟨_,_,_,_,_,_,_,_,_,_,historyShape,_,_,_,smaller⟩ := canonical_sum_child_bound presented
  rw [historyShape] at recorded
  cases List.mem_singleton.mp recorded
  simpa only [canonical_source_size_same same] using smaller

/-- A sum source without members cannot acquire an RSum origin by intrinsic
normalization, even though a nonempty set may retain its selected member. -/
theorem canonical_sum_empty_origin_refused {bound : List TypeExpr} {type : TypeExpr}
    {trace : List EquationalScopedReceipts.Event} {captured completed : Assignment}
    {history : List (Event EquationalScopedReceipts.Event)} {target : Pattern}
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment bound type (sum []) 1 trace captured completed history target) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,decision,_,_,_,selected,_,_⟩ := canonical_sum_child_bound fired
  change ([] : List Pattern)[decision.selected]? = some _ at selected
  simp only [List.getElem?_nil] at selected
  cases selected

#print axioms canonical_sum_child_event_smaller
#print axioms canonical_sum_empty_origin_refused
#print axioms profile_rearrange
#print axioms actual_inferred_spec
#print axioms canonical_source_size_same
#print axioms canonical_sum_child_bound
#print axioms canonical_sum_selected_source
#print axioms profile_member_fixed
#print axioms profile_one_allocation
#print axioms profile_capture_selection
end Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum

namespace Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum
open Mettapedia.OSLF.MeTTaIL Syntax GeneralPremise RuleBinding ScopedRuleMatching CanonicalBags
open Mettapedia.GSLT.LanguageDef.WellSorted
open CollectionSelection
private theorem profile_lift_history {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} {index : Nat} {rule : RewriteRule} {kind : CollType}
    {trace : List EquationalScopedReceipts.Event} {captured completed : Assignment}
    {history : List (Event EquationalScopedReceipts.Event)}
    (unordered : kind ≠ .vec)
    (declared : language.rewrites[index]? = some rule)
    (leftShape : rule.left = .collection kind [.fvar "S"] (some "rest"))
    (premisesShape : rule.premises = [.congruence (.fvar "S") (.fvar "T")])
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment bound type source index trace captured completed history target) :
    ∃ items childIndex childSource childTarget childTrace targetTrace childCaptured childCompleted childHistory,
      ∃ decision : Decision, ∃ childType : TypeExpr,
        canon source = .collection kind items none ∧
        history = [.child 0 0 childIndex bound childSource childTarget childTrace targetTrace
          childCaptured childCompleted childHistory] ∧
        trace = [⟨[],kind,[decision]⟩] ∧ items[decision.selected]? = some childSource ∧
        Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation environment
          bound childType childSource childIndex childTrace childCaptured childCompleted childHistory childTarget ∧
        PatternTreeSize.nodes (canon childSource) < PatternTreeSize.nodes (canon source) := by
  cases fired with
  | @fire _ _ _ _ _ actual spec _ _ _ _ actualDeclared specified _ _ matched _ premises _ _ =>
    have ruleEq : actual = rule := Option.some.inj (actualDeclared.symm.trans declared)
    subst actual
    have specEq := actual_inferred_spec declared specified
    subst spec
    rw [premisesShape] at premises
    cases premises with
    | cons head tail =>
      cases tail
      cases head with
      | step sourceType instantiated child targetMatched targetTyped =>
        obtain ⟨items,sourceShape,decision,traceShape,selected,smaller⟩ :=
          profile_component_source unordered leftShape matched (GeneralScopedMatch.Extends.refl _) instantiated
        exact ⟨items,_,_,_,_,_,_,_,_,decision,_,sourceShape,rfl,traceShape,selected,child,smaller⟩

/-- Every actual canonical child event belongs to RPar or RSum. The other
actual declarations are child-free; no declaration-order premise is used. -/
theorem canonical_child_history_profile {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} {index : Nat} {trace : List EquationalScopedReceipts.Event}
    {captured completed : Assignment} {history : List (Event EquationalScopedReceipts.Event)}
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment bound type source index trace captured completed history target) :
    history = [] ∨ ∃ childIndex childSource childTarget childTrace targetTrace childCaptured childCompleted childHistory,
      ∃ childType : TypeExpr,
        history = [.child 0 0 childIndex bound childSource childTarget childTrace targetTrace
          childCaptured childCompleted childHistory] ∧
        Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation environment
          bound childType childSource childIndex childTrace childCaptured childCompleted childHistory childTarget ∧
        PatternTreeSize.nodes (canon childSource) < PatternTreeSize.nodes (canon source) := by
  cases index with
  | zero =>
    obtain ⟨rule,declared,shape⟩ := Option.map_eq_some_iff.mp lowered_parallel_source
    simp only [Prod.mk.injEq] at shape
    obtain ⟨_,childIndex,childSource,childTarget,childTrace,targetTrace,childCaptured,childCompleted,childHistory,
        _,childType,_,historyShape,_,_,child,smaller⟩ :=
      profile_lift_history (by decide) declared shape.1 shape.2 fired
    exact .inr ⟨childIndex,childSource,childTarget,childTrace,targetTrace,childCaptured,childCompleted,
      childHistory,childType,historyShape,child,smaller⟩
  | succ index =>
    cases index with
    | zero =>
      obtain ⟨rule,declared,shape⟩ := Option.map_eq_some_iff.mp lowered_sum_source
      simp only [Prod.mk.injEq] at shape
      obtain ⟨_,childIndex,childSource,childTarget,childTrace,targetTrace,childCaptured,childCompleted,childHistory,
          _,childType,_,historyShape,_,_,child,smaller⟩ :=
        profile_lift_history (by decide) declared shape.1 shape.2 fired
      exact .inr ⟨childIndex,childSource,childTarget,childTrace,targetTrace,childCaptured,childCompleted,
        childHistory,childType,historyShape,child,smaller⟩
    | succ index =>
      cases fired with
      | fire declared _ _ _ _ _ premises _ _ =>
        change language.rewrites[index + 1 + 1]? = some _ at declared
        have listed := congrArg (fun rows => rows[index + 1 + 1]?) profile_rule_premises
        simp only [List.getElem?_map,declared,Option.map_some] at listed
        cases index with
        | zero =>
          simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at listed
          rw [listed] at premises
          cases premises
          exact .inl rfl
        | succ index =>
          cases index with
          | zero =>
            simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at listed
            rw [listed] at premises
            cases premises
            exact .inl rfl
          | succ index =>
            simp only [List.getElem?_cons_succ,List.getElem?_nil] at listed
            cases listed


private theorem profile_pending_smaller {rule : RewriteRule} {ambient premiseIndex : Nat}
    {parent child sourceSchema targetSchema : Pattern} {kind : CollType}
    {captured assignment : Assignment} {trace : List EquationalScopedReceipts.Event}
    (unordered : kind ≠ .vec)
    (leftShape : rule.left = .collection kind [.fvar "S"] (some "rest"))
    (premisesShape : rule.premises = [.congruence (.fvar "S") (.fvar "T")])
    (occurs : rule.premises[premiseIndex]? = some (.congruence sourceSchema targetSchema))
    (matched : RecursiveCollectionHandoff.canonicalMatchingInterpretation.Matches
      ⟨rule,GeneralRuleBindingInference.inferredSpec rule,ambient,.left,[],0,[],rule.left,parent⟩
      trace captured)
    (extension : GeneralScopedMatch.Extends captured assignment)
    (instantiated : instantiateAt? rule (GeneralRuleBindingInference.inferredSpec rule) ambient
      (.premise premiseIndex 0 0) [] 0 assignment sourceSchema = some child) :
    PatternTreeSize.nodes (canon child) < PatternTreeSize.nodes (canon parent) := by
  rw [premisesShape] at occurs
  cases premiseIndex with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq,Premise.congruence.injEq] at occurs
    obtain ⟨rfl,rfl⟩ := occurs
    obtain ⟨_,_,_,_,_,smaller⟩ := profile_component_source unordered leftShape matched extension instantiated
    exact smaller
  | succ index =>
    simp only [List.getElem?_cons_succ,List.getElem?_nil] at occurs
    cases occurs

/-- Every actual prepared recursive source decreases before child search
succeeds or fails. Incoming captures and the current occurrence stay fixed. -/
theorem canonical_pending_child_smaller {rule : RewriteRule} {index premiseIndex ambient : Nat}
    {parent child sourceSchema targetSchema : Pattern} {captured assignment : Assignment}
    {trace : List EquationalScopedReceipts.Event}
    (declared : language.rewrites[index]? = some rule)
    (occurs : rule.premises[premiseIndex]? = some (.congruence sourceSchema targetSchema))
    (matched : RecursiveCollectionHandoff.canonicalMatchingInterpretation.Matches
      ⟨rule,GeneralRuleBindingInference.inferredSpec rule,ambient,.left,[],0,[],rule.left,parent⟩
      trace captured)
    (extension : GeneralScopedMatch.Extends captured assignment)
    (instantiated : instantiateAt? rule (GeneralRuleBindingInference.inferredSpec rule) ambient
      (.premise premiseIndex 0 0) [] 0 assignment sourceSchema = some child) :
    PatternTreeSize.nodes (canon child) < PatternTreeSize.nodes (canon parent) := by
  cases index with
  | zero =>
    have shape := lowered_parallel_source
    rw [declared] at shape
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at shape
    exact profile_pending_smaller (by decide) shape.1 shape.2 occurs matched extension instantiated
  | succ index =>
    cases index with
    | zero =>
      have shape := lowered_sum_source
      rw [declared] at shape
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at shape
      exact profile_pending_smaller (by decide) shape.1 shape.2 occurs matched extension instantiated
    | succ index =>
      have listed := congrArg (fun rows => rows[index + 1 + 1]?) profile_rule_premises
      simp only [List.getElem?_map,declared,Option.map_some] at listed
      cases index with
      | zero =>
        simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at listed
        simp only [listed,List.getElem?_nil] at occurs
        cases occurs
      | succ index =>
        cases index with
        | zero =>
          simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at listed
          simp only [listed,List.getElem?_nil] at occurs
          cases occurs
        | succ index =>
          simp only [List.getElem?_cons_succ,List.getElem?_nil] at listed
          cases listed

#print axioms profile_pending_smaller
#print axioms canonical_pending_child_smaller

private theorem canonical_history_decreases {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} {index : Nat} {trace : List EquationalScopedReceipts.Event}
    {captured completed : Assignment} {history : List (Event EquationalScopedReceipts.Event)}
    (fired : Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation
      environment bound type source index trace captured completed history target) :
    ∀ child ∈ StructuralDescent.eventsChildSources history,
      PatternTreeSize.nodes (canon child) < PatternTreeSize.nodes (canon source) := by
  intro child member
  rcases canonical_child_history_profile fired with empty | nonempty
  · rw [empty,StructuralDescent.eventsChildSources.eq_1] at member
    cases member
  · obtain ⟨_,actualSource,_,_,_,_,_,_,_,historyShape,_,smaller⟩ := nonempty
    rw [historyShape,StructuralDescent.eventsChildSources.eq_2,StructuralDescent.eventChildSources.eq_3,
      StructuralDescent.eventsChildSources.eq_1,List.append_nil] at member
    cases List.mem_singleton.mp member
    exact smaller

/-- All actual canonical recursive calls decrease the intrinsic source
measure. This proof uses the real RPar/RSum captures and all four declarations. -/
theorem canonical_source_certificate : StructuralDescent.SourceMeasureCertificate
    RecursiveCollectionHandoff.canonicalMatchingExecution environment
    (fun source => PatternTreeSize.nodes (canon source)) :=
  ⟨(fun source => PatternTreeSize.nodes_positive (canon source)),
    (fun fired => canonical_history_decreases fired)⟩

/-- The earned depth covers every canonical receipt of the actual source
language, including recursive calls to the same or a later declaration. -/
theorem canonical_source_depth_bound (source : Pattern) (bound : List TypeExpr) (type : TypeExpr)
    (answer : StructuralDescent.Execution.RootAnswer environment bound type source
      RecursiveCollectionHandoff.canonicalMatchingExecution) :
    answer.requiredDepth ≤ PatternTreeSize.nodes (canon source) :=
  StructuralDescent.Measured.firing_depth_bound canonical_source_certificate source bound type answer

/-- The selected canonical matcher and existing shared scheduler enumerate
exact complete receipts at the proved intrinsic source bound. -/
theorem canonical_complete_receipts (bound : List TypeExpr) (type : TypeExpr) (source : Pattern)
    (index : Nat) (trace : List EquationalScopedReceipts.Event) (captured completed : Assignment)
    (history : List (Event EquationalScopedReceipts.Event)) (target : Pattern) :
    (∃ answer ∈ StructuralDescent.Scheduled.receiptsWith
        (fun value => PatternTreeSize.nodes (canon value))
        (StructuralDescent.Scheduled.finishSourceWith RecursiveCollectionHandoff.canonicalCursorCost
          (fun value => PatternTreeSize.nodes (canon value)) environment bound type source),
      answer.index = index ∧ answer.trace = trace ∧ answer.captured = captured ∧
      answer.completed = completed ∧ answer.history = history ∧ answer.target = target) ↔
    Interpreted.RootFiring RecursiveCollectionHandoff.canonicalMatchingInterpretation environment
      bound type source index trace captured completed history target :=
  StructuralDescent.Scheduled.finishSourceWith_occurrences
    RecursiveCollectionHandoff.canonicalCursorCost RecursiveCollectionHandoff.canonicalCursorLaws
    RecursiveCollectionHandoff.canonical_answer_representation canonical_source_certificate
    bound type source index trace captured completed history target

#print axioms canonical_history_decreases
#print axioms canonical_source_certificate
#print axioms canonical_source_depth_bound
#print axioms canonical_complete_receipts

#print axioms lowered_parallel_source
#print axioms profile_rule_premises
#print axioms profile_component_source
#print axioms profile_lift_history
#print axioms canonical_child_history_profile
end Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls.ActualSum
