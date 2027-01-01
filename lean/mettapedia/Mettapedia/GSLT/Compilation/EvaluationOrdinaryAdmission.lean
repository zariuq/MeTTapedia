module

public import Mettapedia.GSLT.Compilation.EvaluationReadPolicies
public import Mettapedia.GSLT.Compilation.EvaluationPreparationCoverage
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
import all Mettapedia.GSLT.Compilation.EvaluationSourceContractions

/-! # Uniform compiler admission for first-order evaluator schemata

Ordinary constructor/metavariable trees have no rests, scope lowering,
quantified calls or converse choices. At a single control-state sort, their
typing can therefore be given by declarative rule typings and a finite
variable context with each declared variable supplied by the redex.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Match (captureDepth captureDepthList)
open Substitution (noExplicitSubst allNoExplicitSubst)
open ReferenceStep (extraNotDeeper extraNotDeeperList ruleAligned leftByCapture_of_binderFree readsByCapture)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.EquationSortInference (checkScopedHasType_complete rootSorts rootSorts_complete)
open Uniform.WellFormedCheck
open Uniform.TypesRedexesCheck
open Uniform.CompiledGSLT
open Uniform.TypedEquations (binderTypes grammarBinderTypes)
open Administration (rawRows operationalRow)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (BaseParams)
open private control_head from Mettapedia.GSLT.Compilation.EvaluationSourceContractions

private theorem list_syntax (lhs : Pattern) (ps : List Pattern) (all : ∀ p ∈ ps,
    noExplicitSubst p = true ∧ restNames p = [] ∧ extraNotDeeper lhs [] 0 p = true) :
    allNoExplicitSubst ps = true ∧ restNamesList ps = [] ∧ extraNotDeeperList lhs [] 0 ps = true := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := all p List.mem_cons_self
    obtain ⟨d,e,f⟩ := ih (fun q mem => all q (List.mem_cons_of_mem _ mem))
    simp [allNoExplicitSubst,restNamesList,extraNotDeeperList,a,b,c,d,e,f]

private theorem ordinary_syntax (lhs : Pattern) {p : Pattern} (fo : FirstOrder p) :
    noExplicitSubst p = true ∧ restNames p = [] ∧ extraNotDeeper lhs [] 0 p = true := by
  induction fo with
  | metavariable x => cases h : captureDepth x 0 lhs <;> simp [noExplicitSubst,restNames,extraNotDeeper,h,captureDepthList]
  | constructor h xs _ ih => exact list_syntax lhs xs ih

private theorem no_collectors (l : LanguageDef.Source) (base : BaseGrammar l) (t : String) :
    collectionChoiceCheck l.terms = true ∧ checkBindersClosed l (.base t) = true := by
  have coll (g : GrammarRule) (mem : g ∈ l.terms) (n k ty) :
      g.bareParams ≠ [.simple n (.collection k ty)] := by
    intro eq
    unfold GrammarRule.bareParams at eq
    split at eq
    · obtain ⟨_,_,wrong⟩ := base g mem _ (eq ▸ List.mem_cons_self)
      cases wrong
    · contradiction
  constructor
  · apply List.all_eq_true.mpr
    intro g mem
    apply List.all_eq_true.mpr
    intro h _
    split
    · rename_i eq _
      exact (coll g mem _ _ _ eq).elim
    · rfl
  · have no : grammarBinderTypes l = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro g inside
      apply List.flatMap_eq_nil_iff.mpr
      intro p mem
      obtain ⟨n,t,rfl⟩ := base g inside p mem
      rfl
    simp [checkBindersClosed,no,binderTypes]

private theorem only_sort {l : LanguageDef.Source} (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (type : TypeExpr) : stepSorts l type = [type] := by
  have no (ss : List TypeExpr) : reachedSorts l ss = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro r mem
    split <;> simp [ruleStepSorts,quiet r mem]
  simp [stepSorts,closeSorts,addSorts,equationStepSorts,empty,no]

/-- The only variable-context obligations left for a premise-free first-order
rule, besides its declarative typing. -/
structure BoundContext (r : RewriteRule) : Prop where
  distinct : ((instanceContext r).map Prod.fst).Nodup
  supplied : ∀ e ∈ instanceContext r, e.1 ∈ r.left.freeFvarNames

private theorem checked_at {l : LanguageDef.Source} {r : RewriteRule} {t : TypeExpr}
    (ctx : BoundContext r) (quiet : r.premises = []) (left : FirstOrder r.left) (right : FirstOrder r.right)
    (typed : RuleTyping l r (ruleScope l r t) t) (sigs : List LogicRelationDecl) :
    checkMatchSorted sigs l r (ruleScope l r t) t = true := by
  have a := ordinary_syntax r.left left
  have b := ordinary_syntax r.left right
  have binds : Uniform.EquationSorts.bindsDeclared r = true := by
    apply List.all_eq_true.mpr
    intro e mem
    simpa [quiet] using ctx.supplied e mem
  simp [checkMatchSorted,checkRuleTyping,checkScopedHasType_complete typed.left a.1,checkScopedHasType_complete typed.right b.1,
    typed.canonical,ctx.distinct,quiet,b.2.1,binds,flowsFrom]

private theorem aligned {r : RewriteRule} (quiet : r.premises = []) (decl : r.bindings = none)
    (left : FirstOrder r.left) (right : FirstOrder r.right) :
    ruleAligned r = true ∧ checkRuleCompilable r = true := by
  have plain := leftByCapture_of_binderFree decl left.binderFree
  have syntax' := (ordinary_syntax r.left right).2.2
  simp [ruleAligned,ReferenceStep.extraSites,quiet,readsByCapture,decl,plain,syntax',checkRuleCompilable,
    ReferenceStep.keepsCaptures_of_premiseFree quiet left.binderFree,
    Uniform.StepPremises.captureCompatible,Uniform.DirectLeftMatching.admits,Uniform.Totality.freshFlows]

private theorem state_candidate {l : LanguageDef.Source} {r : RewriteRule} {t : TypeExpr} (headed : ∃ h args, r.left = .apply h args)
    (typed : RuleTyping l r (ruleScope l r t) t) : t ∈ ruleSorts l r := by
  obtain ⟨h,args,head⟩ := headed
  have identified : rootSorts l (instanceContext r) r.left =
      some ((rootSorts l (instanceContext r) r.left).getD []) := by rw [head]; rfl
  unfold ruleSorts; apply List.mem_eraseDups.mpr; apply List.mem_append_left
  exact rootSorts_complete (captureContext_sound (scope := ruleScope l r t)) r.left typed.left identified

/-- All ordinary compiler checks follow for a single-sort transition system
over an arbitrarily many-sorted ordinary grammar. Variables in a rule carry
the sorts supplied in its declared context; all redex and result schemata
have the control-state sort. -/
theorem uniform_of_typed {l : LanguageDef.Source} {t : String} (base : BaseGrammar l) (empty : l.equations = [])
    (valid : l.validate = [])
    (rows : ∀ r ∈ l.rewrites, (∃ h args, r.left = .apply h args) ∧ r.bindings = none ∧ r.premises = [] ∧
      FirstOrder r.left ∧ FirstOrder r.right ∧ BoundContext r ∧ RuleTyping l r (ruleScope l r (.base t)) (.base t))
    (supply : List String) : checks [] l (.base t) supply = true := by
  have wf : l.rewrites.all (checkRuleWellFormed [] l) = true := by
    apply List.all_eq_true.mpr
    intro r mem; obtain ⟨head,_,q,a,b,ctx,typed⟩ := rows r mem
    exact List.any_eq_true.mpr ⟨_,state_candidate head typed,checked_at ctx q a b typed []⟩
  have comp : l.rewrites.all checkRuleCompilable = true := List.all_eq_true.mpr (fun r mem => by
    obtain ⟨_,d,q,a,b,_,_⟩ := rows r mem; exact (aligned q d a b).2)
  have aligns : l.rewrites.all ruleAligned = true := List.all_eq_true.mpr (fun r mem => by
    obtain ⟨_,d,q,a,b,_,_⟩ := rows r mem; exact (aligned q d a b).1)
  have sorts := only_sort empty (fun r mem => (rows r mem).2.2.1) (.base t)
  have redexes : checkTypesRedexesOn [] l [.base t] = true := by
    apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨_,_,q,a,b,ctx,typed⟩ := rows r mem
    simp [checkRuleRedexesAt,q,checked_at ctx q a b typed []]
  have grammar := no_collectors l base t
  simp [checks,presentationChecks,sortChecks,checkWellFormed,checkCompilable,valid,empty,wf,comp,aligns,sorts,redexes,
    grammar.1,grammar.2,checkSuppliesChoices,relationArgTypes?]

#print axioms uniform_of_typed
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
