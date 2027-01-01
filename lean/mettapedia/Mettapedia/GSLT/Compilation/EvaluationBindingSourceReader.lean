module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering
import all Mettapedia.GSLT.Compilation.EvaluationSymbolicReading
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection

/-! # The applied evaluator source at the public representation stage

For grammars of base operands and fixed single-name abstraction parameters,
the complete represented row list can be obtained from the guest. The
schema transformations still act on bound variables and declared rules.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open SourceInventory
open DeclarationKeys (allTypes allTerms)
open private declareAlgebras_nil from Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open private groups_nil from Mettapedia.GSLT.Compilation.EvaluationSymbolicReading
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

def BindingParameter : TermParam → Prop
  | .simple _ (.base _) | .abstractionNamed .. => True
  | _ => False

private theorem extended {l : LanguageDef.Source} (s : Spec)
    (source : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) :
    ∀ g ∈ allTerms l s, ∀ p ∈ g.params, BindingParameter p := by
  intro g member
  rcases List.mem_append.mp member with earlier | frame
  · rcases List.mem_append.mp earlier with old | fixed
    · exact source g old
    · obtain ⟨ty,_,one⟩ := List.mem_flatMap.mp fixed
      simp only [sortCtors,List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl | rfl | rfl | rfl | rfl <;> simp [constructorRow,baseParam,BindingParameter]
  · obtain ⟨o,og,added⟩ := List.mem_flatMap.mp frame
    obtain ⟨⟨slot,i⟩,_,rfl⟩ := List.mem_map.mp added
    intro p field
    rcases List.mem_append.mp field with original | last
    · exact source o og p (List.mem_of_mem_eraseIdx original)
    · obtain rfl := List.mem_singleton.mp last
      trivial

private theorem canonical {l : LanguageDef.Source} (source : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) :
    canonicalGrammar l = l := by
  have same : l.terms.map canonicalGrammarRule = l.terms := by
    apply List.map_eq_self_iff.mpr
    intro g mem
    have ps : g.params.map canonicalParam = g.params.map (fun p => (p,[])) := by
      apply List.map_congr_left
      intro p inside
      have h := source g mem p inside
      cases p <;> first | rfl | contradiction
    have none : ((g.params.map canonicalParam).flatMap (·.2)) = [] := by
      rw [ps]
      apply List.flatMap_eq_nil_iff.mpr
      intro entry present
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
      rfl
    rw [canonicalGrammarRule_eq,none,pruneItems_nil,ps]
    simp [Function.comp_def]
  simp [canonicalGrammar,same]

private theorem no_collect {g : GrammarRule} (source : ∀ p ∈ g.params, BindingParameter p) :
    collectionParameterKind g = none := by
  cases h : g.params with
  | nil => simp [collectionParameterKind,h]
  | cons p ps =>
    have ok := source p (h ▸ List.mem_cons_self)
    cases ps with
    | cons => simp [collectionParameterKind,h]
    | nil =>
      cases p with
      | simple name ty => cases ty <;> first | contradiction | simp [collectionParameterKind,h]
      | abstractionNamed | multiAbstractionNamed => simp [collectionParameterKind,h]

mutual
  private theorem unwrap_empty : ∀ p : Pattern, unwrap [] p = p
    | .bvar _ | .fvar _ => rfl
    | .apply h ps => congrArg (Pattern.apply h) (unwrap_list_empty ps)
    | .lambda b p => congrArg (Pattern.lambda b) (unwrap_empty p)
    | .multiLambda n ns p => congrArg (Pattern.multiLambda n ns) (unwrap_empty p)
    | .subst p t => congrArg₂ Pattern.subst (unwrap_empty p) (unwrap_empty t)
    | .collection k ps r => congrArg (fun xs => Pattern.collection k xs r) (unwrap_list_empty ps)
  private theorem unwrap_list_empty : ∀ ps : List Pattern, unwrapList [] ps = ps
    | [] => rfl
    | p::ps => congrArg₂ List.cons (unwrap_empty p) (unwrap_list_empty ps)
end

private theorem flattened {key : String} {v : Value} (lex : v.lexical = []) (bin : v.binaryCollections = [])
    (bare : v.declaredBare = []) {l : LanguageDef.Source} (raw : flattenRaw key v = l)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (quiet : ∀ r ∈ l.rewrites, r.premises = []) (empty : l.equations = []) :
    flatten key v = {l with «types» := l.types ++ implicitSorts l} := by
  have kept : retainSharedCollectionLabels l [] = l := by
    have eq : (retainSharedCollectionLabels l []).terms = l.terms := List.map_eq_self_iff.mpr
      (fun g mem => by simp [no_collect (params g mem)])
    unfold retainSharedCollectionLabels
    rw [show (l.terms.map _) = l.terms from eq]
  have noBare : keepDeclaredBare [] l = l := by simp [keepDeclaredBare]
  have noLabels : bareLabels l = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro g member
    have no := no_collect (params g member)
    cases mode : g.collectionRepresentation with
    | wrapped => simp [GrammarRule.bareParams,mode]
    | bare =>
      simp only [GrammarRule.bareParams,mode]
      unfold collectionParameterKind at no
      split <;> simp_all
  have unwrapL : unwrapLanguage l = l := by
    have rs : l.rewrites.map (unwrapRule []) = l.rewrites := List.map_eq_self_iff.mpr (by
      intro r mem
      have restore : {r with premises := []} = r := by rw [←quiet r mem]
      simpa only [unwrapRule,quiet r mem,List.map_nil,unwrap_empty] using restore)
    have es : l.equations.map (unwrapEquation []) = l.equations := by rw [empty]; rfl
    simp [unwrapLanguage,noLabels,rs,es]
  have binaries : binaryCollectionLabels v = [] := by simp [binaryCollectionLabels,bin]
  simp [flatten,presented,binaries,presentationGrammar,lex,raw,kept,bare,noBare,declareAlgebras_nil]
  exact congrArg (fun q => {q with «types» := l.types ++ implicitSorts l}) unwrapL

private theorem source_groups {l : LanguageDef.Source} (s : Spec)
    (guest : BinderArity.first? l = none) (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    BinderArity.first? (writtenPresentation l s) = none := by
  apply (BinderArity.first_none_iff _).mpr
  intro row inRows p inside use group
  change row ∈ (rows l s false).map _ ++ [].map _ at inRows
  simp only [List.map_nil,List.append_nil,List.mem_map] at inRows
  obtain ⟨r,rule,rfl⟩ := inRows
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at rule
  rcases rule with (control | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control
    obtain ⟨_,q,a,b⟩ := ordinary_controls _ _ _ _ ins
    simp [q] at inside
    rcases inside with rfl | rfl
    · rw [groups_nil a] at group; cases group
    · rw [groups_nil b] at group; cases group
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt
    simp [haltRule,controlRule] at inside
    rcases inside with rfl | rfl <;> cases group
  · obtain ⟨⟨r,i⟩,atRule,ins⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp ins
    have mem := List.fst_mem_of_mem_zipIdx atRule
    have old := (BinderArity.first_none_iff _).mp guest _ (List.mem_append_left _ (List.mem_map_of_mem (l := l.rewrites) mem))
    simp [contractionRule,wrapRule,quiet r mem] at inside
    rcases inside with rfl | rfl
    · exact old r.left List.mem_cons_self use (by simpa [BinderArity.groups,BinderArity.groupsList] using group)
    · exact old r.right (List.mem_cons_of_mem _ List.mem_cons_self) use (by simpa [BinderArity.groups,BinderArity.groupsList] using group)

/-- The public reader passes its written binder-arity check and produces this
exact ordered inventory, including genuine directional declarations. All
hypotheses refer to the guest or its demand strategy. -/
theorem binding_representation {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (base : BaseSlotsFor l s) (located : LocatedRootsFor l) :
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      repr.terms = (rowPresentation l s).terms ∧ repr.equations = [] ∧
      repr.rewrites = (Administration.rawRows c).map (representRow (rowPresentation l s)) := by
  obtain ⟨c,em⟩ := (emitFor_coverage l s false).mpr ⟨base,located⟩
  let name := (layout l).stem ++ "Evaluator"
  let key := name ++ "." ++ "Evaluation"
  let v := StaticInterface.Blocks.tag key (BlockProvenance.stored (allTypes l) (allTerms l s) (rows l s false))
  have prog := emitted_program em empty
  have names := BlockProvenance.uniqueHeaders_of_names (DeclarationKeys.distinct_type_headers l valid)
    (DeclarationKeys.distinct_term_headers l s valid) (DeclarationKeys.distinct_rewrite_headers l s valid)
  have app := BlockProvenance.application name "Evaluation" (allTypes l) (allTerms l s) (rows l s false) names
  have raw := inserted em valid empty quiet
  unfold withEntry at raw
  rw [prog] at raw
  change (do let p ← applyTheory [] _ ["Evaluation"] []; pure (flattenRaw p.1 p.2)) = _ at raw
  rw [app,emitted_rows em] at raw
  have written : flattenRaw key v = writtenPresentation l s := Except.ok.inj raw
  have q : ∀ r ∈ (writtenPresentation l s).rewrites, r.premises = [] := by
    intro r mem
    change r ∈ rows l s false at mem
    simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at mem
    rcases mem with (control | halt) | wrap
    · obtain ⟨g,_,inside⟩ := List.mem_flatMap.mp control
      exact (ordinary_controls _ _ _ _ inside).2.1
    · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; rfl
    · obtain ⟨⟨r,i⟩,ri,ps⟩ := List.mem_flatMap.mp wrap
      obtain ⟨ty,_,rfl⟩ := List.mem_map.mp ps
      exact quiet r (List.fst_mem_of_mem_zipIdx ri)
  have flat : flatten key v = rowPresentation l s := flattened rfl rfl rfl written (extended s params) q rfl
  have grammar : canonicalGrammar (rowPresentation l s) = rowPresentation l s := canonical (extended s params)
  refine ⟨c,represent key v,em,?_,?_⟩
  · unfold withEntry
    rw [prog]
    change (do let p ← applyTheory [] _ ["Evaluation"] []; CheckedViews.rows p.1 p.2) = _
    rw [app]
    change CheckedViews.rows key v = _
    simp [CheckedViews.rows,written,source_groups s arity quiet]
  · unfold represent normalizeSyntax
    rw [flat,grammar,emitted_rows em]
    refine ⟨rfl,rfl,?_⟩
    change ((((rows l s false).map _).map _).map _).map _ = _
    simp [List.map_map,Function.comp_def,representRow]
    intro r _
    exact congrFun (CollectionLiteralKinds.rekindRule_congr
      (first := explicitSubstLanguage (bindNamesLanguage (etaLongLanguage (rowPresentation l s))))
      (second := rowPresentation l s) rfl) _

/-- The actual public representation phase contains the generated abstraction
rule and returns every body intact in its original continuation. -/
theorem represented_binder_fires {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} {p : TermParam}
    (valid : l.validate = []) (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (arity : BinderArity.first? l = none) (params : ∀ o ∈ l.terms, ∀ q ∈ o.params, BindingParameter q)
    (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    (inside : g ∈ l.terms) (decl : g.category ∈ l.typeNames) (binder : g.params = [p])
    (depth : slotDepth p = 1) (regular : g.label ≠ Pattern.evalHead) (value : g.label ∈ s.values) :
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      ∃ r ∈ repr.rewrites, ∀ body k candidate, Administration.Fires r
        (.apply ((layout l).eval g.category) [.apply g.label [.lambda none body],k]) candidate ↔
        candidate = .apply ((layout l).ret g.category) [.apply g.label [.lambda none body],k] := by
  obtain ⟨c,repr,em,read,_,_,inv⟩ := binding_representation valid empty quiet arity params base located
  obtain ⟨c',r,em',selected,_,fires⟩ := binding_value_frame valid inside decl binder depth regular value base located
  obtain rfl := Except.ok.inj (em'.symm.trans em)
  have mem := List.mem_filter.mp (selected.symm ▸ (List.mem_singleton_self r))
  exact ⟨_,_,em,read,_,inv ▸ List.mem_map_of_mem mem.1,fires⟩

#print axioms represented_binder_fires
#print axioms binding_representation
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
