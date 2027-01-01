module

public import Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection

/-! # Static signature and absence of equations after ordinary reading -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Machine)
open LanguageDef.ModuleSource
open DeclarationKeys (allTypes allTerms)
open private canonical from Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (BaseParams)
open private declareAlgebras_nil from Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection

private theorem no_collect {g : GrammarRule} (base : BaseParams g.params) : collectionParameterKind g = none := by
  cases h : g.params with
  | nil => simp [collectionParameterKind,h]
  | cons p ps =>
    obtain ⟨nm,ty,rfl⟩ := base p (h ▸ List.mem_cons_self)
    cases ps <;> simp [collectionParameterKind,h]

theorem flatten_raw_grammar (key : String) (v : Value) (lex : v.lexical = []) (bin : v.binaryCollections = [])
    (bare : v.declaredBare = []) (base : BaseGrammar (flattenRaw key v)) :
    let src := flattenRaw key v
    flatten key v = {unwrapLanguage src with «types» := src.types ++ implicitSorts (unwrapLanguage src)} := by
  let src := flattenRaw key v
  have keep : retainSharedCollectionLabels src [] = src := by
    have ids : (retainSharedCollectionLabels src []).terms = src.terms := by
      apply List.map_eq_self_iff.mpr
      intro g mem
      simp only [no_collect (base g mem)]
    unfold retainSharedCollectionLabels
    rw [show (src.terms.map _) = src.terms from ids]
  have noBare : keepDeclaredBare [] src = src := by simp [keepDeclaredBare]
  have binary : binaryCollectionLabels v = [] := by simp [binaryCollectionLabels,bin]
  have proj : presentationGrammar key v = src := by simp [presentationGrammar,lex,src]
  simp only [flatten,presented,binary,proj,keep,bare,noBare,declareAlgebras_nil]
  rfl

private theorem raw_signature (key : String) (v : Value) (lex : v.lexical = []) (bin : v.binaryCollections = [])
    (bare : v.declaredBare = []) (base : BaseGrammar (flattenRaw key v)) (empty : (flattenRaw key v).equations = []) :
    (represent key v).terms = (flattenRaw key v).terms ∧ (represent key v).equations = [] := by
  let src := flattenRaw key v
  have norm := flatten_raw_grammar key v lex bin bare base
  have same : (flatten key v).terms = src.terms := by rw [norm]; rfl
  have none : (flatten key v).equations = [] := by rw [norm]; change src.equations.map _ = []; rw [empty]; rfl
  have flatBase : BaseGrammar (flatten key v) := fun g mem => base g (same ▸ mem)
  unfold represent normalizeSyntax
  rw [canonical flatBase]
  exact ⟨same,by change ((((flatten key v).equations.map _).map _).map _).map _ = []; rw [none]; rfl⟩

private theorem inferred {l : LanguageDef.Source} {input : LanguageDef.LogicExtension.layer.Total} (empty : l.equations = [])
    (read : inferSorts l = .ok input) : input.1.terms = l.terms ∧ input.1.equations = [] := by
  obtain ⟨sigs,ls,_,eqs,rs,_⟩ := inferSorts_spec read
  have e : inferEquationSorts l sigs = .ok l := by
    have restore : { l with «equations» := [] } = l := by rw [←empty]
    simp only [inferEquationSorts,empty,List.mapM_nil,bind,Except.bind,pure,Except.pure,restore]
  have same := Except.ok.inj (eqs.symm.trans e)
  subst ls
  have shape := (inferRuleSorts_spec rs).1
  have st := congrArg LanguageDef.Source.terms shape
  have se := congrArg LanguageDef.Source.equations shape
  exact ⟨st,se.trans empty⟩

/-- The caller sees the exact generated grammar after sort inference and
binding installation. The compiler's authored equation list stays empty. -/
theorem read_signature {m : Machine} (src : OrdinarySource m.language) {c : Code} (em : emit m = .ok c)
    {entry : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok entry) :
    entry.language.terms = allTerms m.language m.spec ∧ entry.language.equations = [] := by
  let l := m.language
  let s := m.spec
  have eqs := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have prog := emitted_program em eqs
  have names := BlockProvenance.uniqueHeaders_of_names (DeclarationKeys.distinct_type_headers l m.admitted.valid)
    (DeclarationKeys.distinct_term_headers l s m.admitted.valid) (DeclarationKeys.distinct_rewrite_headers l s m.admitted.valid)
  have app := BlockProvenance.application ((layout l).stem ++ "Evaluator") "Evaluation" (allTypes l) (allTerms l s) (rows l s false) names
  obtain ⟨path,args,key,v,addressed,input,at_,made,_,apps,infer_,attached,_⟩ := ModuleProgram.binding_evidence read
  rw [prog] at at_ made
  change some (["Evaluation"],[]) = some (path,args) at at_
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj at_)
  have both := Except.ok.inj (made.symm.trans app)
  have lex : v.lexical = [] := (congrArg (fun p : String × Value => p.2.lexical) both).trans rfl
  have bare : v.declaredBare = [] := (congrArg (fun p : String × Value => p.2.declaredBare) both).trans rfl
  have bin : v.binaryCollections = [] := (congrArg (fun p : String × Value => p.2.binaryCollections) both).trans rfl
  have raw := inserted em m.admitted.valid eqs (fun r mem => (src.direct r mem).1)
  have madeRaw : (flattenRaw key v).terms = allTerms l s ∧ (flattenRaw key v).equations = [] := by
    unfold withEntry at raw
    rw [prog] at raw
    change (do let p ← applyTheory [] _ ["Evaluation"] []; pure (flattenRaw p.1 p.2)) = _ at raw
    rw [made] at raw
    exact ⟨congrArg LanguageDef.Source.terms (Except.ok.inj raw),congrArg LanguageDef.Source.equations (Except.ok.inj raw)⟩
  have base : BaseGrammar (flattenRaw key v) := fun g member => emitted_base_params l s src g (madeRaw.1 ▸ member)
  have shape := raw_signature key v lex bin bare base madeRaw.2
  have interpretedShape :
      (interpreted (represent key v) addressed).terms = (represent key v).terms ∧
      (interpreted (represent key v) addressed).equations = [] := by
    unfold interpreted
    split
    · exact ⟨rfl,shape.2⟩
    have same := ContextualApplications.preserves apps
    have empty : addressed.equations = [] := by
      simpa [shape.2] using same.laws.length_eq.symm
    have basic : BaseGrammar (unwrapLanguage addressed) := by
      intro g mem
      change g ∈ addressed.terms at mem
      rw [same.constructors,shape.1] at mem
      exact base g mem
    unfold normalizeSyntax
    rw [canonical basic]
    refine ⟨same.constructors,?_⟩
    change ((((addressed.equations.map _).map _).map _).map _).map _ = []
    rw [empty]
    rfl
  obtain ⟨terms,none⟩ := inferred interpretedShape.2 infer_
  have eql := attached.equations
  rw [none] at eql
  exact ⟨attached.terms.trans (terms.trans (interpretedShape.1.trans (shape.1.trans madeRaw.1))),by simpa using eql.length_eq.symm⟩

#print axioms read_signature
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
