module

public import Mettapedia.GSLT.Compilation.EvaluationReadSignature
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The evaluator's equation-free observation and relation environment -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.ModuleSource
open LanguageDef.LanguageSortInference
open DeclarationKeys (allTerms)
open Administration (rawRows operationalRow)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

theorem read_row_shape {m : Machine} (src : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {c : Code} (em : emit m = .ok c) {entry : ModuleProgram.Entry}
    (inventory : entry.language.eraseBinderMetadata.rewrites.map operationalRow = (rawRows c).map operationalRow)
    {r : RewriteRule} (member : r ∈ entry.language.eraseBinderMetadata.rewrites) :
    r.bindings = none ∧ r.premises = [] ∧ GeneralFirstOrderProjection.FirstOrder r.left ∧
      GeneralFirstOrderProjection.FirstOrder r.right := by
  have found := List.mem_map_of_mem (f := operationalRow) member
  rw [inventory] at found
  obtain ⟨old,mem,eq⟩ := List.mem_map.mp found
  have shape := rows_first_order em fo old mem
  have binding := rows_undeclared em src old mem
  exact ⟨(congrArg RewriteRule.bindings eq).symm.trans binding,(congrArg RewriteRule.premises eq).symm.trans shape.1,
    (congrArg RewriteRule.left eq) ▸ shape.2.1,(congrArg RewriteRule.right eq) ▸ shape.2.2⟩

protected theorem no_algebras {m : Machine} {g : GrammarRule} (inside : g ∈ allTerms m.language m.spec) :
    g.algebra?.isSome = false := by
  have none := LanguageDef.EquationSemantics.hasAlgebraDeclarations_eq_false_of_isEquationFree m.admitted.equationFree
  rcases List.mem_append.mp inside with before | frame
  · rcases List.mem_append.mp before with old | fixed
    · simpa using List.any_eq_false.mp none g old
    · obtain ⟨ty,_,one⟩ := List.mem_flatMap.mp fixed
      simp only [sortCtors,List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp frame
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp ins
    rfl

open SourceInventory (no_algebras)

theorem read_equationFree {m : Machine} (src : OrdinarySource m.language) {c : Code} (em : emit m = .ok c)
    {entry : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok entry) :
    entry.language.eraseBinderMetadata.isEquationFree = true := by
  obtain ⟨terms,eqs⟩ := read_signature src em read
  let l := entry.language.eraseBinderMetadata
  have ts : l.terms = allTerms m.language m.spec := terms
  have es : l.equations = [] := by change entry.language.equations.map _ = []; rw [eqs]; rfl
  have collections (kind : CollType) : l.usesCollection kind = false := by
    unfold LanguageDef.Source.usesCollection
    rw [ts]; apply List.any_eq_false.mpr
    intro g mem found
    obtain ⟨p,inside,yes⟩ := List.any_eq_true.mp found
    obtain ⟨a,t,rfl⟩ := emitted_base_params _ _ src g mem p inside
    cases yes
  have alg : l.hasAlgebraDeclarations = false := by
    apply List.any_eq_false.mpr
    intro g mem; simpa using no_algebras (ts ▸ mem)
  change l.isEquationFree = true
  simp [LanguageDef.Source.isEquationFree,es,collections,alg]

open LanguageDef.SchemaSortInference
private theorem quiet_signatures {l : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (eqs : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (done_ : inferLanguageSignatures l [] = .ok sigs) : sigs = [] := by
  have flat : ((languageSchemas l).flatMap (fun entry => entry.1.premises)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e mem
    simp only [languageSchemas,eqs,List.map_nil,List.nil_append,List.mem_map] at mem
    obtain ⟨r,ins,rfl⟩ := mem; exact quiet r ins
  have q : queriedRelations (languageSchemas l) = [] := by simp [queriedRelations,flat]
  unfold inferLanguageSignatures inferSignatures at done_
  split at done_
  · contradiction
  · simpa [learnedSignatures,q,Except.map,pure,Except.pure] using done_.symm

open ContextualApplications

private theorem quiet_collected {r s : RewriteRule} {uses}
    (empty : r.premises = []) (hit : (collect .rewrite r).run [] = .ok (s,uses)) :
    s.premises = [] := by
  simp only [collect,empty,List.zipIdx_nil,List.mapM_nil,pure_bind] at hit
  simp only [StateT.run,bind,StateT.bind,Except.bind] at hit
  repeat' first | contradiction | split at hit
  · cases hit; exact empty
  · simp only [StateT.bind,bind,Except.bind] at hit
    split at hit
    · contradiction
    · cases hit; rfl

private theorem quiet_lowered {r s : RewriteRule} (empty : r.premises = [])
    (hit : lower r = .ok s) : s.premises = [] := by
  have ok := (lower_ok (kind := .rewrite) hit).1
  unfold addressed at ok
  split at ok
  · cases ok; exact empty
  cases h : (collect .rewrite r).run [] with
  | error msg => simp [h,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨mid,uses⟩ := pair
    simp only [h,bind,Except.bind] at ok
    split at ok
    · cases ok; exact empty
    cases checked : readback mid with
    | error msg => simp [checked] at ok
    | ok t =>
      simp only [checked] at ok
      split at ok
      · cases ok; exact quiet_collected empty h
      · contradiction

open CoreReduction CollectionLiteralKinds

private theorem quiet_read {l addressed : LanguageDef.Source}
    (read : ContextualApplications.language l = .ok addressed)
    (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    ∀ r ∈ (interpreted l addressed).rewrites, r.premises = [] := by
  have cleared : ∀ r ∈ addressed.rewrites, r.premises = [] := by
    unfold ContextualApplications.language at read
    split at read
    · contradiction
    cases rs : l.rewrites.mapM lower with
    | error e => simp [rs,bind,Except.bind] at read
    | ok qs =>
      cases es : l.equations.mapM lowerEquation with
      | error e => simp [rs,es,bind,Except.bind] at read
      | ok eqs =>
        simp only [rs,es,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at read
        subst addressed
        intro r mem
        obtain ⟨x,occ,ok⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ rs r mem
        exact quiet_lowered (quiet x occ) ok
  unfold interpreted
  split
  · exact quiet
  intro r mem
  change r ∈ ((((addressed.rewrites.map _).map _).map _).map _).map _ at mem
  simp only [List.mem_map] at mem
  obtain ⟨_,⟨_,⟨_,⟨_,⟨x,present,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := mem
  simp [rekindRule,explicitSubstRule,bindNamesRule,etaLongRule,unwrapRule,cleared x present]


/-- An authored evaluator with no equation premises and no rewrite premises
reads with an empty relation-signature list through the ordinary compiler. -/
theorem read_signatures {m : Machine} (src : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {c : Code} (em : emit m = .ok c) {entry : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok entry) :
    entry.signatures = [] := by
  obtain ⟨path,args,key,v,addressed,input,at_,made,_,apps,infer_,attached,logic⟩ := ModuleProgram.binding_evidence read
  obtain ⟨sigs,ls,sigRead,eqSorted,ruleSorted,sigEq⟩ := inferSorts_spec infer_
  have outputNil := (read_signature src em read).2
  have inNil : input.1.equations = [] := by
    have lent := attached.equations.length_eq
    simpa [outputNil] using lent
  have middleNil : ls.equations = [] :=
    (congrArg LanguageDef.Source.equations (inferRuleSorts_spec ruleSorted).1).symm.trans inNil
  have priorNil : (interpreted (represent key v) addressed).equations = [] := by
    have len := (inferEquationSorts_spec eqSorted).2.length_eq
    simpa [middleNil] using len
  have raw := inserted em m.admitted.valid (LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree)
    (fun r mem => (fo r mem).1)
  unfold withEntry at raw
  simp only [at_,made,bind,Except.bind,Except.ok.injEq] at raw
  have base : BaseGrammar (flattenRaw key v) := by
    intro g member
    rw [raw] at member
    exact emitted_base_params _ _ src g member
  have ordinary : FirstOrderRows (flattenRaw key v) := by rw [raw]; exact rows_first_order em fo
  obtain ⟨base',rows'⟩ := flatten_first_order key v base ordinary
  have ordinary' : FirstOrderRows (flatten key v) := fun r mem => ordinary r (rows' ▸ mem)
  have pres := represented_eq_flatten key v base' ordinary'
  have all := quiet_signatures priorNil (quiet_read apps (fun r mem => (ordinary' r (pres ▸ mem)).1)) sigRead
  change entry.total.2.1.relationDeclarations = []
  rw [logic,sigEq,all]

#print axioms read_signatures
#print axioms read_equationFree
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
