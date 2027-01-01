module

public import Mettapedia.GSLT.Compilation.EvaluationSymbolicReading
import all Mettapedia.GSLT.Compilation.EvaluationReaderInventory
import all Mettapedia.GSLT.LanguageDef.LogicExtension

/-! # Constructing the ordinary public reader from individual rule contexts -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.ModuleSource
open LanguageDef.SchemaSortInference
open LanguageDef.LanguageSortInference
open Administration (rawRows)
open Mettapedia.GSLT.LanguageDef.LogicExtension.LogicProgram (premiseRelationsAdmitted)
open private canonical_context from Mettapedia.GSLT.Compilation.EvaluationReaderInventory

def typeRows (l : LanguageDef.Source) (context : RewriteRule → List (String × TypeExpr)) : LanguageDef.Source :=
  {l with «rewrites» := l.rewrites.map (fun r => {r with typeContext := context r})}

private theorem mapM_agrees {α β ε : Type} (f : α → Except ε β) (g : α → β) (xs : List α)
    (agrees : ∀ a ∈ xs, f a = .ok (g a)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [agrees x List.mem_cons_self,ih (fun a mem => agrees a (List.mem_cons_of_mem _ mem)),bind,Except.bind,pure,Except.pure]

private theorem no_queries (l : LanguageDef.Source) (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    inferLanguageSignatures l [] = .ok [] := by
  have none : ((languageSchemas l).flatMap (fun entry => entry.1.premises)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e mem
    simp only [languageSchemas,empty,List.map_nil,List.nil_append,List.mem_map] at mem
    obtain ⟨r,ins,rfl⟩ := mem; exact quiet r ins
  simp [inferLanguageSignatures,inferSignatures,argumentCount,none,learn,learnedSignatures,queriedRelations,Except.map,pure,Except.pure]

theorem infer_row_program (l : LanguageDef.Source) (base : BaseGrammar l) (empty : l.equations = []) (fo : FirstOrderRows l)
    (decl : ∀ r ∈ l.rewrites, r.bindings = none) (context : RewriteRule → List (String × TypeExpr))
    (localContexts : ∀ r ∈ l.rewrites, inferRuleTypeContext l [] r = .ok (context r)) :
    CheckedViews.inferOutput l = some (typeRows l context,[]) := by
  let out := typeRows l context
  have eqs : inferEquationSorts l [] = .ok l := by
    have restore : { l with «equations» := [] } = l := by rw [←empty]
    simp only [inferEquationSorts,empty,List.mapM_nil,bind,Except.bind,pure,Except.pure,restore]
  have rs : inferRuleSorts l [] = .ok out := by
    have all := mapM_agrees (inferRuleSort l []) (fun r => {r with typeContext := context r}) l.rewrites
      (fun r mem => by simp [inferRuleSort,localContexts r mem])
    simp [inferRuleSorts,all,out,typeRows,bind,Except.bind,pure,Except.pure]
  have oq : ∀ r ∈ out.rewrites, r.premises = [] := by
    intro r mem; obtain ⟨old,ins,rfl⟩ := List.mem_map.mp mem; exact (fo old ins).1
  have valid : LanguageDef.LogicExtension.LogicProgram.AdmissibleFor [] out = true := by
    have scan : out.rewrites.all (fun r => premiseRelationsAdmitted [] r.premises) = true :=
      List.all_eq_true.mpr (fun r mem => by simp [oq r mem,premiseRelationsAdmitted])
    have no : out.equations = [] := empty
    simp [LanguageDef.LogicExtension.LogicProgram.AdmissibleFor,no,scan,LanguageDef.LogicExtension.LogicProgram.relationKeys,
      LanguageDef.LogicExtension.LogicProgram.relationDeclarations,LanguageDef.LogicExtension.LogicProgram.clauses]
  have sort : ∃ total : LanguageDef.LogicExtension.layer.Total, inferSorts l = .ok total ∧ total.1 = out ∧
        total.2.1.relationDeclarations = [] := by
    refine ⟨⟨out,⟨[],valid⟩⟩,?_,rfl,rfl⟩
    simp [inferSorts,no_queries l empty (fun r mem => (fo r mem).1),eqs,rs,valid]
  have each (r : RewriteRule) (mem : r ∈ out.rewrites) :
      CheckedBindingRead.rewrite [] (CoreReduction.canonicalGrammar out) r = .ok r := by
    obtain ⟨old,ins,rfl⟩ := List.mem_map.mp mem
    have known := canonical_context (ctx := context old) (List.all_eq_true.mp (specified_of_first_order base fo) old ins)
    have bd := decl old ins
    have restore : {old with typeContext := context old, bindings := none} = {old with typeContext := context old} := by rw [←bd]
    simp [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,known,CheckedBindingRead.valid,bd,restore,bind,Except.bind,pure,Except.pure]
  have all := mapM_agrees _ id out.rewrites each
  have install : CheckedBindingRead.install [] out = .ok out := by
    have no : out.equations = [] := empty
    have restore : {out with «equations» := []} = out := by rw [←no]
    simp [CheckedBindingRead.install,all,no,restore,bind,Except.bind,pure,Except.pure]
  obtain ⟨total,inf,lang,rels⟩ := sort
  simp [CheckedViews.inferOutput,inf,lang,rels,install,Except.toOption,out]

private theorem reads_of_views {source : LanguageDef.ModuleSource.Module} {language : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (views : CheckedViews.views [] source = some (language,sigs)) :
    ∃ e, ModuleProgram.read [] source = .ok e ∧ e.language = language ∧ e.signatures = sigs := by
  unfold CheckedViews.views elaborateWithLogic withEntry at views
  unfold ModuleProgram.read withEntry
  cases h : source.entry with
  | none => simp [h,Except.toOption] at views
  | some select =>
    obtain ⟨p,args⟩ := select
    cases a : applyTheory [] source p args with
    | error err => simp [h,a,Except.toOption,bind,Except.bind] at views
    | ok pair =>
      obtain ⟨key,v⟩ := pair
      cases el : elaborateValue key v with
      | error err => simp [h,a,el,Except.toOption,bind,Except.bind] at views
      | ok total =>
        simp only [h,a,el,bind,Except.bind,Except.toOption,Option.map_some,Option.some.injEq,Prod.mk.injEq] at views
        exact ⟨⟨total,v.operations,v.lexical.map LexicalEntry.row⟩,by simp [a,el,bind,Except.bind,pure,Except.pure],views⟩

/-- Each row's independently supplied variable context is checked in the
symbolic grammar. Successful individual readings construct the ordinary
public entry with its exact inferred rows. -/
theorem public_read_of_contexts {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {c : Code} (em : emit m = .ok c) (context : RewriteRule → List (String × TypeExpr))
    (localContexts : ∀ r ∈ rows m.language m.spec false, inferRuleTypeContext (rowPresentation m.language m.spec) [] r = .ok (context r)) :
    ∃ entry, ModuleProgram.read [] c.module_ = .ok entry ∧ entry.language = typeRows (rowPresentation m.language m.spec) context ∧
      entry.signatures = [] := by
  apply reads_of_views
  have direct : ContextualApplications.language (rowPresentation m.language m.spec) =
      .ok (rowPresentation m.language m.spec) := by
    have quiet : ∀ r ∈ rows m.language m.spec false, r.premises = [] := by
      rw [← emitted_rows em]
      exact fun r mem => (rows_first_order em fo r mem).1
    exact ContextualApplications.quiet rfl quiet (fun r mem =>
      (ordinary.scopes.instructions m.spec r mem).fixed (quiet r mem))
  rw [CheckedViews.stages,symbolic_rows ordinary fo em,Except.toOption,Option.bind_some,CheckedViews.ordinary direct]
  apply infer_row_program (rowPresentation m.language m.spec) (emitted_base_params _ _ ordinary) rfl
  · intro r mem; exact rows_first_order em fo r ((emitted_rows em).symm ▸ mem)
  · intro r mem; exact rows_undeclared em ordinary r ((emitted_rows em).symm ▸ mem)
  · exact localContexts

#print axioms public_read_of_contexts
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
