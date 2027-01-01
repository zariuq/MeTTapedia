module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadTable
public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory

/-! # A qualified contraction at its actual public reader entry

The arity and representation passes return the language in which this
individual rule is subsequently sorted. The public sort inference and
binding installer each return that rule, including its completed declaration.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding
open Control.AuthoredEvaluation (Spec Machine)
open SourceInventory
open LanguageDef.ModuleSource
open DeclarationKeys (allTypes allTerms)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open private flattened extended from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader

private theorem read_static_fields {l : LanguageDef.Source} {s : Spec} {c : Code} {repr : LanguageDef.Source}
    (valid : l.validate = []) (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (em : emitFor l s false = .ok c) (read : withEntry [] c.module_ CheckedViews.rows = .ok repr) :
    repr.name = (rowPresentation l s).name ∧ repr.types = (rowPresentation l s).types := by
  let name := (layout l).stem ++ "Evaluator"
  let key := name ++ "." ++ "Evaluation"
  let v := StaticInterface.Blocks.tag key (BlockProvenance.stored (allTypes l) (allTerms l s) (rows l s false))
  have prog := emitted_program em empty
  have names := BlockProvenance.uniqueHeaders_of_names (DeclarationKeys.distinct_type_headers l valid)
    (DeclarationKeys.distinct_term_headers l s valid) (DeclarationKeys.distinct_rewrite_headers l s valid)
  have app := BlockProvenance.application name "Evaluation" (allTypes l) (allTerms l s) (rows l s false) names
  have raw := inserted em valid empty quiet
  unfold withEntry at raw read
  rw [prog] at raw read
  change (do let p ← applyTheory [] _ ["Evaluation"] []; pure (flattenRaw p.1 p.2)) = _ at raw
  change (do let p ← applyTheory [] _ ["Evaluation"] []; CheckedViews.rows p.1 p.2) = _ at read
  rw [app,emitted_rows em] at raw
  rw [app] at read
  have written : flattenRaw key v = writtenPresentation l s := Except.ok.inj raw
  change CheckedViews.rows key v = .ok repr at read
  unfold CheckedViews.rows at read
  split at read
  · contradiction
  · obtain rfl := Except.ok.inj read
    have q : ∀ r ∈ (writtenPresentation l s).rewrites, r.premises = [] := by
      intro r mem
      change r ∈ rows l s false at mem
      simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at mem
      rcases mem with (control | halt) | wrap
      · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control
        exact (ordinary_controls _ _ _ _ ins).2.1
      · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; rfl
      · obtain ⟨⟨r,i⟩,at_,ins⟩ := List.mem_flatMap.mp wrap
        obtain ⟨ty,_,rfl⟩ := List.mem_map.mp ins
        exact quiet r (List.fst_mem_of_mem_zipIdx at_)
    have flat : flatten key v = rowPresentation l s := flattened rfl rfl rfl written (extended s params) q rfl
    change (flatten key v).name = _ ∧ (flatten key v).types = _
    rw [flat]
    exact ⟨rfl,rfl⟩

/-- This particular indexed declaration passes all three actual stages,
with no hypothesis about an emitted rule or target module. -/
theorem qualified_emitted_contraction (m : Machine) (quiet : ∀ r ∈ m.language.rewrites, r.premises = [])
    (arity : BinderArity.first? m.language = none)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    (regular : ∀ g ∈ m.language.terms, g.label ≠ Pattern.evalHead) (base : BaseSlots m) (located : LocatedRoots m)
    {r : RewriteRule} {d : RuleBindingSpec} {idx : Nat} (atRule : m.language.rewrites[idx]? = some r)
    (declares : r.bindings = some d) (admitted : admittedFor r d = true)
    (types : dependencySortsDeclared m.language d = true) (canonical : r.eraseBinderMetadata = r)
    (left : LocatedSyntax m.language r.left) (right : LocatedSyntax m.language r.right)
    (leftForm : RepresentedGuest m.language r.left) (rightForm : RepresentedGuest m.language r.right)
    (root : String) (decl : root ∈ m.language.typeNames)
    (atSort : .base root ∈ Uniform.WellFormedCheck.ruleSorts m.language r) (vars : SuppliedSorts m.language r root) :
    let n := layout m.language
    let w := contractionRule n r idx root (n.wrapperName r)
    ∃ c repr, emit m = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧ w ∈ repr.rewrites ∧
      inferRuleSort repr [] w = .ok w ∧ CheckedBindingRead.rewrite [] (canonicalGrammar repr) w = .ok w := by
  let l := m.language
  let sig := rowPresentation l m.spec
  let n := layout l
  let w := contractionRule n r idx root (n.wrapperName r)
  have valid := m.admitted.valid
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  obtain ⟨c,repr,em,stage,terms,eqs,inv⟩ := binding_representation valid empty quiet arity params base located
  have orig := List.mem_of_getElem? atRule
  have q := quiet r orig
  have norm := represent_contraction m.spec valid params regular r q left right leftForm rightForm idx root decl
  have mem : w ∈ Administration.rawRows c := Administration.emitted_contraction em atRule atSort
  have fields := read_static_fields valid empty quiet params em stage
  have same : repr = withRows sig repr.equations repr.rewrites := by
    obtain ⟨name,types⟩ := fields
    cases repr
    simp only [withRows,LanguageDef.Source.mk.injEq] at *
    exact ⟨name,types,terms,trivial,trivial⟩
  have sortPass := infer_contraction l m.spec valid r q left right idx root decl vars
  change inferRuleSort sig [] w = .ok w at sortPass
  refine ⟨c,repr,em,stage,inv ▸ List.mem_map.mpr ⟨w,mem,norm⟩,?_,?_⟩
  · conv_lhs => rw [same]
    simpa only [inferRuleSort,inferRuleTypeContext_withRows] using sortPass
  · apply install_contraction m.spec r declares admitted types canonical
    change repr.types.map TypeDecl.name = sig.types.map TypeDecl.name
    rw [fields.2]

#print axioms qualified_emitted_contraction
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
