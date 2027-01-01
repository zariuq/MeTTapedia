module

public import Mettapedia.GSLT.Compilation.EvaluationReadPolicies
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
import all Mettapedia.GSLT.Compilation.EvaluationReadSignature

/-! # The evaluator's represented source before inference

This presents the actual generated signature and ordered rule schemata as a
function of the guest and its demand order. The ordinary module reader enters
this exact five-field presentation, including its implicit sort policy.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.ModuleSource
open DeclarationKeys (allTypes allTerms)
open Administration (rawRows)
open private canonical from Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
open private raw_signature from Mettapedia.GSLT.Compilation.EvaluationReadSignature

def writtenPresentation (l : LanguageDef.Source) (s : Spec) : LanguageDef.Source :=
  ⟨(layout l).stem ++ "Evaluator" ++ "." ++ "Evaluation",allTypes l,allTerms l s,[],rows l s false⟩

def rowPresentation (l : LanguageDef.Source) (s : Spec) :=
  let written := writtenPresentation l s
  {written with «types» := written.types ++ implicitSorts written}

private theorem groups_nil {p : Pattern} (ordinary : FirstOrder p) : BinderArity.groups p = [] := by
  induction ordinary with
  | metavariable x => rfl
  | constructor h xs _ ih =>
    rw [BinderArity.groups,BinderArity.groupsList_eq_flatMap]; exact List.flatMap_eq_nil_iff.mpr ih

private theorem correct_arity {l : LanguageDef.Source} (empty : l.equations = []) (ordinary : FirstOrderRows l) :
    BinderArity.first? l = none := by
  apply (BinderArity.first_none_iff l).mpr
  intro row mem p inside g group
  simp only [BinderArity.rows,empty,List.map_nil,List.append_nil,List.mem_map] at mem
  obtain ⟨r,rIn,rfl⟩ := mem
  obtain ⟨prem,a,b⟩ := ordinary r rIn
  simp [prem] at inside
  rcases inside with rfl | rfl
  · rw [groups_nil a] at group; cases group
  · rw [groups_nil b] at group; cases group

private theorem core_eq {a b : LanguageDef.Source} (hn : a.name = b.name) (hd : a.types = b.types)
    (hg : a.terms = b.terms) (he : a.equations = b.equations) (hr : a.rewrites = b.rewrites) : a = b := by
  cases a; cases b; simp_all

private theorem closed_repr {key : String} {v : Value} (lex : v.lexical = []) (bin : v.binaryCollections = [])
    (bare : v.declaredBare = []) {written : LanguageDef.Source} (raw : flattenRaw key v = written)
    (base : BaseGrammar written) (empty : written.equations = []) (fo : FirstOrderRows written) :
    represent key v = {written with «types» := written.types ++ implicitSorts written} := by
  have b : BaseGrammar (flattenRaw key v) := raw ▸ base
  have shape := raw_signature key v lex bin bare b (raw ▸ empty)
  have f := flatten_raw_grammar key v lex bin bare b
  rw [raw] at f
  have eq := flatten_first_order key v b (raw ▸ fo)
  have repr := represented_eq_flatten key v eq.1 (fun r mem => fo r (raw ▸ (eq.2 ▸ mem)))
  apply core_eq
  · unfold represent normalizeSyntax; rw [canonical eq.1]; change (flatten key v).name = _; rw [f]; rfl
  · unfold represent normalizeSyntax; rw [canonical eq.1]; change (flatten key v).types = _; rw [f]; rfl
  · change _ = written.terms; exact shape.1.trans (congrArg LanguageDef.Source.terms raw)
  · exact shape.2.trans empty.symm
  · change _ = written.rewrites; exact repr.trans (eq.2.trans (congrArg LanguageDef.Source.rewrites raw))

/-- The actual public arity and representation stage is obtained without
any target-side check, value, or module interpretation hypothesis. -/
theorem symbolic_rows {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {c : Code} (em : emit m = .ok c) :
    withEntry [] c.module_ CheckedViews.rows = .ok (rowPresentation m.language m.spec) := by
  let l := m.language
  let s := m.spec
  have eqs := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have prog := emitted_program em eqs
  have names := BlockProvenance.uniqueHeaders_of_names (DeclarationKeys.distinct_type_headers l m.admitted.valid)
    (DeclarationKeys.distinct_term_headers l s m.admitted.valid) (DeclarationKeys.distinct_rewrite_headers l s m.admitted.valid)
  let name := (layout l).stem ++ "Evaluator"
  let key := name ++ "." ++ "Evaluation"
  let body := BlockProvenance.stored (allTypes l) (allTerms l s) (rows l s false)
  let v := StaticInterface.Blocks.tag key body
  have app := BlockProvenance.application name "Evaluation" (allTypes l) (allTerms l s) (rows l s false) names
  have raw := inserted em m.admitted.valid eqs (fun r inside => (ordinary.direct r inside).1)
  unfold withEntry at raw ⊢
  rw [prog] at raw ⊢
  change (do let p ← applyTheory [] _ ["Evaluation"] []; pure (flattenRaw p.1 p.2)) = _ at raw
  change (do let p ← applyTheory [] _ ["Evaluation"] []; CheckedViews.rows p.1 p.2) = _
  rw [app] at raw ⊢
  rw [emitted_rows em] at raw
  have written : flattenRaw key v = writtenPresentation l s := Except.ok.inj raw
  have input : FirstOrderRows (writtenPresentation l s) := by
    intro r inside
    exact rows_first_order em fo r ((emitted_rows em).symm ▸ inside)
  have repr := closed_repr (v := v) (key := key) rfl rfl rfl written (emitted_base_params l s ordinary) rfl input
  have arity := correct_arity (l := flattenRaw key v) (written ▸ rfl) (written ▸ input)
  change CheckedViews.rows key v = _
  simp [CheckedViews.rows,arity,repr,rowPresentation,l,s]

#print axioms symbolic_rows
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
