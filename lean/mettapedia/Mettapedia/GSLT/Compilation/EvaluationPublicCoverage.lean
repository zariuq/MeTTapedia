module

public import Mettapedia.GSLT.Compilation.EvaluationTypedFormation
public import Mettapedia.GSLT.Compilation.EvaluationPublicInventory
import all Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping

/-! # Public preparation for many-sorted ordinary evaluator presentations

Guest admission is sufficient to construct the specified evaluator, read and
type its generated rows through the ordinary source pipeline, and install the
actual Transform program. Constructor arities, the number of sorts and the
length and order of each list of strict positions are unrestricted.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Machine deriveModule)
open LanguageDef.ModuleSource (ApplicationPolicy)
open LanguageDef.RewriteValidationCertificate (constructorLabels)
open Administration (rawRows)
open private same_guest from Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping

protected theorem resolved_variables (labels bound : List String) {p : Pattern} (ordinary : FirstOrder p) :
    ∀ x ∈ (p.resolveNullary labels bound).freeFvarNames, x ∉ bound → x ∉ labels := by
  induction ordinary with
  | metavariable n =>
    intro x h free
    by_cases localName : n ∈ bound
    · simp [Pattern.resolveNullary,localName,Pattern.freeFvarNames] at h
      exact (free (h.symm ▸ localName)).elim
    by_cases inside : n ∈ labels
    · simp [Pattern.resolveNullary,inside,localName,Pattern.freeFvarNames] at h
    · have eq : x = n := by simpa [Pattern.resolveNullary,inside,Pattern.freeFvarNames] using h
      exact eq ▸ inside
  | constructor h xs children ih =>
    change ∀ x ∈ Pattern.freeFvarNamesList (Pattern.resolveNullaryList labels bound xs), x ∉ bound → x ∉ labels
    clear children
    induction xs with
    | nil => intro _ mem; cases mem
    | cons x xs rec_ =>
      intro z mem
      rcases List.mem_append.mp mem with left | right
      · exact ih x List.mem_cons_self z left
      · exact rec_ (fun y mem => ih y (List.mem_cons_of_mem _ mem)) z right
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (resolved_variables)

theorem validates_emission {m : Machine} {guest : ModuleProgram.Entry} {supply : List String}
    (admission : SortedExecution.guestChecks m guest supply = true) (canonical : guest.language.eraseBinderMetadata = m.language)
    (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) {c : Code} (em : emit m = .ok c) :
    (rowPresentation m.language m.spec).validate = [] := by
  let l := m.language
  let s := m.spec
  let sig := rowPresentation l s
  let labels := constructorLabels sig
  have eqs := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have ct : constructors c = DeclarationKeys.allTerms l s := by
    unfold constructors
    rw [emitted_program em eqs]
    simp [BlockProvenance.program,LanguageDef.ModuleSource.StaticInterface.Blocks.blockList,l,s]
  have contained : labels ⊆ (constructors c).map GrammarRule.label := by rw [ct]; exact fun _ h => h
  have original := emitted_rows (show emitFor l s false = .ok c from em)
  have stated : (TypeExpr.base (layout l).state).baseNames ⊆ sig.typeNames := by
    simp [sig,rowPresentation,writtenPresentation,DeclarationKeys.allTypes,LanguageDef.Source.typeNames,TypeDecl.plain,
      List.map_map,Function.comp_def,TypeExpr.baseNames]
  apply valid_of_rule_formation _ _ m.admitted.valid
  intro r inside
  obtain ⟨q,a,b⟩ := rows_first_order em fo r (original.symm ▸ inside)
  apply valid_row_of_typing (l := sig) (emitted_base_params l s ordinary) (fun _ mem _ field => parameter_declared m.admitted.valid mem field)
    (DeclarationKeys.distinct_term_headers l s m.admitted.valid) stated (row_witnesses admission canonical ordinary fo em r inside) q a b
  intro x mem
  have fixed := InsertionHygiene.emitted_left_resolves em m.admitted.valid (fun _ h => (fo _ h).1) labels contained r (original.symm ▸ inside)
  apply resolved_variables labels (r.typeContext.map Prod.fst) a x
  rw [fixed]
  exact mem

/-- A constructor-headed first-order guest accepted at its original result
sorts always prepares through the public compiler at any declared root.
The theorem requires no hypotheses about the emitted evaluator, its module
reader, its variable contexts, or its target program. -/
theorem always_prepares {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module} {text root : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : deriveModule lib source text policy = .ok m) (guestRead : ModuleProgram.read lib source policy = .ok guest)
    (admission : SortedExecution.guestChecks m guest supply = true) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (decl : root ∈ m.language.typeNames) :
    Nonempty (SortedExecution.Prepared lib source text root supply policy) := by
  obtain ⟨c,em,_⟩ := emits_checked ordinary root decl
  apply prepares_of_structural_validation supply derived guestRead admission ordinary fo decl
  exact validates_emission admission (same_guest derived guestRead fo ordinary) ordinary fo em

#print axioms always_prepares
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
