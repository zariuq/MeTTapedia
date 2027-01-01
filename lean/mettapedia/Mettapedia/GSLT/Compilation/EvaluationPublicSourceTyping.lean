module

public import Mettapedia.GSLT.Compilation.EvaluationContextValidation
public import Mettapedia.GSLT.Compilation.EvaluationLocalInference
public import Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping
import all Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping
public import Mettapedia.GSLT.LanguageDef.SortedStepInclusion
import all Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission

/-! # Public preparation from declaratively typed evaluator schemata

The finite source constructions depend only on the ordinary guest and its
strategy. Each schema is assigned a typing by the caller in any context
extending its written declarations. The reader reconstructs the principal
context from the positions in the two sides. This establishes existence of
the source read, the emitted program, and the complete operational directory.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine deriveModule)
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open LanguageDef.SchemaSortInference
open LanguageDef.SortedRewriting
open LanguageDef.EquationSemantics (BinderScope)
open private no_collectors from Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission
open private raw_headed from Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping

/-- A typing witness uses the mathematical rule judgment and may choose
any extension of the authored variable context. Distinct input variables
and range restriction are conditions on the schema's actual sides. -/
structure RowWitness (l : LanguageDef.Source) (t : TypeExpr) (r : RewriteRule) : Prop where
  names : (r.typeContext.map Prod.fst).Nodup
  declared : r.typeContext.map Prod.fst ⊆ r.left.freeFvarNames
  uses : r.right.freeFvarNames ⊆ r.left.freeFvarNames
  typable : ∃ ctx, (∀ n ty, FreeTypeContext.ofList r.typeContext n = some ty → FreeTypeContext.ofList ctx n = some ty) ∧
    RuleTyping l {r with typeContext := ctx} BinderScope.empty t

private theorem first_order_erases {l : LanguageDef.Source} (empty : l.equations = [])
    (base : BaseGrammar l) (ordinary : FirstOrderRows l) : l.eraseBinderMetadata = l := by
  have known := specified_of_first_order base ordinary
  have rs := List.map_eq_self_iff.mpr (fun r mem => CheckedBindingRead.erase_eq_of_specified (List.all_eq_true.mp known r mem))
  unfold Syntax.LanguageDef.Source.eraseBinderMetadata
  rw [rs,empty,List.map_nil,←empty]

/-- The caller supplies mathematical typings on the grammar and schemata
constructed from the guest. The full public reader, its inferred contexts,
and the entire uniform checker are consequences. -/
theorem prepares_of_source_typings {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module} {text root : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : deriveModule lib source text policy = .ok m) (guestRead : ModuleProgram.read lib source policy = .ok guest)
    (guestChecks : SortedExecution.guestChecks m guest supply = true) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (decl : root ∈ m.language.typeNames)
    (valid : (rowPresentation m.language m.spec).validate = [])
    (typing : ∀ r ∈ rows m.language m.spec false, RowWitness (rowPresentation m.language m.spec) (.base (layout m.language).state) r) :
    Nonempty (SortedExecution.Prepared lib source text root supply policy) := by
  let sig := rowPresentation m.language m.spec
  let t := TypeExpr.base (layout m.language).state
  let context := positionContext sig t
  let out := typeRows sig context
  have sigBase : BaseGrammar sig := emitted_base_params _ _ ordinary
  have outBase : BaseGrammar out := sigBase
  obtain ⟨c,em,_⟩ := emits_checked ordinary root decl
  have state := (Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok c from em)).2.1
  have rws := emitted_rows (show emitFor m.language m.spec false = .ok c from em)
  have oldFo : FirstOrderRows sig := fun r mem => rows_first_order em fo _ (rws.symm ▸ mem)
  have declared : t.baseNames ⊆ sig.typeNames := by
    simp [sig,t,rowPresentation,writtenPresentation,DeclarationKeys.allTypes,LanguageDef.Source.typeNames,TypeDecl.plain,
      List.map_map,Function.comp_def,TypeExpr.baseNames]
  have locatedValid : out.validate = [] := valid_positions sig valid sigBase oldFo t declared
    (fun r mem => ⟨(typing r mem).names,(typing r mem).declared,(typing r mem).uses⟩)
  have headed (r : RewriteRule) (mem : r ∈ sig.rewrites) : ∃ h args, r.left = .apply h args :=
    raw_headed em r (rws.symm ▸ mem)
  have localContexts (r : RewriteRule) (mem : r ∈ sig.rewrites) :
      inferRuleTypeContext sig [] r = .ok (context r) := by
    obtain ⟨ctx,keeps,typed⟩ := (typing r mem).typable
    obtain ⟨q,a,b⟩ := oldFo r mem
    exact infer_positions sigBase valid q a b (headed r mem) typed keeps
  obtain ⟨entry,read,entryEq,_⟩ := public_read_of_contexts ordinary fo em context localContexts
  have outFo : FirstOrderRows out := by
    intro r mem; obtain ⟨old,ins,rfl⟩ := List.mem_map.mp mem; exact oldFo old ins
  have equal : entry.language.eraseBinderMetadata = out := by
    rw [entryEq,first_order_erases (l := out) rfl outBase outFo]
  apply prepares_of_typed_rows supply derived guestRead guestChecks ordinary fo decl em read (equal ▸ locatedValid)
  rw [equal,state]
  intro r mem
  obtain ⟨old,ins,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,a,b⟩ := oldFo old ins
  have witness := typing old ins
  have bound := position_bound sig t q witness.names witness.declared witness.uses
  obtain ⟨manual,keeps,typed⟩ := witness.typable
  have choice : CollectionChoiceDeterministic sig := collectionChoiceDeterministic_of_check (no_collectors sig sigBase "").1
  have pren := inferRuleTypeContext_sound (covered_first_order q a b []) (by simp [q]) valid choice (localContexts old ins)
    keeps (mem_ruleCandidates (headed old ins) typed) typed (fun p used => by rw [q] at used; cases used)
  refine ⟨bound,?_⟩
  rw [scope_empty out (r := {old with typeContext := context old}) t a b]
  exact ruleTyping_of_terms_subset (small := sig) (large := out) (fun _ x => x) pren.1

#print axioms prepares_of_source_typings
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
