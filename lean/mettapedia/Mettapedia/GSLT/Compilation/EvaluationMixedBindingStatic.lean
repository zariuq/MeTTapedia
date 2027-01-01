module

public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingValidation
public import Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
import Mettapedia.GSLT.Compilation.EvaluationReadPolicies

@[expose] public section

/-! # Static gates of the read mixed-source evaluator

The generated continuations copy parameter types from the guest. The
signature therefore introduces no collection laws or algebra declarations,
and explicitly declares the state sort selected by the public compiler.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec Machine)
open SourceInventory
open LanguageDef.ModuleSource
open DeclarationKeys (allTerms)
open EvaluationMachineLowering.BindingSource (parameter_of_constructor)
open EvaluationMachineLowering.SourceInventory (no_algebras)

private theorem collection_free_extends {l : LanguageDef.Source} (s : Spec) (kind : CollType)
    (source : l.usesCollection kind = false) {g : GrammarRule} (inside : g ∈ allTerms l s) :
    g.params.any (fun p => p.typeExpr.mentionsCollection kind) = false := by
  have original (g : GrammarRule) (mem : g ∈ l.terms) :
      g.params.any (fun p => p.typeExpr.mentionsCollection kind) = false := by
    simpa using List.any_eq_false.mp source g mem
  rcases List.mem_append.mp inside with before | frame
  · rcases List.mem_append.mp before with old | fixed
    · exact original g old
    · obtain ⟨ty,_,one⟩ := List.mem_flatMap.mp fixed
      simp only [sortCtors,List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨old,mem,place⟩ := List.mem_flatMap.mp frame
    obtain ⟨⟨slot,stage⟩,_,rfl⟩ := List.mem_map.mp place
    apply List.any_eq_false.mpr
    intro p field
    rcases List.mem_append.mp field with copied | k
    · exact List.any_eq_false.mp (original old mem) p (List.mem_of_mem_eraseIdx copied)
    · obtain rfl := List.mem_singleton.mp k
      exact Bool.false_ne_true

theorem mixed_static_gates {m : Machine} (check : mixedSourceCheck m.language m.spec = true)
    {c : Code} {e : ModuleProgram.Entry} (em : emit m = .ok c) (read : ModuleProgram.read [] c.module_ = .ok e) :
    e.language.eraseBinderMetadata.validate = [] ∧ e.language.eraseBinderMetadata.isEquationFree = true ∧
      c.sort ∈ e.language.eraseBinderMetadata.typeNames := by
  let l := m.language
  let sig := rowPresentation l m.spec
  have ok := (mixedSourceCheck_iff ..).mp check
  have params := fun g mem => parameter_of_constructor (ok.constructors g mem)
  have valid := mixed_entry_valid ok.quiet ok.arity params ok.base ok.located ok.regular ok.constructors ok.rules em read
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have scopes : SourceInventory.ResolvedSource l := ⟨ok.regular, fun r mem => by
    rcases (ok.rules r mem).binding with ⟨bare, _, _⟩ | ⟨d, dec, okd, _, _⟩
    · exact .implicit bare ((ok.rules r mem).left.unapplied ok.regular) ((ok.rules r mem).right.unapplied ok.regular)
    · exact .declared dec okd⟩
  obtain ⟨c',em',table⟩ := rows_of_source m.admitted.valid empty ok.quiet ok.arity params ok.base ok.located scopes
  obtain rfl := Except.ok.inj (em'.symm.trans em)
  rw [read] at table
  obtain ⟨rs,_,fields⟩ := Option.map_eq_some_iff.mp (show _ = some (e.language,e.signatures) from table.symm)
  have language := congrArg Prod.fst fields
  change withRows sig [] rs = e.language at language
  have ty := (Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok c' from em)).2.1
  have declared : (layout l).state ∈ sig.typeNames := by
    simp [sig,rowPresentation,writtenPresentation,DeclarationKeys.allTypes,LanguageDef.Source.typeNames,TypeDecl.plain,List.map_map,Function.comp_def]
  refine ⟨valid,?_,?_⟩
  · have old := m.admitted.equationFree
    simp only [LanguageDef.Source.isEquationFree,Bool.and_eq_true,Bool.not_eq_true'] at old
    have oldBag := old.1.1.2
    have oldSet := old.1.2
    let target := e.language.eraseBinderMetadata
    have terms : target.terms = allTerms l m.spec := by rw [show target.terms = e.language.terms from rfl,←language]; rfl
    have equations : target.equations = [] := by change e.language.equations.map _ = []; rw [←language]; rfl
    have collection (kind : CollType) (free : l.usesCollection kind = false) : target.usesCollection kind = false := by
      unfold LanguageDef.Source.usesCollection
      rw [terms]
      exact List.any_eq_false.mpr (fun g mem => by simpa using collection_free_extends m.spec kind free mem)
    have algebra : target.hasAlgebraDeclarations = false := by
      unfold LanguageDef.Source.hasAlgebraDeclarations
      rw [terms]; exact List.any_eq_false.mpr (fun g mem => by simpa using no_algebras (m := m) mem)
    change target.isEquationFree = true
    simp [LanguageDef.Source.isEquationFree,equations,collection .hashBag oldBag,collection .hashSet oldSet,algebra]
  · rw [ty]
    change (layout l).state ∈ e.language.typeNames
    rw [←language]; exact declared

theorem checked_valid_mixed {m : Machine} (check : mixedSourceCheck m.language m.spec = true) :
    ∃ c e, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e ∧
      e.language.eraseBinderMetadata.validate = [] ∧ e.language.eraseBinderMetadata.isEquationFree = true ∧
      c.sort ∈ e.language.eraseBinderMetadata.typeNames := by
  obtain ⟨c,e,em,read⟩ := always_reads_checked check
  exact ⟨c,e,em,read,mixed_static_gates check em read⟩

#print axioms mixed_static_gates
#print axioms checked_valid_mixed
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
