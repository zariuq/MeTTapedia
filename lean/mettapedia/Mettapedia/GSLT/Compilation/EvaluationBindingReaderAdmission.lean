module

public import Mettapedia.GSLT.Compilation.EvaluationLocalBindings
public import Mettapedia.GSLT.Compilation.EvaluationBindingValueQualification
public import Mettapedia.GSLT.Compilation.EvaluationBindingReturnSorts
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadQualification
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory

/-! # Admission of the emitted binder-aware module, by original source component

At this boundary the representation has already succeeded from the source
conditions. The remaining reads can be tested at each generated constructor
instruction and each guest rule's result sort. The top-level return for
each declared sort has a derivation independent of these tests.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open private read_static_fields from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadQualification

def readInstruction? (l : LanguageDef) (s : Spec) (r : RewriteRule) :=
  Reader.readRule? (rowPresentation l s) (representRow (rowPresentation l s) r)

private theorem quiet_rows {l : LanguageDef} {s : Spec} (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    ∀ q ∈ rows l s false, q.premises = [] := by
  intro q mem
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at mem
  rcases mem with (control | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control
    exact (ordinary_controls _ _ _ _ ins).2.1
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; rfl
  · obtain ⟨⟨r,i⟩,at_,ins⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp ins
    exact quiet r (List.fst_mem_of_mem_zipIdx at_)

theorem halt_read {l : LanguageDef} {s : Spec} (valid : l.validate = []) {sort : String} (decl : sort ∈ l.typeNames) :
    readInstruction? l s (haltRule (layout l) sort) = some (haltRule (layout l) sort) := by
  let r := haltRule (layout l) sort
  have sortPass := infer_represented_halt s valid rfl decl []
  have fixed : CheckedBindingRead.alreadySpecified r = true := by
    simp [CheckedBindingRead.alreadySpecified,r,haltRule,controlRule,value,RewriteRule.eraseBinderMetadata,
      Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList,Match.binderFree,Match.binderFreeList]
  have binding (grammar : LanguageDef) : CheckedBindingRead.rewrite [] grammar r = .ok r := by
    have absent : r.bindings = none := rfl
    simp only [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,fixed,ite_true,absent,
      CheckedBindingRead.valid,Option.all_none,bind,Except.bind,pure,Except.pure]
    rfl
  unfold readInstruction? Reader.readRule?
  rw [sortPass]
  exact congrArg Except.toOption (binding _)

theorem rows_of_source {l : LanguageDef} {s : Spec} (valid : l.validate = []) (empty : l.equations = [])
    (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s) (located : LocatedRootsFor l) :
    ∃ c, emitFor l s false = .ok c ∧
      ((ModuleProgram.read [] c.module_).toOption.map (fun entry => (entry.language,entry.signatures))) =
        ((rows l s false).mapM (readInstruction? l s)).map (fun rs => (withRows (rowPresentation l s) [] rs,[])) := by
  obtain ⟨c,repr,em,stage,terms,eqs,inv⟩ := binding_representation valid empty quiet arity params base located
  have emitted := emitted_rows em
  have sigma := read_static_fields valid empty quiet params em stage
  have same : repr = withRows (rowPresentation l s) [] repr.rewrites := by
    cases repr
    simp only [withRows,LanguageDef.mk.injEq] at *
    exact ⟨sigma.1,sigma.2,terms,eqs,trivial⟩
  have qr (r) (mem : r ∈ repr.rewrites) : r.premises = [] := by
    rw [inv,emitted] at mem
    obtain ⟨q,ins,rfl⟩ := List.mem_map.mp mem
    simp [representRow,CollectionLiteralKinds.rekindRule,explicitSubstRule,bindNamesRule,etaLongRule,quiet_rows quiet q ins]
  refine ⟨c,em,(Reader.public_table stage eqs qr).trans ?_⟩
  have rowReads (r) : Reader.readRule? repr r = Reader.readRule? (rowPresentation l s) r := by
    conv_lhs => rw [same]
    exact Reader.readRule?_withRows ..
  have rebuild (rs : List RewriteRule) : {repr with «rewrites» := rs} = withRows (rowPresentation l s) [] rs := by
    conv_lhs => rw [same]
    rfl
  simp only [inv,emitted,List.mapM_map,Function.comp_def,rowReads,rebuild]
  rfl

/-- Every public failure in this class originates in a constructor's
instruction or a specific guest contraction. All top-level return rows
are already covered. The criterion checks the original parameter lists
and original rule ordinals. -/
theorem by_source_component {l : LanguageDef} {s : Spec} (valid : l.validate = []) (empty : l.equations = [])
    (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s) (located : LocatedRootsFor l) :
    let n := layout l
    ∃ c, emitFor l s false = .ok c ∧
      ((ModuleProgram.read [] c.module_).toOption.isSome ↔
      (∀ g ∈ l.terms, ∀ r ∈ controlRules n s g (slots s g), (readInstruction? l s r).isSome) ∧
      (∀ ri ∈ l.rewrites.zipIdx, ∀ r ∈ wrappers n l ri, (readInstruction? l s r).isSome)) := by
  obtain ⟨c,em,out⟩ := rows_of_source valid empty quiet arity params base located
  refine ⟨c,em,?_⟩
  have agree := congrArg Option.isSome out
  simp only [Option.isSome_map] at agree
  rw [agree,Reader.all_read]
  have ret (t : String) (decl : t ∈ l.typeNames) : (readInstruction? l s (haltRule (layout l) t)).isSome :=
    by rw [halt_read valid decl]; rfl
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ret⟩,h.2⟩⟩

#print axioms by_source_component
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
