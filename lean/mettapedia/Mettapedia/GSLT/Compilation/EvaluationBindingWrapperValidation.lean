module

public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader
public import Mettapedia.GSLT.Compilation.EvaluationTypedFormation
public import Mettapedia.GSLT.LanguageDef.RewriteValidationTransport

import all Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader
import all Mettapedia.GSLT.Compilation.EvaluationTypedFormation
import all Mettapedia.GSLT.LanguageDef.RewriteValidationTransport
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Structural validation of a generated guest contraction

The source rule already supplies its constructor arities, binder scope,
range restriction and declared sorts. Extending the signature and adding
the fresh continuation preserves those obligations for the whole wrapper.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec Machine)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.RewriteValidationCertificate
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ref_head)

theorem actual_constructors {m : Machine} {c : Code} (em : emit m = .ok c) :
    constructors c = (rowPresentation m.language m.spec).terms := by
  unfold constructors
  rw [emitted_program em (LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree)]
  simp [BlockProvenance.program,LanguageDef.ModuleSource.StaticInterface.Blocks.blockList,rowPresentation,writtenPresentation]

theorem continuation_sort_declared {l : LanguageDef.Source} (s : Spec) {root : String} (home : root ∈ l.typeNames) :
    (layout l).kont root ∈ (rowPresentation l s).typeNames := by
  let g := constructorRow ((layout l).halt root) ((layout l).kont root) []
  have mem : g ∈ (rowPresentation l s).terms := fixed_member home (by simp [g,sortCtors])
  exact category_declared mem

theorem guest_valid_in_signature {m : Machine} {c : Code} (em : emit m = .ok c)
    {r : RewriteRule} (present : r ∈ m.language.rewrites) (quiet : r.premises = []) :
    Certificate (rowPresentation m.language m.spec) r := by
  let l := m.language
  let sig := rowPresentation m.language m.spec
  have original := certificate_of_validate (LanguageDef.Source.validateRewrite_eq_nil_of_validate_eq_nil m.language m.admitted.valid r present)
  have terms : constructors c = sig.terms := actual_constructors em
  have protect {x : String} (id_ : x ∈ schemaIdentifiers r) (clean : x ∉ constructorLabels l) : x ∉ constructorLabels sig := by
    intro conflict
    apply emitted_preserves_guest_identifier (r := r) em present id_ clean
    simpa only [terms,constructorLabels] using conflict
  refine ⟨?_,?_,?_,?_,?_,original.allPatternsScoped,?_,?_,?_,original.rightBound⟩
  · intro entry h n name
    change n ∈ (((DeclarationKeys.allTypes l) ++ _).map TypeDecl.name)
    simp only [DeclarationKeys.allTypes,List.map_append,List.mem_append]
    exact .inl (.inl (original.contextTypes entry h n name))
  · simp [quiet]
  · intro ref inside
    obtain ⟨g,mem,eq⟩ := List.mem_map.mp (original.leftDeclared ref inside)
    exact List.mem_map.mpr ⟨g,original_member mem,eq⟩
  · intro ref inside
    obtain ⟨g,mem,eq⟩ := List.mem_map.mp (original.rightDeclared ref inside)
    exact List.mem_map.mpr ⟨g,original_member mem,eq⟩
  · simp [quiet]
  · intro x mem outside
    apply protect _ (original.unboundAvoidConstructors x mem outside)
    simp [LanguageDef.Source.patternFvarNames,quiet] at mem
    simp only [schemaIdentifiers,ruleNames,List.mem_append]
    tauto
  · intro x mem
    apply protect _ (original.bindersAvoidConstructors x mem)
    simp [quiet] at mem
    simp only [schemaIdentifiers,ruleNames,List.mem_append]
    tauto
  · intro e mem unused
    apply protect _ (original.unusedAvoidConstructors e mem unused)
    have h := List.mem_map_of_mem (f := Prod.fst) mem
    simp only [schemaIdentifiers,ruleNames,List.mem_append]
    tauto

protected theorem outer_refs {sig : LanguageDef.Source} {h : String} {x : Pattern} {k : String}
    (header : (h,2) ∈ constructorSignatures sig) (body : x.constructorRefs ⊆ constructorSignatures sig) :
    (Pattern.apply h [x,.fvar k]).constructorRefs ⊆ constructorSignatures sig := by
  intro ref mem
  rcases List.mem_cons.mp (ref_head _ _ mem) with same | below
  · exact same ▸ header
  · apply body
    simpa [Pattern.constructorRefsList,Pattern.constructorRefs] using below
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (outer_refs)

theorem wrapped_validation {m : Machine} {c : Code} (em : emit m = .ok c)
    {r : RewriteRule} (present : r ∈ m.language.rewrites) (quiet : r.premises = [])
    (i : Nat) (sort : String) (home : sort ∈ m.language.typeNames) :
    let n := layout m.language
    (rowPresentation m.language m.spec).validateRewrite (contractionRule n r i sort (n.wrapperName r)) = [] := by
  let l := m.language
  let n := layout l
  let sig := rowPresentation l m.spec
  let k := n.wrapperName r
  let w := contractionRule n r i sort k
  have src : Certificate sig r := guest_valid_in_signature em present quiet
  have terms : constructors c = sig.terms := actual_constructors em
  have kFresh : k ∉ constructorLabels sig := by
    change k ∉ sig.terms.map GrammarRule.label
    rw [←terms]
    exact emitted_wrapper_fresh em present
  have add (h : String) (mem : h ∈ [n.reduce sort,n.eval sort]) : (h,2) ∈ constructorSignatures sig := by
    let row := constructorRow h n.state [baseParam "term" sort,baseParam "kont" (n.kont sort)]
    have member : row ∈ sig.terms := fixed_member home (by simp at mem; rcases mem with rfl | rfl <;> simp [row,sortCtors,n,l])
    exact List.mem_map.mpr ⟨row,member,rfl⟩
  have q : w.premises = [] := quiet
  change sig.validateRewrite w = []
  apply validateRewrite_eq_nil (DeclarationKeys.distinct_term_headers _ _ m.admitted.valid)
  constructor
  · intro e mem x used
    change e ∈ r.typeContext ++ [(k,TypeExpr.base (n.kont sort))] at mem
    rcases List.mem_append.mp mem with old | new_
    · exact src.contextTypes e old x used
    · obtain rfl := List.mem_singleton.mp new_
      obtain rfl := List.mem_singleton.mp used
      exact continuation_sort_declared _ home
  · simp [q]
  · exact outer_refs (add _ List.mem_cons_self) src.leftDeclared
  · exact outer_refs (add _ (by simp)) src.rightDeclared
  · simp [q]
  · obtain ⟨a,b⟩ := (by simpa [quiet] using src.allPatternsScoped : r.left.isWellScoped ∧ r.right.isWellScoped)
    change (Pattern.isWellScoped (.apply _ [r.left,.fvar k]) && Pattern.isWellScoped (.apply _ [r.right,.fvar k]) && _) = true
    simp [Pattern.isWellScoped,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,q] at a b ⊢
    exact ⟨a,b⟩
  · intro x mem outside
    have old := src.unboundAvoidConstructors x
    have unbound : x ∉ r.typeContext.map Prod.fst := by
      intro entry
      apply outside
      change x ∈ (r.typeContext ++ [_]).map Prod.fst
      rw [List.map_append]
      exact List.mem_append_left _ entry
    simp [w,contractionRule,wrapRule,app,var_,LanguageDef.Source.patternFvarNames,quiet,Pattern.freeFvarNames] at mem
    simp [LanguageDef.Source.patternFvarNames,quiet] at old unbound
    have equal : x = k → x ∉ constructorLabels sig := fun e => e ▸ kFresh
    tauto
  · intro x mem
    apply src.bindersAvoidConstructors x
    simpa [w,contractionRule,wrapRule,app,var_,quiet,LanguageDef.Source.patternBinderNames] using mem
  · intro e mem unused
    rcases List.mem_append.mp mem with old | new_
    · apply src.unusedAvoidConstructors e old
      simp [w,contractionRule,wrapRule,app,var_,LanguageDef.Source.patternFvarNames,quiet,Pattern.freeFvarNames] at unused ⊢
      tauto
    · obtain rfl := List.mem_singleton.mp new_; exact kFresh
  · intro x mem
    have old := src.rightBound x
    simp [w,contractionRule,wrapRule,app,var_,quiet,LanguageDef.Source.patternFvarNames,Pattern.freeFvarNames] at mem ⊢
    simp [LanguageDef.Source.patternFvarNames,quiet] at old
    exact mem.imp old id

#print axioms wrapped_validation
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
