module

public import Mettapedia.GSLT.Compilation.EvaluationMixedReaderInventory
public import Mettapedia.GSLT.Compilation.EvaluationReadTraversal

import all Mettapedia.GSLT.Compilation.EvaluationMixedReaderInventory
import all Mettapedia.GSLT.Compilation.EvaluationReadTraversal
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
import all Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
@[expose] public section

/-! # Selecting the actual instructions of a mixed evaluator

The only changed left-hand pattern in this class is the insertion of
the anonymous body binder at an abstraction entry. All control selectors
retain their original candidate ordinals. Selectors disjoint from these
binding heads retain their original operational rows as well.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Machine)
open SourceInventory
open Administration (operationalRow rawRows ControlShape possibleHead)
open ValueSorts (rawInputFor)
open private selected_for represented_for from Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open private projected_filter projected_selection from Mettapedia.GSLT.Compilation.EvaluationReadTraversal
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)

def cooked (m : Machine) (r : RewriteRule) := (representRow (rowPresentation m.language m.spec) r).eraseBinderMetadata

private theorem erased {r : RewriteRule} (quiet : r.premises = []) (left : Match.binderFree r.left)
    (right : Match.binderFree r.right) : r.eraseBinderMetadata = r := by
  have same : {r with premises := []} = r := by rw [←quiet]
  simp [RewriteRule.eraseBinderMetadata,quiet,Pattern.eraseBinderMetadata_of_binderFree left,
    Pattern.eraseBinderMetadata_of_binderFree right,same]

private theorem changed {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {r : RewriteRule} (mem : r ∈ rawRows c) :
    cooked m r = r ∨ ∃ g ∈ m.language.terms, SortedExecution.ordinaryParams g = false ∧ ∃ exit : ValueSorts.Exit,
      r = rawInputFor exit (layout m.language) g.category g.label ∧
      cooked m r = ValueSorts.emittedFor exit (layout m.language) g.category g.label := by
  let l := m.language
  let n := layout l
  let s := m.spec
  have params (g : GrammarRule) (hg : g ∈ l.terms) := parameter_of_constructor (covered.constructors g hg)
  rw [emitted_rows em] at mem
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at mem
  rcases mem with (ctl | halt) | wrap
  · obtain ⟨g,found,at_⟩ := List.mem_flatMap.mp ctl
    rcases covered.constructors g found with simple | ⟨p,dom,cod,field,depth,arrow⟩
    · left
      obtain ⟨_,q,L,R⟩ := ordinary_controls _ _ _ _ at_
      exact (congrArg RewriteRule.eraseBinderMetadata (represent_local_control em found simple at_)).trans (erased q L.binderFree R.binderFree)
    · right
      have non : SortedExecution.ordinaryParams g = false := by
        cases p <;> first | contradiction | simp [SortedExecution.ordinaryParams,field]
      have one (exit : ValueSorts.Exit) (applies : exit.applies s g.label) :
          r = rawInputFor exit n g.category g.label ∧ cooked m r = ValueSorts.emittedFor exit n g.category g.label := by
        refine ⟨unary_raw_only exit covered.base found field depth applies at_,?_⟩
        unfold cooked
        rw [unary_control_shape exit m.admitted.valid covered.base found field depth (covered.regular g found) applies at_]
        rfl
      refine ⟨g,found,non,?_⟩
      by_cases valued : g.label ∈ s.values
      · exact ⟨.value,one .value valued⟩
      · exact ⟨.ready,one .ready valued⟩
  · obtain ⟨ty,decl,rfl⟩ := List.mem_map.mp halt
    left
    unfold cooked
    rw [represent_halt _ m.admitted.valid decl]
    rfl
  · left
    obtain ⟨⟨old,i⟩,at_,has⟩ := List.mem_flatMap.mp wrap
    have oldMem := List.fst_mem_of_mem_zipIdx at_
    have good := covered.rules old oldMem
    obtain ⟨ty,found,rfl⟩ := List.mem_map.mp has
    obtain ⟨t,choice,h⟩ := List.mem_filterMap.mp found
    cases t <;> cases h
    have canon : old.eraseBinderMetadata = old := by
      rcases good.binding with ⟨_,L,R⟩ | ⟨_,_,_,_,eq⟩
      · exact erased (covered.quiet old oldMem) L R
      · exact eq
    unfold cooked
    rw [represent_contraction s m.admitted.valid params covered.regular old (covered.quiet old oldMem) good.left good.right
      good.leftForm good.rightForm i ty (good.roots ty choice).1]
    have L := congrArg RewriteRule.left canon
    have R := congrArg RewriteRule.right canon
    change old.left.eraseBinderMetadata = old.left at L
    change old.right.eraseBinderMetadata = old.right at R
    simp [contractionRule,wrapRule,RewriteRule.eraseBinderMetadata,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList,
      covered.quiet old oldMem,L,R]

private theorem filter_cooked {m : Machine} (q : ControlShape) (xs : List RewriteRule)
    (keys : ∀ r ∈ xs, q.admits (cooked m r).left = q.admits r.left) :
    (xs.map (fun r => operationalRow (cooked m r))).filter (fun x => q.admits x.left) =
      (xs.filter (fun r => q.admits r.left)).map (fun r => operationalRow (cooked m r)) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have key := keys r List.mem_cons_self
    have tail := ih (fun x h => keys x (List.mem_cons_of_mem _ h))
    cases h : q.admits r.left <;> simp [h,key,tail,operationalRow] at *

theorem selected_inventory {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) (q : ControlShape) :
    (e.language.eraseBinderMetadata.rewrites.filter (fun r => q.admits r.left)).map operationalRow =
      ((rawRows c).filter (fun r => q.admits r.left)).map (fun r => operationalRow (cooked m r)) := by
  have inv := public_inventory covered em read
  have extra := congrArg (List.map RewriteRule.eraseBinderMetadata) inv
  have list : e.language.eraseBinderMetadata.rewrites.map operationalRow = (rawRows c).map (fun r => operationalRow (cooked m r)) := by
    simpa only [LanguageDef.Source.eraseBinderMetadata,List.map_map,Function.comp_def,operationalRow,cooked,RewriteRule.eraseBinderMetadata] using extra
  rw [←projected_filter,list]
  apply filter_cooked
  intro r inside
  rcases changed covered em inside with eq | ⟨g,_,_,exit,old,new_⟩
  · rw [eq]
  · rw [new_,old]
    cases q <;> rfl

/-- A selector which cannot match an expanded unary binding entry sees the
same candidate rows the original emitter placed at that control shape. -/
theorem unchanged_selection {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) (q : ControlShape)
    (away : ∀ g ∈ m.language.terms, SortedExecution.ordinaryParams g = false → ∀ exit,
      q.admits (rawInputFor exit (layout m.language) g.category g.label).left = false) :
    (q.select? e.language.eraseBinderMetadata).map operationalRow =
      (q.select? {m.language with «rewrites» := rawRows c}).map operationalRow := by
  have eq := selected_inventory covered em read q
  have same : ((rawRows c).filter (fun r => q.admits r.left)).map (fun r => operationalRow (cooked m r)) =
      ((rawRows c).filter (fun r => q.admits r.left)).map operationalRow := by
    apply List.map_congr_left
    intro r mem
    obtain ⟨present,sel⟩ := List.mem_filter.mp mem
    rcases changed covered em present with fixed | ⟨g,inside,binder,exit,rfl,_⟩
    · rw [fixed]
    · rw [away g inside binder exit] at sel
      cases sel
  rw [projected_selection,projected_selection]
  unfold ControlShape.select?
  simp only [projected_filter]
  rw [eq,same]

#print axioms selected_inventory
#print axioms unchanged_selection
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
