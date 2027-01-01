module

public import Mettapedia.GSLT.Compilation.RecursiveGuestIsolation
public import Mettapedia.GSLT.Compilation.EvaluationSourceEntries

/-! # Fresh heads in the generated recursive evaluator

All additional rewrite heads use the generated namespace. Even if a guest
uses the preferred `Cek` prefix, the alternative is longer than every guest
identifier. Once the reader preserves the operational fields and the guest
prefix, disjointness follows from the source grammar.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec)
open EvaluationMachineLowering EvaluationMachineLowering.Administration EvaluationMachineLowering.RootExecution
open EvaluationMachineLowering.SourceInventory

theorem fresh_head (l : LanguageDef.Source) (g : GrammarRule) (declared : g ∈ l.terms) (suffix : String) :
    g.label ≠ (layout l).stem ++ suffix :=
  layout_stem_fresh l (by simp [namespaceNames,presentationNames,List.mem_map.mpr ⟨g,declared,rfl⟩]) suffix

def registered (a : Alphabet) (l : LanguageDef.Source) : Prop :=
  ∀ e ∈ a, ∃ g ∈ l.terms, g.label = e.1

theorem alphabet_registered (l : LanguageDef.Source) (sort : String) : registered (alphabet l sort) l := by
  intro e mem
  obtain ⟨g,inTerms,found⟩ := List.mem_filterMap.mp mem
  split at found <;> try contradiction
  cases found
  exact ⟨g,inTerms,rfl⟩

private theorem control_head (n : Layout) (s : Spec) (g : GrammarRule) (slots : List OperandSlot)
    {r : RewriteRule} (inRows : r ∈ controlRules n s g slots) : ∃ tail xs, r.left = .apply (n.stem ++ tail) xs := by
  let rs := controlRules n s g slots
  have splitRows : rs = rs.take 1 ++ rs.tail := by cases rs <;> rfl
  change r ∈ rs at inRows
  rw [splitRows] at inRows
  rcases List.mem_append.mp inRows with entry | resume_
  · obtain ⟨row,one,_,_,lhs,_⟩ := source_entry (n := n) s g slots
    rw [show rs.take 1 = [row] from one,List.mem_singleton] at entry
    subst r
    exact ⟨"Eval_" ++ g.category,_,by simpa [Layout.eval,String.append_assoc] using lhs⟩
  · obtain ⟨sort,_,_,_,lhs⟩ := source_resumes s g slots resume_
    exact ⟨"Apply_" ++ sort,_,by simpa [Layout.ret,String.append_assoc] using lhs⟩

theorem emitted_disjoint {l : LanguageDef.Source} {s : Spec} {c : Code} {a : Alphabet}
    (emitted : emitFor l s true = .ok c) (declared : registered a l) :
    ∀ r ∈ (rawRows c).drop l.rewrites.length, disjointHead a r = true := by
  rw [emitted_rows emitted]
  intro r hr
  simp only [SourceInventory.rows,ite_true,List.drop_left,List.mem_append,List.mem_flatMap,List.mem_map] at hr
  have generated : ∃ tail xs, r.left = .apply ((layout l).stem ++ tail) xs := by
    rcases hr with (⟨g,_,ctrl⟩ | ⟨sort,_,rfl⟩) | ⟨ri,_,wrapped⟩
    · exact control_head _ _ _ _ ctrl
    · exact ⟨"Apply_" ++ sort,[.fvar (layout l).haltVariable,.apply ((layout l).halt sort) []],by simp [haltRule,controlRule,Layout.ret,String.append_assoc]⟩
    · obtain ⟨sort,_,rfl⟩ := List.mem_map.mp wrapped
      exact ⟨"Reduce_" ++ sort,[ri.1.left,.fvar ((layout l).wrapperName ri.1)],by simp [contractionRule,wrapRule,Layout.reduce,String.append_assoc]⟩
  obtain ⟨tail,xs,lhs⟩ := generated
  apply List.all_eq_true.mpr
  intro e inside
  obtain ⟨g,present,same⟩ := declared e inside
  simp [possibleHead,lhs,←same,(fresh_head l g present tail).symm]

/-- The extension is checked at its ordinary reader. Isolation follows from
the source rule discipline and symbol table; no verification of candidate
proofs or bounded calibration of recursive calls is required. -/
theorem of_reader {l : LanguageDef.Source} {s : Spec} {c : Code} {entry : ModuleProgram.Entry} {a : Alphabet}
    (emitted : emitFor l s true = .ok c) (declared : registered a l)
    (closed : l.eraseBinderMetadata.rewrites.all (ruleClosed a) = true)
    (retained : guestPrefix l entry.language = true) (reader : readerPreserves c entry = true) :
    check a l.eraseBinderMetadata entry.language.eraseBinderMetadata = true := by
  have fields : (rawRows c).map operationalRow = entry.language.eraseBinderMetadata.rewrites.map operationalRow :=
    eq_of_beq reader
  have len : l.eraseBinderMetadata.rewrites.length = l.rewrites.length := by simp [LanguageDef.Source.eraseBinderMetadata]
  simp only [check,show decide (l.eraseBinderMetadata.rewrites <+: entry.language.eraseBinderMetadata.rewrites) = true from retained,
    closed,Bool.true_and,len,List.all_eq_true]
  intro r mem
  have selected := List.mem_map_of_mem (f := operationalRow) mem
  rw [List.map_drop,←fields,←List.map_drop] at selected
  obtain ⟨raw,inRows,eq⟩ := List.mem_map.mp selected
  have left := congrArg RewriteRule.left eq
  change raw.left = r.left at left
  simpa only [disjointHead,←left] using emitted_disjoint emitted declared raw inRows

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
