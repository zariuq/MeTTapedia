module

public import Mettapedia.GSLT.Compilation.EvaluationBlockProvenance
public import Mettapedia.GSLT.Compilation.EvaluationFreshGrammarKeys
public import Mettapedia.GSLT.Compilation.EvaluationFreshRuleKeys
public import Mettapedia.GSLT.Compilation.EvaluationInsertionHygiene
import all Mettapedia.GSLT.Compilation.EvaluationSourceInventory

/-! # Source provenance for the emitted evaluator's public module

The constructor signatures, ordered controls, and contraction wrappers enter
the public module interpreter in a single fresh theory. Its source value
retains these blocks, including the actual variables in every rule.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.ModuleSource
open DeclarationKeys (allTypes allTerms)
open Administration (rawRows)
open private traversal_eq_map lift_exact from Mettapedia.GSLT.Compilation.EvaluationSourceInventory

theorem emitted_program {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (empty : l.equations = []) :
    c.module_ = BlockProvenance.program ((layout l).stem ++ "Evaluator") "Evaluation"
      (allTypes l) (allTerms l s) (rows l s false) := by
  unfold emitFor at em
  cases cs : l.terms.mapM (constructorCode (layout l) s) with
  | error err => simp [cs,bind,Except.bind] at em
  | ok ps =>
    cases ls : l.rewrites.zipIdx.mapM (fun (r,i) => liftRule (layout l) l r i) with
    | error err => simp [cs,ls,bind,Except.bind] at em
    | ok rs =>
      obtain rfl := Except.ok.inj (by simpa only [cs,ls,bind,Except.bind,pure,Except.pure] using em)
      have terms := traversal_eq_map cs _ (fun _ _ h => constructor_exact h)
      have roots := traversal_eq_map ls _ (fun ri _ h => lift_exact (i := ri.2) (r := ri.1) h)
      rw [terms,roots]
      simp [BlockProvenance.program,allTypes,allTerms,rows,empty,List.flatMap_def,Function.comp_def]

/-- Every equation-free, premise-free validated source that emits code reads
through the public raw entry with exactly its declared signatures and rules. -/
theorem inserted {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (valid : l.validate = []) (empty : l.equations = []) (plain : ∀ r ∈ l.rewrites, r.premises = []) :
    withEntry [] c.module_ (fun name v => .ok (flattenRaw name v)) =
      .ok { name := (layout l).stem ++ "Evaluator" ++ "." ++ "Evaluation", types := allTypes l, terms := allTerms l s, equations := [], rewrites := rawRows c } := by
  have prog := emitted_program em empty
  have ct : constructors c = allTerms l s := by
    unfold constructors
    rw [prog]
    simp [BlockProvenance.program,StaticInterface.Blocks.blockList]
  have sub : BlockProvenance.labels (allTerms l s) ⊆ (constructors c).map GrammarRule.label := by
    rw [ct]
    intro x inside
    obtain ⟨g,mem,eq⟩ := List.mem_filterMap.mp inside
    split at eq
    · exact List.mem_map.mpr ⟨g,mem,Option.some.inj eq⟩
    · cases eq
  have hygiene := Lexical.read_fixed_list _ _ (InsertionHygiene.resolved_rows em valid plain _ sub)
  have names := BlockProvenance.uniqueHeaders_of_names (DeclarationKeys.distinct_type_headers l valid)
    (DeclarationKeys.distinct_term_headers l s valid) (DeclarationKeys.distinct_rewrite_headers l s valid)
  rw [prog,BlockProvenance.read_rows _ _ _ _ _ names,←emitted_rows em,hygiene]

#print axioms inserted
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
