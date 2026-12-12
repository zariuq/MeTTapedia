module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryCommit

/-! # The source occurrence word and the indexed Transform clause -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call provider)
open Control.AuthoredEvaluation (Machine attempt)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Relations RelationStep)
open NamesOnTheStep (Expr)
open RuleSyntax.Metagraph.Publication (Store)
open RootRewritesOnTheStep (encode numeral)

theorem outputs_of_attempt (m : Machine) (facts : List Fact) (i : Fin m.language.rewrites.length) (qs : List Call)
    (support : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs) (s : Pattern) :
    (IndexedQueryWitnesses.outputs facts m.language.rewrites[i] qs s).map Prod.snd =
      (attempt (provider facts) m.language s i).map Prod.snd := by
  let row := m.language.rewrites[i]
  have source := IndexedQueryWitnesses.erase_rule m.language facts row qs support i s 0
  have base : attempt (provider facts) m.language s i =
    (IndexedQueryWitnesses.alternatives facts row qs i s).map Prod.snd := by
    rw [source]
    simp only [attempt,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [base]
  simp [IndexedQueryWitnesses.alternatives,IndexedQueryWitnesses.outputs,row,List.map_flatMap,List.map_map,Function.comp_def]

/-- On a held table, erasing fact ordinals gives the actual guest attempt's
ordered list of endpoints. No quotient by equality of the endpoints is taken. -/
theorem full_source_word {O : Type} [DecidableEq O] (m : Machine) (fs : FactTable O) (st : Store O) (held : fs.Held st)
    (i : Fin m.language.rewrites.length) {qs program} (support : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs)
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some program)
    (data : ∀ f ∈ fs.facts, isDataList f.2 = true) {s : Pattern} (object : isData s = true) :
    (surviving fs st (body m.language.rewrites[i] qs) s).map Prod.snd =
      (attempt (provider fs.facts) m.language s i).map Prod.snd := by
  rw [full_table fs st held data support compiled object,outputs_of_attempt m fs.facts i qs support s]

/-- With the same index word, the ordinary indexed read rule on the
existing multiset Transform machine and the live addressed selector agree
on every answer whose required occurrences are held. -/
theorem surviving_iff_indexed {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O)
    {r : RewriteRule} {qs program} (support : IndexedQueryWitnesses.Supported r qs)
    (compiled : IndexedQueryCompiler.compile r.left r.right qs = some program)
    (data : ∀ f ∈ fs.facts, isDataList f.2 = true) (R : Relations) (ordinal : Nat) (origin : Expr)
    {s t : Pattern} (object : isData s = true) (ids : List Nat) :
    (ids,t) ∈ surviving fs st (body r qs) s ↔ fs.accepts st ids = true ∧
      ∃ output, RelationStep R (IndexedFactFirings.emit ordinal program.origin program.input program.output program.reads)
        (IndexedFactFirings.bag origin (encode s) fs.facts) output ∧
        IndexedFactFirings.edge ordinal (IndexedFactFirings.rowList (ids.map numeral)) origin (encode t) ∈ output := by
  rw [IndexedQueryCompiler.fires_exact compiled R ordinal fs.facts origin s t ids,accepts_iff,surviving_iff fs st data support compiled object ids,and_comm]

theorem zero_survivors {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) (a b s : Pattern) :
    surviving fs st ⟨a,b,[]⟩ s = (EvaluationStoredEquation.instances a b s).map (fun h => ([],h.2)) := by
  simp [surviving,empty_calls,List.filter_map,FactTable.accepts,FactTable.atIndices,Function.comp_def]

#print axioms full_source_word
#print axioms surviving_iff_indexed
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
