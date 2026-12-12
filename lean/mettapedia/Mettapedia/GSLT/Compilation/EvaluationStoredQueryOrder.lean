module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQuerySource

/-! # Exact order of the physical receipt stream -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call provider)
open Control.AuthoredEvaluation (Machine attempt)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication (Store)
open Mettapedia.Machines.Refocusing (Context)

variable {O : Type} [DecidableEq O]

theorem offered_word {m : Machine} (tables : Tables O m.language) (st : Store O) (i : Fin m.language.rewrites.length)
    (o : O) {k : m.spec.declaration.signature.Kind} (ctx : Context m.spec.declaration.signature () k)
    (red : Pattern) (data : isData red = true) (s : Schema) :
    (offered (m := m) tables st i o ctx red s).map (fun r => (r.indices,r.answer)) = surviving tables.facts st s red := by
  let src := surviving tables.facts st s red
  let make := fun (pair : List Nat × Pattern) => (tables.facts.atIndices pair.1).map
    (fun reads => record (m := m) tables i o ctx red s pair.1 reads pair.2)
  have project (word : List (List Nat × Pattern)) (sub : word ⊆ src) :
      (word.filterMap make).map (fun r => (r.indices,r.answer)) = word := by
    induction word with
    | nil => rfl
    | cons h t ih =>
      have valid := (List.mem_filter.mp (sub List.mem_cons_self)).2
      obtain ⟨selected,registered,_⟩ := (accepts_iff tables.facts st h.1).mp valid
      have read := (atIndices_iff ..).mpr registered
      simp only [List.filterMap_cons,make,read,Option.map_some,List.map_cons]
      change h :: _ = _
      rw [ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))]
  unfold offered; rw [ite_eq_left data]
  exact project src (fun _ h => h)

theorem issued_word_of_selected {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) {qs}
    (admission : eligible tables st o s = true) (read : readSchema? tables st i = some (body m.language.rewrites[i] qs))
    {k : m.spec.declaration.signature.Kind} {ctx : Context m.spec.declaration.signature () k} {red : m.spec.declaration.signature.Redex k}
    (chosen : m.spec.declaration.decompose () s = .redex ctx red) (object : isData red.1 = true) :
    (issueOne m tables st o s i).map (fun r => (r.indices,r.answer)) = surviving tables.facts st (body m.language.rewrites[i] qs) red.1 := by
  rw [issueOne,ite_eq_left admission,chosen,read]
  exact offered_word tables st i o ctx red.1 object _

theorem issued_order {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) {qs} (supported : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs) :
    ((issueOne m tables st o s i).map Receipt.indices).Pairwise (List.Lex (· < ·)) := by
  by_cases a : eligible tables st o s = true
  · cases h : readSchema? tables st i with
    | none => unfold issueOne; rw [ite_eq_left a,h]; cases m.spec.declaration.decompose () s <;> exact .nil
    | some schema =>
      obtain ⟨rfl,_⟩ := (readSchema_iff tables st i qs (supported_calls supported) schema).mp h
      cases chosen : m.spec.declaration.decompose () s with
      | value _ | blocked _ => unfold issueOne; rw [ite_eq_left a,chosen]; exact .nil
      | redex ctx red =>
        cases obj : isData red.1 with
        | false =>
          unfold issueOne; rw [ite_eq_left a,chosen,h]
          change ((offered (m := m) tables st i o ctx red.1 _).map _).Pairwise _
          simp [offered,obj]
        | true =>
          have word := issued_word_of_selected tables st o s i a h chosen obj
          have keys := congrArg (List.map Prod.fst) word
          have exactKeys : (issueOne m tables st o s i).map Receipt.indices = (surviving tables.facts st (body m.language.rewrites[i] qs) red.1).map Prod.fst := by
            simpa only [List.map_map,Function.comp_def] using keys
          rw [exactKeys]
          exact List.pairwise_map.mpr (surviving_order tables.facts st _ qs supported red.1)
  · unfold issueOne; rw [ite_eq_right a]; exact .nil

#print axioms issued_order
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
