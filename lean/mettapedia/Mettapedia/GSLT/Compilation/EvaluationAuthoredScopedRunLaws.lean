module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedMenu
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedQueries

/-! # Invariants and observable termination of a live scoped session

Advancing retains the physical store occurrence set, preserves all other
labels and records both the chosen redex and its retained inner read. A
value is reported only when the corresponding physical occurrence is live
and decodes to the value recorded by the guest evaluator.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open EvaluationScopedSchemaTerms (toFamily)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (AnswerDemand)
open Control.FairOccurrenceEnumeration
variable {p : Compiled}

theorem Session.step_effect {w z : Session p} {o : Nat} {can : Write Nat → Bool} {h : Occurrence Nat}
    (advanced : (h,z) ∈ w.advance o can) :
    z.table = w.table ∧ z.store.live = w.store.live ∧
      (∀ j, j ≠ o → z.store.label j = w.store.label j ∧ z.objects[j]? = w.objects[j]?) ∧
      ∃ old body, z.knowledge = w.knowledge ++ [(old,old),(body,body)] := by
  obtain ⟨sort,s,at_,offered,rfl⟩ := (Session.advance_iff w o can h z).mp advanced
  have membership : h ∈ p.events w.table sort s w.store o w.knowledge can := by simpa [Session.offers,at_] using offered
  obtain ⟨path,focus,_,row,_,t,_,e,_,_⟩ := (Compiled.event_origin ..).mp membership
  obtain ⟨ctx,red,q,_,_,_,_,_,_,_,state,_⟩ := row.code.physical_event _ _ _ _ _ _ _ _ e
  refine ⟨rfl,?_,?_,?_⟩
  · change h.event.state.present = w.store.live
    rw [state]; rfl
  · intro j diff
    refine ⟨?_,List.getElem?_set_ne (by omega)⟩
    change h.event.state.label j = w.store.label j
    rw [state]
    exact Function.update_of_ne diff ..
  · change ∃ a b, h.event.state.knowledge = w.knowledge ++ [(a,a),(b,b)]
    rw [state]; exact ⟨_,_,rfl⟩

theorem Session.preserves_knowledge {w z : Session p} {o : Nat} {can : Write Nat → Bool} {h : Occurrence Nat}
    (advanced : (h,z) ∈ w.advance o can) (ok : consistent? w.knowledge = true) : consistent? z.knowledge = true := by
  obtain ⟨_,_,_,a,b,eq⟩ := Session.step_effect advanced
  simp [eq,consistent?,List.all_append] at ok ⊢
  exact ok

theorem Session.published_iff (w : Session p) (o : Nat) (v : Pattern) :
    w.value? o = some v ↔ ∃ sort t, w.objects[o]? = some (sort,v) ∧ p.machine.spec.declaration.isValue v = true ∧
      WorldObjects.object? (effective p.machine.language) sort v = some t ∧ o ∈ w.store.live ∧
      consistent? w.knowledge = true ∧ w.store.label o = WorldObjects.tree w.table t := by
  cases h : w.objects[o]? with
  | none => simp [Session.value?,WorldObjects.value?,WorldObjects.valueAt?,h]
  | some cell =>
    rcases cell with ⟨sort,s⟩
    cases value : p.machine.spec.declaration.isValue s <;>
      cases t : WorldObjects.object? (effective p.machine.language) sort s <;>
      simp [Session.value?,WorldObjects.value?,WorldObjects.valueAt?,h,value,t,guard,Option.bind_eq_some_iff] <;> grind

/-- Each layer includes all authorized derivation occurrences of that
length. A finite budget and an empty answer word can coexist with a live
frontier. -/
theorem Session.eventual_iff (w : Session p) (o : Nat) (can : Write Nat → Bool) (v : Pattern) :
    (∃ rounds, v ∈ (w.ask o can .all rounds).answers) ↔
      ∃ n z, AtDepth (fun a b : Session p => ∃ h, (h,b) ∈ a.advance o can) [w] n z ∧ z.value? o = some v := by
  have one (a b : Session p) : b ∈ Session.next o can a ↔ ∃ h, (h,b) ∈ a.advance o can := by
    simp [Session.next,List.mem_map,Prod.exists]
  simpa only [Session.ask_exact,AnswerDemand.observe] using eventually_iff (Session.next o can) one (Session.value? o) [w] v

#print axioms Session.step_effect
#print axioms Session.eventual_iff
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
