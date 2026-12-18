module

public import Mettapedia.GSLT.Compilation.Correctness.DefinitionSubstitution
public import Mettapedia.GSLT.Control.OperatorTemplates

/-!
# An inference at formal arguments

A rule with distinct parameters at the head and no premises can be
run once on its open tuple of variables. Every actual application is
a substitution instance of that one computation. The right side
may use its parameters beneath binders, use them several times, or
compute an explicit substitution. The parameter order is recovered
from the actual matcher.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ContextSubstitution (Assignment substitute substituteList_eq_map)
open EquationClosure (ordinary)
open Control.OperatorTemplates (slots)
open Expansion (at_head values values_id formal binderFree_sites)

structure Shape (r : RewriteRule) where
  operator : String
  parameters : List String
  head : r.left = .apply operator (parameters.map .fvar)
  distinct : parameters.Nodup
  bindings : r.bindings = none
  premises : r.premises = []
  scope : r.right.isWellScopedAt 0
  closed : r.right.restFree

def read (r : RewriteRule) : Option (Shape r) := do
  let .apply c args := r.left | none
  let names ← args.mapM (fun x => match x with | .fvar name => some name | _ => none)
  if ok : r.left = .apply c (names.map .fvar) ∧ names.Nodup ∧ r.bindings = none ∧
      r.premises = [] ∧ r.right.isWellScopedAt 0 ∧ r.right.restFree then
    return ⟨c,names,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2⟩
  else none

def run (r : RewriteRule) (x : Pattern) : Option Pattern := do
  let [bs] := Inputs.schematic.matchLeft r x | none
  ruleReduct? r bs .schematic

variable {r : RewriteRule} (h : Shape r)

theorem Shape.reading (x : Pattern) :
    Inputs.schematic.matchLeft r x = ordinary .schematic (.apply h.operator (h.parameters.map .fvar)) x := by
  simp only [Inputs.matchLeft,Inputs.equality,Inputs.leftValue,h.bindings,ordinary,h.head]

theorem Shape.reduct (bs : Bindings) :
    ruleReduct? r bs .schematic =
      some (applyBindingsScoped (Inputs.schematic.sitesOf
        (.apply h.operator (h.parameters.map .fvar)) []) bs 0 r.right) := by
  have keep := keepsCaptures_of_binderFree (binderFree_sites h.operator h.parameters) r.right
  simp only [ruleReduct?,h.bindings,Inputs.sites,h.premises,h.head,dependencySites,
    List.isEmpty_nil,ite_true,applyBindingsMoved?_of_keepsCaptures keep]

theorem Shape.inputs {x : Pattern} {bs : Bindings} (hit : bs ∈ Inputs.schematic.matchLeft r x) :
    ∃ args, x = .apply h.operator args ∧ args.length = h.parameters.length := by
  rw [h.reading] at hit
  cases x <;> simp only [ordinary,matchPatternReading] at hit <;> try contradiction
  split at hit
  · rename_i op args eq
    obtain ⟨name,len⟩ := Bool.and_eq_true_iff.mp eq
    rw [List.length_map] at len
    exact ⟨args,by rw [beq_iff_eq.mp name],(beq_iff_eq.mp len).symm⟩
  · contradiction

include h in
theorem run_iff (x y : Pattern) :
    run r x = some y ↔
      ∃ bs ∈ Inputs.schematic.matchLeft r x, ruleReduct? r bs .schematic = some y := by
  constructor
  · intro p
    unfold run at p
    split at p
    · rename_i bs found
      exact ⟨bs,found ▸ List.mem_singleton_self _,p⟩
    · contradiction
  · rintro ⟨bs,hit,out⟩
    obtain ⟨args,rfl,len⟩ := h.inputs hit
    obtain ⟨ψ,_,exactly⟩ := at_head _ _ args h.distinct len
    have read := exactly id
    rw [List.map_id,values_id] at read
    rw [h.reading,read,List.mem_singleton] at hit
    subst bs
    simp only [run,h.reading,read,out]

theorem Shape.diagram (args : List Pattern) (len : args.length = h.parameters.length) :
    ∃ y, run r (.apply h.operator args) = some y ∧
      ∀ σ, run r (.apply h.operator (args.map (substitute σ))) = some (substitute σ y) := by
  obtain ⟨bs,order,one⟩ := at_head h.operator _ args h.distinct len
  have base := one id
  rw [List.map_id,values_id] at base
  refine ⟨applyBindingsScoped (Inputs.schematic.sitesOf
    (.apply h.operator (h.parameters.map .fvar)) []) bs 0 r.right,?_,?_⟩
  · unfold run
    rw [h.reading,base]
    exact h.reduct bs
  · intro σ
    unfold run
    rw [h.reading,one]
    have answer := h.reduct (values (substitute σ) bs)
    rw [Expansion.substitution (formal h.operator h.parameters order) σ 0 _ h.scope h.closed,
      ContextSubstitution.lift_zero] at answer
    exact answer

include h in
theorem natural {x y : Pattern} (yes : run r x = some y) (σ : Assignment) :
    run r (substitute σ x) = some (substitute σ y) := by
  obtain ⟨bs,hit,_⟩ := (run_iff h _ _).mp yes
  obtain ⟨args,rfl,len⟩ := h.inputs hit
  obtain ⟨v,base,all⟩ := h.diagram args len
  obtain rfl := Option.some.inj (yes.symm.trans base)
  rw [substitute,substituteList_eq_map,all]

def Shape.subject : Pattern :=
  .apply h.operator ((List.range h.parameters.length).map Pattern.bvar)

theorem Shape.generic : ∃ y, run r h.subject = some y := by
  obtain ⟨y,p,_⟩ := h.diagram ((List.range h.parameters.length).map Pattern.bvar) (by simp)
  exact ⟨y,p⟩

theorem Shape.factor {x y : Pattern} (yes : run r x = some y) :
    ∃ σ u, run r h.subject = some u ∧ substitute σ h.subject = x ∧ substitute σ u = y := by
  obtain ⟨bs,hit,_⟩ := (run_iff h _ _).mp yes
  obtain ⟨args,rfl,len⟩ := h.inputs hit
  obtain ⟨u,ok⟩ := h.generic
  have chosen : substitute (slots args) h.subject = .apply h.operator args := by
    simp only [Shape.subject,substitute,substituteList_eq_map,List.map_map]
    congr 1
    apply List.ext_getElem (by simp [len])
    intro j valid inside
    simp [Function.comp_def,substitute,slots,List.getElem?_eq_getElem inside]
  refine ⟨slots args,u,ok,chosen,?_⟩
  have same := natural h ok (slots args)
  rw [chosen,yes] at same
  exact Option.some.inj same.symm

#print axioms natural
#print axioms Shape.factor

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
