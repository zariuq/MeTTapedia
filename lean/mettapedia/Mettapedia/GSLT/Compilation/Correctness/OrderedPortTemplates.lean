module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSelectedRecords

/-!
# Open templates for relational fields

The same templates act on the displayed request, supplied answer,
matching presentation and instantiated request. An assignment of
ports is simultaneously substituted through the native binders of
each field. The independent field order may duplicate or omit a
source field. Every written template has a checked source arity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

open ContextSubstitution (substitute lift substitute_comp)
open Control.OperatorTemplates (slots)
open ContextSubstitution (Assignment)

structure Template (arity : Nat) where
  body : Pattern
  valid : body.isWellScopedAt arity

structure Scheme where
  arity : Nat
  fields : List (Template arity)

def Scheme.render (t : Scheme) (xs : List Pattern) :=
  t.fields.map fun field => substitute (slots xs) field.body

theorem Scheme.width (t : Scheme) (xs : List Pattern) :
    (t.render xs).length = t.fields.length := by simp [render]

theorem Scheme.natural (t : Scheme) (xs : List Pattern) (enough : xs.length = t.arity)
    (σ : Assignment) :
    t.render (xs.map (substitute σ)) = (t.render xs).map (substitute σ) := by
  rw [render,render,List.map_map]
  apply List.map_congr_left
  intro field _
  rw [Function.comp_apply,substitute_comp]
  apply ContextSubstitution.substitute_congr_of_isWellScopedAt _ field.valid
  intro i lt
  have inside : i < xs.length := by rwa [enough]
  simp [slots,List.getElem?_eq_getElem inside]

theorem Scheme.scoped {n : Nat} (t : Scheme) (xs : List Pattern)
    (enough : xs.length = t.arity) (inside : ∀ x ∈ xs, x.isWellScopedAt n) :
    ∀ x ∈ t.render xs, x.isWellScopedAt n := by
  intro x mem
  obtain ⟨field,_,rfl⟩ := List.mem_map.mp mem
  apply ContextSubstitution.substitute_wellScoped (source := t.arity) _ field.valid
  intro i bound
  have ok : i < xs.length := by rwa [enough]
  rw [slots,List.getElem?_eq_getElem ok,Option.getD_some]
  exact inside _ (List.getElem_mem ok)

structure Action where
  syntaxMap : Image
  fields : String → List Pattern → List Pattern
  accepts : String → List Pattern → Bool

namespace Action

def direct (f : Image) : Action := ⟨f,fun _ xs => xs.map f.plan.term,fun _ _ => true⟩

def templates (f : Image) (table : String → Option Scheme) : Action :=
  ⟨f,fun name xs =>
      let ys := xs.map f.plan.term
      match table name with
      | none => ys
      | some t => t.render ys,
    fun name xs => match table name with
      | none => true
      | some t => xs.length == t.arity⟩

def comp (f g : Action) : Action :=
  ⟨f.syntaxMap.comp g.syntaxMap,
    fun name xs => g.fields (f.syntaxMap.relation name) (f.fields name xs),
    fun name xs => f.accepts name xs && g.accepts (f.syntaxMap.relation name) (f.fields name xs)⟩

variable (f g : Action)

def use (u : RelationReads.Use) : RelationReads.Use :=
  ⟨f.syntaxMap.relation u.relation,f.fields u.relation u.request,f.fields u.relation u.result⟩

def query (q : Query) : Query :=
  ⟨f.use q.use,f.fields q.use.relation q.shown,
    Expansion.values f.syntaxMap.plan.term q.extra,f.fields q.use.relation q.filled⟩

def checks (q : Query) :=
  f.accepts q.use.relation q.use.request && f.accepts q.use.relation q.use.result &&
  f.accepts q.use.relation q.shown && f.accepts q.use.relation q.filled

theorem use_comp (u : RelationReads.Use) : (f.comp g).use u = g.use (f.use u) := rfl

theorem query_comp (q : Query) : (f.comp g).query q = g.query (f.query q) := by
  simp only [query,use_comp,show (f.comp g).syntaxMap = f.syntaxMap.comp g.syntaxMap from rfl,
    Image.comp,Plan.values_comp]
  rfl

theorem checks_comp (q : Query) :
    (f.comp g).checks q ↔ f.checks q ∧ g.checks (f.query q) := by
  simp only [checks,comp,query,use,Bool.and_eq_true]
  tauto

theorem natural (m : Image) (table : String → Option Scheme) (name : String)
    (xs : List Pattern) (valid : (templates m table).accepts name xs) (σ : Assignment) :
    (templates m table).fields name (xs.map (substitute σ)) =
      ((templates m table).fields name xs).map (substitute (m.plan.term ∘ σ)) := by
  have mapped : (xs.map (substitute σ)).map m.plan.term =
      (xs.map m.plan.term).map (substitute (m.plan.term ∘ σ)) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun x _ => m.plan.natural.substituteAt σ x)
  simp only [templates,mapped] at valid ⊢
  cases h : table name with
  | none => rfl
  | some t =>
    rw [h] at valid
    exact t.natural _ (by rw [List.length_map];exact beq_iff_eq.mp valid) _

#print axioms Scheme.scoped
#print axioms query_comp
#print axioms natural

end Action
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
