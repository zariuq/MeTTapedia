module

public import Mettapedia.GSLT.LanguageDef.SchemaAssembly
public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement

/-!
# Typed expressions in contextual argument positions

An operand is a term of the language, possibly with further applications
of contextual formals. A positive-arity formal takes its entire ordered
argument list. A member bound by a local quantifier shadows that formal
and reads as an ordinary variable. The two spellings are projections of
one signature, so the variable still has one contextual assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open WellSorted (FreeTypeContext MatchesParameterRepresentation parameterType? UsesBareCollection)
open EquationSemantics (BinderScope)
open DeclaredSchemaTyping (ArgumentsTyped)

variable {l : LanguageDef.Source} {f : FreeTypeContext} {D : BinderScope}
  {locals : List String} {Γ : List TypeExpr} {s : TypeExpr}

/-- A read of the formal arguments in their actual object context. -/
def SpineTerms (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) (locals : List String)
    (Δ : List TypeExpr) (xs : List Pattern) (ds : List TypeExpr) : Prop :=
  ∃ args : Arguments l f D (ds.map fun a => ([],a)) Δ,
    renderArgs (some locals) args = some xs

theorem arguments : ∀ {xs : List Pattern} {ds : List TypeExpr}, ArgumentsTyped Γ xs ds →
    SpineTerms l f D locals Γ xs ds
  | [],[],.nil => ⟨.nil,rfl⟩
  | _ :: _,_ :: _,.cons ⟨i,rfl,slot⟩ tail => by
    obtain ⟨v,rfl⟩ := variable_exists slot
    obtain ⟨vs,h⟩ := arguments tail
    refine ⟨.cons (.var v) vs,?_⟩
    change (renderArgs (some locals) vs).bind
      (fun ts => some (Pattern.bvar (BindingSyntax.variableIndex v) :: ts)) = _
    rw [h]; rfl

/-- A bare variable supplies its lexical arguments implicitly. -/
structure Bare (f : FreeTypeContext) (D : BinderScope) (locals : List String)
    (Γ : List TypeExpr) (x : String) (s : TypeExpr) : Prop where
  declared : f x = some s
  localOrNullary : x ∈ locals ∨ D x = []
  scope : D x <:+ Γ

inductive Tail (f : FreeTypeContext) (D : BinderScope) (locals : List String)
    (Γ : List TypeExpr) (k : CollType) (s : TypeExpr) : Option String → Prop where
  | none : Tail f D locals Γ k s none
  | some {x} (u : Bare f D locals Γ x (.collection k s)) : Tail f D locals Γ k s (some x)

mutual
inductive Operand (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) (locals : List String) :
    List TypeExpr → Pattern → TypeExpr → Prop where
  | bvar {Γ : List TypeExpr} {i : Nat} {s : TypeExpr} (v : Γ[i]? = some s) :
      Operand l f D locals Γ (.bvar i) s
  | fvar {Γ x s} (v : Bare f D locals Γ x s) : Operand l f D locals Γ (.fvar x) s
  | invoke {Γ x xs t} (slot : f x = some t) (outer : x ∉ locals) (positive : D x ≠ [])
      (actual : Operands l f D locals Γ xs (D x)) :
      Operand l f D locals Γ (.apply Pattern.evalHead (.fvar x :: xs)) t
  | constructor {Γ xs} {r : GrammarRule} (present : r ∈ l.terms)
      (ordinary : ¬ UsesBareCollection r) (named : r.label ≠ Pattern.evalHead)
      (fields : OperandFields l f D locals Γ xs r.params) :
      Operand l f D locals Γ (.apply r.label xs) (.base r.category)
  | lambda {Γ x t a b} (body : Operand l f D locals (a :: Γ) t b) :
      Operand l f D locals Γ (.lambda x t) (.arrow a b)
  | multi {Γ n names t a b} (body : Operand l f D locals (List.replicate n a ++ Γ) t b) :
      Operand l f D locals Γ (.multiLambda n names t) (.arrow (.multiBinder a) b)
  | subst {Γ t v a b} (body : Operand l f D locals (a :: Γ) t b)
      (value : Operand l f D locals Γ v a) : Operand l f D locals Γ (.subst t v) b
  | collection {Γ k xs tail s} (values : Operands l f D locals Γ xs (List.replicate xs.length s))
      (rest : Tail f D locals Γ k s tail) : Operand l f D locals Γ (.collection k xs tail) (.collection k s)
  | carrier {Γ k xs tail s x} {r : GrammarRule} (present : r ∈ l.terms)
      (shape : r.bareParams = [.simple x (.collection k s)])
      (values : Operands l f D locals Γ xs (List.replicate xs.length s))
      (rest : Tail f D locals Γ k s tail) : Operand l f D locals Γ (.collection k xs tail) (.base r.category)

inductive Operands (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) (locals : List String) :
    List TypeExpr → List Pattern → List TypeExpr → Prop where
  | nil {Γ : List TypeExpr} : Operands l f D locals Γ [] []
  | cons {Γ x xs s ss} (head : Operand l f D locals Γ x s)
      (tail : Operands l f D locals Γ xs ss) :
      Operands l f D locals Γ (x :: xs) (s :: ss)

inductive OperandFields (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) (locals : List String) :
    List TypeExpr → List Pattern → List TermParam → Prop where
  | nil {Γ : List TypeExpr} : OperandFields l f D locals Γ [] []
  | cons {Γ param x xs s ps}
      (shape : MatchesParameterRepresentation param x) (sort : parameterType? param = some s)
      (head : Operand l f D locals Γ x s)
      (tail : OperandFields l f D locals Γ xs ps) :
      OperandFields l f D locals Γ (x :: xs) (param :: ps)
end

theorem Bare.reads {x : String} (h : Bare f D locals Γ x s) :
    ∃ z, Built l f D (.operand locals) Γ (.fvar x) s z := by
  obtain ⟨args,r⟩ := arguments (l := l) (f := f) (D := D) (locals := locals)
    (CaptureDeclaredAgreement.argumentsTyped_captureSpine h.scope)
  refine ⟨_,formal h.declared args,?_,rfl⟩
  rcases h.localOrNullary with here | nullary
  · simp [formal,render,Style.spelling,here]
  · simp [formal,render,Style.spelling,nullary]

theorem Tail.reads {k tail} (h : Tail f D locals Γ k s tail) :
    ∃ z, BuiltRest l f D (.operand locals) Γ k s tail z := by
  cases h with
  | none => exact ⟨[],rfl⟩
  | some proof =>
    obtain ⟨z,ok⟩ := proof.reads (l := l)
    exact ⟨z,ok.realized⟩

theorem SpineTerms.built {xs : List Pattern}
    (terms : SpineTerms l f D locals Γ xs (List.replicate xs.length s)) :
    ∃ z, BuiltElements l f D (.operand locals) Γ xs s z := by
  unfold SpineTerms at terms
  rw [List.map_replicate] at terms
  obtain ⟨as,h⟩ := terms
  exact ⟨_,as,h,rfl⟩

theorem invocation {x : String} {xs : List Pattern}
    (slot : f x = some s) (outer : x ∉ locals) (positive : D x ≠ [])
    (values : SpineTerms l f D locals Γ xs (D x)) :
    ∃ z, Built l f D (.operand locals) Γ (.apply Pattern.evalHead (.fvar x :: xs)) s z := by
  obtain ⟨args,ok⟩ := values
  refine ⟨_,formal slot args,?_,rfl⟩
  simp [formal,render,Style.spelling,outer,positive]
  change (renderArgs (some locals) args).bind
    (fun ys => some (Pattern.apply Pattern.evalHead (.fvar x :: ys))) = _
  rw [ok]; rfl

theorem more {x : Pattern} {xs : List Pattern} {ts : List TypeExpr}
    (h : ∃ z, Built l f D (.operand locals) Γ x s z)
    (tail : SpineTerms l f D locals Γ xs ts) :
    SpineTerms l f D locals Γ (x :: xs) (s :: ts) := by
  obtain ⟨_,b⟩ := h
  obtain ⟨t,ht,_⟩ := b.realized
  obtain ⟨args,ha⟩ := tail
  refine ⟨.cons t args,?_⟩
  change (render (some locals) t).bind
    (fun p => (renderArgs (some locals) args).bind fun ps => some (p :: ps)) = _
  change render (some locals) t = some x at ht
  rw [ht,ha]; rfl

theorem Operands.reconstruct {xs ds} (typed : Operands l f D locals Γ xs ds) :
    SpineTerms l f D locals Γ xs ds := by
  refine Operands.rec
    (motive_1 := fun Δ p a _ => ∃ z, Built l f D (.operand locals) Δ p a z)
    (motive_2 := fun Δ ps ts _ => SpineTerms l f D locals Δ ps ts)
    (motive_3 := fun Δ ps params _ => ∃ z, BuiltFields l f D (.operand locals) Δ ps params z)
    (fun v => ⟨_,bvar v⟩)
    (fun v => v.reads)
    (fun slot outer positive _ ih => invocation slot outer positive ih)
    ?_ ?_ ?_ ?_ ?_ ?_
    ⟨.nil,rfl⟩ (fun _ _ h t => more h t)
    ⟨_,noFields⟩ ?_ typed
  · intro _ _ _ member ordinary _ _ ih
    obtain ⟨index⟩ := (alias_iff _).mpr member
    obtain ⟨_,fields⟩ := ih
    exact ⟨_,construct index ordinary fields⟩
  · intro _ _ _ _ _ _ ih
    obtain ⟨_,body⟩ := ih
    exact ⟨_,lambda body⟩
  · intro _ _ _ _ _ _ _ ih
    obtain ⟨_,body⟩ := ih
    exact ⟨_,multi body⟩
  · intro _ _ _ _ _ _ _ ih iv
    obtain ⟨_,body⟩ := ih
    obtain ⟨_,value⟩ := iv
    exact ⟨_,substitution body value⟩
  · intro _ _ _ _ _ _ tail ih
    obtain ⟨_,values⟩ := ih.built
    obtain ⟨_,rest⟩ := tail.reads (l := l)
    exact ⟨_,collection values rest⟩
  · intro _ _ _ _ _ _ _ present shape _ tail ih
    obtain ⟨index⟩ := (alias_iff _).mpr present
    obtain ⟨_,values⟩ := ih.built
    obtain ⟨_,rest⟩ := tail.reads (l := l)
    exact ⟨_,bare index shape values rest⟩
  · intro _ _ _ _ _ _ shape sort _ _ ih rest
    obtain ⟨_,head⟩ := ih
    obtain ⟨_,tail⟩ := rest
    exact ⟨_,nextField shape sort head tail⟩

theorem Operands.length {xs ds} (h : Operands l f D locals Γ xs ds) : xs.length = ds.length := by
  induction xs generalizing ds with
  | nil => cases h; rfl
  | cons _ xs ih =>
    cases h with
    | cons _ tail => exact congrArg Nat.succ (ih tail)

theorem Operand.bare_iff {x : String} :
    Operand l f D locals Γ (.fvar x) s ↔ Bare f D locals Γ x s := by
  constructor
  · intro h
    cases h with
    | fvar h => exact h
  · exact .fvar

theorem Operand.applied_iff {x : String} {xs : List Pattern} :
    Operand l f D locals Γ (.apply Pattern.evalHead (.fvar x :: xs)) s ↔
      f x = some s ∧ x ∉ locals ∧ D x ≠ [] ∧ Operands l f D locals Γ xs (D x) := by
  constructor
  · intro h
    generalize shape : Pattern.apply Pattern.evalHead (.fvar x :: xs) = p at h
    cases h <;> try contradiction
    case invoke =>
      cases shape
      exact ⟨by assumption,by assumption,by assumption,by assumption⟩
    case constructor present ordinary named fields =>
      exact absurd (Pattern.apply.inj shape).1.symm named
  · rintro ⟨slot,outer,positive,args⟩
    exact .invoke slot outer positive args

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.Operands.reconstruct
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.Operand.applied_iff
