module

public import Mettapedia.OSLF.MeTTaIL.OrderedQueries

/-!
# Conditions of a checked declaration

A condition has a telescope of quantified members and a single leaf.
The leaf is an ordinary step, a step at specified binder sorts or a
relation request. Terms retain their binding syntax. A rewritten rule
and either orientation of an equation share one clause representation.

The forward projection is onto exactly the fragment of the authored
grammar without primitive name tests. Reading the same declaration
under a different private relation namespace can change its meaning,
so the namespace belongs to the enclosing checked language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OrderedQueries

open Syntax

structure Condition where
  members : List (String × String)
  call : (Pattern × Pattern) ⊕ ScopedStepPremise ⊕ (String × List Pattern)

namespace Condition

def issue (k : Nat) : Premise → Condition
  | .congruence s t => ⟨[],.inl (s,t)⟩
  | .scopedStep p => ⟨[],.inr (.inl p)⟩
  | .relationQuery name args => ⟨[],.inr (.inr (name,args))⟩
  | .freshness c => ⟨[],.inr (.inr (key k c.varName,[c.term]))⟩
  | .forAll xs x p =>
    let body := issue k p
    {body with members := (xs,x) :: body.members}

def premise (q : Condition) : Premise :=
  let leaf := match q.call with
    | .inl (s,t) => Premise.congruence s t
    | .inr (.inl p) => .scopedStep p
    | .inr (.inr (name,args)) => .relationQuery name args
  q.members.foldr (fun b p => .forAll b.1 b.2 p) leaf

theorem emit (k : Nat) (p : Premise) : (issue k p).premise = lower k p := by
  induction p with
  | forAll xs x body ih => exact congrArg (Premise.forAll xs x) ih
  | _ => rfl

/-- Distinct instructions always have distinct projected syntax. -/
theorem recover (k : Nat) (q : Condition) : issue k q.premise = q := by
  obtain ⟨members,call⟩ := q
  induction members with
  | nil => rcases call with ⟨s,t⟩ | (p | ⟨name,args⟩) <;> rfl
  | cons pair tail ih =>
    obtain ⟨xs,x⟩ := pair
    exact congrArg (fun r : Condition => {r with members := (xs,x)::r.members}) ih

theorem guard_free (q : Condition) : guardFree q.premise := by
  obtain ⟨members,call⟩ := q
  induction members with
  | nil => rcases call with ⟨s,t⟩ | (p | ⟨name,args⟩) <;> rfl
  | cons _ _ ih => exact ih

theorem representable (p : Premise) :
    (∃ q : Condition, q.premise = p) ↔ guardFree p := by
  constructor
  · rintro ⟨q,rfl⟩
    exact q.guard_free
  · intro h
    refine ⟨issue 0 p,?_⟩
    rw [emit]
    induction p with
    | freshness => contradiction
    | forAll xs x body ih => exact congrArg (Premise.forAll xs x) (ih h)
    | _ => rfl

end Condition

structure Clause where
  name : String
  typeContext : List (String × TypeExpr)
  conditions : List Condition
  left : Pattern
  right : Pattern
  bindings : Option RuleBindingSpec

namespace Clause

def ofRule (k : Nat) (r : RewriteRule) : Clause :=
  ⟨r.name,r.typeContext,r.premises.map (Condition.issue k),r.left,r.right,r.bindings⟩

def ofLaw (k : Nat) (e : Equation) : Clause :=
  ⟨e.name,e.typeContext,e.premises.map (Condition.issue k),e.left,e.right,e.bindings⟩

def rewrite (r : Clause) : RewriteRule :=
  ⟨r.name,r.typeContext,r.conditions.map Condition.premise,r.left,r.right,r.bindings⟩

def equation (r : Clause) : Equation :=
  ⟨r.name,r.typeContext,r.conditions.map Condition.premise,r.left,r.right,r.bindings⟩

theorem project_rule (k : Nat) (r : RewriteRule) : (ofRule k r).rewrite = rule k r := by
  simp only [rewrite,ofRule,List.map_map,Function.comp_def,Condition.emit,rule]

theorem project_law (k : Nat) (e : Equation) : (ofLaw k e).equation = law k e := by
  simp only [equation,ofLaw,List.map_map,Function.comp_def,Condition.emit,law]

theorem recover_rule (k : Nat) (r : Clause) : ofRule k r.rewrite = r := by
  simp [ofRule,rewrite,List.map_map,Function.comp_def,Condition.recover]

theorem recover_law (k : Nat) (r : Clause) : ofLaw k r.equation = r := by
  simp [ofLaw,equation,List.map_map,Function.comp_def,Condition.recover]

end Clause

private theorem fixed {k : Nat} {p : Premise} (clean : guardFree p) : lower k p = p := by
  induction p with
  | freshness => contradiction
  | forAll xs x body ih => exact congrArg (Premise.forAll xs x) (ih clean)
  | _ => rfl

theorem already_lowered {l : LanguageDef} (clean : noPrimitive l) (k : Nat) : language k l = l := by
  simp only [noPrimitive,Bool.and_eq_true,List.all_eq_true] at clean
  have rs : l.rewrites.map (rule k) = l.rewrites := by
    refine List.map_eq_self_iff.mpr fun r hr => ?_
    have ps : r.premises.map (lower k) = r.premises :=
      List.map_eq_self_iff.mpr fun p hp => fixed (clean.1 r hr p hp)
    simp only [rule,ps]
  have es : l.equations.map (law k) = l.equations := by
    refine List.map_eq_self_iff.mpr fun e he => ?_
    have ps : e.premises.map (lower k) = e.premises :=
      List.map_eq_self_iff.mpr fun p hp => fixed (clean.2 e he p hp)
    simp only [law,ps]
  simp only [language,rs,es]

#print axioms Condition.representable
#print axioms Condition.recover
#print axioms Clause.project_rule
#print axioms Clause.project_law

end Mettapedia.OSLF.MeTTaIL.OrderedQueries
