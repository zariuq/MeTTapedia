module

public import Mettapedia.SetTheory.Hyperuniverse.ComprehensionTerms
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Scoped forms of closed positive comprehension

Parameters must themselves have closed readings. A reference to the
outer variable inside a parameter is not a constant of the new class.
Use the binding-normalized forms of the source grammar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.Comprehension

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.SetTheory.Hyperuniverse.PositiveTests

mutual
def write : Expression → Pattern
  | .empty => .apply "EmptySet" []
  | .pair a b => .apply "PairSet" [write a,write b]
  | .union a => .apply "Union" [write a]
  | .collect p => .apply "Collect" [.lambda none (body p)]
termination_by structural t => t

def body : Query Expression → Pattern
  | .all => .apply "Same" [.bvar 0,.bvar 0]
  | .self => .apply "In" [.bvar 0,.bvar 0]
  | .equal x => .apply "Same" [.bvar 0,write x]
  | .inside x => .apply "In" [.bvar 0,write x]
  | .contains x => .apply "In" [write x,.bvar 0]
  | .both p q => .apply "Both" [body p,body q]
  | .either p q => .apply "Either" [body p,body q]
termination_by structural q => q
end

mutual
def read : Pattern → Option Expression
  | .apply "EmptySet" [] => some .empty
  | .apply "PairSet" [x,y] => return .pair (← read x) (← read y)
  | .apply "Union" [x] => return .union (← read x)
  | .apply "Collect" [.lambda none t] => return .collect (← predicate t)
  | _ => none
termination_by structural x => x

def predicate : Pattern → Option (Query Expression)
  | .apply "Same" [.bvar 0,.bvar 0] => some .all
  | .apply "In" [.bvar 0,.bvar 0] => some .self
  | .apply "Same" [.bvar 0,x] => return .equal (← read x)
  | .apply "In" [.bvar 0,x] => return .inside (← read x)
  | .apply "In" [x,.bvar 0] => return .contains (← read x)
  | .apply "Both" [a,b] => return .both (← predicate a) (← predicate b)
  | .apply "Either" [a,b] => return .either (← predicate a) (← predicate b)
  | _ => none
termination_by structural x => x
end

private theorem not_var (p : Expression) : write p ≠ .bvar 0 := by
  cases p <;> simp [write]

theorem read_write (e : Expression) : read (write e) = some e := by
  induction e using Expression.rec (motive_2 := fun q => predicate (body q) = some q) with
  | empty => rfl
  | pair a b ha hb => simp [read,write,ha,hb]
  | union a ha => simp [read,write,ha]
  | collect q h => simp [read,write,h]
  | all | self => rfl
  | equal a h | inside a h | contains a h => simp [predicate,body,not_var,h]
  | both _ _ ha hb | either _ _ ha hb => simp [predicate,body,ha,hb]

theorem read_body (p : Query Expression) : predicate (body p) = some p := by
  induction p with
  | all | self => rfl
  | equal a | inside a | contains a => simp [predicate,body,not_var,read_write]
  | both _ _ ha hb | either _ _ ha hb => simp [predicate,body,ha,hb]

mutual
theorem write_read (x : Pattern) (p : Expression) (ok : read x = some p) :
    write p = x := by
  unfold read at ok
  split at ok
  · cases ok; rfl
  · rename_i a b
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,v,hv,rfl⟩ := ok
    rw [write,write_read a u hu,write_read b v hv]
  · rename_i a
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,rfl⟩ := ok
    rw [write,write_read a u hu]
  · rename_i t
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,rfl⟩ := ok
    rw [write,body_predicate t u hu]
  · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp_wf; omega

theorem body_predicate (x : Pattern) (p : Query Expression) (ok : predicate x = some p) :
    body p = x := by
  unfold predicate at ok
  split at ok
  · cases ok; rfl
  · cases ok; rfl
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,rfl⟩ := ok
    rw [body,write_read _ u hu]
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,rfl⟩ := ok
    rw [body,write_read _ u hu]
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,rfl⟩ := ok
    rw [body,write_read _ u hu]
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,v,hv,rfl⟩ := ok
    rw [body,body_predicate _ u hu,body_predicate _ v hv]
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,v,hv,rfl⟩ := ok
    rw [body,body_predicate _ u hu,body_predicate _ v hv]
  · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp_wf; omega
end

end Mettapedia.Tools.Formats.GSLT.Comprehension
