module

public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mathlib.Data.List.Basic

/-! # Consistent sort requirements on free names and loose indices

Conjunction threads one assignment through successive checks. Disjunction
keeps alternative grammar readings separate. A requirement records a sort
on first use and checks that same sort on every later use.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.OpenSortChecking

open Mettapedia.OSLF.MeTTaIL.Syntax

inductive Key where
  | free (name : String)
  | loose (index : Nat)
  deriving DecidableEq
abbrev Store := List (Key × TypeExpr)
abbrev Assignment := Key → Option TypeExpr

inductive Constraint where
  | test (passes : Bool)
  | hasSort (key : Key) (expected : TypeExpr)
  | both (left right : Constraint)
  | either (left right : Constraint)

namespace Constraint

def holds (a : Assignment) : Constraint → Bool
  | .test b => b
  | .hasSort k t => a k == some t
  | .both p q => p.holds a && q.holds a
  | .either p q => p.holds a || q.holds a

def choose {α : Type*} (f : α → Constraint) : List α → Constraint
  | [] => .test false
  | x :: xs => .either (f x) (choose f xs)

theorem holds_choose {α : Type*} (a : Assignment) (f : α → Constraint) (xs : List α) :
    (choose f xs).holds a = xs.any (fun x => (f x).holds a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [choose, holds, List.any_cons, ih]

/-- A failed syntactic guard avoids constructing its dependent subcheck. -/
def guard (allowed : Bool) (subcheck : Unit → Constraint) : Constraint :=
  if allowed then subcheck () else .test false

theorem holds_guard (a : Assignment) (allowed : Bool) (subcheck : Unit → Constraint) :
    (guard allowed subcheck).holds a = (allowed && (subcheck ()).holds a) := by
  cases allowed <;> rfl

def bind (e : Store) (k : Key) (t : TypeExpr) : List Store :=
  match e.lookup k with
  | none => [(k,t)::e]
  | some previous => if previous = t then [e] else []

def solve : Constraint → Store → List Store
  | .test b, e => if b then [e] else []
  | .hasSort k t, e => bind e k t
  | .both p q, e => (p.solve e).flatMap q.solve
  | .either p q, e => p.solve e ++ q.solve e

/-- Depth-first search, returning at the first assignment accepted by
the remaining constraints. Failed later requirements resume alternatives. -/
def first {Y : Type*} : Constraint → Store → (Store → Option Y) → Option Y
  | .test b, e, done => if b then done e else none
  | .hasSort k t, e, done => (bind e k t).findSome? done
  | .both p q, e, done => p.first e (fun mid => q.first mid done)
  | .either p q, e, done => match p.first e done with
    | some y => some y
    | none => q.first e done

private theorem find_flatMap {X Y Z : Type*} (xs : List X) (f : X → List Y) (g : Y → Option Z) :
    (xs.flatMap f).findSome? g = xs.findSome? (fun x => (f x).findSome? g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (f x).findSome? g <;> rfl

theorem first_agrees {Y : Type*} (p : Constraint) (e : Store) (done : Store → Option Y) :
    p.first e done = (p.solve e).findSome? done := by
  induction p generalizing e done with
  | test b => cases b <;> simp [first,solve]
  | hasSort => rfl
  | both p q hp hq =>
    simp only [first,solve,find_flatMap,hp,hq]
  | either p q hp hq =>
    simp only [first,solve,List.findSome?_append,hp,hq]
    cases (p.solve e).findSome? done <;> rfl

theorem first_solution (p : Constraint) (e : Store) :
    p.first e some = (p.solve e).head? := by
  rw [first_agrees]
  cases p.solve e <;> rfl

def Agrees (a : Assignment) (e : Store) : Prop :=
  ∀ k t, e.lookup k = some t → a k = some t

private theorem agree_cons (a : Assignment) (e : Store) (k : Key) (t : TypeExpr)
    (unused : e.lookup k = none) :
    Agrees a ((k,t)::e) ↔ Agrees a e ∧ a k = some t := by
  constructor
  · intro agrees
    refine ⟨?_, agrees k t (by simp)⟩
    intro key type found
    by_cases same : key = k
    · subst key; simp [unused] at found
    · exact agrees key type (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using found)
  · rintro ⟨agrees, assigned⟩ key type found
    by_cases same : key = k
    · subst key
      have equal : t = type := by simpa [List.lookup_cons] using found
      simpa [←equal] using assigned
    · exact agrees key type (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using found)

/-- A valuation models the result of a branch exactly when it extends
the incoming assignment and meets all the constraints of that branch. -/
theorem solve_iff (p : Constraint) (e : Store) (a : Assignment) :
    (∃ out ∈ p.solve e, Agrees a out) ↔ Agrees a e ∧ p.holds a = true := by
  induction p generalizing e with
  | test b =>
    cases b <;> simp [solve, holds]
  | hasSort k t =>
    cases lookup : e.lookup k with
    | none => simp [solve, bind, holds, lookup, agree_cons a e k t lookup]
    | some v =>
      by_cases same : v = t
      · subst v
        simp only [solve, bind, lookup, ite_true, List.mem_singleton, exists_eq_left, holds, beq_iff_eq]
        exact ⟨fun agrees => ⟨agrees, agrees k t lookup⟩, And.left⟩
      · simp only [solve, bind, lookup, ite_eq_right same, List.not_mem_nil, false_and, exists_false, holds, beq_iff_eq,
          false_iff]
        intro h
        exact same (Option.some.inj ((h.1 k v lookup).symm.trans h.2))
  | both p q left right =>
    simp only [solve, List.mem_flatMap, holds, Bool.and_eq_true]
    constructor
    · rintro ⟨out, ⟨middle, produced, next⟩, agrees⟩
      obtain ⟨atMiddle, hq⟩ := (right middle).mp ⟨out,next,agrees⟩
      obtain ⟨before, hp⟩ := (left e).mp ⟨middle,produced,atMiddle⟩
      exact ⟨before,hp,hq⟩
    · rintro ⟨before, hp, hq⟩
      obtain ⟨middle, produced, middleAgrees⟩ := (left e).mpr ⟨before,hp⟩
      obtain ⟨out, next, agrees⟩ := (right middle).mpr ⟨middleAgrees,hq⟩
      exact ⟨out,⟨middle,produced,next⟩,agrees⟩
  | either p q left right =>
    simp only [solve, List.mem_append, holds, Bool.or_eq_true]
    constructor
    · rintro ⟨out, hp | hq, valid⟩
      · exact (left e).mp ⟨out,hp,valid⟩ |>.imp_right Or.inl
      · exact (right e).mp ⟨out,hq,valid⟩ |>.imp_right Or.inr
    · rintro ⟨before, hp | hq⟩
      · obtain ⟨out, found, h⟩ := (left e).mpr ⟨before,hp⟩
        exact ⟨out,Or.inl found,h⟩
      · obtain ⟨out, found, h⟩ := (right e).mpr ⟨before,hq⟩
        exact ⟨out,Or.inr found,h⟩

end Constraint
end Mettapedia.GSLT.Compilation.OpenSortChecking
