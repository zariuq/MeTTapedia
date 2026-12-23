module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementEquality

/-!
# Receiving a linear proof and its grouping

A firing occupies one column. An equation column consumes the
number of leaves in its binary tree. Every original command, including
an explicit reflexivity, has a column. An empty image has none.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Columns

open Equality (Shape)

inductive Form where
  | fire
  | equality (tree : Shape)
  deriving DecidableEq, Repr

def column : Command → Form × Word
  | .fire e => (.fire,[.fire e])
  | .convert x y p =>
    let t := Equality.separate x y p
    (.equality t.1,t.2)

def layout (xs : Word) : List Form := xs.map fun c => (column c).1
def leaves (xs : Word) : Word := xs.flatMap fun c => (column c).2

def read : List Form → Word → Option Word
  | [],xs => if xs.isEmpty then some [] else none
  | .fire::fs,.fire e::xs => (read fs xs).map (.fire e :: ·)
  | .fire::_,_ => none
  | .equality t::fs,xs => do
    let (a,ys) ← t.read xs
    return .convert a.left a.right a.proof :: (← read fs ys)

theorem left_inverse (xs : Word) : read (layout xs) (leaves xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases c with
    | fire e =>
      change (read (layout xs) (leaves xs)).map _ = _
      rw [ih]
      rfl
    | convert x y p =>
      rw [show layout (.convert x y p :: xs) =
        Form.equality (Equality.separate x y p).1 :: layout xs from rfl, read]
      have hit := Shape.emit (Equality.parsed x y p) (leaves xs)
      simp only [leaves,List.flatMap_cons,column] at hit ⊢
      rw [hit]
      change (read (layout xs) (leaves xs)).bind _ = _
      rw [ih]
      rfl

theorem faithful {xs ys : Word} (groups : layout xs = layout ys) (words : leaves xs = leaves ys) :
    xs = ys := Option.some.inj ((left_inverse xs).symm.trans
      ((congrArg₂ read groups words).trans (left_inverse ys)))

/-- An empty receiving word can be decoded only with an empty layout. -/
theorem empty (fs : List Form) (xs : Word) :
    read fs [] = some xs ↔ fs = [] ∧ xs = [] := by
  cases fs with
  | nil => simp [read,eq_comm]
  | cons f fs =>
    cases f with
    | fire => simp [read]
    | equality t =>
      suffices h : t.read [] = none by simp [read,h]
      induction t with
      | leaf => rfl
      | cut _ _ left _ => simp [Shape.read,left]

theorem silent {s : Shape} {x y : Pattern} {p : Proof} {xs : Word}
    (h : s.Spells x y p xs) (ws : Word) :
    proper (xs ++ ws) = proper ws := by
  have yes := (Shape.layout h).2.1
  unfold Silent proper at yes
  rw [proper,List.filterMap_append,yes,List.nil_append]
  rfl

theorem observed {fs : List Form} {xs ys : Word} (ok : read fs ys = some xs) :
    proper ys = proper xs := by
  induction fs generalizing xs ys with
  | nil =>
    cases ys <;> cases ok
    rfl
  | cons f fs ih =>
    cases f with
    | fire =>
      rcases ys with _|⟨_|⟨x,y,p⟩,rest⟩ <;> try contradiction
      obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact congrArg (List.cons _) (ih more)
    | equality t =>
      rw [read] at ok
      obtain ⟨⟨⟨x,y,p⟩,zs⟩,one,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ws,nextDone,delivered⟩ := Option.bind_eq_some_iff.mp rest
      cases delivered
      obtain ⟨bs,actual,rfl⟩ := Shape.parse one
      exact (silent actual _).trans (ih (xs := ws) (ys := zs) nextDone)

end Columns

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
