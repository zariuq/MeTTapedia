module

public import Mettapedia.Validation.Lean.PeTTa.Numbering

/-!
# Sorts of structural keys

Pair identifiers share their representation with ordinary numbers.
Consequently equality of representations reflects equality only on
specified domains. The domains here are those of the four image
operations, scopes, lists of character codes, and universe levels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


namespace Intern

variable {m : Table} {x y a b c d : Atom} {xs ys : List Atom}

/-- Values which can safely be compared by their representations. -/
def Compatible (x y : Atom) : Prop :=
  ∀ {m c}, Valid m → Encodes m x c → Encodes m y c → x = y

theorem Compatible.refl (x : Atom) : Compatible x x := fun _ _ _ => rfl

theorem Compatible.symm (h : Compatible x y) : Compatible y x :=
  fun ok r l => (h ok l r).symm

theorem Compatible.leaves (l : ∀ xs, x ≠ .expression xs)
    (r : ∀ ys, y ≠ .expression ys) : Compatible x y :=
  fun _ left right => (left.atom_eq l).symm.trans (right.atom_eq r)

theorem Compatible.grounded {x y : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue} :
    Compatible (.grounded x) (.grounded y) :=
  Compatible.leaves (by simp) (by simp)

theorem Compatible.nil (ys : List Atom) : Compatible (.expression []) (.expression ys) := by
  intro m c ok h j
  cases ys with
  | nil => rfl
  | cons => exact (j.nonzero ok h.empty_eq).elim

theorem Compatible.cons (head : Compatible x y)
    (tail : x = y → Compatible (.expression xs) (.expression ys)) :
    Compatible (.expression (x :: xs)) (.expression (y :: ys)) := by
  intro m c ok l r
  obtain ⟨_, _, a, b, d, e⟩ := l.split r ok
  have eq := head ok a b
  rw [eq, Atom.expression.inj (tail eq ok d e)]

theorem Compatible.one (h : Compatible x y) : Compatible (.expression [x]) (.expression [y]) :=
  Compatible.cons h fun _ => Compatible.nil _

theorem Compatible.two (h : Compatible x y) (j : Compatible a b) :
    Compatible (.expression [x,a]) (.expression [y,b]) := Compatible.cons h fun _ => Compatible.one j

theorem Compatible.three (h : Compatible x y) (j : Compatible a b) (k : Compatible c d) :
    Compatible (.expression [x,a,c]) (.expression [y,b,d]) := Compatible.cons h fun _ => Compatible.two j k

theorem Compatible.tag (name : String) (h : Compatible (.expression xs) (.expression ys)) :
    Compatible (form name xs) (form name ys) := Compatible.cons (Compatible.refl _) fun _ => h

theorem Compatible.different {k j : String} (diff : k ≠ j) :
    Compatible (form k xs) (form j ys) :=
  Compatible.cons (Compatible.leaves (by simp) (by simp)) fun same => (diff (Atom.symbol.inj same)).elim

theorem Compatible.symbol (k : String) (xs : List Atom) :
    Compatible (.symbol k) (.expression xs) := by
  intro m c _ h r
  have eq := h.atom_eq (by simp)
  subst c
  cases xs with
  | nil => cases r.empty_eq
  | cons =>
    obtain ⟨_, _, _, _, _, _, bad⟩ := r.uncons
    cases bad

/-- A homogeneous family of representations. -/
def Sorted (P : Atom → Prop) : Prop := ∀ {x y}, P x → P y → Compatible x y

inductive SequenceOf (P : Atom → Prop) : Atom → Prop
  | list {xs : List Atom} : (∀ x ∈ xs, P x) → SequenceOf P (.expression xs)

theorem Sorted.sequences {P : Atom → Prop} (h : Sorted P) : Sorted (SequenceOf P) := by
  rintro _ _ @⟨xs, good⟩ @⟨ys, right⟩
  induction xs generalizing ys with
  | nil => exact Compatible.nil _
  | cons x xs ih =>
    cases ys with
    | nil => exact Compatible.symm (Compatible.nil _)
    | cons y ys =>
      obtain ⟨left, rest⟩ := List.forall_mem_cons.mp good
      obtain ⟨first, last⟩ := List.forall_mem_cons.mp right
      exact Compatible.cons (h left first) fun _ => ih rest last

def int (i : Int) : Atom := .grounded (.int i)

inductive Integer : Atom → Prop
  | int (i : Int) : Integer (Intern.int i)

theorem Integer.sorted : Sorted Integer := by
  intro _ _ h j
  cases h
  cases j
  exact Compatible.grounded

inductive Level : Atom → Prop
  | zero : Level (.symbol "Zero")
  | param (i : Int) : Level (form "Param" [int i])
  | succ {a : Atom} : Level a → Level (form "Succ" [a])
  | max {a b : Atom} : Level a → Level b → Level (form "Max" [a,b])
  | imax {a b : Atom} : Level a → Level b → Level (form "IMax" [a,b])

theorem Level.sorted : Sorted Level := by
  intro x y h j
  induction h generalizing y with
  | zero =>
    cases j
    · exact Compatible.refl _
    all_goals exact Compatible.symbol _ _
  | param i =>
    cases j
    · exact Compatible.symm (Compatible.symbol _ _)
    · exact Compatible.tag _ (Compatible.one Compatible.grounded)
    all_goals exact Compatible.different (by decide)
  | succ a ih =>
    cases j with
    | zero => exact Compatible.symm (Compatible.symbol _ _)
    | succ b => exact Compatible.tag _ (Compatible.one (ih b))
    | _ => exact Compatible.different (by decide)
  | max a b ih jh =>
    cases j with
    | zero => exact Compatible.symm (Compatible.symbol _ _)
    | max a' b' => exact Compatible.tag _ (Compatible.two (ih a') (jh b'))
    | _ => exact Compatible.different (by decide)
  | imax a b ih jh =>
    cases j with
    | zero => exact Compatible.symm (Compatible.symbol _ _)
    | imax a' b' => exact Compatible.tag _ (Compatible.two (ih a') (jh b'))
    | _ => exact Compatible.different (by decide)

inductive Free : Atom → Prop
  | entry (n i : Nat) : Free (form "Free" [number n, number i])

theorem Free.sorted : Sorted Free := by
  intro _ _ h j
  cases h
  cases j
  exact Compatible.tag _ (Compatible.two Compatible.grounded Compatible.grounded)

/-- Universe parameters and both lists in a replacement have known
sorts. Whether their lengths agree is a separate condition. -/
inductive Operation : Atom → Prop
  | openArgs {es : Atom} : SequenceOf Integer es → Operation (form "Open" [es])
  | close (n x : Nat) : Operation (form "Close" [number n, number x])
  | put (n : Int) {xs es : Atom} :
      SequenceOf Integer xs → SequenceOf Integer es → Operation (form "Put" [int n,xs,es])
  | levels {ps ls : Atom} :
      SequenceOf Level ps → SequenceOf Level ls → Operation (form "Levels" [ps,ls])

theorem Operation.sorted : Sorted Operation := by
  have nums : Sorted (SequenceOf Integer) := Sorted.sequences Integer.sorted
  have lvls : Sorted (SequenceOf Level) := Sorted.sequences Level.sorted
  intro x y h j
  cases h <;> cases j <;> try exact Compatible.different (by decide)
  · exact Compatible.tag _ (Compatible.one (nums (by assumption) (by assumption)))
  · exact Compatible.tag _ (Compatible.two Compatible.grounded Compatible.grounded)
  · exact Compatible.tag _ (Compatible.three Compatible.grounded
      (nums (by assumption) (by assumption)) (nums (by assumption) (by assumption)))
  · exact Compatible.tag _ (Compatible.two (lvls (by assumption) (by assumption))
      (lvls (by assumption) (by assumption)))

theorem Sorted.codes {P : Atom → Prop} (sorted : Sorted P) (ok : Valid m)
    (l : P x) (r : P y) (a' : Encodes m x a) (b' : Encodes m y b) : a = b ↔ x = y := by
  constructor
  · rintro rfl
    exact sorted l r ok a' b'
  · rintro rfl
    exact a'.unique ok b'

theorem NumberCode.compare {P : Atom → Prop} (sorted : Sorted P)
    {p : Program} {s t u : State} (code : NumberCode p) (view : Holds m s)
    (l : P x) (r : P y)
    (first : Serial.Invokes p s "kernel:number" [x] t [a])
    (second : Serial.Invokes p t "kernel:number" [y] u [b]) : a = b ↔ x = y := by
  obtain ⟨mid, step, left⟩ := code.encode view first
  obtain ⟨last, next, right⟩ := code.encode step.view second
  exact Sorted.codes sorted next.view.toValid l r (left.more next.grows) right

end Intern

end Mettapedia.Validation.Lean.PeTTa
