module

public import Mettapedia.Validation.Lean.PeTTa.NamePath

/-!
# Structural numbering in the PeTTa kernel

The representation of a nonempty expression is the identifier of the
pair of its head and tail representations. An atomic value is already
its own representation. Unique encoding does not imply unique decoding
unless the sort of the input is known.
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

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Intern

/-- This judgment describes all inputs, including ill-sorted ones. -/
inductive Encodes (m : Table) : Atom → Atom → Prop
  | leaf {x : Atom} : (∀ xs, x ≠ .expression xs) → Encodes m x x
  | empty : Encodes m (.expression []) (number 0)
  | cons {x a b c : Atom} {xs : List Atom} :
      Encodes m x a → Encodes m (.expression xs) b → Linked m a b c →
      Encodes m (.expression (x :: xs)) c

variable {m q : Table} {x y a b c d : Atom} {xs ys : List Atom}

theorem Encodes.more (h : Encodes m x c) (step : Grows m q) : Encodes q x c := by
  induction h with
  | leaf atom => exact .leaf atom
  | empty => exact .empty
  | cons _ _ pair first tail => exact .cons first tail (pair.more step)

theorem Encodes.unique (h : Encodes m x c) (ok : Valid m) (k : Encodes m x d) : c = d := by
  induction h generalizing d with
  | leaf atom =>
    cases k with
    | leaf => rfl
    | empty | cons => exact (atom _ rfl).elim
  | empty =>
    cases k with
    | leaf atom => exact (atom _ rfl).elim
    | empty => rfl
  | cons _ _ pair first tail =>
    cases k with
    | leaf atom => exact (atom _ rfl).elim
    | cons h t link =>
      cases first h
      cases tail t
      exact pair.unique ok link

theorem Encodes.uncons (h : Encodes m (.expression (x :: xs)) c) :
    ∃ a b, Encodes m x a ∧ Encodes m (.expression xs) b ∧ Linked m a b c := by
  cases h with
  | leaf atom => exact (atom _ rfl).elim
  | cons left right pair => exact ⟨_, _, left, right, pair⟩

theorem Encodes.empty_eq (h : Encodes m (.expression []) c) : c = number 0 := by
  cases h with
  | leaf atom => exact (atom _ rfl).elim
  | empty => rfl

theorem Encodes.atom_eq (h : Encodes m x c) (leaf : ∀ xs, x ≠ .expression xs) : c = x := by
  cases h with
  | leaf => rfl
  | empty | cons => exact (leaf _ rfl).elim

theorem Encodes.split (h : Encodes m (.expression (x :: xs)) c)
    (j : Encodes m (.expression (y :: ys)) c) (ok : Valid m) :
    ∃ a b, Encodes m x a ∧ Encodes m y a ∧
      Encodes m (.expression xs) b ∧ Encodes m (.expression ys) b := by
  obtain ⟨u, v, left, right, l⟩ := h.uncons
  obtain ⟨w, z, left', right', r⟩ := j.uncons
  obtain ⟨rfl,rfl⟩ := l.injective ok r
  exact ⟨_, _, left, left', right, right'⟩

theorem Encodes.nonzero (h : Encodes m (.expression (x :: xs)) c) (ok : Valid m) :
    c ≠ number 0 := by
  obtain ⟨_, _, _, _, l⟩ := h.uncons
  exact l.nonzero ok

namespace Syntax

def combine := form "kernel:pair" [
    form "kernel:number" [.var "a"], form "kernel:number" [.var "b"]]
def numberCode (wild : Atom) := casesOn (.var "x") [
  (.expression [], number 0),
  (form "cons" [.var "a", .var "b"], combine),
  (wild, .var "x")]

end Syntax

structure NumberCode (p : Program) : Prop where
  allocation : Code p
  numberFn : ∃ wild, Definition p "kernel:number" [.var "x"] (Syntax.numberCode wild)

variable {p : Program} {s t : State}

theorem NumberCode.dispatch (code : NumberCode p) : FunctionAt p "kernel:number" 1 := by
  obtain ⟨_, fn⟩ := code.numberFn
  exact fn.dispatch

private theorem atomic_input
    (empty : matchValue [("x",x)] (.expression []) x = none)
    (nonempty : matchValue [("x",x)] (form "cons" [.var "a",.var "b"]) x = none) :
    ∀ xs, x ≠ .expression xs := by
  rintro (_|⟨a,as⟩) rfl
  · simp [matchValue, matchValue.matchValues] at empty
  · rw [Serial.match_cons_pair, Serial.match_fresh (by rfl)] at nonempty
    simp [matchValue, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,
      Subst.lookup] at nonempty

theorem NumberCode.encode (code : NumberCode p) (view : Holds m s)
    (run : Invokes p s "kernel:number" [x] t [a]) :
    ∃ q, Extension m s q t ∧ Encodes q x a := by
  induction x using WellFounded.induction (measure (fun v : Atom => sizeOf v)).wf
      generalizing s t m a with
  | h x ih =>
    obtain ⟨wild, fn⟩ := code.numberFn
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ := Gives.casesOn (fn.unary_var run)
    obtain ⟨same, input⟩ := arg.lookup (v := x) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨empty, rfl⟩ | ⟨notEmpty, more⟩
    · obtain ⟨rfl, _⟩ := Serial.match_empty empty
      obtain ⟨rfl, rfl⟩ := act.grounded
      exact ⟨m, .refl view, .empty⟩
    rcases Serial.select_cons more with ⟨pair, rfl⟩ | ⟨notPair, last⟩
    · obtain ⟨y, ys, rfl, head, tail⟩ := Serial.matched_cons_vars pair
      obtain ⟨u, a', v, b', left, right, call⟩ :=
        code.allocation.dispatch.binary_inv rfl act
      have first := left.argument code.dispatch rfl head
      have second := right.argument code.dispatch rfl tail
      obtain ⟨q, init, encoded⟩ := ih y
        (by change sizeOf y < sizeOf (Atom.expression (y :: ys)); simp; omega) view first
      obtain ⟨r, next, rest⟩ := ih (.expression ys)
        (by change sizeOf (Atom.expression ys) < sizeOf (Atom.expression (y :: ys)); simp)
        init.view second
      obtain ⟨out, step⟩ := code.allocation.intern next.view call
      exact ⟨out, (init.trans next).trans (step.extension next.view),
        .cons (encoded.more (next.grows.trans step.grows)) (rest.more step.grows) step.linked⟩
    · obtain ⟨bound, rfl⟩ := Serial.select_single last
      have kept := SpaceSemantics.matchValue_lookup_extends bound "x" x rfl
      obtain ⟨same, result⟩ := act.lookup kept
      subst t a
      exact ⟨m, .refl view, .leaf (atomic_input notEmpty notPair)⟩

end Intern

end Mettapedia.Validation.Lean.PeTTa
