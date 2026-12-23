module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementWords

/-!
# Absorbing comparison steps at the existing event boundaries

A proof of conversion can be used at its own computed level.
Combining two proofs only requires their maximum level. Folding from
the end gives either a certified conversion or an ordinary positive
history with exactly the original sequence of selected rule proofs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open Frames (conversion core)
open EquationClosure (later)

/-- The last event absorbs a trailing conversion. At internal boundaries
the next event absorbs the preceding conversions. -/
def enter (x : Pattern) (n : ℕ) (e : Event) : Event :=
  {e with start := x,enter := max n e.enter}

def leave (e : Event) (n : ℕ) (y : Pattern) : Event :=
  {e with finish := y,leave := max e.leave n}

theorem trans {x y z : Pattern} {n m : ℕ}
    (l : (conversion A n).r x y) (r : (conversion A m).r y z) :
    (conversion A (max n m)).r x z :=
  (conversion A _).iseqv.trans
    (later .schematic _ _ (Nat.le_max_left _ _) _ _ l)
    (later .schematic _ _ (Nat.le_max_right _ _) _ _ r)

theorem before {e : Event} {x : Pattern} {n : ℕ} (yes : Event.program A e)
    (h : (conversion A n).r x e.start) : Event.program A (enter x n e) := by
  obtain ⟨beg,pick,tail⟩ := (Event.check_iff ..).mp yes
  exact (Event.check_iff ..).mpr ⟨trans h beg,pick,tail⟩

theorem after {e : Event} {y : Pattern} {n : ℕ} (yes : Event.program A e)
    (h : (conversion A n).r e.finish y) : Event.program A (leave e n y) := by
  obtain ⟨beg,pick,tail⟩ := (Event.check_iff ..).mp yes
  exact (Event.check_iff ..).mpr ⟨beg,pick,trans tail h⟩

inductive Summary where
  | quiet (depth : ℕ)
  | firing (head : Event) (rest : List Event)

def Summary.words : Summary → List Event
  | .quiet _ => []
  | .firing e es => e :: es

def Summary.valid (A : Stage) (x y : Pattern) : Summary → Prop
  | .quiet n => (conversion A n).r x y
  | .firing e es => Live.joined x y (e::es) ∧ ∀ z ∈ e::es, Event.program A z

def prepend (y : Pattern) : Command → Summary → Summary
  | .convert _ _ p,.quiet n => .quiet (max p.depth n)
  | .convert x _ p,.firing e es => .firing (enter x p.depth e) es
  | .fire e,.quiet n => .firing (leave e n y) []
  | .fire e,.firing z zs => .firing e (z::zs)

def summarize (y : Pattern) (xs : Word) : Summary := xs.foldr (prepend y) (.quiet 0)

theorem prepends {y : Pattern} {c : Command} {s : Summary}
    (good : c.valid A) (tail : s.valid A c.last y) : (prepend y c s).valid A c.first y := by
  cases c with
  | fire e =>
    cases s with
    | quiet n =>
      exact ⟨⟨rfl,rfl⟩,List.forall_mem_singleton.mpr (after good tail)⟩
    | firing z zs =>
      exact ⟨⟨rfl,tail.1⟩,List.forall_mem_cons.mpr ⟨good,tail.2⟩⟩
  | convert x t p =>
    have bridge : (conversion A p.depth).r x t := Proof.exact_at _ _ _ good
    cases s with
    | quiet n => exact trans bridge tail
    | firing e es =>
      have same : e.start = t := tail.1.1
      rw [← same] at bridge
      exact ⟨⟨rfl,tail.1.2⟩,List.forall_mem_cons.mpr
        ⟨before (tail.2 _ List.mem_cons_self) bridge,(List.forall_mem_cons.mp tail.2).2⟩⟩

theorem valid {xs : Word} {x y : Pattern} (yes : Checked A x y xs) :
    (summarize y xs).valid A x y := by
  induction xs generalizing x with
  | nil => exact (nil ..).mp yes
  | cons c cs ih =>
    obtain ⟨rfl,h,t⟩ := (cons ..).mp yes
    exact prepends h (ih t)

/-- Every original selected proof stays at its place, in order.
Only the representatives and the levels at the edges may change. -/
theorem faithful (y : Pattern) (xs : Word) :
    (summarize y xs).words.map core = (proper xs).map core := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    change (prepend y c (summarize y cs)).words.map core = _
    cases h : summarize y cs <;> rw [h] at ih <;> cases c
    · exact congrArg (_ :: ·) ih
    · exact ih
    · exact congrArg (_ :: ·) ih
    · exact ih

theorem length (y : Pattern) (xs : Word) :
    (summarize y xs).words.length = (proper xs).length := by
  simpa only [List.length_map] using congrArg List.length (faithful y xs)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
