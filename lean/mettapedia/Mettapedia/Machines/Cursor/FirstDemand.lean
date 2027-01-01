module

public import Mettapedia.Machines.Cursor.LetPlacement
public import Mettapedia.Machines.Cursor.LetChoiceEffects

/-!
# First demand in a changing world

A case with a default for an empty producer observes the producer, never
the success of the arm. Looking ahead and restarting can change even the
first value. We characterize precisely when it preserves *all* uses, and
give an implementation that retains the result and the residual instead.

We also characterize moving an evaluated binding into a context. The
criterion is preservation of left composition. It covers arbitrarily
effectful and branching continuations, including later readers of the store.
This is the finite shared-store trace of LibTransform. No totality assumption
on a native program follows from a theorem on a finite trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.FirstDemand

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Trace Search)
open LetPlacement (yieldOne yield_bind append_done)

variable {S A B C : Type}

theorem append_assoc (x : Trace S A) (f g : Search S A) :
    (x.append f).append g = x.append (fun s => (f s).append g) := by
  induction x with
  | done => rfl
  | answer _ _ _ ih =>
    simp only [Trace.append]
    congr 1
    exact funext ih

theorem append_bind (x : Trace S A) (f : Search S A) (g : A → Search S B) :
    (x.append f).bind g = (x.bind g).append (f.bind g) := by
  induction x with
  | done => rfl
  | answer _ _ _ ih =>
    simp only [Trace.append, Trace.bind, append_assoc]
    congr 1
    exact funext ih

theorem bind_assoc (x : Trace S A) (f : A → Search S B) (g : B → Search S C) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  induction x with
  | done => rfl
  | answer _ _ _ ih =>
    simp only [Trace.bind, append_bind]
    congr 1
    exact funext ih

theorem compose (x : Search S A) (f : A → Search S B) (g : B → Search S C) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) :=
  funext fun _ => bind_assoc ..

theorem return_values (x : Search S A) : x.bind yieldOne = x :=
  funext fun s => LetChoiceEffects.bind_identity (x s)

/-- This equation compares an eager let with its replacement at the use
site. The argument of the context is executable, so its placement matters. -/
def Movable (use : Search S A → Search S B) : Prop :=
  ∀ x, use x = x.bind (fun a => use (yieldOne a))

/-- The contexts into which a let can move are exactly the leftmost
evaluation contexts, up to observational equality of *whole* traces. -/
theorem move_iff (use : Search S A → Search S B) :
    Movable use ↔ ∀ (x : Search S A) (f : A → Search S A),
      use (x.bind f) = x.bind (fun a => use (f a)) := by
  constructor
  · intro move x f
    rw [move, compose]
    exact congrArg (Search.bind x) (funext fun a => (move (f a)).symm)
  · intro hom x
    simpa only [return_values] using hom x yieldOne

/-- A structural certificate for a unique next use. After demanding the
hole, the frames can test, call, branch, match, fail or publish. -/
inductive First : (Search S A → Search S A) → Prop
  | hole : First id
  | frame {use} (before : First use) (k : A → Search S A) :
      First (fun x => (use x).bind k)

theorem First.moves {use : Search S A → Search S A} (h : First use) :
    Movable use := by
  induction h with
  | hole => exact fun x => (return_values x).symm
  | @frame use _ k ih =>
    intro x
    dsimp only
    rw [ih x, compose]

/-- Aliasing a known value works even in a non-strict context. -/
theorem value_alias (use : Search S A → Search S B) (a : A) :
    (yieldOne a).bind (fun v => use (yieldOne v)) = use (yieldOne a) :=
  yield_bind ..

/-- Source rule reading. On failure of a selected arm keep searching
the producer, without converting that failure into the empty arm. -/
def branch (input : Trace S A) (arm : A → Search S B) (empty : Search S B) :
    Trace S B :=
  match input with
  | .done s => empty s
  | .answer a s more => (arm a s).append (fun t => (more t).bind arm)

/-- One lookahead tags the item and resumes the remainder in ordinary
mode. Only the initial exhaustion is eligible for the default. -/
def peek : Trace S A → Trace S (Option A)
  | .done s => .answer none s .done
  | .answer a s more => .answer (some a) s (fun t =>
      (more t).bind (fun b => yieldOne (some b)))

theorem peek_dispatch (input : Trace S A) (arm : A → Search S B) (empty : Search S B) :
    (peek input).bind (fun o => o.elim empty arm) = branch input arm empty := by
  cases input with
  | done => exact append_done _
  | answer _ _ more =>
    simp only [peek, Trace.bind, Option.elim, branch]
    congr 1
    funext t
    rw [bind_assoc]
    simp only [yield_bind]

/-- A second implementation, probing, dropping the answer and re-opening
the producer from the store left by the probe. -/
def restart (p : Search S A) (arm : A → Search S B) (empty : Search S B) (s : S) :
    Trace S B :=
  match p s with
  | .done t => empty t
  | .answer _ t _ => (p t).bind arm

/-- At every first answer, re-opening must recover the entire original
trace, including the first answer and its subsequent continuations. -/
def Repeatable (p : Search S A) : Prop :=
  ∀ s a t more, p s = .answer a t more → p t = .answer a t more

theorem restart_iff (p : Search S A) :
    Repeatable p ↔ ∀ (arm : A → Search S A) (empty : Search S A) s,
      restart p arm empty s = branch (p s) arm empty := by
  constructor
  · intro ok arm empty s
    unfold restart
    cases h : p s with
    | done => rfl
    | answer a t more =>
      simp only [ok s a t more h, Trace.bind, branch]
  · intro all s a t more h
    have e := all yieldOne Trace.done s
    unfold restart at e
    rw [h] at e
    change (p t).bind _ = (Trace.answer a t more).bind (fun x => yieldOne x) at e
    exact (LetChoiceEffects.bind_identity (p t)).symm.trans
      (e.trans (LetChoiceEffects.bind_identity _))

theorem stable_read (p : Search S A)
    (readonly : ∀ s a t more, p s = .answer a t more → t = s) :
    Repeatable p := by
  intro s a t more h
  have e := readonly s a t more h
  subst t
  exact h

namespace Controls

def tick : Search Nat Bool := fun s => .answer (s == 0) (s+1) .done

theorem read_twice :
    (branch (tick 0) yieldOne Trace.done).drain = ([true],1) ∧
    (restart tick yieldOne Trace.done 0).drain = ([false],2) := by decide

theorem not_repeatable : ¬Repeatable tick := by
  intro h
  have wrong := congrArg Trace.drain ((restart_iff tick).mp h yieldOne Trace.done 0)
  rw [read_twice.1, read_twice.2] at wrong
  cases wrong

theorem arm_failure :
    (branch (tick 0) (fun _ => Trace.done) (yieldOne 7)).drain = ([],1) ∧
    (branch (Trace.done 1 : Trace Nat Bool) (fun _ => Trace.done) (yieldOne 7)).drain =
      ([7],1) := by decide

theorem lost_choices : ¬Movable (Search.once : Search Unit Bool → Search Unit Bool) := by
  intro h
  have e := congrArg (fun m => (m ()).drain.1) (h (Search.superpose [true,false]))
  change [true] = [true,false] at e
  cases e

theorem default_demand :
    ¬Movable (fun x : Search Unit Bool => fun s => branch (x s) yieldOne (yieldOne false)) := by
  intro h
  have e := congrArg (fun m => (m ()).drain.1) (h Trace.done)
  change [false] = [] at e
  cases e

end Controls

end Mettapedia.Machines.Cursor.FirstDemand
