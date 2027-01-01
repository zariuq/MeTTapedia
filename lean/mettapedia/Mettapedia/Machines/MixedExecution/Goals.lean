module

public import Mettapedia.Machines.CreditSimulation

/-!
# Goals, their answers, and what waits for them

A program does one goal after the other. A goal may have no answer, one, or many, in an order. The
rest of the program goes on with the first answer; when it comes back, the goal is asked for the next
one. In the meantime other goals have run, and they may have printed something or changed a space. This
module says what such a program does, step by step, for goals of any kind.

## The model

* `Does`: what somebody who works on a goal does next. He works, and nobody sees it; he shows an effect,
  which is never taken back; he gives an answer, and there is something left that gives the others; he
  makes a cut; he raises an error; or he has no more answers.
* An **evaluator** is anything that does this: a state, and a function `Program.ask` that says what is
  done next in this state. The function sees all effects so far. So it knows what is in a space now, also
  if another goal has changed it since the last answer. An evaluator may go on for ever.
* `Work`: what a program still has to do. There are goals that nobody has begun (`call`), evaluators that
  have been asked (`asked`), alternatives (`either`), and two ways in which the rest of the program waits
  for answers:
  * `andThen w k`: after each answer of `w` come the goals `k`, always in the same way;
  * `within w b`: the box `b` stands around `w`, and may change with each answer: a `once`, which wants one
    answer only, a collection, which keeps them, somebody who catches errors, or the call of a function,
    in which a cut acts. **A cut drops the alternatives in the innermost box**, and nothing else.
* `Program.does`: the next step of some work. `enter` says how a goal is begun that nobody has begun.
* `Program.machine`: the whole program as a machine (`Machines.CreditSimulation`). It shows the effects
  and its own answers, in the order in which they come, and the error that has stopped it, if there was
  one.

Work is written as a tree. `Machines.MixedExecution.TwoStacks` says how two machines hold it on two stacks
of alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

/-! ## What is done next -/

/-- **What somebody who works on a goal does next.** `left` is what he then still has to do. -/
inductive Does (P A E X : Type*) where
  /-- He works, and nobody sees it. -/
  | works (left : P)
  /-- An effect: he prints something, or adds an atom to a space. It is never taken back. -/
  | shows (e : E) (left : P)
  /-- An answer. What is left gives the other answers. -/
  | answers (a : A) (left : P)
  /-- A cut: the alternatives in the box around him are dropped, and he goes on. -/
  | cuts (left : P)
  /-- An error. -/
  | raises (x : X)
  /-- There are no more answers. -/
  | ends

/-- The same, if what is left is held in another way. -/
def Does.map {P Q A E X : Type*} (f : P → Q) : Does P A E X → Does Q A E X
  | .works w => .works (f w)
  | .shows e w => .shows e (f w)
  | .answers a w => .answers a (f w)
  | .cuts w => .cuts (f w)
  | .raises x => .raises x
  | .ends => .ends

/-- What the outside sees of a whole program: an effect, or one of its answers. -/
inductive Shown (A E : Type*) where
  | effect (e : E)
  | answer (a : A)
  deriving DecidableEq, Repr

/-- The effects among what has been shown. -/
def effects {A E : Type*} : List (Shown A E) → List E
  | [] => []
  | .effect e :: rest => e :: effects rest
  | .answer _ :: rest => effects rest

theorem effects_append {A E : Type*} (xs ys : List (Shown A E)) :
    effects (xs ++ ys) = effects xs ++ effects ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | effect e => exact congrArg (e :: ·) ih
      | answer a => exact ih

/-! ## Programs -/

/-- **What a program still has to do.** `G` are its goals, `K` the goals that come after an answer, `B` the
boxes around some work, `S` the states of evaluators, `A` answers, `E` effects, `X` errors. -/
inductive Work (G K B S A E X : Type*) where
  /-- A goal that nobody has begun. -/
  | call (g : G)
  /-- An evaluator has been asked, and is in this state. -/
  | asked (s : S)
  /-- Some work, and after each of its answers the goals `k`. -/
  | andThen (w : Work G K B S A E X) (k : K)
  /-- Some work with a box around it. -/
  | within (w : Work G K B S A E X) (b : B)
  /-- First the one, and when it has no more answers, the other. -/
  | either (w v : Work G K B S A E X)
  /-- One answer. -/
  | answer (a : A)
  /-- No answer. -/
  | ends
  /-- An effect, and then the work. -/
  | shows (e : E) (w : Work G K B S A E X)
  /-- A cut, and then the work. -/
  | cut (w : Work G K B S A E X)
  /-- An error. -/
  | raises (x : X)

/-- **A program**: its evaluators, what its goals and boxes do with an answer, and two ways to begin a
goal. -/
structure Program (G K B S A E X : Type*) where
  /-- What an evaluator does next. It sees all effects so far. -/
  ask : List E → S → Does S A E X
  /-- The goals that come after, with this answer. -/
  after : K → A → Work G K B S A E X
  /-- What goes on after a box has got an answer, and what the box then is. None: it wants no more. -/
  answered : B → A → Work G K B S A E X × Option B
  /-- What goes on when there are no more answers in the box. -/
  ended : B → Work G K B S A E X
  /-- What goes on after an error in the box. -/
  raised : B → X → Work G K B S A E X
  /-- The goal, handed over to the general evaluator after the effects so far. -/
  general : List E → G → Work G K B S A E X
  /-- The goal, done natively, if it is known how. This may change with the effects: a function may get
  another equation. -/
  native : List E → G → Option (Work G K B S A E X)

section Steps

variable {G K B S A E X : Type*}

/-- What is done by some work after whose answers the goals `k` come. -/
def Program.thenGoals (P : Program G K B S A E X) (k : K) :
    Does (Work G K B S A E X) A E X → Does (Work G K B S A E X) A E X
  | .works w => .works (.andThen w k)
  | .shows e w => .shows e (.andThen w k)
  | .answers a w => .works (.either (P.after k a) (.andThen w k))
  | .cuts w => .cuts (.andThen w k)
  | .raises x => .raises x
  | .ends => .ends

/-- What is done by some work in the box `b`. -/
def Program.inBox (P : Program G K B S A E X) (b : B) :
    Does (Work G K B S A E X) A E X → Does (Work G K B S A E X) A E X
  | .works w => .works (.within w b)
  | .shows e w => .shows e (.within w b)
  | .answers a w => .works ((P.answered b a).2.elim (P.answered b a).1 fun b' =>
      .either (P.answered b a).1 (.within w b'))
  | .cuts w => .works (.within w b)
  | .raises x => .works (P.raised b x)
  | .ends => .works (P.ended b)

/-- What is done by some work after which `v` waits as the other alternative. -/
def orElse (v : Work G K B S A E X) :
    Does (Work G K B S A E X) A E X → Does (Work G K B S A E X) A E X
  | .works w => .works (.either w v)
  | .shows e w => .shows e (.either w v)
  | .answers a w => .answers a (.either w v)
  | .cuts w => .cuts w
  | .raises x => .raises x
  | .ends => .works v

/-- **The next step of some work**, after the effects `past`. `enter` says how a goal is begun. -/
def Program.does (P : Program G K B S A E X) (enter : List E → G → Work G K B S A E X) (past : List E) :
    Work G K B S A E X → Does (Work G K B S A E X) A E X
  | .call g => .works (enter past g)
  | .asked s => (P.ask past s).map .asked
  | .andThen w k => P.thenGoals k (Program.does P enter past w)
  | .within w b => P.inBox b (Program.does P enter past w)
  | .either w v => orElse v (Program.does P enter past w)
  | .answer a => .answers a .ends
  | .ends => .ends
  | .shows e w => .shows e w
  | .cut w => .cuts w
  | .raises x => .raises x

/-- A way to do the next step of some work, after some effects. -/
abbrev Way (G K B S A E X : Type*) :=
  List E → Work G K B S A E X → Does (Work G K B S A E X) A E X

/-- Every goal is handed over. -/
abbrev Program.handingOver (P : Program G K B S A E X) : Way G K B S A E X := P.does P.general

/-- Every goal is done natively if it is known how, and otherwise handed over. -/
def Program.natively (P : Program G K B S A E X) (past : List E) (g : G) : Work G K B S A E X :=
  (P.native past g).getD (P.general past g)

/-! ## The whole program as a machine -/

/-- Where the whole program stands: what it has shown, what it has to do, and the error that stopped
it, if there was one. -/
structure Stand (G K B S A E X : Type*) where
  shown : List (Shown A E)
  todo : Work G K B S A E X
  error : Option X

/-- Where the program stands after a step. -/
def Stand.after (shown : List (Shown A E)) (error : Option X) :
    Does (Work G K B S A E X) A E X → Option (Stand G K B S A E X)
  | .works w => some ⟨shown, w, error⟩
  | .shows e w => some ⟨shown ++ [.effect e], w, error⟩
  | .answers a w => some ⟨shown ++ [.answer a], w, error⟩
  | .cuts w => some ⟨shown, w, error⟩
  | .raises x => some ⟨shown, .ends, some x⟩
  | .ends => none

/-- A program with some way to do the next step, as a machine. It stops when there are no more answers,
or after an error. -/
def machineOf (step : Way G K B S A E X) :
    Machine (Stand G K B S A E X) (List (Shown A E) × Option X) where
  next c := Stand.after c.shown c.error (step (effects c.shown) c.todo)
  seen c := (c.shown, c.error)

/-- **The whole program as a machine.** -/
def Program.machine (P : Program G K B S A E X) (enter : List E → G → Work G K B S A E X) :
    Machine (Stand G K B S A E X) (List (Shown A E) × Option X) :=
  machineOf (P.does enter)

/-- The beginning of a program: nothing has been shown yet. -/
def Work.start (w : Work G K B S A E X) : Stand G K B S A E X := ⟨[], w, none⟩

/-! ### What has been shown is never taken back -/

theorem Stand.shown_prefix {shown : List (Shown A E)} {error : Option X}
    {d : Does (Work G K B S A E X) A E X} {c : Stand G K B S A E X}
    (after : Stand.after shown error d = some c) : shown <+: c.shown := by
  cases d <;> simp only [Stand.after, Option.some.injEq, reduceCtorEq] at after <;> subst after
  · exact List.prefix_rfl
  · exact List.prefix_append ..
  · exact List.prefix_append ..
  · exact List.prefix_rfl
  · exact List.prefix_rfl

/-- What has been shown at some moment stays shown. -/
theorem shown_lasts (step : Way G K B S A E X) (xs : List (Shown A E)) :
    (machineOf step).Lasting fun seen => xs <+: seen.1 :=
  fun _ _ one before => List.IsPrefix.trans before (Stand.shown_prefix one)

end Steps

end Mettapedia.Machines.MixedExecution
