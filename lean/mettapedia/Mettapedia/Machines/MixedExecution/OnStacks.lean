module

public import Mettapedia.Machines.MixedExecution.AnyChoice
public import Mettapedia.Machines.MixedExecution.TwoStacks

/-!
# A program on two stacks

`Machines.MixedExecution.Goals` writes what a program still has to do as a tree. Here a machine keeps it as
machines do: one thing is being done, it is known where its answers go (`Receiver`), and all that waits
lies on stacks of alternatives (`Waiting`): alternatives that nobody has begun, what is left of a goal that
has answered, and the boxes around some work.

The machine is the same for one stack and for two. It uses its stacks only through five operations
(`Stacks`). `sides` says which of the two machines goes on with the goals that come after an answer; a goal
that is begun natively is done by the fast one, and a goal that is handed over by the general evaluator; a
box belongs to the machine that has put it on its stack, and that machine deals with its answers, its end,
its errors and its cuts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

/-! ## Stacks, as a machine uses them -/

/-- What a machine may do with its alternatives. -/
structure Stacks (σ W : Type*) where
  /-- Which machine is running. -/
  running : σ → Side
  /-- The running machine puts something on its stack. -/
  put : W → σ → σ
  /-- The other machine goes on. -/
  pass : σ → σ
  /-- The newest place of all, and what is then left. -/
  newest : σ → Option (W × σ)
  /-- The newest place of the running machine that passes the test, and what is older. -/
  dropTo : (W → Bool) → σ → Option (W × σ)
  /-- Change this place where it lies. -/
  change : (W → Bool) → (W → W) → σ → σ
  /-- Nothing waits any more. -/
  clear : σ → σ

/-- One stack for both machines. -/
def oneStack (W : Type*) : Stacks (OneStack W) W where
  running := OneStack.running
  put := OneStack.put
  pass := OneStack.pass
  newest := OneStack.newest
  dropTo := OneStack.dropTo
  change := OneStack.change
  clear o := ⟨o.running, []⟩

/-- A stack for each machine, with borders. -/
def twoStacks (W : Type*) : Stacks (TwoStacks W) W where
  running := TwoStacks.running
  put := TwoStacks.put
  pass := TwoStacks.pass
  newest := TwoStacks.newest
  dropTo := TwoStacks.dropTo
  change := TwoStacks.change
  clear t := ⟨t.running, [], []⟩

/-! ## What waits -/

/-- **Where the answers of some work go**: to the goals that come after it, one after the other, and then to
the box around it. A box is named by the machine that has it on its stack, and a number. Without a box the
answer is one of the whole program. -/
structure Receiver (K : Type*) where
  goals : List K
  box : Option (Side × ℕ)

/-- **What waits on a stack.** -/
inductive Waiting (G K B S A E X : Type*) where
  /-- Another way to go on. -/
  | alternative (w : Work G K B S A E X) (dest : Receiver K)
  /-- A box. Whoever comes back to it finds that there are no more answers in it. -/
  | box (name : ℕ) (b : B) (dest : Receiver K)

section Machine

variable {G K B S A E X σ : Type*}

/-- Is it the box with this number? -/
def Waiting.isBox (n : ℕ) : Waiting G K B S A E X → Bool
  | .alternative _ _ => false
  | .box m _ _ => decide (m = n)

/-- The box, after it has changed. -/
def Waiting.become (b : B) : Waiting G K B S A E X → Waiting G K B S A E X
  | .alternative w dest => .alternative w dest
  | .box n _ dest => .box n b dest

/-- **Where the machine stands**: what it has shown, the error that has stopped it, what is being done and
where its answers go, the stacks, and the number of the next box. -/
structure Holding (G K B S A E X σ : Type*) where
  shown : List (Shown A E)
  error : Option X
  todo : Work G K B S A E X
  dest : Receiver K
  waiting : σ
  names : ℕ

variable (P : Program G K B S A E X) (I : Stacks σ (Waiting G K B S A E X)) (sides : K → Side)

/-- The machine `s` goes on. -/
def Stacks.goOn {W : Type*} (I : Stacks σ W) (s : Side) (st : σ) : σ :=
  if I.running st = s then st else I.pass st

/-- **Begin some work.** What waits in it goes on the stack, down to the first thing that has to be done. -/
def begin (c : Holding G K B S A E X σ) : Work G K B S A E X → Receiver K → Holding G K B S A E X σ
  | .andThen w k, dest => begin c w ⟨k :: dest.goals, dest.box⟩
  | .within w b, dest =>
      begin { c with waiting := I.put (.box c.names b dest) c.waiting, names := c.names + 1 } w
        ⟨[], some (I.running c.waiting, c.names)⟩
  | .either w v, dest => begin { c with waiting := I.put (.alternative v dest) c.waiting } w dest
  | w, dest => { c with todo := w, dest := dest }

/-- **Go back** to the newest alternative. If this is a box, there are no more answers in it. -/
def goBack (c : Holding G K B S A E X σ) : Option (Holding G K B S A E X σ) :=
  (I.newest c.waiting).map fun found =>
    match found.1 with
    | .alternative w dest => begin I { c with waiting := found.2 } w dest
    | .box _ b dest => begin I { c with waiting := found.2 } (P.ended b) dest

/-- **An answer goes to its receiver.** The machine whose goals or whose box this is goes on. What is left
of the goal that has answered already waits on the stack. -/
def receive (c : Holding G K B S A E X σ) (a : A) (dest : Receiver K) :
    Option (Holding G K B S A E X σ) :=
  match dest.goals, dest.box with
  | k :: goals, box =>
      some (begin I { c with waiting := I.goOn (sides k) c.waiting } (P.after k a) ⟨goals, box⟩)
  | [], some (s, n) =>
      let st := I.goOn s c.waiting
      match I.dropTo (Waiting.isBox n) st with
      | some (.box _ b dest', older) =>
          match P.answered b a with
          | (now, some b') => some (begin I { c with
              waiting := I.change (Waiting.isBox n) (Waiting.become b') st } now dest')
          | (now, none) => some (begin I { c with waiting := older } now dest')
      | _ => none
  | [], none => some { c with shown := c.shown ++ [.answer a], todo := .ends, dest := dest }

/-- **An error** goes to the box around: all alternatives in it go, and the box with them. -/
def fail (c : Holding G K B S A E X σ) (x : X) (dest : Receiver K) : Option (Holding G K B S A E X σ) :=
  match dest.box with
  | none => some { c with
      error := some x, todo := .ends, dest := ⟨[], none⟩, waiting := I.clear c.waiting }
  | some (s, n) =>
      match I.dropTo (Waiting.isBox n) (I.goOn s c.waiting) with
      | some (.box _ b dest', older) => some (begin I { c with waiting := older } (P.raised b x) dest')
      | _ => none

/-- **A cut** goes to the box around: all alternatives in it go, and the box stays. -/
def cutTo (c : Holding G K B S A E X σ) (dest : Receiver K) : Option (Holding G K B S A E X σ) :=
  match dest.box with
  | none => some { c with waiting := I.clear c.waiting }
  | some (s, n) =>
      (I.dropTo (Waiting.isBox n) (I.goOn s c.waiting)).map fun found =>
        { c with waiting := I.put found.1 found.2 }

/-- An evaluator that has been asked has done this. -/
def evaluated (c : Holding G K B S A E X σ) : Does S A E X → Option (Holding G K B S A E X σ)
  | .works s => some { c with todo := .asked s }
  | .shows e s => some { c with shown := c.shown ++ [.effect e], todo := .asked s }
  | .answers a s =>
      receive P I sides { c with waiting := I.put (.alternative (.asked s) c.dest) c.waiting } a c.dest
  | .cuts s => (cutTo I c c.dest).map fun c' => { c' with todo := .asked s, dest := c.dest }
  | .raises x => fail P I c x c.dest
  | .ends => goBack P I c

/-- **One step of the machine.** `enter` says how a goal is begun, and by whom. -/
def onStacks (enter : List E → G → Side × Work G K B S A E X) (c : Holding G K B S A E X σ) :
    Option (Holding G K B S A E X σ) :=
  match c.todo with
  | .call g =>
      let begun := enter (effects c.shown) g
      some (begin I { c with waiting := I.goOn begun.1 c.waiting } begun.2 c.dest)
  | .asked s => evaluated P I sides c (P.ask (effects c.shown) s)
  | .answer a => receive P I sides c a c.dest
  | .ends => goBack P I c
  | .shows e w => some (begin I { c with shown := c.shown ++ [.effect e] } w c.dest)
  | .cut w => (cutTo I c c.dest).map fun c' => begin I c' w c.dest
  | .raises x => fail P I c x c.dest
  | .andThen _ _ | .within _ _ | .either _ _ => none

/-- Who begins a goal, and how: natively if `use` says so and it is known how, and otherwise the general
evaluator. -/
def Program.enter (use : Bool) (past : List E) (g : G) : Side × Work G K B S A E X :=
  match use, P.native past g with
  | true, some w => (.fast, w)
  | _, _ => (.general, P.general past g)

/-- **The machine that keeps its alternatives on the stacks `I`, and decides at every step** who does a goal
that is begun. `use` may look at everything: the state, the stacks, and a note of its own. -/
def Program.stackMachine {N : Type*} (use : N → Holding G K B S A E X σ → Bool)
    (note : N → Holding G K B S A E X σ → N) :
    Machine (N × Holding G K B S A E X σ) (List (Shown A E) × Option X) where
  next z := (onStacks P I sides (P.enter (use z.1 z.2)) z.2).map fun c => (note z.1 z.2, c)
  seen z := (z.2.shown, z.2.error)

/-- Where the machine stands in the beginning, with empty stacks. -/
def Work.startOn (st : σ) (w : Work G K B S A E X) : Holding G K B S A E X σ :=
  begin I ⟨[], none, .ends, ⟨[], none⟩, st, 0⟩ w ⟨[], none⟩

end Machine

end Mettapedia.Machines.MixedExecution
