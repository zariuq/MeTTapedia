module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameSlot

/-!
# Moving blocks through nested positions

Check each layer at the point where it is used. A layer nearest the
root may become inactive even though all deeper layers remain valid.
The same address is used throughout the block.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

abbrev Context (A : Stage) := List (Slot A)

/-- Outermost slot first, in the same order as an occurrence address. -/
def wrap (ss : Context A) (x : State A) : State A := ss.foldr Slot.wrap x
def frame (ss : Context A) (e : Event) := ss.foldr Slot.frame e
def accepts (ss : Context A) (e : Event) : Bool :=
  match ss with
  | [] => true
  | s::ss => accepts ss e && s.accepts (frame ss e)

def peel : Context A → Event → Option Event
  | [],e => some e
  | s::ss,e => (s.peel e).bind (peel ss)

variable (ss : Context A)

theorem boundaries (e : Event) :
    ((frame ss e).start,(frame ss e).finish) = (wrap ss e.start,wrap ss e.finish) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    exact (s.boundaries _).trans (congrArg (Prod.map s.wrap s.wrap) ih)

theorem labels (e : Event) :
    (frame ss e).place = ss.map Slot.mark ++ e.place ∧ (frame ss e).focus.proof = e.focus.proof := by
  induction ss with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    exact ⟨(s.address _).trans (congrArg (s.mark :: ·) ih.1),(s.proof _).trans ih.2⟩

theorem recover (e : Event) (ok : accepts ss e) : peel ss (frame ss e) = some e := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨earlier,here⟩ := Bool.and_eq_true_iff.mp ok
    change (s.peel (s.frame (frame ss e))).bind _ = _
    rw [s.roundtrip _ here]
    exact ih earlier

theorem checked (e : Firing A) (ok : accepts ss e.val) : Event.program A (frame ss e.val) := by
  induction ss with
  | nil => exact e.property
  | cons s ss ih =>
    obtain ⟨earlier,here⟩ := Bool.and_eq_true_iff.mp ok
    exact s.checked ⟨_,ih earlier⟩ here

section

variable (test : Event → Bool) (valid : ∀ e : Firing A, test e.val → Event.program A (frame ss e.val))

def place : Action A A (wrap ss) := fun e h =>
  if ok : test e.val then
    some (single ⟨_,valid e ok⟩
      ((boundaries ss e.val).trans (congrArg (Prod.map (wrap ss) (wrap ss)) h.down)))
  else none

variable {x y : State A}

theorem walk_with (p : Trace A x y) :
    (Action.walk (place ss test valid) p).map word =
      if (word p).all (test) then some ((word p).map (frame ss)) else none := by
  induction p with
  | nil => rfl
  | @cons a b c e h p ih =>
    erw [Action.walk.eq_2]
    change _ = if (e.val :: word p).all (test) then
      some ((e.val :: word p).map (frame ss)) else none
    rw [List.all_cons,List.map_cons]
    by_cases ok : test e.val
    · have step : place ss test valid e h = some (single ⟨_,valid e ok⟩
          ((boundaries ss e.val).trans (congrArg (Prod.map (wrap ss) (wrap ss)) h.down))) := by
        unfold place
        exact dite_eq_left ok
      rw [step,Option.bind_some,ok,Bool.true_and]
      calc
        _ = ((Action.walk (place ss test valid) p).map word).map (frame ss e.val :: ·) := by
          rw [Option.map_map,Option.map_map]
          rfl
        _ = _ := by rw [ih];split <;> rfl
    · have step : place ss test valid e h = none := by unfold place;exact dite_eq_right ok
      rw [step]
      simp [ok]

theorem image_with (p : History A) :
    (imageOf (place ss test valid) p).map (fun q => word q.block.val) =
      if (word p.block.val).all (test) then some ((word p.block.val).map (frame ss)) else none := by
  erw [← walk_with ss test valid p.block.val,← Action.carry_val (place ss test valid) p.block,imageOf,Option.map_map,Option.map_map]
  rfl

end

/-- Publish a step with the original selected firing at the nested address.
Only the local slot conditions are tested. -/
def action : Action A A (wrap ss) := place ss (accepts ss) (checked ss)

theorem walk {x y : State A} (p : Trace A x y) :
    (Action.walk (action ss) p).map word =
      if (word p).all (accepts ss) then some ((word p).map (frame ss)) else none :=
  walk_with ss _ (checked ss) p

theorem image (p : History A) :
    (imageOf (action ss) p).map (fun q => word q.block.val) =
      if (word p.block.val).all (accepts ss) then some ((word p.block.val).map (frame ss)) else none :=
  image_with ss _ (checked ss) p

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
