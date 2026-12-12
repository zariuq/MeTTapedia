module

public import Mettapedia.Machines.OrderedProtocol.Erasure

/-! # Emitting program effects distinctly from observer marks
Each primitive computes one reached world, a finite batch of original
effects and its exit at that world. Ordered alternatives and sequencing
compose these actions without giving guest primitives a marker constructor. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.OrderedProtocol.ObservedAction
open Mettapedia.Logic.ConstraintTypes (Trace)
variable {S W F P E A M : Type}

inductive Exit (S F P : Type) where
  | yield (s : S) | cutYield (s : S) | next | saved | fault (f : F) | pause (p : P)

structure Reply (S W F P E : Type) where
  world : W
  effects : List E
  exit : Exit S F P

def invoke {Out : Type} (emit : E → Out) (op : S → W → Reply S W F P E) :
    Kernel S W F P (Trace A F Out) := fun s ok next saved fault pause w =>
  let r := op s w
  let tail := match r.exit with
    | .yield s' => ok s' next r.world
    | .cutYield s' => ok s' saved r.world
    | .next => next r.world
    | .saved => saved r.world
    | .fault e => fault e r.world
    | .pause p => pause p r.world
  r.effects.foldr (fun e t => .effect (emit e) t) tail

private theorem batch (es : List E) (x : Trace A F (Sum M E)) (y : Trace A F E) (same : Erasure.erase x = y) :
    Erasure.erase (es.foldr (fun e t => .effect (.inr e) t) x) =
      es.foldr Trace.effect y := by
  induction es with
  | nil => exact same
  | cons _ _ ih => exact congrArg (Trace.effect _) ih

theorem invoke_sim (op : S → W → Reply S W F P E) :
    Erasure.Sim (Erasure.erase (Mark:=M) (A:=A)) (invoke Sum.inr op) (invoke id op) := by
  intro s ok ok' no no' saved saved' f f' p p' yes hn hs hf hp w
  unfold invoke
  cases h : op s w with
  | mk reached es finish =>
    apply batch
    cases finish with
    | yield v => exact yes v no no' hn reached
    | cutYield v => exact yes v saved saved' hs reached
    | next => exact hn reached
    | saved => exact hs reached
    | fault e => exact hf e reached
    | pause e => exact hp e reached

end Mettapedia.Machines.OrderedProtocol.ObservedAction

