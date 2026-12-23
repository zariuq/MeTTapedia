module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameOuter
public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptEquality

/-!
# Paths with explicit changes of representative

An empty word stays at its starting point. A conversion can change
representative with no proper firing and keeps its particular proof.
A firing returning to its own input remains a proper firing. The
starting point of an empty word is essential to its identity.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

inductive Command where
  | fire (e : Event)
  | convert (start finish : Pattern) (proof : Proof)

namespace Command

def first : Command → Pattern
  | .fire e => e.start
  | .convert x _ _ => x

def last : Command → Pattern
  | .fire e => e.finish
  | .convert _ y _ => y

def event : Command → Option Event
  | .fire e => some e
  | .convert .. => none

def valid (A : Stage) : Command → Prop
  | .fire e => Event.program A e
  | .convert x y h => h.verify A.provider A.definition (.conv x y)

local instance : DecidableEq Event := Prefixes.eventEq
local instance : DecidableEq Proof := Ordered.Native.Copying.Converting.proofEq

instance : DecidableEq Command
  | .fire _,.fire _ => decidable_of_iff _ (eq_iff_iff.mp (fire.injEq ..)).symm
  | .convert ..,.convert .. => decidable_of_iff _ (eq_iff_iff.mp (convert.injEq ..)).symm
  | .fire _,.convert .. | .convert ..,.fire _ => isFalse (fun h => nomatch h)

end Command

abbrev Word := List Command
def proper (xs : Word) := xs.filterMap Command.event
def Silent (xs : Word) := proper xs = []

instance (xs : Word) : Decidable (Silent xs) :=
  decidable_of_iff ((proper xs).isEmpty = true) List.isEmpty_iff

def Joined : Pattern → Pattern → Word → Prop
  | x,y,[] => x = y
  | x,y,c::cs => x = c.first ∧ Joined c.last y cs

instance instDecidableJoined (x y : Pattern) : (xs : Word) → Decidable (Joined x y xs)
  | [] => inferInstanceAs (Decidable (x = y))
  | c::cs =>
    letI := instDecidableJoined c.last y cs
    inferInstanceAs (Decidable (x = c.first ∧ Joined c.last y cs))

def Checked (A : Stage) (x y : Pattern) (xs : Word) :=
  Joined x y xs ∧ ∀ c ∈ xs, Command.valid A c

theorem nil (A : Stage) (x y : Pattern) : Checked A x y [] ↔ x = y := by
  simp [Checked,Joined]

theorem cons (A : Stage) (x y : Pattern) (c : Command) (cs : Word) :
    Checked A x y (c::cs) ↔ x = c.first ∧ c.valid A ∧ Checked A c.last y cs := by
  simp only [Checked,Joined,List.forall_mem_cons]
  tauto

theorem split (A : Stage) (x z : Pattern) (xs ys : Word) :
    Checked A x z (xs ++ ys) ↔ ∃ y, Checked A x y xs ∧ Checked A y z ys := by
  induction xs generalizing x with
  | nil => simp [nil]
  | cons c cs ih =>
    rw [List.cons_append,cons,ih]
    simp only [cons]
    exact ⟨fun ⟨a,b,y,h,t⟩ => ⟨y,⟨a,b,h⟩,t⟩,
      fun ⟨y,⟨a,b,h⟩,t⟩ => ⟨a,b,y,h,t⟩⟩

theorem end_unique {xs : Word} {x y z : Pattern}
    (l : Joined x y xs) (r : Joined x z xs) : y = z := by
  induction xs generalizing x with
  | nil => exact (show x = y from l).symm.trans r
  | cons _ xs ih => exact ih l.2 r.2

@[ext] structure Path (A : Stage) where
  start : Pattern
  finish : Pattern
  steps : Word
  checked : Checked A start finish steps

namespace Path

def stay (x : Pattern) : Path A := ⟨x,x,[],(nil ..).mpr rfl⟩

def single (c : Command) (good : c.valid A) : Path A :=
  ⟨c.first,c.last,[c],(cons ..).mpr ⟨rfl,good,(nil ..).mpr rfl⟩⟩

def join (p q : Path A) (key : p.finish = q.start) : Path A :=
  ⟨p.start,q.finish,p.steps ++ q.steps,
    (split ..).mpr ⟨_,p.checked,key.symm ▸ q.checked⟩⟩

theorem agree (p q : Path A) (start : p.start = q.start) (steps : p.steps = q.steps) : p = q := by
  apply Path.ext start _ steps
  have yes := p.checked.1
  rw [start,steps] at yes
  exact end_unique yes q.checked.1

theorem units (p : Path A) :
    (stay p.start).join p rfl = p ∧ p.join (stay p.finish) rfl = p := by
  exact ⟨agree _ _ rfl rfl,agree _ _ rfl (List.append_nil _)⟩

theorem associative (p q r : Path A) (l : p.finish = q.start) (m : q.finish = r.start) :
    (p.join q l).join r m = p.join (q.join r m) l :=
  agree _ _ rfl (List.append_assoc ..)

end Path

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
