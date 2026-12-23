module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementScan

/-!
# Selecting checked proof pairs

A key specifies both the input command and its offered response.
Matching the proposed source against an actual input compares the
entire command. A permission for another proof of the same endpoints
is inapplicable. The reader also checks the exterior and the rule
that a comparison cannot create a firing.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Menu

variable {X Y : Object} {κ : Type}

structure Entry (Y : Object) where
  source : Command
  result : Path Y.stage

local instance : DecidableEq Event := Prefixes.eventEq

def Accepts (f : Pattern → Pattern) (c : Command) (u : Entry Y) :=
  c = u.source ∧ f c.first = u.result.start ∧ f c.last = u.result.finish ∧
  (c.event = none → Silent u.result.steps)

instance (c : Command) (u : Entry Y) : Decidable (Accepts f c u) := by
  unfold Accepts
  infer_instance

def request (f : Pattern → Pattern) (c : Command) (u : Entry Y) : Option (Image Y f c) :=
  if h : Accepts f c u then
    some ⟨u.result.steps,by rw [h.2.1,h.2.2.1];exact u.result.checked,h.2.2.2⟩
  else none

def reader (X : Object) (f : Pattern → Pattern) (list : κ → Entry Y) : Reader X Y κ where
  term := f
  read c k := request f c.val (list k)

variable (list : κ → Entry Y)

theorem at_key (c : Ticket X) (k : κ) (xs : Word) :
    Cycle.issued (reader X f list) (c,k) xs ↔
      Accepts f c.val (list k) ∧ (list k).result.steps = xs := by
  simp only [Cycle.issued,reader,request]
  split <;> simp_all

theorem receives (c : Ticket X) (k : κ) (q : Path Y.stage) :
    (reader X f list).result (Path.single c.val c.property) [k] = some q ↔
      Accepts f c.val (list k) ∧ (list k).result = q := by
  rw [Reader.once]
  simp only [reader,request]
  split
  · rename_i h
    simp only [Option.some.injEq,exists_eq_left',and_iff_right h]
    rw [show Reader.middle _ = (list k).result from Path.ext h.2.1 h.2.2.1 rfl]
  · simp_all

theorem serves (c : Command) (ys : Word) :
    (reader X f list).view.sends c ys ↔ c.valid X.stage ∧
      ∃ k, Accepts f c (list k) ∧ (list k).result.steps = ys := by
  constructor
  · rintro ⟨h,k,ok⟩
    exact ⟨h,k,(at_key (f := f) list (⟨c,h⟩ : Ticket X) k _).mp ok⟩
  rintro ⟨h,k,ok⟩
  exact ⟨h,k,(at_key (f := f) list (⟨c,h⟩ : Ticket X) k _).mpr ok⟩

end Menu

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
