module

public import Mettapedia.Algorithms.WellFoundedServices.InertRecursor
public import Mettapedia.Languages.Lean.Recursion.RecipeFuel

/-!
# Transport along propositional accessibility computation

An implementation with a propositional unfolding law can replace
judgmental computation in proofs that observe only the resulting value.
The recursion may depend on the accessibility witness. Abstracting over
that witness moves the dependency inside the result type of an inert
recursor. Both well-founded fixpoints and older eliminators can then be
compared at the same motives.

The last section connects the propositional result to actual structural
evaluation on a decreasing measure. No reduction of an accessibility
proof is required by that evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport

open Mettapedia.Order Mettapedia.Algorithms.WellFoundedServices
open Mettapedia.Languages.Lean.Recursion

universe u v w

variable {α : Sort u} {r : α → α → Prop} {x : α}

/-- The well-founded fixpoint requires accessibility only at the given
argument. The unfolding theorem works for opaque witnesses as well. -/
noncomputable def byFix (r : α → α → Prop) : InertRecursor.{u,v} r where
  recursor F a q := WellFounded.fixF F a (acc_of_accCode q)
  unfold F a q := WellFounded.fixF_eq F a (acc_of_accCode q)

theorem agrees {D : α → Sort v} (F : ∀ a, (∀ b, r b a → D b) → D a)
    (q : AccCode r x) :
    (InertRecursor.ofAcc r).recursor F x q = WellFounded.fixF F x (acc_of_accCode q) :=
  (InertRecursor.ofAcc r).rec_eq (byFix r) F q

abbrev Step (C : (a : α) → Acc r a → Sort v) :=
  (a : α) → (down : ∀ b, r b a → Acc r b) →
    (∀ b, (h : r b a) → C b (down b h)) → C a (Acc.intro a down)

variable {C : (a : α) → Acc r a → Sort v} {D : (a : α) → Acc r a → Sort w}

def body (F : Step C) (a : α) (next : ∀ b, r b a → ∀ h, C b h) (h : Acc r a) : C a h :=
  F a (fun _ rel => h.inv rel) (fun b rel => next b rel (h.inv rel))

def run (I : InertRecursor.{u,v} r) (F : Step C) (x : α) (h : Acc r x) : C x h :=
  I.recursor (C := fun a => ∀ proof, C a proof) (body F) x (accCode_of_acc h) h

theorem unfold (I : InertRecursor.{u,v} r) (F : Step C) (h : Acc r x) :
    run I F x h =
      F x (fun _ rel => h.inv rel) (fun y rel => run I F y (h.inv rel)) :=
  congrFun (I.unfold (body F) x (accCode_of_acc h)) h

/-- Two implementations may compute differently. The result relation
need only be preserved by a single body call at each point. -/
theorem related (I : InertRecursor.{u,v} r) (J : InertRecursor.{u,w} r)
    (F : Step C) (G : Step D) (R : ∀ a h, C a h → D a h → Prop)
    (preserve : ∀ a down left right,
      (∀ y edge, R y (down y edge) (left y edge) (right y edge)) →
      R a (Acc.intro a down) (F a down left) (G a down right))
    (h : Acc r x) : R x h (run I F x h) (run J G x h) := by
  induction h with
  | intro a down ih =>
    rw [unfold,unfold J]
    exact preserve a down _ _ ih

/-- A proof-dependent eliminator is determined pointwise by its
computation equation. This includes proofs other than constructors. -/
theorem unique (I : InertRecursor.{u,v} r) (F : Step C)
    (g : ∀ a h, C a h)
    (eq : ∀ a (h : Acc r a), g a h =
      F a (fun _ rel => h.inv rel) (fun b rel => g b (h.inv rel)))
    (h : Acc r x) : run I F x h = g x h := by
  induction h with
  | intro a down ih =>
    rw [unfold,eq a]
    exact congrArg (F a down) (funext fun b => funext fun rel => ih b rel)

theorem independent (I J : InertRecursor.{u,v} r) (F : Step C) :
    run I F = run J F := by
  funext a h
  exact unique I F (run J F) (fun _ p => unfold J F p) h

/-- Re-express the recursive call with an accessibility proof
dependent motive in the language of ordinary well-founded fixpoints. -/
theorem as_fix (F : Step C) (h : Acc r x) :
    run (InertRecursor.ofAcc r) F x h =
      WellFounded.fixF (C := fun a => ∀ p, C a p) (body F) x h h :=
  congrFun (congrFun (independent (InertRecursor.ofAcc r) (byFix r) F) x) h

theorem bounded {B : α → Sort v} (measure : α → Nat)
    (recipe : ∀ x, (∀ y, measure y < measure x → B y) → B x)
    (seed : ∀ x, B x) (fuel : Nat) (bound : measure x < fuel)
    (h : Acc (fun y x => measure y < measure x) x) :
    AccessibleRecipe.fuel measure recipe seed fuel x = WellFounded.fixF recipe x h :=
  (AccessibleRecipe.fuel_eq_evaluate measure recipe seed fuel x bound).trans
    (agrees recipe (accCode_measure measure x))

end Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport
