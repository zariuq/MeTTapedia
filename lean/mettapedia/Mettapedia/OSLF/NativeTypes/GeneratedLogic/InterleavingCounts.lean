module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.InterleavingObservations

/-!
# Cardinalities for three different observers

For two nonempty local proofs, the local histories give one answer,
the choice of the first participant gives two, and the complete word
of participant choices distinguishes all schedules. Thus even a
one-bit observation can invalidate serialization, and even an
observation of all schedule bits need not record the payloads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.RouteOrder

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.Ultrainfinite.Interleaving

universe u v w z h

variable {X : Type u} {Y : Type v} {A : X → X → Type w} {B : Y → Y → Type z}
    {x x' : X} {y y' : Y} {a b : X × Y}

def Schedule.word : {m n : ℕ} → Schedule m n → List Bool
  | _,_,.done => []
  | _,_,.left rest => false :: rest.word
  | _,_,.right rest => true :: rest.word

theorem Schedule.word_injective {m n : ℕ} : Function.Injective (@word m n) := by
  intro p
  induction p with
  | done => intro q _; cases q; rfl
  | left p ih =>
    intro q h
    cases q with
    | left q => exact congrArg left (ih (List.cons.inj h).2)
    | right => cases (List.cons.inj h).1
  | right p ih =>
    intro q h
    cases q with
    | left => cases (List.cons.inj h).1
    | right q => exact congrArg right (ih (List.cons.inj h).2)

def word (r : Run A B a b) := Route.trace side r

theorem order_word (r : Run A B a b) : (plan r).order.word = word r := by
  induction r with
  | refl => rfl
  | cons e _ ih =>
    cases e with
    | left => exact congrArg (false :: ·) ih
    | right => exact congrArg (true :: ·) ih

variable (p : Route A x x') (q : Route B y y')

theorem word_weave (s : Schedule p.length q.length) :
    word (weaveFibre p q s).val = s.word := by
  rw [← order_word]
  exact congrArg (fun r : Plan A B (x,y) (x',y') => r.order.word) (plan_execute ⟨p,q,s⟩)

theorem word_separates : Function.Injective (fun r : Fibre p q => word r.val) := by
  intro r s same
  obtain ⟨i,rfl⟩ := (recipes p q).2 r
  obtain ⟨j,rfl⟩ := (recipes p q).2 s
  dsimp only at same
  rw [word_weave,word_weave] at same
  exact congrArg _ (Schedule.word_injective same)

theorem word_card : Nat.card (Seen p q word) = (p.length + q.length).choose p.length :=
  (maximal p q word).mpr (word_separates _ _)

def histories (r : Run A B a b) := (projectLeft r,projectRight r)

theorem histories_card : Nat.card (Seen p q histories) = 1 :=
  one_of_invariant p q histories (fun _ _ swapped =>
    Prod.ext (swap_projects swapped).1 (swap_projects swapped).2)

def first (r : Run A B a b) : Bool := (word r).headD false

theorem first_onto (left : p.length ≠ 0) (right : q.length ≠ 0) :
    Function.Surjective (fun r : Fibre p q => first r.val) := by
  have equal := schedules_project p q
  intro choice
  cases choice with
  | false =>
    refine ⟨⟨leftThenRight p q,equal.1,equal.2.1⟩,?_⟩
    cases p with
    | refl => exact False.elim (left rfl)
    | cons => rfl
  | true =>
    refine ⟨⟨rightThenLeft p q,equal.2.2.1,equal.2.2.2⟩,?_⟩
    cases q with
    | refl => exact False.elim (right rfl)
    | cons => rfl

theorem first_card (left : p.length ≠ 0) (right : q.length ≠ 0) :
    Nat.card (Seen p q first) = 2 := by
  have onto : Function.Surjective (fun r : Seen p q first => r.val) := by
    intro bit
    obtain ⟨r,h⟩ := first_onto p q left right bit
    exact ⟨read p q first r,h⟩
  rw [Nat.card_eq_of_bijective _ ⟨Subtype.val_injective,onto⟩,Nat.card_eq_fintype_card]
  rfl

theorem first_obstructs (left : p.length ≠ 0) (right : q.length ≠ 0) :
    ¬ Invariant (first (A := A) (B := B) (a := (x,y)) (b := (x',y'))) := by
  intro safe
  have bad := (one_of_invariant p q _ safe).symm.trans (first_card p q left right)
  contradiction

/-- Count a finite family of local proof occurrences. An index is
retained even when another occurrence has exactly the same payload. -/
theorem total {I J : Type*} [Fintype I] [Fintype J] (left : I → Route A x x') (right : J → Route B y y') :
    Nat.card (Σ i, Σ j, Fibre (left i) (right j)) =
      ∑ i, ∑ j, ((left i).length + (right j).length).choose (left i).length := by
  let _ : ∀ i j, Finite (Fibre (left i) (right j)) := fun i j => fibre_finite _ _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => fibre_card _ _

section Example

/-- These local events leave the same Boolean state and carry the same
payload. Every distinction in the three counts comes from the observer. -/
private inductive Pulse : Bool → Bool → Type where
  | beat : Pulse false false

private def two : Route Pulse false false := .cons .beat (.cons .beat (.refl false))
private def one : Route Pulse false false := .cons .beat (.refl false)

private theorem comparison :
    Nat.card (Seen two one histories) = 1 ∧ Nat.card (Seen two one first) = 2 ∧
    Nat.card (Seen two one word) = 3 :=
  ⟨histories_card _ _,first_card _ _ (by decide) (by decide),(word_card two one).trans (by decide)⟩

private theorem repeated :
    Nat.card (Σ _ : Bool, Σ _ : Bool, Fibre two one) = 12 := by
  rw [total (fun _ : Bool => two) (fun _ : Bool => one)]
  decide

end Example
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.RouteOrder
