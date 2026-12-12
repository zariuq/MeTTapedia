module

public import Mettapedia.GSLT.Compilation.ServiceReplyGraph

/-! # First replies and ordinary reach of terminal publications -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.TerminalPublications
open DeterministicSegments (firstReply)
open FiniteServiceReplies (EveryReply)
open InevitableObservation (Inevitable)
open Control.AuthoredEvaluation
variable {X : Type}

def observe (visible : X → Bool) (x : X) := if visible x then some x else none

@[simp] theorem observe_some (visible : X → Bool) (x y : X) :
    observe visible x = some y ↔ visible x = true ∧ x = y := by
  by_cases h : visible x <;> simp [observe,h]

@[simp] theorem observe_none (visible : X → Bool) (x : X) :
    observe visible x = none ↔ visible x = false := by cases h : visible x <;> simp [observe,h]

variable {step : X → X → Prop} {visible : X → Bool} {s : X}

private theorem silent_prefix (stopped : ∀ y, firstReply step (observe visible) s y → ∀ v, ¬ step y v)
    {y : X} (path : Relation.ReflTransGen step s y) :
    Relation.ReflTransGen (fun u v => ((observe visible u).isNone = true ∧ step u v)) s y := by
  induction path with
  | refl => exact .refl
  | @tail x y _ edge ih =>
    cases h : visible x with
    | false => exact ih.tail ⟨by simp [observe,h],edge⟩
    | true => exact (stopped x ⟨x,ih,by simp [h]⟩ y edge).elim

theorem first_iff (stopped : ∀ y, firstReply step (observe visible) s y → ∀ v, ¬ step y v) (y : X) :
    firstReply step (observe visible) s y ↔ Relation.ReflTransGen step s y ∧ visible y = true := by
  constructor
  · rintro ⟨z,path,seen⟩
    obtain ⟨h,rfl⟩ := (observe_some ..).mp seen
    exact ⟨Relation.ReflTransGen.mono (fun _ _ edge => edge.2) s z path,h⟩
  · rintro ⟨path,h⟩
    exact ⟨y,silent_prefix stopped path,by simp [h]⟩

theorem every_iff (stopped : ∀ y, firstReply step (observe visible) s y → ∀ v, ¬ step y v) (p : X → Prop) :
    EveryReply step (observe visible) s p ↔ Inevitable step (fun z => visible z = true ∧ p z) s := by
  let rel : X → X → Prop := fun u v => u = v ∧ Relation.ReflTransGen step s u
  let cut : X → X → Prop := fun u v => observe visible u = none ∧ step u v
  have fwd : ∀ u v, rel u v → ∀ y, cut u y → ∃ z, step v z ∧ rel y z := by
    rintro u _ ⟨rfl,prior⟩ y ⟨_,edge⟩
    exact ⟨y,edge,rfl,prior.tail edge⟩
  have back : ∀ u v, rel u v → ∀ z, step v z → ∃ y, cut u y ∧ rel y z := by
    rintro u _ ⟨rfl,prior⟩ z edge
    cases h : visible u with
    | true => exact (stopped _ ((first_iff stopped u).mpr ⟨prior,h⟩) _ edge).elim
    | false => exact ⟨z,⟨by simp [h],edge⟩,rfl,prior.tail edge⟩
  have obs (u : X) : (∃ a, observe visible u = some a ∧ p a) ↔ visible u = true ∧ p u := by simp
  constructor
  · intro h
    exact Must.carry (rel := rel) (a := cut) (fun u _ r h => r.1 ▸ (obs u).mp h) fwd back h s ⟨rfl,.refl⟩
  · intro h
    exact Must.carry (rel := fun v u => rel u v) (b := cut)
      (fun u v r h => (obs v).mpr (r.1 ▸ h)) (fun v u r => back u v r) (fun v u r => fwd u v r) h s ⟨rfl,.refl⟩
end Mettapedia.GSLT.Compilation.TerminalPublications
