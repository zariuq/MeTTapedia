module

public import Mettapedia.GSLT.Compilation.FiniteServiceReplies

/-! # Replacing a service call by its small steps

A caller stores an unfinished service and steps it until its first reply. A
reply advances to its own continuation. Matching every outgoing edge at
these intermediate states suffices to realize and reflect finite success and
universal eventual publication, including a service that can run forever.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ServiceContinuation
open InevitableObservation (Inevitable)
open DeterministicSegments (firstReply)
open FiniteServiceReplies (EveryReply)
variable {X Y A : Type*}

structure Call (step : X → X → Prop) (service : Y → Y → Prop) (read : Y → Option A) where
  inside : Y → X
  resume : A → X
  waiting : ∀ t, read t = none → ∀ u, step (inside t) u ↔ ∃ z, service t z ∧ u = inside z
  returning : ∀ t a, read t = some a → ∀ u, step (inside t) u ↔ u = resume a

variable {step : X → X → Prop} {service : Y → Y → Prop} {read : Y → Option A}
    (call : Call step service read)

theorem Call.reaches_iff (goal : X) (hidden : ∀ t, call.inside t ≠ goal) (t : Y) :
    Relation.ReflTransGen step (call.inside t) goal ↔ ∃ a, firstReply service read t a ∧
      Relation.ReflTransGen step (call.resume a) goal := by
  constructor
  · intro run
    suffices ∀ x, Relation.ReflTransGen step x goal → ∀ t, x = call.inside t →
        ∃ a, firstReply service read t a ∧ Relation.ReflTransGen step (call.resume a) goal from
      this _ run t rfl
    intro x h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro t eq; exact (hidden t eq.symm).elim
    | @head u v edge tail ih =>
      rintro t rfl
      cases r : read t with
      | some a =>
        obtain rfl := (call.returning t a r v).mp edge
        exact ⟨a,⟨t,.refl,r⟩,tail⟩
      | none =>
        obtain ⟨z,one,atZ⟩ := (call.waiting t r v).mp edge
        obtain ⟨a,⟨end_,path,seen⟩,rest⟩ := ih z atZ
        exact ⟨a,⟨end_,.head ⟨by simp [r],one⟩ path,seen⟩,rest⟩
  · rintro ⟨a,⟨z,path,r⟩,rest⟩
    have prefixPath : Relation.ReflTransGen step (call.inside t) (call.inside z) := by
      clear r
      induction path with
      | refl => exact .refl
      | tail _ edge ih => exact ih.tail ((call.waiting _ (Option.isNone_iff_eq_none.mp edge.1) _).mpr ⟨_,edge.2,rfl⟩)
    exact prefixPath.trans (.head ((call.returning z a r _).mpr rfl) rest)

theorem Call.inevitable_iff (p : X → Prop) (hidden : ∀ t, ¬p (call.inside t)) (t : Y) :
    Inevitable step p (call.inside t) ↔ EveryReply service read t (fun a => Inevitable step p (call.resume a)) := by
  constructor
  · intro win
    suffices ∀ x, Inevitable step p x → ∀ t, x = call.inside t →
        EveryReply service read t (fun a => Inevitable step p (call.resume a)) from this _ win t rfl
    intro x h
    induction h with
    | hit ok => rintro t rfl; exact (hidden t ok).elim
    | @progress x live all ih =>
      rintro t rfl
      cases r : read t with
      | some a => exact .hit ⟨a,r,all _ ((call.returning t a r _).mpr rfl)⟩
      | none =>
        obtain ⟨y,edge⟩ := live
        obtain ⟨z,one,_⟩ := (call.waiting t r y).mp edge
        exact .progress ⟨z,r,one⟩ fun z e => ih _ ((call.waiting t r _).mpr ⟨z,e.2,rfl⟩) z rfl
  · intro replies
    induction replies with
    | @hit t ok =>
      obtain ⟨a,r,win⟩ := ok
      refine .progress ⟨_,(call.returning t a r _).mpr rfl⟩ ?_
      intro z e
      exact (call.returning t a r z).mp e ▸ win
    | @progress t enabled _ ih =>
      obtain ⟨z,r,e⟩ := enabled
      refine .progress ⟨_,(call.waiting t r _).mpr ⟨z,e,rfl⟩⟩ ?_
      intro y h
      obtain ⟨z,move,rfl⟩ := (call.waiting t r y).mp h
      exact ih z ⟨r,move⟩

end Mettapedia.GSLT.Compilation.ServiceContinuation
