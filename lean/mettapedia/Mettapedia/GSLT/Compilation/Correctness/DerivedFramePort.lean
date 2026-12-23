module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameArguments
public import Mettapedia.GSLT.Control.FramedCoherence

/-!
# Closing a selected proof under a simultaneous binder

Preserve the exact opening names, the selected focus, and the labels
on the displayed binder. Check both endpoints of each open event,
including intermediate endpoints of a longer block. This construction
covers equal endpoints of both exterior conversion segments. Equations
inside the proof and its premises remain governed by the selected rule.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames closeNames closeNames_openNames)

structure Port (A : Stage) where
  guide : Stage.Guide A
  symbol : String
  left : List Pattern
  right : List Pattern
  binder : Pattern
  names : List String

namespace Port

variable (p : Port A)

def body (x : Pattern) := closeNames 0 p.names x
def bind (x : Pattern) := withBody p.binder (p.body x)
def wrap (x : Pattern) := args p.symbol p.left p.right (p.bind x)

def frame (e : Event) : Event :=
  { nest (.port p.left.length) p.wrap e with focus := e.focus.under p.names }

/-- Regions outside the chosen proof can use different positions.
This checks the given port and the concrete next occupant. -/
def accepts (e : Event) : Bool :=
  decide (e.start = e.before) && decide (e.after = e.finish) &&
    decide ((binderOf p.binder).map Prod.fst = some p.names.length) &&
    decide p.names.Nodup && decide (∀ z ∈ p.names, z ∉ p.guide.literals) &&
    decide (openNames 0 p.names (p.body e.before) = e.before) &&
    decide (openNames 0 p.names (p.body e.after) = e.after) &&
    (A.places.port () p.symbol (p.left ++ p.bind e.before :: p.right) p.left.length).isSome

theorem read {x : Pattern} (shape : (binderOf p.binder).map Prod.fst = some p.names.length) :
    binderOf (p.bind x) = some (p.names.length,p.body x) := by
  obtain ⟨⟨n,t⟩,atBinder,len⟩ := Option.map_eq_some_iff.mp shape
  change n = p.names.length at len
  subst n
  rcases binderOf_eq_some atBinder with ⟨label,h,u⟩|⟨labels,h⟩
  · simp [bind,h,← u]
  · simp [bind,h]

theorem replace (shape : (binderOf p.binder).map Prod.fst = some p.names.length)
    (x y : Pattern) : withBody (p.bind x) (p.body y) = p.bind y := by
  obtain ⟨⟨_,_⟩,atBinder,_⟩ := Option.map_eq_some_iff.mp shape
  exact withBody_withBody atBinder _ _

theorem unbind (b x : Pattern) (h : binderOf b = some (p.names.length,x))
    (same : p.binder = b) (fresh : ∀ s ∈ p.names, s ∉ Substitution.freeVars x)
    (distinct : p.names.Nodup) : p.bind (openNames 0 p.names x) = b := by
  unfold bind body
  rw [closeNames_openNames 0 p.names x distinct fresh,same]
  rcases binderOf_eq_some h with ⟨_,rfl,_⟩|⟨_,rfl⟩ <;> rfl

theorem checked (e : Firing A) (allowed : p.accepts e.val) :
    Event.program A (p.frame e.val) := by
  obtain ⟨_,selected,_⟩ := (Event.check_iff _ _).mp e.property
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at allowed
  obtain ⟨⟨⟨⟨⟨⟨⟨first,last⟩,shape⟩,distinct⟩,fresh⟩,before⟩,after⟩,use⟩ := allowed
  obtain ⟨opened,activate⟩ := Option.isSome_iff_exists.mp use
  have clear (z : String) (m : z ∈ p.names) :
      z ∉ SelectedOpening.outside p.guide.literals (p.body e.val.before) (p.body e.val.after) := by
    simp only [SelectedOpening.outside,List.mem_append,not_or]
    exact ⟨fresh z m,not_mem_freeVars_closeNames _ _ _ _ m,not_mem_freeVars_closeNames _ _ _ _ m⟩
  have atOpen : Selected A.places (Event.declared A)
      (openNames 0 p.names (p.body e.val.before)) e.val.place
      (openNames 0 p.names (p.body e.val.after)) e.val.focus := by
    rw [before,after]
    exact selected
  have step := SelectedOpening.at_port (R := Event.declared A) p.guide.supported
    activate (by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl)
    (p.read shape) distinct clear atOpen
  rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero,p.replace shape] at step
  apply (Event.check_iff ..).mpr
  refine ⟨?_,step,?_⟩
  · change (conversion A e.val.enter).r (p.wrap e.val.start) (p.wrap e.val.before)
    rw [first]
  · change (conversion A e.val.leave).r (p.wrap e.val.after) (p.wrap e.val.finish)
    rw [last]

end Port

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
