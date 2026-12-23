module

public import Mettapedia.GSLT.Compilation.Correctness.OpenBinderFirings

/-!
# Ordered histories through a premise under an abstraction

A binding field takes a proof of one rule at the root of its body.
Internal conversions can use the full declared equations. At each
intermediate state the result is the input of the next abstraction.
The action carries each proof occurrence once, in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.BindingField

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EngineCoded.Schematic.Uniform.Conversion (Claim)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open Structural (Event)

namespace Schema

/-- Conversion of the request, the actual child proof, and conversion
of its result are three different caller slots. -/
def caller : List (Event → Claim) :=
  [fun e => .conv e.start e.before,
   fun e => .step e.before e.focus.proof e.after,
   fun e => .conv e.after e.finish]

variable (b : Schema) {A : Stage}

def inside (e : Event) : Event :=
  root (b.wrap e.start) (b.proof e.start e.finish e.focus.proof) (b.wrap e.finish)

variable (site : A.definition.rewrites[b.index]? = some b.written)
  (mode : A.reading = .equational)

include site in
theorem open_event :
    Open A.provider A.definition caller (fun e => .step (b.wrap e.start)
      (b.proof e.start e.finish e.focus.proof) (b.wrap e.finish)) := by
  refine b.liftAround site Event.start Event.before Event.after Event.finish
    (fun e => e.focus.proof) none ?_ ?_ ?_
  · exact .caller (Γ := caller) ⟨0,by decide⟩
  · exact .caller (Γ := caller) ⟨1,by decide⟩
  · exact .caller (Γ := caller) ⟨2,by decide⟩

include site mode in
theorem install {e : Event} (hit : Event.program A e) (atRoot : e.place = []) :
    Event.program A (b.inside e) := by
  apply (b.open_event site).program mode e
  obtain ⟨left,step,right⟩ := (Event.check_iff _ _).mp hit
  rw [atRoot] at step
  have actual : StepValid A.provider A.definition e.before e.focus.proof e.after
      (declaredBoundaryPolicy A.provider A.definition) := by
    have contracted : Event.declared A e.before e.focus.proof e.after := by
      generalize e.before = x, e.after = y, e.focus = p at step ⊢
      cases step with
      | root used => exact used
    unfold Event.declared at contracted
    rw [mode] at contracted
    exact contracted
  intro i
  match i with
  | ⟨0,_⟩ => exact (show Equivalent A.provider A.definition e.start e.before from ⟨e.enter,left⟩)
  | ⟨1,_⟩ => exact actual
  | ⟨2,_⟩ => exact (show Equivalent A.provider A.definition e.after e.finish from ⟨e.leave,right⟩)

def enclosure (b : Schema) (A : Stage) : State A → State A := fun x => b.wrap x

def through (site : A.definition.rewrites[b.index]? = some b.written)
    (mode : A.reading = .equational) : Action A A (b.enclosure A) :=
  fun e h =>
    if root : e.val.place.isEmpty then
      some (single (A := A)
        ⟨b.inside e.val,b.install site mode e.property (List.isEmpty_iff.mp root)⟩
        (congrArg (Prod.map (b.enclosure A) (b.enclosure A)) h.down))
    else none

variable {x y : State A}

/-- The exact domain excludes a contextual child whose commitment is
at a deeper address. It includes all possible conversions at the root. -/
theorem walks (p : Trace A x y) :
    (Action.walk (b.through site mode) p).isSome ↔
      ∀ e ∈ p.sites _, (e : Firing A).val.place = [] := by
  induction p with
  | nil => simp [Action.walk,EventPath.sites]
  | @cons _ _ _ e h rest ih =>
    rw [Action.walk]
    by_cases atRoot : (e : Firing A).val.place = []
    · simp [through,atRoot,EventPath.sites,ih]
    · simp [through,atRoot,EventPath.sites]

theorem witnesses {p : Trace A x y} {q : Trace A (b.enclosure A x) (b.enclosure A y)}
    (found : Action.walk (b.through site mode) p = some q) :
    (q.sites _).map (fun e => (e : Firing A).val) =
      (p.sites _).map (fun e => b.inside (e : Firing A).val) ∧
    q.pathLength _ = p.pathLength _ := by
  induction p with
  | nil =>
    cases Option.some.inj found
    exact ⟨rfl,rfl⟩
  | @cons _ _ _ e h rest ih =>
    rw [Action.walk] at found
    obtain ⟨first,image,hit⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨last,remainder,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨mapped,size⟩ := ih remainder
    unfold through at image
    split at image
    · obtain rfl := Option.some.inj image
      constructor
      · exact congrArg (List.cons _) mapped
      · exact congrArg (1 + ·) size
    · contradiction

theorem admits (p : Block A x y) :
    (Action.carry (b.through site mode) p).isSome ↔
      ∀ e ∈ p.val.sites _, (e : Firing A).val.place = [] := by
  rw [Action.carry,Option.isSome_pmap]
  exact b.walks site mode _

theorem block {p : Block A x y} {q : Block A (b.enclosure A x) (b.enclosure A y)}
    (found : Action.carry (b.through site mode) p = some q) :
    (q.val.sites _).map (fun e => (e : Firing A).val) =
      (p.val.sites _).map (fun e => b.inside (e : Firing A).val) ∧
    q.val.pathLength _ = p.val.pathLength _ := by
  apply b.witnesses site mode
  rw [← Action.carry_val,found]
  rfl

section Transport

variable {B : Stage} (target : Schema)
  (atTarget : B.definition.rewrites[target.index]? = some target.written)
  (equations : B.reading = .equational) {f : State A → State B}
  (u : Action A B f) (w : Witness)
  (child : StepValid A.provider A.definition x w y)

/-- One actual proof of the premise gives the index into the child's
action. No other proof at those endpoints is tried. -/
def fromChild (u : Action A B f) (w : Witness)
    (child : StepValid A.provider A.definition x w y) :=
  u (x := x) (y := y) ⟨_,root_program child⟩ ⟨rfl⟩

def expand (atTarget : B.definition.rewrites[target.index]? = some target.written)
    (equations : B.reading = .equational) (u : Action A B f) (w : Witness)
    (child : StepValid A.provider A.definition x w y) :=
  (fromChild u w child).bind (Action.carry (target.through atTarget equations))

theorem domain :
    (target.expand atTarget equations u w child).isSome ↔
      ∃ p, fromChild u w child = some p ∧
        ∀ e ∈ p.val.sites _, (e : Firing B).val.place = [] := by
  rw [expand,Option.isSome_iff_exists]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨p,hp,hq⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨p,hp,(target.admits atTarget equations p).mp (Option.isSome_iff_exists.mpr ⟨q,hq⟩)⟩
  · rintro ⟨p,hp,all⟩
    rw [hp,Option.bind_some]
    exact Option.isSome_iff_exists.mp ((target.admits atTarget equations p).mpr all)

variable (onWrapper : ∀ t, f (b.enclosure A t) = target.enclosure B (f t))

def adjust (onWrapper : ∀ t, f (b.enclosure A t) = target.enclosure B (f t))
    (p : Block B (target.enclosure B (f x)) (target.enclosure B (f y))) :
    Block B (f (b.enclosure A x)) (f (b.enclosure A y)) :=
  (onWrapper x).symm ▸ (onWrapper y).symm ▸ p

/-- Promotion from a selected child to its conditional parent. The
child computation may consist of several receiving root commitments. -/
def promote (atTarget : B.definition.rewrites[target.index]? = some target.written)
    (equations : B.reading = .equational) (u : Action A B f) (w : Witness)
    (child : StepValid A.provider A.definition x w y)
    (onWrapper : ∀ t, f (b.enclosure A t) = target.enclosure B (f t)) :
    Action A B f :=
  fun e h => (target.expand atTarget equations u w child).bind fun p =>
    Action.selected (A := A) (B := B) (f := f) (x := b.enclosure A x) (y := b.enclosure A y)
      (b.proof x y w) (b.adjust target onWrapper p) e h

include site child in
theorem parent :
    Event.program A (root (b.enclosure A x) (b.proof x y w) (b.enclosure A y)) :=
  root_program ((b.valid site x y w none).mpr child)

include site in
theorem promotion {p : Block B (f x) (f y)}
    (found : fromChild u w child = some p)
    (all : ∀ e ∈ p.val.sites _, (e : Firing B).val.place = []) :
    ∃ q, target.expand atTarget equations u w child = some q ∧
      (q.val.sites _).map (fun e => (e : Firing B).val) =
        (p.val.sites _).map (fun e => target.inside (e : Firing B).val) ∧
      q.val.pathLength _ = p.val.pathLength _ ∧
      Action.walk (b.promote target atTarget equations u w child onWrapper)
        (single (A := A) (x := b.enclosure A x) (y := b.enclosure A y)
          ⟨_,b.parent site w child⟩ rfl).val =
        some (b.adjust target onWrapper q).val := by
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp ((target.admits atTarget equations p).mpr all)
  have receipt : target.expand atTarget equations u w child = some q := by
    rw [expand,found,Option.bind_some,hit]
  obtain ⟨same,count⟩ := target.block atTarget equations hit
  refine ⟨q,receipt,same,count,?_⟩
  unfold promote
  rw [receipt]
  exact Action.applied (f := f) (x := b.enclosure A x) (y := b.enclosure A y)
    (b.proof x y w) (b.adjust target onWrapper q) (b.parent site w child)

end Transport

#print axioms promotion
#print axioms domain
#print axioms open_event
#print axioms install
#print axioms walks
#print axioms witnesses

end Schema
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.BindingField
