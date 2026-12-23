module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenProofs
public import Mettapedia.GSLT.Compilation.Correctness.BindingPathAction

/-!
# Issuing the image found from a source root

An ordered interpretation supplies a partial action on occurrences.
Its exact domain at roots is decidable for a fixed source proof. The
positive output records the unique tree selected by the plan, and
substitution of actions extends it to nonempty histories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

def Call.event (a : Call) := root a.start a.proof a.finish

def Call.block (a : Call) (A : Stage) (ok : Event.program A a.event) : Block A a.start a.finish :=
  single ⟨_,ok⟩ rfl

variable {A B C : Stage} {f g : Plan} {a : Call}

theorem Linked.programs (h : Linked f A.definition B.definition a) :
    Event.program A a.event ∧ Event.program B (f.send a).event := by
  obtain ⟨left,right⟩ := h.sound A.provider B.provider
  exact ⟨root_program left,root_program right⟩

namespace Plan

def emit (f : Plan) (A B : Stage) (a : Call) :
    Option (Block B (f.term a.start) (f.term a.finish)) :=
  if hit : accepts f A.definition B.definition a then
    some ((f.send a).block B ((accepts_iff.mp hit).programs (A := A) (B := B)).2)
  else none

theorem emit_iff :
    (f.emit A B a).isSome ↔ Linked f A.definition B.definition a := by
  rw [← accepts_iff]
  unfold emit
  split
  · rename_i h; exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h; exact ⟨fun no => by contradiction,fun yes => (h yes).elim⟩

theorem output {p : Block B (f.term a.start) (f.term a.finish)} (found : f.emit A B a = some p) :
    (p.val.sites _).map (fun e => (e : Firing B).val) = [(f.send a).event] := by
  unfold emit at found
  split at found
  · obtain rfl := Option.some.inj found
    rfl
  · contradiction

def action (f : Plan) (A B : Stage) : Action A B f.term :=
  fun {x y} e _ =>
    let w := e.val.focus.proof
    letI := rootEq e.val x w y
    if e.val = root x w y then f.emit A B ⟨0,x,w,y⟩ else none

theorem action_iff {x y : State A} (e : Firing A) (h : Edge A x y e) :
    (f.action A B e h).isSome ↔
      e.val = root x e.val.focus.proof y ∧
        Linked f A.definition B.definition ⟨0,x,e.val.focus.proof,y⟩ := by
  dsimp only [action]
  split
  · rename_i eq
    exact (emit_iff.trans ⟨fun l => ⟨eq,l⟩,And.right⟩)
  · rename_i ne
    exact ⟨(fun h => nomatch h),fun h => (ne h.1).elim⟩

theorem step (h : Linked f A.definition B.definition a) (ok : Event.program A a.event) :
    Action.walk (f.action A B) (a.block A ok).val =
      some ((f.send a).block B (h.programs (A := A) (B := B)).2).val := by
  obtain ⟨d,x,w,y⟩ := a
  have start : accepts f A.definition B.definition ⟨0,x,w,y⟩ := by
    cases h with
    | rule read moved children => exact accepts_iff.mpr (.rule read moved children)
  simp only [Call.block,single]
  erw [Action.walk.eq_2]
  simp [action,Call.event,root,emit,start,Action.walk,single,Call.block]
  rfl

/-- Admission is complete for the selected image, including a proof
of that image from the given source, with no totality condition. -/
theorem success (a : Call) :
    accepts f A.definition B.definition a ↔
      ∃ (source : Event.program A a.event) (target : Event.program B (f.send a).event),
        Action.walk (f.action A B) (a.block A source).val =
          some ((f.send a).block B target).val := by
  constructor
  · intro hit
    have link := accepts_iff.mp hit
    obtain ⟨src,dst⟩ := link.programs (A := A) (B := B)
    exact ⟨src,dst,step link src⟩
  · rintro ⟨src,dst,yes⟩
    simp only [Call.block,single] at yes
    erw [Action.walk.eq_2] at yes
    obtain ⟨p,hp,_⟩ := Option.bind_eq_some_iff.mp yes
    have ok := (action_iff ..).mp (Option.isSome_iff_exists.mpr ⟨p,hp⟩)
    cases ok.2 with
    | rule read moved children => exact accepts_iff.mpr (.rule read moved children)

theorem factor (first : accepts f A.definition B.definition a) :
    accepts (f.comp g) A.definition C.definition a ↔
      accepts g B.definition C.definition (f.send a) := by
  rw [accepts_iff,accepts_iff]
  exact (accepts_iff.mp first).factor

/-- At the observation of actual emitted events, the routed and
direct actions agree whenever both component tests succeed. -/
theorem routed (left : Linked f A.definition B.definition a)
    (right : Linked g B.definition C.definition (f.send a))
    (ok : Event.program A a.event) :
    Action.walk (Action.compose (f.action A B) (g.action B C)) (a.block A ok).val =
      Action.walk ((f.comp g).action A C) (a.block A ok).val := by
  erw [Action.walk_comp,step left ok,Option.bind_some,step right,step (left.compose right)]
  have same {x y : State C} {p q : Witness} (hp : Event.program C (root x p y))
      (hq : Event.program C (root x q y)) (eq : p = q) :
      (single (A := C) (x := x) (y := y) ⟨_,hp⟩ rfl).val =
        (single (A := C) (x := x) (y := y) ⟨_,hq⟩ rfl).val := by
    cases eq
    rfl
  exact congrArg some (same (right.programs (A := B) (B := C)).2
    ((left.compose right).programs (A := A) (B := C)).2 (f.proof_comp g a.proof).symm)

end Plan

#print axioms Plan.success
#print axioms Plan.routed
#print axioms Plan.action_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered
