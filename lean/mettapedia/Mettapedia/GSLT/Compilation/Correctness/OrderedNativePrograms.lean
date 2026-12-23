module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeGrowth
public import Mettapedia.GSLT.Compilation.Correctness.OrderedProgramImages

/-!
# Native rule transport as a partial action on emitted histories

The interpretation inspects an actual root proof, including all of its
children. A successful image is one committed event. Internal calls,
guard answers and individual quantified checks contribute no extra
commitments. Nonempty histories compose by substitution of actions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open CertifiedStages (ModuleAt Request)

variable {v : View} {A B C : Stage} {f g : Image} {a : Call}

abbrev Related (v : View) (f : Image) (A B : Stage) :=
  Linked v f A.provider A.definition B.provider B.definition

theorem programs (h : Related v f A B a) :
    Event.program A a.event ∧ Event.program B (f.plan.send a).event :=
  ⟨root_program h.sound.1,root_program h.sound.2⟩

def emit (v : View) (f : Image) (A B : Stage) (a : Call) :
    Option (Block B (f.plan.term a.start) (f.plan.term a.finish)) :=
  if hit : accepts v f A.provider A.definition B.provider B.definition a then
    some ((f.plan.send a).block B (programs (A := A) (B := B) (accepts_iff.mp hit)).2)
  else none

theorem emit_iff : (emit v f A B a).isSome ↔ Related v f A B a := by
  unfold emit
  split
  · rename_i h; exact ⟨fun _ => accepts_iff.mp h,fun _ => rfl⟩
  · rename_i h; exact ⟨fun no => by contradiction,fun yes => (h (accepts_iff.mpr yes)).elim⟩

def action (v : View) (f : Image) (A B : Stage) : Action A B f.plan.term :=
  fun {x y} e _ =>
    let w := e.val.focus.proof
    letI := rootEq e.val x w y
    if e.val = root x w y then emit v f A B ⟨0,x,w,y⟩ else none

theorem action_iff {x y : State A} (e : Firing A) (h : Edge A x y e) :
    (action v f A B e h).isSome ↔
      e.val = root x e.val.focus.proof y ∧ Related v f A B ⟨0,x,e.val.focus.proof,y⟩ := by
  dsimp only [action]
  split
  · rename_i eq; exact emit_iff.trans ⟨fun l => ⟨eq,l⟩,And.right⟩
  · rename_i ne; exact ⟨(fun h => nomatch h),fun h => (ne h.1).elim⟩

theorem unit (v : View) (f : Image) (A B : Stage) : UnitCost (action v f A B) := by
  intro x y e h p hit
  dsimp only [action] at hit
  split at hit
  · unfold emit at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      rfl
    · contradiction
  · contradiction

theorem step (h : Related v f A B a) (ok : Event.program A a.event) :
    Action.walk (action v f A B) (a.block A ok).val =
      some ((f.plan.send a).block B (programs h).2).val := by
  obtain ⟨d,x,w,y⟩ := a
  have start : accepts v f A.provider A.definition B.provider B.definition ⟨0,x,w,y⟩ := by
    cases h with
    | rule original target children => exact accepts_iff.mpr (.rule original target children)
  simp only [Call.block,single]
  erw [Action.walk.eq_2]
  simp [action,Call.event,root,emit,start,Action.walk,single,Call.block]
  rfl

theorem success (a : Call) :
    accepts v f A.provider A.definition B.provider B.definition a ↔
      ∃ (source : Event.program A a.event) (target : Event.program B (f.plan.send a).event),
        Action.walk (action v f A B) (a.block A source).val =
          some ((f.plan.send a).block B target).val := by
  constructor
  · intro yes
    have link : Related v f A B a := accepts_iff.mp yes
    obtain ⟨src,dst⟩ := programs link
    exact ⟨src,dst,step link src⟩
  · rintro ⟨src,dst,yes⟩
    simp only [Call.block,single] at yes
    erw [Action.walk.eq_2] at yes
    obtain ⟨p,hp,_⟩ := Option.bind_eq_some_iff.mp yes
    have ok := (action_iff ..).mp (Option.isSome_iff_exists.mpr ⟨p,hp⟩)
    cases ok.2 with
    | rule original target children => exact accepts_iff.mpr (.rule original target children)

theorem routed (left : Related v f A B a) (right : Related v g B C (f.plan.send a))
    (ok : Event.program A a.event) :
    Action.walk (Action.compose (action v f A B) (action v g B C)) (a.block A ok).val =
      Action.walk (action v (f.comp g) A C) (a.block A ok).val := by
  erw [Action.walk_comp,step left ok,Option.bind_some,step right,step (left.compose right)]
  have same {x y : State C} {p q : Witness} (hp : Event.program C (root x p y))
      (hq : Event.program C (root x q y)) (eq : p = q) :
      (single (A := C) (x := x) (y := y) ⟨_,hp⟩ rfl).val =
        (single (A := C) (x := x) (y := y) ⟨_,hq⟩ rfl).val := by
    cases eq
    rfl
  exact congrArg some (same (programs right).2 (programs (A := A) (B := C)
    (left.compose right)).2 (f.plan.proof_comp g.plan a.proof).symm)

theorem module_image {s t : ModuleGrammar.Files String} {i j : Request}
    (X : ModuleAt s i) (Y : ModuleAt t j) (c : Call) (env next : Engine.RelationEnv)
    (ok : accepts v f env X.definition next Y.definition c)
    (u w : Nat → Bool) (m n : ScopedContexts.Reading) :
    ScopedContexts.fires m u (X.result env).program c.start c.proof c.finish ∧
    ScopedContexts.fires n w (Y.result next).program
      (f.plan.term c.start) (f.plan.proof c.proof) (f.plan.term c.finish) := by
  obtain ⟨left,right⟩ := (accepts_iff.mp ok).sound
  rw [X.firings,Y.firings]
  constructor
  · cases m with
    | presentation => exact left
    | equational => exact stepValid_equational_of_presentation _ _ left
  · cases n with
    | presentation => exact right
    | equational => exact stepValid_equational_of_presentation _ _ right

/-- Preservation of existing actions at their actual observation.
The same proof object, including both source and receiving sites, occurs. -/
theorem conservative_event (v : View) (f : Image)
    (h : Ordered.Linked f.plan A.definition B.definition a)
    (ok : Event.program A a.event) :
    Action.walk (action v f A B) (a.block A ok).val =
      Action.walk (f.plan.action A B) (a.block A ok).val := by
  erw [step (promote h) ok,Plan.step h ok]

#print axioms success
#print axioms routed
#print axioms module_image
#print axioms conservative_event

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
