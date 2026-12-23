module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeRoutes

/-!
# Executing an ordered sequence of rule images

The constructor works directly from accepted source evidence. All
intermediate commitments retain their exact receiving proof trees.
The number of committed events is the number of phases, independently
of the number of guards, calls and quantified occurrences visited.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

variable {A B C : Stage} {x y : Pattern} {c : Call} {cs : List Call}

theorem cons_boundary (h : follow x (c :: cs) = some y) :
    c.start = x ∧ follow c.finish cs = some y := by
  rw [follow] at h
  split at h
  · exact ⟨by symm; assumption,h⟩
  · contradiction

/-- Assemble the exact path one site at a time. No event is selected
from the erasure of a nonempty reachability proof. -/
def gather (A : Stage) : (cs : List Call) → {x y : State A} →
    follow x cs = some y → (∀ c ∈ cs, c.valid A.provider A.definition) → Trace A x y
  | [],x,_,h,_ => (Option.some.inj h) ▸ EventPath.nil x
  | c :: cs,_,_,h,steps =>
    .cons (site := ⟨c.event,root_program (A := A) (steps c List.mem_cons_self)⟩)
      (middle := c.finish) ⟨Prod.ext (cons_boundary h).1 rfl⟩
      (gather A cs (cons_boundary h).2 (fun d hd => steps d (List.mem_cons_of_mem _ hd)))

theorem gathered {x y : State A} (h : follow x cs = some y)
    (steps : ∀ c ∈ cs, c.valid A.provider A.definition) :
    ((gather A cs h steps).sites _).map (fun e => (e : Firing A).val) = cs.map Call.event ∧
    (gather A cs h steps).pathLength _ = cs.length := by
  induction cs generalizing x with
  | nil =>
    cases Option.some.inj h
    exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨sites,length⟩ := ih (x := c.finish) (cons_boundary h).2
      (fun d hd => steps d (List.mem_cons_of_mem _ hd))
    constructor
    · exact congrArg (List.cons c.event) sites
    · change 1 + _ = Nat.succ cs.length
      rw [length,Nat.add_comm]

namespace Route

variable {v : View} {r : Route}

abbrev Related (v : View) (r : Route) (A B : Stage) :=
  Sends v r A.provider A.definition B.provider B.definition

def block (h : Related v r A B c) : Block B (r.term c.start) (r.term c.finish) :=
  ⟨gather B _ h.fits.2 h.sound,by
    erw [(gathered (A := B) h.fits.2 h.sound).2]
    exact List.length_pos_iff.mpr h.fits.1⟩

theorem events (h : Related v r A B c) :
    ((block h).val.sites _).map (fun e => (e : Firing B).val) = (r.steps c).map Call.event ∧
    (block h).val.pathLength _ = r.phases.length := by
  obtain ⟨terms,count⟩ := gathered (A := B) h.fits.2 h.sound
  exact ⟨terms,count.trans (List.length_map ..)⟩

def emit (v : View) (r : Route) (A B : Stage) (a : Call) :
    Option (Block B (r.term a.start) (r.term a.finish)) :=
  if hit : accepts v r A.provider A.definition B.provider B.definition a then
    some (block (A := A) (B := B) (accepts_iff.mp hit))
  else none

theorem emit_iff : (emit v r A B c).isSome ↔ Related v r A B c := by
  unfold emit
  split
  · rename_i h; exact ⟨fun _ => accepts_iff.mp h,fun _ => rfl⟩
  · rename_i h; exact ⟨fun no => by contradiction,fun yes => (h (accepts_iff.mpr yes)).elim⟩

def action (v : View) (r : Route) (A B : Stage) : Action A B r.term :=
  fun {x y} e _ =>
    let w := e.val.focus.proof
    letI := rootEq e.val x w y
    if e.val = root x w y then emit v r A B ⟨0,x,w,y⟩ else none

theorem action_iff {x y : State A} (e : Firing A) (h : Edge A x y e) :
    (action v r A B e h).isSome ↔
      e.val = root x e.val.focus.proof y ∧ Related v r A B ⟨0,x,e.val.focus.proof,y⟩ := by
  dsimp only [action]
  split
  · rename_i eq; exact emit_iff.trans ⟨fun l => ⟨eq,l⟩,And.right⟩
  · rename_i ne; exact ⟨(fun h => nomatch h),fun h => (ne h.1).elim⟩

theorem step {w : Witness} (h : Related v r A B ⟨0,x,w,y⟩)
    (ok : Event.program A (root x w y)) :
    Action.walk (action v r A B) ((Call.mk 0 x w y).block A ok).val = some (block h).val := by
  have hit := accepts_iff.mpr h
  simp only [Call.block,single]
  erw [Action.walk.eq_2]
  simp only [action,Call.event,root,↓reduceIte,emit,Action.walk,Option.map_some]
  erw [dite_eq_left hit,Option.bind_some,EventPath.append_nil]

theorem complete {w : Witness} :
    accepts v r A.provider A.definition B.provider B.definition ⟨0,x,w,y⟩ ↔
      ∃ (source : Event.program A (root x w y)) (target : Block B (r.term x) (r.term y)),
        Action.walk (action v r A B) ((Call.mk 0 x w y).block A source).val = some target.val ∧
        (target.val.sites _).map (fun e => (e : Firing B).val) =
          (r.steps ⟨0,x,w,y⟩).map Call.event ∧
        target.val.pathLength _ = r.phases.length := by
  constructor
  · intro test
    have link : Related v r A B ⟨0,x,w,y⟩ := accepts_iff.mp test
    exact ⟨root_program link.source,block link,step link _,events link⟩
  · rintro ⟨src,dst,yes,_⟩
    simp only [Call.block,single] at yes
    erw [Action.walk.eq_2] at yes
    obtain ⟨p,hp,_⟩ := Option.bind_eq_some_iff.mp yes
    exact accepts_iff.mpr ((action_iff ..).mp (Option.isSome_iff_exists.mpr ⟨p,hp⟩)).2

#print axioms events
#print axioms action_iff
#print axioms complete

end Route
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
