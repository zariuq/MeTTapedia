module

public import Mettapedia.Machines.MatchReader

/-!
# What can happen after a match hands over its bindings

One exact binding or a certified miss lets the caller keep all
its own control, including effects and scoped cuts. This criterion
is necessary for a replacement that works for every continuation.
It does not restrict a caller that observes only a projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open OrderedPatternQuery ScopedCommit

variable {Row A B W Z : Type} {r : Request Row A B} {a : Option A}

def hand (a : Option A) (body : Body A W) (success : Success A W Z)
    (failure saved : Failure W Z) (world : W) : Z :=
  match a with
  | none => failure world
  | some frame => eval body frame success failure saved world

theorem hand_iff (m : Matcher Row A) (rows : List Row) (seed : A) (a : Option A) :
    (∀ (W Z : Type) (body : Body A W) (success : Success A W Z)
       (failure saved : Failure W Z) (world : W),
      eval (sourceBody m rows body) seed success failure saved world =
        hand a body success failure saved world) ↔
      memberAnswers m rows seed = a.toList := by
  constructor
  · intro all
    have result : run (sourceBody m rows .done) seed () = (a.toList, ()) := by
      rw [run, all]
      cases a <;> rfl
    rw [source_readout] at result
    exact (Prod.mk.inj result).1
  · intro single W Z body success failure saved world
    rw [source_compiled]
    simp only [compiledBody, OrderedGuardPipeline.guard, eval, single]
    cases a <;> rfl

theorem Reader.handoff (reader : Reader r)
    (got : ask .one reader.probe reader.direct reader.index r.rows = some a)
    (body : Body A W) (success : Success A W Z) (failure saved : Failure W Z) (world : W) :
    eval (sourceBody r.matcher r.rows body) r.seed success failure saved world =
      hand a body success failure saved world :=
  (hand_iff _ _ _ _).mpr
    (ask_sound (q := .one) (hits := fun i => r.matcher i r.seed)
      reader.cheap reader.ordered reader.in_order got) W Z body success failure saved world

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match
  Mettapedia.OSLF.MeTTaIL.MatchSpec

/-- A structural request returning one refinement never discards
a pre-existing binding. New binding values come from the same
occurrence, via a consistent merge with the caller. -/
theorem binding_origin {req : Request Pattern Bindings B} (reader : Reader req)
    {pattern : Pattern} {frame : Bindings}
    (uses : req.matcher = patternMatcher pattern)
    (got : ask .one reader.probe reader.direct reader.index req.rows = some (some frame)) :
    BindingsExtends req.seed frame ∧
    ∃ value ∈ req.rows, ∃ captured, MatchRel pattern value captured ∧
      mergeBindings req.seed captured = some frame := by
  have one : memberAnswers req.matcher req.rows req.seed = [frame] :=
    ask_sound (q := .one) (hits := fun i => req.matcher i req.seed)
      reader.cheap reader.ordered reader.in_order got
  rw [uses] at one
  have member : frame ∈ memberAnswers (patternMatcher pattern) req.rows req.seed := by
    rw [one]; exact List.mem_cons_self
  exact ⟨pattern_members_preserve_existing member, pattern_members_witness.mp member⟩

end Mettapedia.Machines.PreparedQuery
