module

public import Mettapedia.GSLT.Core.StoppingMonitor
public import Mettapedia.GSLT.Core.InteractionComposition

/-! # Which stopping tests survive the erasure of events?

A sampler on authenticated events can count or inspect the firing itself.
Endpoint sampling can implement every such word observation exactly when
the event reading factors through the endpoints of each edge.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingEventTraces

open Core.InteractionEvent Core.InteractionComposition
open Core.InteractionEvent.InteractionPresentation

variable {S : GSLT} {A : Type*} {P : InteractionPresentation S}

/-- Observations of the actual events on a finite execution. -/
def eventWord (v : EventCost P A) {s t} (path : EventPath P s t) : List A :=
  match path with
  | .nil _ => []
  | .cons event rest => v.cost event :: eventWord v rest

/-- Observations available from pairs of successive system states. -/
def edgeWord (read : S.Term → S.Term → A) {s t} (path : S.RewritePath s t) : List A :=
  match path with
  | .nil _ => []
  | @GSLT.RewritePath.cons _ first mid _ _ rest => read first mid :: edgeWord read rest

theorem erasure_iff (v : EventCost P A) :
    v.FactorsThroughEndpoints ↔
      ∃ read, ∀ {s t} (path : EventPath P s t), edgeWord read (path.erase P) = eventWord v path := by
  constructor
  · rintro ⟨read, agreement⟩
    refine ⟨read, ?_⟩
    intro s t path
    induction path with
    | nil => rfl
    | cons event _ ih => exact congrArg₂ List.cons (agreement event) ih
  · rintro ⟨read, words⟩
    refine ⟨read, ?_⟩
    intro site s t event
    have single := words (EventPath.cons event (.nil t))
    exact (List.cons.inj single).1

theorem eventWord_append (v : EventCost P A) {s u t} (p : EventPath P s u) (q : EventPath P u t) :
    eventWord v (p.append P q) = eventWord v p ++ eventWord v q := by
  induction p with
  | nil => rfl
  | cons event _ ih => exact congrArg (v.cost event :: ·) (ih q)

/-- The monitor can continue from its earlier memory at the cut. -/
theorem observe_append {Q : Type*} (v : EventCost P A) (m : DFA A Q) {s u t}
    (p : EventPath P s u) (q : EventPath P u t) :
    m.eval (eventWord v (p.append P q)) = m.evalFrom (m.eval (eventWord v p)) (eventWord v q) := by
  rw [eventWord_append]
  exact m.evalFrom_of_append _ _ _

open Core.InteractionEvent.Canary in
/-- The two authenticated events in the existing loop have the same
endpoints. Their cost words lead to opposite verdicts for the same test. -/
theorem equal_endpoints_opposite_verdicts :
    let p : EventPath loopPresentation () () := @EventPath.cons _ loopPresentation () () () LoopSite.cheap () (@EventPath.nil _ loopPresentation ())
    let q : EventPath loopPresentation () () := @EventPath.cons _ loopPresentation () () () LoopSite.dear () (@EventPath.nil _ loopPresentation ())
    let m := StoppingMonitor.history ({[2]} : Set (List Nat))
    p.erase loopPresentation = q.erase loopPresentation ∧
      eventWord loopCost p ∉ m.accepts ∧ eventWord loopCost q ∈ m.accepts := by
  dsimp only
  simp only [StoppingMonitor.accepts_history]
  refine ⟨rfl, ?_, rfl⟩
  change ([1] : List Nat) ≠ [2]
  decide

end Mettapedia.GSLT.StoppingEventTraces
