module

public import Mettapedia.GSLT.Core.InteractionComposition
public import Mettapedia.GSLT.Causality.OccurrenceHistory
public import Mettapedia.GSLT.Dynamics.IndexedEventValuation
public import Mathlib.Algebra.Ring.Nat

/-!
# Valuations of authenticated interaction paths

This module connects occurrence-preserving interaction paths to the generic
indexed valuation algebra.  Cost, provenance, evidence, and attention remain
independent observers of the same event history; they do not add semantic
steps.  Chronological path composition is reflected exactly by valuation
composition.
-/

@[expose] public section

namespace Mettapedia.GSLT.Dynamics.InteractionEventValuation

open Mettapedia.GSLT
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Core.InteractionComposition
open Mettapedia.GSLT.Dynamics.IndexedEventValuation

universe uSite uEvent uGrade

variable {theory : GSLT}
  (presentation : InteractionPresentation.{uSite, uEvent} theory)

/-- One event packaged with the source indexing its evidence. -/
abbrev Occurrence : Type _ :=
  Σ source, presentation.Enabled source

/-- Transport a packaged occurrence using the same state, site and evidence
maps as its containing interaction path. -/
def mapOccurrence {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (evidence : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last)) :
    Occurrence presentation → Occurrence target
  | ⟨first, event⟩ =>
      ⟨states first, ⟨sites event.site, states event.target, evidence event.evidence⟩⟩

namespace EventPath

/-- The chronological occurrence history retained by a path. -/
def events : {source target : theory.Term} →
    Core.InteractionComposition.EventPath presentation source target →
      List (Occurrence presentation)
  | _, _, .nil _ => []
  | source, _, .cons (site := site) event rest =>
      ⟨source, { site := site, target := _, evidence := event }⟩ ::
        events rest

/-- Mapping a path maps each occurrence exactly once and in the same order. -/
@[simp] theorem events_map {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (evidence : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last))
    {first last : theory.Term}
    (path : Core.InteractionComposition.EventPath presentation first last) :
    events target
        (Core.InteractionComposition.EventPath.map presentation target states sites evidence path) =
      (events presentation path).map
        (mapOccurrence presentation target states sites evidence) := by
  induction path with
  | nil => rfl
  | cons event rest ih =>
      simp only [Core.InteractionComposition.EventPath.map, events,
        List.map_cons, mapOccurrence, ih]

/-- Path composition is chronological event-list concatenation. -/
@[simp] theorem events_append {source middle target : theory.Term}
    (first : Core.InteractionComposition.EventPath
      presentation source middle)
    (second : Core.InteractionComposition.EventPath
      presentation middle target) :
    events presentation
        (Core.InteractionComposition.EventPath.append presentation first second) =
      events presentation first ++ events presentation second := by
  induction first with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp only [Core.InteractionComposition.EventPath.append, events,
        List.cons_append]
      rw [inductionHypothesis]

/-- Every retained occurrence is reached by an actual prefix of the path.
Membership in an event list does not invent reachability evidence. -/
theorem mem_events_prefix {source target : theory.Term}
    (path : Core.InteractionComposition.EventPath presentation source target)
    (occurrence : Occurrence presentation)
    (member : occurrence ∈ events presentation path) :
    Nonempty (Core.InteractionComposition.EventPath presentation source occurrence.1) := by
  induction path with
  | nil => simp [events] at member
  | @cons source middle target site event rest ih =>
    simp only [events, List.mem_cons] at member
    rcases member with head | tail
    · subst occurrence
      exact ⟨.nil source⟩
    · obtain ⟨priorPath⟩ := ih tail
      exact ⟨.cons event priorPath⟩

/-- Value an exact path without changing its endpoints or event evidence. -/
def grade
    (valuation : Valuation (Occurrence presentation))
    {source target : theory.Term}
    (path : Core.InteractionComposition.EventPath
      presentation source target) :
    Option valuation.Grade :=
  valuation.historyGrade (events presentation path)

/-- Occurrence-path transport and valuation pullback form one commuting
square. The chosen grade algebra is preserved, including undefined grades. -/
theorem grade_map {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (evidence : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last))
    (valuation : Valuation (Occurrence target))
    {first last : theory.Term}
    (path : Core.InteractionComposition.EventPath presentation first last) :
    grade target valuation
        (Core.InteractionComposition.EventPath.map presentation target states sites evidence path) =
      grade presentation
        (valuation.pullback (mapOccurrence presentation target states sites evidence)) path := by
  unfold grade
  rw [events_map, Valuation.pullback_historyGrade]

/-- Path valuation composes in the same chronological order as path
composition. -/
theorem grade_append
    (valuation : Valuation (Occurrence presentation))
    {source middle target : theory.Term}
    (first : Core.InteractionComposition.EventPath
      presentation source middle)
    (second : Core.InteractionComposition.EventPath
      presentation middle target) :
    grade presentation valuation
        (Core.InteractionComposition.EventPath.append presentation first second) =
      (grade presentation valuation first).bind fun left =>
        (grade presentation valuation second).bind fun right =>
          valuation.algebra.op left right := by
  unfold grade
  rw [events_append, Valuation.historyGrade_append]

/-- Count authenticated event occurrences independently of their endpoints,
payloads, and producer. -/
abbrev eventCountValuation : Valuation (Occurrence presentation) :=
  additive fun _ => (1 : Nat)

/-- Event-count grade is exactly the proof-relevant path length. -/
theorem eventCount_grade
    {source target : theory.Term}
    (path : Core.InteractionComposition.EventPath
      presentation source target) :
    grade presentation (eventCountValuation presentation) path =
      some (Core.InteractionComposition.EventPath.pathLength presentation
        path) := by
  induction path with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp only [grade, events, Valuation.historyGrade_cons]
      change
        (some 1).bind (fun head =>
          ((eventCountValuation presentation).historyGrade
            (events presentation rest)).bind fun tail =>
              some (head + tail)) = _
      rw [show
        (eventCountValuation presentation).historyGrade
            (events presentation rest) =
          grade presentation (eventCountValuation presentation) rest from rfl]
      rw [inductionHypothesis]
      rfl

end EventPath

/-- Interpret an existing occurrence-indexed cost assignment in any additive
cost algebra. -/
abbrev additiveEventCost {Cost : Type uGrade} [AddMonoid Cost]
    (cost : InteractionPresentation.EventCost presentation Cost) :
    Valuation (Occurrence presentation) :=
  additive fun occurrence => cost.cost occurrence.2.evidence

end Mettapedia.GSLT.Dynamics.InteractionEventValuation

namespace Mettapedia.GSLT.Causality.OccurrenceHistory.OccurrenceValuation

open Mettapedia.GSLT
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Dynamics.IndexedEventValuation
open Mettapedia.GSLT.Dynamics.InteractionEventValuation

universe uSite uEvent uGrade

variable {theory : GSLT}
  {presentation : InteractionPresentation.{uSite, uEvent} theory}
  {Grade : Type uGrade} [AddMonoid Grade]

/-- A total additive occurrence valuation is the total part of the indexed
partial valuation interface. No event or grade is identified by this map. -/
abbrev toIndexedValuation (valuation : OccurrenceValuation presentation Grade) :
    Valuation (Dynamics.InteractionEventValuation.Occurrence presentation) :=
  additive fun occurrence => valuation.grade ⟨occurrence.2.site, occurrence.2.evidence⟩

/-- The categorical and indexed valuation interfaces compute the same grade
on the two equivalent representations of a complete occurrence path. -/
theorem grade_toEventPath (valuation : OccurrenceValuation presentation Grade)
    {source target : theory.Term} (path : OccurrencePath presentation source target) :
    EventPath.grade presentation valuation.toIndexedValuation path.toEventPath =
      some (valuation.onPath path) := by
  induction path with
  | refl => rfl
  | cons occurrence rest ih =>
      simp only [OccurrencePath.toEventPath, EventPath.grade, EventPath.events,
        Valuation.historyGrade_cons] at ih ⊢
      rw [ih]
      rfl

end Mettapedia.GSLT.Causality.OccurrenceHistory.OccurrenceValuation
