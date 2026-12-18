module

public import Mettapedia.GSLT.Compilation.Correctness.VisitCharges
public import Mettapedia.GSLT.Core.FilteredEventHistories
public import Mettapedia.CategoryTheory.IndRealization

/-!
# Ordered observations through filtered growth

Each occurrence retains the charges of its root and every ordered
premise. Passing to the compiled reading and carrying a history along
a map of graded languages preserve these observations. Combining a
finite history only requires a monoid. No commutativity, cancellation
or positivity is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.RuleObservations

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realizeIso)
open Mettapedia.GSLT.IndexedOperational (EventSpan)
open Mettapedia.GSLT.ProofRelevant (ExactTranslation)

variable (V : Type)

abbrev source := underlying V ⋙ Structural.original
abbrev target := underlying V ⋙ Structural.emitted

def declaredEvents : EventSpan (source V) where
  events := underlying V ⋙ Structural.Event.written.events
  endpoints A := Structural.Event.written.endpoints A.stage
  natural _ _ := rfl
  covers A := Structural.Event.written.covers A.stage

def receivedEvents : EventSpan (target V) where
  events := underlying V ⋙ Structural.Event.executed.events
  endpoints A := Structural.Event.executed.endpoints A.stage
  natural _ _ := rfl
  covers A := Structural.Event.executed.covers A.stage

def declaration : (declaredEvents V).Observation (List (Option V)) where
  measure A p := chargesAt A.table A.stage p.val.focus.proof
  carries f p := on_event f.val f.property p.val ((Structural.Event.check_iff _ _).mpr p.property)

def receipt : (receivedEvents V).Observation (List (Option V)) where
  measure A p := chargesAt A.table A.stage p.val.focus.proof
  carries f p := on_event f.val f.property p.val p.property

def correspondence : (declaredEvents V).events ≅ (receivedEvents V).events :=
  Functor.isoWhiskerLeft (underlying V) Structural.Event.correspondence

noncomputable section

variable {V} (X : IndDiagram (Language V))

def compiled : ExactTranslation ((declaredEvents V).realized X) ((receivedEvents V).realized X) :=
  (declaredEvents V).comparison (receivedEvents V)
    (Functor.isoWhiskerLeft _ Structural.natural) (correspondence V) (fun _ _ => rfl) X

def compiledEvent : (declaredEvents V).Event X ≃ (receivedEvents V).Event X :=
  (realizeIso (canonical _) (canonical _) (correspondence V) X).toEquiv

theorem same_observation (e : (declaredEvents V).Event X) :
    (receipt V).read X (compiledEvent X e) = (declaration V).read X e := by
  obtain ⟨i,p,rfl⟩ := (declaredEvents V).representative X e
  have move : compiledEvent X ((declaredEvents V).atStage X i p) =
      (receivedEvents V).atStage X i ((correspondence V).hom.app _ p) :=
    ConcreteCategory.congr_hom (IndDiagram.ι_realize (canonical _) (canonical _)
      (correspondence V).hom X i) p
  rw [move,EventSpan.Observation.read_at,EventSpan.Observation.read_at]
  rfl

variable {X} {Y : IndDiagram (Language V)}

theorem natural (f : X.value ⟶ Y.value) (e : (declaredEvents V).Event X) :
    compiledEvent Y ((declaredEvents V).carry f e) =
      (receivedEvents V).carry f (compiledEvent X e) :=
  ConcreteCategory.congr_hom
    (IndDiagram.realize_natural (canonical _) (canonical _) (correspondence V).hom f) e

def total [Monoid V] {x y} (p : (receivedEvents V).History X x y) : Option V :=
  (((receipt V).sequence X p).flatten.mapM id).map List.prod

theorem total_preserved [Monoid V] (f : X.value ⟶ Y.value) {x y}
    (p : (receivedEvents V).History X x y) :
    total ((receivedEvents V).carryPath f p) = total p := by
  unfold total
  rw [(receipt V).chronological]

#print axioms compiled
#print axioms same_observation
#print axioms total_preserved

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.RuleObservations
