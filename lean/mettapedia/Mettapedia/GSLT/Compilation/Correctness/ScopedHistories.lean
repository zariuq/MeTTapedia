module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedObservations
public import Mettapedia.GSLT.Core.StoppingEventTraces

/-!
# Labeled occurrences and histories of scoped contractions

One interaction contains a rule occurrence, its matched redex, resulting
contractum, initial assignment and ordered premise witnesses. Endpoint
conversions license the use of this event at equivalent representatives.
Conversion proofs themselves are unobserved.

The two systems of evidence have different admission tests. The checked
correspondence on those tests gives a bijection of histories keeping the
entire sequence of events. A cost or label can inspect the event even when
it cannot be recovered from the endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedHistories

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Core.InteractionEvent Core.InteractionComposition
open Core.InteractionEvent.InteractionPresentation (EventCost)
open StoppingEventTraces (eventWord)
open HennessyMilner (System SystemCover Formula)
open IndExecution (Language)
open ScopedObservations (steps)
open ConditionalExecution (conversion)

/-- Data retained at one site, before erasing a contraction to its endpoints. -/
structure Instance where
  redex : Pattern
  contractum : Pattern
  initial : Bindings
  premises : List Witness

def Instance.proof (e : Instance) (i : Nat) := Witness.rule i e.initial e.premises

variable (A : Language)

def Source (i : Nat) (x y : Pattern) (e : Instance) : Prop :=
  A.stage.source.Equiv x e.redex ∧
  StepValid A.stage.provider A.stage.language e.redex (e.proof i) e.contractum A.stage.policy ∧
  A.stage.source.Equiv e.contractum y

def Fired (i : Nat) (x y : Pattern) (e : Instance) : Prop :=
  conversion A.stage.compile x e.redex ∧
  ScopedContexts.fires A.stage.reading A.select A.stage.compile e.redex (e.proof i) e.contractum ∧
  conversion A.stage.compile e.contractum y

theorem fired_iff (i : Nat) (x y : Pattern) (e : Instance) :
    Fired A i x y e ↔ Source A i x y e :=
  and_congr (A.converts _ _) (and_congr
    (ScopedContexts.fires_iff A.stage.provider A.stage.language A.stage.reading A.select _ _ _)
    (A.converts _ _))

theorem source_step {i x y e} (h : Source A i x y e) : A.stage.source.Step x y :=
  ⟨e.redex, e.contractum, h.1, ⟨e.proof i, h.2.1⟩, h.2.2⟩

theorem fired_step {i x y e} (h : Fired A i x y e) : (steps A).Step x y :=
  ⟨e.redex, e.contractum, e.proof i, h⟩

def written : InteractionPresentation A.stage.source where
  Site := Nat
  Event i x y := {e // Source A i x y e}
  sound e := source_step A e.property

def executed : InteractionPresentation (steps A) where
  Site := Nat
  Event i x y := {e // Fired A i x y e}
  sound e := fired_step A e.property

private theorem outer_rule {env : Engine.RelationEnv} {lang : LanguageDef.Source}
    {x w y p} (h : StepValid env lang x w y p) :
    ∃ i bs ps, w = Witness.rule i bs ps := by
  cases h <;> exact ⟨_, _, _, rfl⟩

theorem complete_source : (written A).Complete := by
  rintro x y ⟨a, b, before, ⟨w, step⟩, after⟩
  obtain ⟨i, bs, ps, rfl⟩ := outer_rule step
  exact ⟨⟨i, ⟨⟨a, b, bs, ps⟩, before, step, after⟩⟩⟩

def toEvent {i x y} (e : (written A).Event i x y) : (executed A).Event i x y :=
  ⟨e.val, (fired_iff A i x y _).mpr e.property⟩

def fromEvent {i x y} (e : (executed A).Event i x y) : (written A).Event i x y :=
  ⟨e.val, (fired_iff A i x y _).mp e.property⟩

theorem complete_execution : (executed A).Complete := by
  intro x y h
  obtain ⟨⟨i, e⟩⟩ := complete_source A ((ScopedObservations.outgoing_iff A x y).mp h)
  exact ⟨⟨i, toEvent A e⟩⟩

/-- Each ordered proof tree in a finite path is retained verbatim. -/
def histories (x y : Pattern) : EventPath (written A) x y ≃ EventPath (executed A) x y where
  toFun := EventPath.map (written A) (executed A) (fun x => x) (fun i => i) (fun e => toEvent A e)
  invFun := EventPath.map (executed A) (written A) (fun x => x) (fun i => i) (fun e => fromEvent A e)
  left_inv p :=
    (EventPath.map_comp (written A) (executed A) (written A)
      (fun x => x) (fun i => i) (fun e => toEvent A e)
      (fun x => x) (fun i => i) (fun e => fromEvent A e) p).trans (EventPath.map_id _ p)
  right_inv p :=
    (EventPath.map_comp (executed A) (written A) (executed A)
      (fun x => x) (fun i => i) (fun e => fromEvent A e)
      (fun x => x) (fun i => i) (fun e => toEvent A e) p).trans (EventPath.map_id _ p)

theorem history_sites {x y : Pattern} (p : EventPath (written A) x y) :
    EventPath.sites (executed A) (histories A x y p) = EventPath.sites (written A) p :=
  (EventPath.sites_map (written A) (executed A) (fun x => x) (fun i => i)
    (fun e => toEvent A e) p).trans (List.map_id _)

theorem history_append {x y z : Pattern}
    (p : EventPath (written A) x y) (q : EventPath (written A) y z) :
    histories A x z (p.append _ q) = (histories A x y p).append _ (histories A y z q) :=
  EventPath.map_append (written A) (executed A) (fun x => x) (fun i => i)
    (fun e => toEvent A e) p q

variable {V : Type*} (v : Nat → Instance → V)

def sourceCost : EventCost (written A) V where
  cost {i _ _} e := v i e.val

def compiledCost : EventCost (executed A) V where
  cost {i _ _} e := v i e.val

theorem history_word {x y : Pattern} (p : EventPath (written A) x y) :
    eventWord (compiledCost A v) (histories A x y p) = eventWord (sourceCost A v) p :=
  EventPath.rec (presentation := written A)
    (motive := fun s t path => eventWord (compiledCost A v) (histories A s t path) =
      eventWord (sourceCost A v) path)
    (fun _ => rfl) (fun e _ h => congrArg ((sourceCost A v).cost e :: ·) h) p

/-- Multiplication follows execution order, even for a noncommutative grade. -/
theorem history_product [Monoid V] {x y : Pattern} (p : EventPath (written A) x y) :
    (eventWord (compiledCost A v) (histories A x y p)).prod =
      (eventWord (sourceCost A v) p).prod :=
  congrArg List.prod (history_word A v p)

section Labeled

variable {Atom Label : Type} (P : Atom → EquationPredicate A.stage.source)
  (label : Nat → Instance → Label)

/-- Labels may inspect the entire witness, including repeated citations.
They do not depend on which external representatives were supplied. -/
def action (R : Nat → Pattern → Pattern → Instance → Prop) (l : Label) (x y : Pattern) : Prop :=
  ∃ i e, R i x y e ∧ label i e = l

theorem action_iff (l : Label) (x y : Pattern) :
    action label (Fired A) l x y ↔ action label (Source A) l x y :=
  exists_congr fun _ => exists_congr fun _ => and_congr (fired_iff _ _ _ _ _) Iff.rfl

theorem rebase {l : Label} {x x' y y' : Pattern}
    (h : action label (Source A) l x y) (left : A.stage.source.Equiv x x')
    (right : A.stage.source.Equiv y y') : action label (Source A) l x' y' := by
  obtain ⟨i, e, ⟨pre, valid, post⟩, mark⟩ := h
  have E := A.stage.source.equations.iseqv
  exact ⟨i, e, ⟨E.trans (E.symm left) pre, valid, E.trans post right⟩, mark⟩

def sourceLogic : System A.stage.source where
  Atom := Atom
  observes a := (P a).val
  observes_resp a {_ _} h := (P a).property h
  Label := Label
  act := action label (Source A)
  act_resp_left same h := ⟨_, rebase A label h same (A.stage.source.equations.iseqv.refl _),
    A.stage.source.equations.iseqv.refl _⟩
  act_resp_right h same := rebase A label h (A.stage.source.equations.iseqv.refl _) same

def compiledLogic : System (steps A) where
  Atom := Atom
  observes a := (P a).val
  observes_resp a {_ _} h := (P a).property ((A.converts _ _).mp h)
  Label := Label
  act := action label (Fired A)
  act_resp_left same h := ⟨_, (action_iff A label _ _ _).mpr
    (rebase A label ((action_iff A label _ _ _).mp h)
      ((A.converts _ _).mp same) (A.stage.source.equations.iseqv.refl _)),
    (steps A).equations.iseqv.refl _⟩
  act_resp_right h same := (action_iff A label _ _ _).mpr
    (rebase A label ((action_iff A label _ _ _).mp h)
      (A.stage.source.equations.iseqv.refl _) ((A.converts _ _).mp same))

def cover : SystemCover (sourceLogic A P label) (compiledLogic A P label) where
  mapTerm := fun x => x
  mapAtom := fun a => a
  mapLabel := fun l => l
  mapEquiv := (A.converts _ _).mpr
  observes_iff _ _ := Iff.rfl
  mapAct := (action_iff A label _ _ _).mpr
  liftAct := fun h => ⟨_, (action_iff A label _ _ _).mp h, (steps A).equations.iseqv.refl _⟩

theorem satisfaction (φ : Formula Atom Label) (x : Pattern) :
    (compiledLogic A P label).sat φ x ↔ (sourceLogic A P label).sat φ x := by
  have h := (cover A P label).sat_map φ x
  change (compiledLogic A P label).sat (φ.map id id) x ↔ _ at h
  erw [HennessyMilner.Formula.map_id φ] at h
  exact h

theorem labeled_bisimilar (x y : Pattern) :
    (compiledLogic A P label).Bisimilar x y ↔ (sourceLogic A P label).Bisimilar x y :=
  (cover A P label).bisimilar_map_iff Function.surjective_id Function.surjective_id x y

theorem modal_adequacy (finite : (sourceLogic A P label).ImageFiniteModulo) (x y : Pattern) :
    (compiledLogic A P label).Bisimilar x y ↔
      ∀ φ : Formula Atom Label, (sourceLogic A P label).sat φ x ↔ (sourceLogic A P label).sat φ y :=
  (labeled_bisimilar A P label x y).trans
    ((sourceLogic A P label).logicallyEquivalent_iff_bisimilar finite x y).symm

end Labeled

end Mettapedia.GSLT.Compilation.Correctness.ScopedHistories
