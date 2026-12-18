module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementImages
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredEventSpan
public import Mettapedia.GSLT.Control.TemplateOccurrences

/-!
# An interpretation of selected Transform firings

Choose a source witness, including its address and the particular
openings at its binder positions. The target has a corresponding
witness with the same ordered calls. The target may discover keys in
a different order and a permuted argument has the new address. Both
conversion levels and the actual fresh names are retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages (Stage)
open AuthoredStages.Structural (Event)
open LanguageDef.WellSorted
open Control (enabled Selected)
open Control.OperatorTemplates (term address retain Slices)
open IndexedOperational (OperationalTranslation)

variable {old new : GrammarRule} {r : Image old new} {A B : Stage}

structure Link (r : Image old new) (A B : Stage) where
  rules : Program r A.definition B.definition
  laws : Program.Laws r A.definition B.definition
  supply : Supplies r.action A.provider B.provider
  policy : B.reading = .presentation → A.reading = .presentation

namespace Link

variable (f : Link r A B)

theorem atRoot {x d y} (yes : Event.declared A x d y) :
    ∃ e, Carries r.action f.rules.index d e ∧
      Event.declared B (term r.action x) e (term r.action y) := by
  unfold Event.declared at yes ⊢
  cases h : B.reading with
  | presentation =>
    rw [f.policy h] at yes
    exact f.rules.raw f.supply yes
  | equational =>
    cases a : A.reading <;> rw [a] at yes
    · obtain ⟨e,how,valid⟩ := f.rules.raw f.supply yes
      exact ⟨e,how,stepValid_equational_of_presentation _ e valid⟩
    · exact f.rules.declared f.supply f.laws yes

abbrev Actual (A : Stage) := ScopedContexts.fires A.reading A.select A.result.program

theorem atProgram {x d y} (yes : Actual A x d y) :
    ∃ e, Carries r.action f.rules.index d e ∧ Actual B (term r.action x) e (term r.action y) := by
  obtain ⟨e,how,valid⟩ := f.atRoot ((ScopedContexts.fires_iff A.provider A.definition A.reading A.select
    x d y).mp yes)
  exact ⟨e,how,(ScopedContexts.fires_iff B.provider B.definition B.reading B.select _ _ _).mpr valid⟩

def carry (r : Image old new) (e : Event) (proof : Witness) : Event :=
  ⟨term r.action e.start,term r.action e.before,address r.action e.before e.place,
    retain r.action e.focus proof,term r.action e.after,term r.action e.finish,e.enter,e.leave⟩

def event (A : Stage) (R : Pattern → Witness → Pattern → Prop) (e : Event) :=
  (ConditionalExecution.layer A.result.program e.enter).r e.start e.before ∧
  Selected A.places R e.before e.place e.after e.focus ∧
  (ConditionalExecution.layer A.result.program e.leave).r e.after e.finish

include f in
theorem layer (n : Nat) :
    Preserves r.action (ConditionalExecution.layer A.result.program n)
      (ConditionalExecution.layer B.result.program n) := by
  have asSource (C : Stage) : ConditionalExecution.layer C.result.program n =
      EquationClosure.level .schematic C.provider C.definition n :=
    ConditionalExecution.layer_eq C.provider C.definition .schematic n
  rw [asSource,asSource]
  exact f.rules.stratum f.supply f.laws n

theorem sends {P Q : Pattern → Witness → Pattern → Prop}
    (hit : Slices r.action A.places B.places (enabled P))
    (prove : ∀ ⦃x d y⦄, P x d y → ∃ e, Carries r.action f.rules.index d e ∧
      Q (term r.action x) e (term r.action y)) {e : Event} (ok : event A P e) :
    ∃ d, Carries r.action f.rules.index e.focus.proof d ∧ event B Q (carry r e d) := by
  obtain ⟨first,chosen,last⟩ := ok
  obtain ⟨d,how,yes⟩ := prove chosen.actual
  have every : ∀ x y, enabled P x y → enabled Q (term r.action x) (term r.action y) := by
    rintro x y ⟨w,valid⟩
    obtain ⟨p,_,t⟩ := prove valid
    exact ⟨p,t⟩
  exact ⟨d,how,f.layer _ first,hit.selected every chosen yes,f.layer _ last⟩

theorem compiled (hit : Slices r.action A.places B.places (enabled (Actual A)))
    {e : Event} (ok : Event.program A e) :
    ∃ d, Carries r.action f.rules.index e.focus.proof d ∧ Event.program B (carry r e d) :=
  f.sends hit (Q := Actual B) (fun {_ _ _} => f.atProgram) ok

def TypedAt (A : Stage) (x : Pattern) (d : Witness) (y : Pattern) :=
  Actual A x d y ∧ ∃ F Γ t,
    HasType A.definition F Γ x t ∧ HasType A.definition F Γ y t

theorem typed (free : Image.Unused old new A.definition)
    (groups : Image.cuts old new A.definition B.definition)
    (fromPlaces : A.places = ContextualReduction.compatible A.definition)
    (toPlaces : B.places = ContextualReduction.compatible B.definition)
    {e : Event} (ok : event A (TypedAt A) e) :
    ∃ d, Carries r.action f.rules.index e.focus.proof d ∧ event B (TypedAt B) (carry r e d) := by
  refine f.sends ?_ ?_ ok
  · rw [fromPlaces,toPlaces]
    refine r.slices f.rules.named free groups ?_
    rintro _ _ ⟨_,_,_,_,_,_,out⟩
    exact Image.known out
  · rintro x w y ⟨valid,F,Γ,t,left,right⟩
    obtain ⟨d,how,done⟩ := f.atProgram valid
    exact ⟨d,how,done,F,Γ,t,r.carriesType f.rules.named f.laws.signature left,
      r.carriesType f.rules.named f.laws.signature right⟩

def source (hit : Slices r.action A.places B.places (enabled (Actual A)))
    (f : Link r A B) : OperationalTranslation A.source B.source where
  mapTerm := term r.action
  mapEquiv := fun h => f.rules.conversion f.supply f.laws h
  mapStep := by
    intro x y h
    obtain ⟨e,here,eq⟩ := (Event.source_iff A x y).mpr h
    obtain ⟨d,_,there⟩ := f.compiled hit ((Event.check_iff ..).mpr here)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (Event.source_iff B _ _).mp ⟨_,(Event.check_iff ..).mp there,rfl⟩

def target (hit : Slices r.action A.places B.places (enabled (Actual A)))
    (f : Link r A B) : OperationalTranslation A.execution B.execution where
  mapTerm := term r.action
  mapEquiv := fun h => (B.converts _ _).mpr ((f.source hit).mapEquiv ((A.converts _ _).mp h))
  mapStep := fun h => (B.fires_iff _ _).mpr ((f.source hit).mapStep ((A.fires_iff _ _).mp h))

#print axioms compiled
#print axioms typed
#print axioms target

end Link

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
