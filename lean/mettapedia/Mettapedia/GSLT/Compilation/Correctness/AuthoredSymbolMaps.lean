module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
public import Mettapedia.GSLT.LanguageDef.SchematicPresentationTransport
public import Mettapedia.GSLT.Control.SymbolFrames

/-!
# Maps of authored languages acting on their actual Transform programs

An arrow acts on declarations and their positions. It transports the
calculus of premises, the chosen context frames and relation providers.
The map can identify constructors. The target can allow additional conversions.

The action on compiled evidence keeps the conversion strata, selected
addresses, order of premise use and choices in the proof tree. Forgetting
the labels gives an operational translation of the declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern_id)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap Rules)
open Control (FrameAction)
open IndexedOperational (OperationalTheory OperationalTranslation)
open IndexedOperational.OperationalColimits (Test)
open ContextualReduction (Observation segment modulo)
open EvaluationScopedValues (scope scope_injective)

/-- An interpretation that preserves the shape of applications. -/
structure SymbolMap (A B : Stage) where
  presentation : PresentationMap A.provider B.provider A.definition B.definition
  policy : B.reading = .presentation → A.reading = .presentation
  frames : FrameAction presentation.symbols id A.places B.places

namespace SymbolMap

variable {A B C D : Stage}

@[ext] theorem ext {f g : SymbolMap A B} (same : f.presentation = g.presentation) : f = g := by
  cases f
  cases g
  cases same
  rfl

def identity (A : Stage) : SymbolMap A A where
  presentation := .id A.provider A.definition
  policy := id
  frames := .ident A.places

variable (f : SymbolMap A B) (g : SymbolMap B C)

def comp : SymbolMap A C where
  presentation := f.presentation.comp g.presentation
  policy h := f.policy (g.policy h)
  frames := f.frames.comp g.frames

abbrev term := f.presentation.term
abbrev proof := f.presentation.rules.carry

theorem term_id (A : Stage) (p : Pattern) : (identity A).term p = p := mapPattern_id p

theorem term_comp (p : Pattern) : (f.comp g).term p = g.term (f.term p) :=
  f.presentation.term_comp g.presentation p

theorem proof_id (A : Stage) (d : Witness) : (identity A).proof d = d :=
  Rules.identity A.provider A.definition d

theorem proof_comp (d : Witness) : (f.comp g).proof d = g.proof (f.proof d) :=
  (f.presentation.rules.composition g.presentation.rules d).symm

/-- An observation at the image retains only witnesses with an actual
source. Mapping a predicate by inverse image would run in the wrong
direction for a non-injective map. -/
def observation (a : Observation) : Observation :=
  ⟨a.address,fun u r v => ∃ x d y, a.event x d y ∧
    f.term x = u ∧ f.proof d = r ∧ f.term y = v⟩

theorem observation_id (A : Stage) (a : Observation) :
    (identity A).observation a = a := by
  obtain ⟨address,event⟩ := a
  apply congrArg (Observation.mk address)
  funext u w v
  apply propext
  simp [term_id,proof_id]

theorem observation_comp (a : Observation) :
    (f.comp g).observation a = g.observation (f.observation a) := by
  apply congrArg (Observation.mk a.address)
  funext u w v
  apply propext
  simp only [observation,term_comp,proof_comp]
  constructor
  · rintro ⟨x,d,y,yes,rfl,rfl,rfl⟩
    exact ⟨_,_,_,⟨x,d,y,yes,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,⟨x,d,y,yes,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨x,d,y,yes,rfl,rfl,rfl⟩

theorem step {x d y} (ok : StepValid A.provider A.definition x d y
    (ScopedContexts.policy A.provider A.definition A.reading)) :
    StepValid B.provider B.definition (f.term x) (f.proof d) (f.term y)
      (ScopedContexts.policy B.provider B.definition B.reading) := by
  cases mode : B.reading with
  | presentation =>
    rw [f.policy mode] at ok
    exact f.presentation.raw ok
  | equational =>
    apply f.presentation.step
    cases a : A.reading <;> rw [a] at ok
    · exact stepValid_equational_of_presentation _ d ok
    · exact ok

theorem fires {x d y} (ok : ScopedContexts.fires A.reading A.select A.result.program x d y) :
    ScopedContexts.fires B.reading B.select B.result.program (f.term x) (f.proof d) (f.term y) :=
  (ScopedContexts.fires_iff B.provider B.definition B.reading B.select _ _ _).mpr
    (f.step ((ScopedContexts.fires_iff A.provider A.definition A.reading A.select _ _ _).mp ok))

theorem addressed {a x y} (h : ContextualReduction.observed A.provider A.definition
    A.reading A.places a x y) :
    ContextualReduction.observed B.provider B.definition B.reading B.places
      (f.observation a) (f.term x) (f.term y) := by
  refine f.frames.addressed (A := ContextualReduction.sourceRoot A.provider A.definition A.reading a.event)
    (B := ContextualReduction.sourceRoot B.provider B.definition B.reading (f.observation a).event) ?_ h
  rintro u v ⟨w,seen,proof⟩
  exact ⟨_,⟨u,w,v,seen,rfl,rfl,rfl⟩,f.step proof⟩

theorem modulo_map {a x y} (h : modulo A.provider A.definition A.reading A.places a x y) :
    modulo B.provider B.definition B.reading B.places (f.observation a) (f.term x) (f.term y) := by
  obtain ⟨u,v,before,atPlace,after⟩ := h
  exact ⟨_,_,f.presentation.conversion before,f.addressed atPlace,f.presentation.conversion after⟩

theorem segment_map {a x y} (h : segment A.reading A.select A.places A.result.program a
    (scope x) (scope y)) :
    segment B.reading B.select B.places B.result.program (f.observation a)
      (scope (f.term x)) (scope (f.term y)) := by
  obtain ⟨t,run,eq⟩ := (ContextualReduction.segment_iff A.provider A.definition _ _ _ _ _ _).mp h
  obtain rfl := scope_injective eq
  exact (ContextualReduction.segment_iff B.provider B.definition _ _ _ _ _ _).mpr
    ⟨_,f.modulo_map run,rfl⟩

theorem trace {events x y}
    (h : ContextualReduction.Trace (modulo A.provider A.definition A.reading A.places) events x y) :
    ContextualReduction.Trace (modulo B.provider B.definition B.reading B.places)
      (events.map f.observation) (f.term x) (f.term y) := by
  induction h with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (f.modulo_map edge) ih

def history {x y : Pattern} (h : A.History A.result x y) :
    B.History B.result (f.term x) (f.term y) := by
  refine ⟨h.1.map f.observation,⟨?_⟩⟩
  obtain ⟨t,run,eq⟩ := (ContextualReduction.trace_iff A.provider A.definition _ _ _ _ _ _).mp h.2.down
  obtain rfl := scope_injective eq
  exact (ContextualReduction.trace_iff B.provider B.definition _ _ _ _ _ _).mpr
    ⟨_,f.trace run,rfl⟩

def conversion {x y : Pattern} (h : Stage.Conversion A.result x y) :
    Stage.Conversion B.result (f.term x) (f.term y) := by
  refine ⟨h.1,⟨?_⟩⟩
  have layer := h.2.down
  change (ConditionalExecution.layer (ScopedContexts.compile A.provider A.definition) h.1).r x y at layer
  change (ConditionalExecution.layer (ScopedContexts.compile B.provider B.definition) h.1).r _ _
  unfold ScopedContexts.compile at *
  rw [ConditionalExecution.layer_eq] at layer ⊢
  exact f.presentation.stratum _ layer

/-- Act on the evidence attached to an issued program. -/
def evidence {x y : Pattern} (kind : Test) :
    A.Evidence A.result x y kind → B.Evidence B.result (f.term x) (f.term y) kind := by
  cases kind with
  | same => exact fun p => ⟨congrArg (scope ∘ f.term) (scope_injective p.down)⟩
  | equivalent => exact f.conversion
  | contraction => exact fun p => ⟨f.observation p.1,⟨f.segment_map p.2.down⟩⟩
  | reach => exact f.history
  | modulo => exact fun p => ⟨f.term p.1,f.history p.2.1,f.conversion p.2.2⟩

def sourceAction : OperationalTranslation A.source B.source where
  mapTerm := f.term
  mapEquiv := fun h => f.presentation.conversion h
  mapStep := fun ⟨_,h⟩ => ⟨_,f.modulo_map h⟩

def programAction : OperationalTranslation A.execution B.execution where
  mapTerm := f.term
  mapEquiv := fun h => (B.converts _ _).mpr (f.presentation.conversion ((A.converts _ _).mp h))
  mapStep := fun ⟨_,h⟩ => ⟨_,f.segment_map h⟩

end SymbolMap

instance : Category.{0} Stage where
  Hom := SymbolMap
  id := SymbolMap.identity
  comp := SymbolMap.comp
  id_comp _ := SymbolMap.ext (PresentationMap.ext rfl rfl)
  comp_id _ := SymbolMap.ext (PresentationMap.ext rfl rfl)
  assoc _ _ _ := SymbolMap.ext (PresentationMap.ext rfl rfl)

namespace Structural

def original : Stage ⥤ OperationalTheory where
  obj A := ⟨A.source⟩
  map f := f.sourceAction
  map_id A := OperationalTranslation.ext (funext fun x => SymbolMap.term_id A x)
  map_comp f g := OperationalTranslation.ext (funext (f.term_comp g))

def emitted : Stage ⥤ OperationalTheory where
  obj A := ⟨A.execution⟩
  map f := f.programAction
  map_id A := OperationalTranslation.ext (funext fun x => SymbolMap.term_id A x)
  map_comp f g := OperationalTranslation.ext (funext (f.term_comp g))

def natural : original ≅ emitted :=
  NatIso.ofComponents Stage.comparison (fun _ => OperationalTranslation.ext rfl)

noncomputable def naturalInd : IndDiagram.lift original ≅ IndDiagram.lift emitted :=
  IndDiagram.liftFunctor.mapIso natural

#print axioms SymbolMap.proof_comp
#print axioms SymbolMap.observation_comp
#print axioms SymbolMap.evidence
#print axioms naturalInd

end Structural
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
