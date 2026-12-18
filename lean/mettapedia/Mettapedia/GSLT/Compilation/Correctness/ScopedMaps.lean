module

public import Mathlib.CategoryTheory.InducedCategory
public import Mettapedia.GSLT.Compilation.Correctness.IndObservations
public import Mettapedia.GSLT.Compilation.Correctness.ScopedHistories
public import Mettapedia.GSLT.Core.OperationalColimitGraphs
public import Mettapedia.GSLT.Core.SemanticCoverage

/-!
# Changing the observations of a scoped program

The same authored stages support four classes of maps. Forward maps
preserve one contraction. They may introduce new alternatives. Path
maps can expand a contraction into a computation. Behavioral maps need
only preserve bisimilarity. Maps lifting steps admit all three readings
simultaneously.

Here the one-step and behavioral functors use the actual scoped graph.
Their comparisons commute with passage to filtered objects and with
arbitrary maps represented by compatible families of legs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedMaps

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndexedOperational IndexedOperational.OperationalColimits
open ScopedObservations (outgoing_iff bisimilar_iff)
open ScopedHistories (Fired executed)

namespace Forward

def operational (L : IndExecution.Language) : OperationalTheory := ⟨L.stage.source⟩
abbrev Language := InducedCategory OperationalTheory operational
abbrev data (A : Language) : IndExecution.Language := A
abbrev source := inducedFunctor operational

/-- Apply the bare map to the actual endpoints. The one-step adequacy
theorem discharges preservation of the corresponding contractions. -/
def program : Language ⥤ OperationalTheory where
  obj A := ⟨ScopedObservations.steps (data A)⟩
  map {A B} f :=
    { mapTerm := f.hom.mapTerm
      mapEquiv := fun h => ((data B).converts _ _).mpr
        (f.hom.mapEquiv (((data A).converts _ _).mp h))
      mapStep := fun h => (outgoing_iff (data B) _ _).mpr
        (f.hom.mapStep ((outgoing_iff (data A) _ _).mp h)) }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

def comparison : source ≅ program :=
  NatIso.ofComponents (fun A =>
    { hom := (ScopedObservations.compile (data A)).toOperational
      inv := (ScopedObservations.readback (data A)).toOperational
      hom_inv_id := OperationalTranslation.ext rfl
      inv_hom_id := OperationalTranslation.ext rfl }) (fun _ => OperationalTranslation.ext rfl)

def compiledFullyFaithful : program.FullyFaithful :=
  (fullyFaithfulInducedFunctor operational).ofIso comparison

/-- A primitive step gives a finite path, even when no new alternatives
of the receiving stage can be lifted. -/
def toPaths : Language ⥤ IndExecution.Language where
  obj := data
  map f := ⟨f.hom.mapTerm, f.hom.mapEquiv, fun h => GSLT.closure_step_of_step (f.hom.mapStep h)⟩
  map_id _ := PathTranslation.ext rfl
  map_comp _ _ := PathTranslation.ext rfl

def fromCovered : IndObservations.Language ⥤ Language where
  obj A := A.data
  map f := InducedCategory.homMk f.toOperational
  map_id _ := InducedCategory.hom_ext (OperationalTranslation.ext rfl)
  map_comp _ _ := InducedCategory.hom_ext (OperationalTranslation.ext rfl)

def forget_square : fromCovered ⋙ program ≅ IndObservations.program ⋙ forgetCoverage :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => OperationalTranslation.ext rfl)

section Read

variable {J : Type} [SmallCategory J] [IsFiltered J]
  (D : FilteredExecution.Diagram J) (select : J → ℕ → Bool)
  (preserves : ∀ {i j : J} (u : i ⟶ j) {x y : Pattern},
    (D.stage i).source.Step x y →
      (D.stage j).source.Step ((D.arrow u).mapTerm x) ((D.arrow u).mapTerm y))

/-- The extra premise for treating a path transport as a primitive
transport is precisely that it preserves primitive steps. -/
abbrev ofDiagram : IndDiagram Language where
  I := J
  F :=
    { obj := fun i => (⟨D.stage i,select i⟩ : IndExecution.Language)
      map := fun f => InducedCategory.homMk
        ⟨(D.arrow f).mapTerm,(D.arrow f).mapEquiv,preserves f⟩
      map_id := fun i => InducedCategory.hom_ext
        (OperationalTranslation.ext (funext (D.identity i)))
      map_comp := fun f g => InducedCategory.hom_ext
        (OperationalTranslation.ext (funext (D.compose f g))) }

end Read

noncomputable section

abbrev compileInd := IndDiagram.lift program

def fullyFaithful : compileInd.FullyFaithful :=
  IndDiagram.liftFullyFaithful compiledFullyFaithful

/-- Compiling at finite stages and then realizing commutes with the
extension of the original operational interpretation. -/
def comparisonInd : IndDiagram.lift source ⋙ steps ≅ compileInd ⋙ steps :=
  Functor.isoWhiskerRight (IndDiagram.liftFunctor.mapIso comparison) steps

def realizationInd : compileInd ⋙ steps ≅
    IndDiagram.extend (program ⋙ 𝟭 _) (IndDiagram.throughFunctor program (𝟭 _) (realization _)) :=
  IndDiagram.liftExtend program (𝟭 _) (realization _)

abbrev system (X : IndDiagram Language) := X.F ⋙ program
abbrev atStage (X : IndDiagram Language) (i : X.I) (x : Pattern) := inject (system X) i x

variable {X Y : IndDiagram Language}

abbrev action (f : X.value ⟶ Y.value) := transport program f

theorem action_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (x : Pattern) :
    (action f).mapTerm (atStage X i x) = atStage Y j (a.hom.mapTerm x) :=
  transport_inject program h x

theorem positive (f : X.value ⟶ Y.value) (P : EquationPredicate (theory (system Y)))
    (x : Term (system X)) :
    let Q := (action f).equationMap.pullback P
    (semanticDiamond (theory (system X)) Q x →
      semanticDiamond (theory (system Y)) P ((action f).mapTerm x)) ∧
    (semanticReach (theory (system X)) Q x →
      semanticReach (theory (system Y)) P ((action f).mapTerm x)) ∧
    (allNext P ((action f).mapTerm x) → allNext Q x) :=
  ⟨(action f).preserves_semanticDiamond P x, (action f).may P x, (action f).allNext_of_map P x⟩

/-- At represented endpoints a cofinal change of shape preserves and
reflects the primitive step, including when a stage identifies terms. -/
theorem reindex_iff (D : IndDiagram Language) {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.I) [p.Final] (i j : J) (x y : Pattern) :
    Reduction (system (D.reindex p)) (atStage (D.reindex p) i x) (atStage (D.reindex p) j y) ↔
      Reduction (system D) (atStage D (p.obj i) x) (atStage D (p.obj j) y) :=
  reindex_reduction program D p i j x y

end

end Forward

namespace Behavior

def behavioral (L : IndExecution.Language) := L.stage.source
abbrev Language := InducedCategory GSLT behavioral
abbrev data (A : Language) : IndExecution.Language := A
abbrev source := inducedFunctor behavioral

/-- A behavioral interpretation can discard transitions. Its action
on the compiled program is justified by coinductive adequacy. -/
def program : Language ⥤ GSLT where
  obj A := ScopedObservations.steps (data A)
  map {A B} f :=
    { toFun := f.hom.toFun
      preserves_bisim := fun h => (bisimilar_iff (data B) _ _).mpr
        (f.hom.preserves_bisim ((bisimilar_iff (data A) _ _).mp h)) }
  map_id _ := GSLT.Morphism.ext rfl
  map_comp _ _ := GSLT.Morphism.ext rfl

def comparison : source ≅ program :=
  NatIso.ofComponents (fun A =>
    { hom := ⟨id, (bisimilar_iff (data A) _ _).mpr⟩
      inv := ⟨id, (bisimilar_iff (data A) _ _).mp⟩
      hom_inv_id := GSLT.Morphism.ext rfl
      inv_hom_id := GSLT.Morphism.ext rfl }) (fun _ => GSLT.Morphism.ext rfl)

def fromCovered : IndObservations.Language ⥤ Language where
  obj A := A.data
  map f := InducedCategory.homMk f.toBehavioralMorphism
  map_id _ := InducedCategory.hom_ext (GSLT.Morphism.ext rfl)
  map_comp _ _ := InducedCategory.hom_ext (GSLT.Morphism.ext rfl)

def forget_square : fromCovered ⋙ program ≅ IndObservations.program ⋙ IndexedOperational.forget :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => GSLT.Morphism.ext rfl)

noncomputable section

abbrev compileInd := IndDiagram.lift program

def fullyFaithful : compileInd.FullyFaithful :=
  IndDiagram.liftFullyFaithful ((fullyFaithfulInducedFunctor behavioral).ofIso comparison)

/-- The general behavioral realization takes the colimit of classes.
No action on arbitrary executions is inferred from these maps. -/
def comparisonInd : IndDiagram.lift source ⋙ BehavioralSearch.behaviors ≅
    compileInd ⋙ BehavioralSearch.behaviors :=
  Functor.isoWhiskerRight (IndDiagram.liftFunctor.mapIso comparison) BehavioralSearch.behaviors

abbrev outputs (X : IndDiagram Language) := mapDiagram program X

abbrev atStage (X : IndDiagram Language) (i : X.I) (x : Pattern) :=
  BehavioralSearch.atStage (outputs X).F i x

variable {X Y : IndDiagram Language}

abbrev action (f : X.value ⟶ Y.value) := BehavioralSearch.transportClasses (mapHom program f)

theorem action_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (x : Pattern) :
    action f (atStage X i x) = atStage Y j (a.hom.toFun x) :=
  BehavioralSearch.transport_atStage (h.map program) x

theorem equal_iff (X : IndDiagram Language) (i j : X.I) (x y : Pattern) :
    atStage X i x = atStage X j y ↔
      ∃ (k : X.I) (u : i ⟶ k) (v : j ⟶ k), (data (X.F.obj k)).stage.source.Bisimilar
        ((X.F.map u).hom.toFun x) ((X.F.map v).hom.toFun y) :=
  (BehavioralSearch.atStage_eq (outputs X).F (i := i) (j := j) x y).trans
    (exists_congr fun k => exists_congr fun _ =>
      exists_congr fun _ => bisimilar_iff (data (X.F.obj k)) _ _)

end

end Behavior

end Mettapedia.GSLT.Compilation.Correctness.ScopedMaps
