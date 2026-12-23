module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyCoverage
public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilySearch

public import Mettapedia.GSLT.Core.IndOperational

/-!
# Operational changes of family

The representatives can land in different objects of a different
category. Each generating comparison has its own pair of continuations.
Sending a finite graph uses only the induced map on the colimits.
The target search is free to use different derivations and a
different common receiver.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive positive_image positive_observed)
open Program (Reads Reading)
open Motion (observe)

open OperationalColimits (inject theory Test)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)

variable {J K : Type} [SmallCategory J] [SmallCategory K] [DecidableEq J] [DecidableEq K]
    {P : Presentation J} {Q : Presentation K}
    {F : Family P} {T : Family Q} (c : F.Change T)
    {r : ∀ A : Program, Reading A}

/-- The scale of the diagram must also be respected on the vertical legs. -/
def Change.AtScale (r : ∀ A : Program, Reading A) :=
  ∀ i, ∀ {x y}, (r (F.input i).program).step x y →
    (r (T.input (c.landing i)).program).step ((c.leg i).state x) ((c.leg i).state y)

theorem Change.paths : c.AtScale Reading.any :=
  fun i _ _ => (c.justified i).preserves.path

def Change.over (legs : c.AtScale r) (i : J) :
    OperationalTranslation (graph (r (F.input i).program))
      (graph (r (T.input (c.landing i)).program)) where
  mapTerm := (c.leg i).state
  mapEquiv := (c.justified i).preserves.conversion
  mapStep := legs i

variable (p : P.Free) (s : P.Supported) (a : F.Carries r)
    (q : Q.Free) (t : Q.Supported) (b : T.Carries r) (legs : c.AtScale r)

noncomputable abbrev diagram (F : Family P) (p : P.Free) (s : P.Supported) (a : F.Carries r) :=
  P.diagram p s (F.dynamics p a) (F.respects_dynamics p a)

theorem Change.operational :
    let X := F.diagram p s a
    let Y := T.diagram q t b
    ∃! f : X.value ⟶ Y.value, ∀ i,
      Represents f (P.project.obj i) (Q.project.obj (c.landing i)) (c.over legs i) := by
  apply one_map_of_generators P Q (F.dynamics p a) (T.dynamics q b) c.landing
    (c.over legs) p s (F.respects_dynamics p a) q t (T.respects_dynamics q b)
  intro i j u given
  obtain ⟨k,l,m,same⟩ := c.later_states u given
  exact ((T.diagram q t b).eq_iff _ _).mpr ⟨Q.project.obj k,Q.project.map l,Q.project.map m,
    OperationalTranslation.ext (funext same)⟩

/-- The extension is computed on an injected state by the whole
declared leg. The target colimit identifies the two continuations of
every square. -/
noncomputable def Change.transport :
    OperationalTranslation (theory (F.system p a s)) (theory (T.system q b t)) :=
  OperationalColimits.transport (X := F.diagram p s a) (Y := T.diagram q t b) (𝟭 _)
    (c.operational p s a q t b legs).exists.choose

theorem Change.at_origin (i : J) (x : (F.input i).program.State) :
    (c.transport p s a q t b legs).mapTerm
        (inject (F.system p a s) (P.project.obj i) x) =
      inject (T.system q b t) (Q.project.obj (c.landing i)) ((c.leg i).state x) :=
  OperationalColimits.transport_inject (X := F.diagram p s a) (Y := T.diagram q t b) (𝟭 _)
    ((c.operational p s a q t b legs).exists.choose_spec i) x

theorem Change.lifts (d : Direction)
    (out : ∀ {i j} (u : i ⟶ j), listed Q.arrows u → d.Lifts (T.movement q b u))
    (each : ∀ i, d.Lifts (c.over legs i)) :
    d.Lifts (c.transport p s a q t b legs) := by
  intro x y step
  obtain ⟨⟨i⟩,v,rfl⟩ := OperationalColimits.term_from_stage (F.system p a s) x
  let start := inject (F.system p a s) (P.project.obj i)
  change d.edge _ ((c.transport p s a q t b legs).mapTerm (start v)) y at step
  dsimp only [start] at step
  erw [c.at_origin p s a q t b legs i v] at step
  obtain ⟨w,seen,eq⟩ := (d.compose (each i)
    (T.lifts q b t d out (c.landing i))) v y step
  refine ⟨start w,d.send (F.into p a s i) seen,?_⟩
  dsimp only [start]
  erw [c.at_origin p s a q t b legs i w]
  exact eq

/-- Two arbitrary source terms first meet at some stage of the
source family. The leg there and then the target inclusion reflect
their equation in succession. -/
theorem Change.reflects
    (stable : ∀ {i j} (u : i ⟶ j), listed Q.arrows u → Reflects (T.movement q b u))
    (each : ∀ i, Reflects (c.over legs i)) :
    Reflects (c.transport p s a q t b legs) := by
  let D := F.system p a s
  intro x y eq
  obtain ⟨⟨i⟩,v,rfl⟩ := OperationalColimits.term_from_stage D x
  obtain ⟨⟨j⟩,w,rfl⟩ := OperationalColimits.term_from_stage D y
  let _ := P.filtered p s
  obtain ⟨⟨k⟩,l,u,_⟩ := IsFilteredOrEmpty.cocone_objs (P.project.obj i) (P.project.obj j)
  erw [OperationalColimits.inject_along D l v, OperationalColimits.inject_along D u w] at eq ⊢
  let first := (D.map l).mapTerm v
  let last := (D.map u).mapTerm w
  have move (z : (F.input k).program.State) :
      (c.transport p s a q t b legs).mapTerm (inject D (P.project.obj k) z) =
        (T.into q b t (c.landing k)).mapTerm ((c.over legs k).mapTerm z) :=
    c.at_origin p s a q t b legs k z
  erw [move first,move last] at eq
  exact (F.into p a s k).mapEquiv
    (each k first last (T.reflects q b t stable (c.landing k) _ _ eq))

variable {V : Type*} [Finite V] {m : Nat}
    (test : Probes r) (sites : List J) (ne : sites ≠ []) (links : List Nat)
    (origin : V → J) (mem : ∀ v, origin v ∈ sites.toFinset)
    (x : ∀ v, (F.input (origin v)).program.State) (src dst : Fin m → V) (ask : Fin m → Test)
    (targets : List K) (nonempty : targets ≠ []) (edges : List Nat)
    (land : ∀ v, c.landing (origin v) ∈ targets.toFinset)

include p s a q t b legs in
/-- The receiving family finds the whole graph. No preservation of a
particular search order, chosen derivation or history is assumed. -/
theorem Change.discover
    (inside : P.Inside sites.toFinset links) (included : Q.Inside targets.toFinset edges)
    (found : ∃ n, F.discover test sites ne links origin mem x src dst ask n) :
    ∃ n, T.discover test targets nonempty edges (c.landing ∘ origin) land
      (fun v => (c.leg (origin v)).state (x v)) src dst ask n := by
  apply (T.discover_iff test targets nonempty edges (c.landing ∘ origin) land _
    src dst ask q t b included).mpr
  intro e
  have observed := (F.discover_iff test sites ne links origin mem x src dst ask
    p s a inside).mp found e
  have sent := (ask e).carry (c.transport p s a q t b legs) observed
  rw [c.at_origin,c.at_origin] at sent
  exact sent

#print axioms Change.discover
#print axioms Change.lifts
#print axioms Change.reflects

#print axioms Change.operational

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
