module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyMovements

/-!
# Coverage in a presented operational colimit

An action of the growing language has a finite support. Its target
can be new at a later stage. For modal observations, recovering a
source action with an equivalent target suffices. The construction
does not enumerate a successor list and permits infinite branching.

Lifting successors, lifting predecessors and reflecting equations are
separate conditions. Each can be checked on the generating arrows.
Reflection at one stage admits an exact test over its future arrows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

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

open OperationalColimits
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticBox semanticReach)

/-- Either direction of the action relation, leaving equations fixed. -/
inductive Direction where
  | future
  | past

namespace Direction

variable {S T U : GSLT.{0}}

def edge (d : Direction) (A : GSLT.{0}) (x y : A.Term) :=
  match d with
  | .future => A.Step x y
  | .past => A.Step y x

theorem send (d : Direction) (f : OperationalTranslation S T) {x y}
    (h : d.edge S x y) : d.edge T (f.mapTerm x) (f.mapTerm y) := by
  cases d <;> exact f.mapStep h

def Lifts (d : Direction) (f : OperationalTranslation S T) :=
  ∀ x y, d.edge T (f.mapTerm x) y → ∃ z, d.edge S x z ∧ T.Equiv (f.mapTerm z) y

variable (d : Direction)

theorem identity (S : GSLT.{0}) : d.Lifts (OperationalTranslation.id S) :=
  fun _ y h => ⟨y,h,S.equations.iseqv.refl _⟩

theorem compose {f : OperationalTranslation S T} {g : OperationalTranslation T U}
    (early : d.Lifts f) (late : d.Lifts g) : d.Lifts (f.comp g) := by
  intro x y h
  obtain ⟨z,go,finish⟩ := late (f.mapTerm x) y h
  obtain ⟨w,step,same⟩ := early x z go
  exact ⟨w,step,U.equations.iseqv.trans (g.mapEquiv same) finish⟩

variable {J : Type} [SmallCategory J] [IsFilteredOrEmpty J] (D : J ⥤ OperationalTheory)

/-- Only arrows starting at the chosen site are needed. -/
theorem injection (i : J) (all : ∀ {j} (u : i ⟶ j), d.Lifts (D.map u)) :
    d.Lifts (inclusion D i) := by
  intro x y go
  have supported : HasStageRelation D (fun j => d.edge (D.obj j).theory)
      (inject D i x) y := by
    cases d with
    | future => exact (reduction_iff_has_stage_reduction D).mp go
    | past =>
      obtain ⟨j,a,b,s,t,step⟩ := (reduction_iff_has_stage_reduction D).mp go
      exact ⟨j,b,a,t,s,step⟩
  obtain ⟨j,u,b,seen,rfl⟩ := stage_relation_from_inject D _
    (fun {_ _} f {_ _} => d.send (D.map f)) x supported
  obtain ⟨a,step,same⟩ := all u x b seen
  refine ⟨a,step,?_⟩
  change (theory D).Equiv (inject D i a) _
  rw [inject_along D u a]
  exact (inclusion D j).mapEquiv same

end Direction

def Reflects {S T : GSLT.{0}} (f : OperationalTranslation S T) : Prop :=
  ∀ x y, T.Equiv (f.mapTerm x) (f.mapTerm y) → S.Equiv x y

theorem reflects_iff {S T : GSLT.{0}} (f : OperationalTranslation S T) :
    Reflects f ↔ Function.Injective f.mapSemantic := by
  constructor
  · intro h x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b eq => Quotient.sound (h a b (Quotient.exact eq))
  · exact fun inj _ _ h => Quotient.exact (inj (Quotient.sound h))

theorem reflects_inclusion_iff {J : Type} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : J ⥤ OperationalTheory) (i : J) :
    Reflects (inclusion D i) ↔ ∀ {j} (u : i ⟶ j), Reflects (D.map u) := by
  constructor
  · intro stable j u x y eq
    apply stable
    change (theory D).Equiv (inject D i x) (inject D i y)
    rw [inject_along D u x,inject_along D u y]
    exact (inclusion D j).mapEquiv eq
  · intro stable x y eq
    have common := (equivalent_iff_has_stage_equation D).mp eq
    obtain ⟨_,u,same⟩ := (stage_relation_same_route_iff D _
      (fun {_ _} f {_ _} => (D.map f).mapEquiv) x y).mp common
    exact stable u x y same

namespace Family

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
    (F : Family P) (free : P.Free) {r : ∀ A : Program, Reading A} (keeps : F.Carries r)
    (support : P.Supported)

noncomputable def into (i : J) :
    OperationalTranslation (graph (r (F.input i).program))
      (theory (F.system free keeps support)) :=
  inclusion (F.system free keeps support) (P.project.obj i)

/-- A compositional requirement on the maps descends through a
presented category even if its quotient identifies different words. -/
theorem along (law : ∀ {S T : GSLT.{0}}, OperationalTranslation S T → Prop)
    (unit : ∀ S, law (OperationalTranslation.id S))
    (join : ∀ {S T U : GSLT.{0}} {f : OperationalTranslation S T}
      {g : OperationalTranslation T U}, law f → law g → law (f.comp g))
    (given : ∀ {i j} (u : i ⟶ j), listed P.arrows u → law (F.movement free keeps u))
    {i j} (u : P.project.obj i ⟶ P.project.obj j) :
    law ((F.system free keeps support).map u) := by
  obtain ⟨v,rfl⟩ := P.project.map_surjective u
  change law ((F.dynamics free keeps).map v)
  induction free.generated v with
  | of a h => exact given a h
  | id i => erw [(F.dynamics free keeps).map_id i]; exact unit _
  | comp_of a b _ hb ih =>
    erw [(F.dynamics free keeps).map_comp a b]
    exact join ih (given b hb)

theorem lifts (d : Direction)
    (given : ∀ {i j} (u : i ⟶ j), listed P.arrows u → d.Lifts (F.movement free keeps u))
    (i : J) : d.Lifts (F.into free keeps support i) := by
  let _ := P.filtered free support
  apply d.injection
  rintro ⟨j⟩ u
  exact F.along free keeps support d.Lifts d.identity (fun h k => d.compose h k)
    given (i := i) (j := j) u

theorem reflects
    (given : ∀ {i j} (u : i ⟶ j), listed P.arrows u → Reflects (F.movement free keeps u))
    (i : J) : Reflects (F.into free keeps support i) := by
  let _ := P.filtered free support
  apply (reflects_inclusion_iff (F.system free keeps support) (P.project.obj i)).mpr
  rintro ⟨j⟩ u
  exact F.along free keeps support Reflects (fun _ _ _ h => h)
    (fun h k x y eq => h x y (k _ _ eq)) given (i := i) (j := j) u

variable (outgoing : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
    (F.movement free keeps u).CoversClasses)

/-- A covered inclusion gives a separate lifting theorem for infinite
runs as well as modal, behavioral and reachability observations. -/
noncomputable def covered
    (outgoing : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
      (F.movement free keeps u).CoversClasses) (i : J) :
    SemanticCoveredTranslation (graph (r (F.input i).program))
      (theory (F.system free keeps support)) :=
  (F.into free keeps support i).covered (F.lifts free keeps support .future outgoing i)

include outgoing in
theorem observations {Atom : Type*}
    (V : Atom → EquationPredicate (theory (F.system free keeps support)))
    (φ : HennessyMilner.Formula Atom Unit) (i : J) (x y : (F.input i).program.State) :
    let f := F.into free keeps support i
    let W := fun a => f.equationMap.pullback (V a)
    ((logic V).sat φ (f.mapTerm x) ↔ (logic W).sat φ x) ∧
    ((observed V).Bisimilar (f.mapTerm x) (f.mapTerm y) ↔ (observed W).Bisimilar x y) := by
  let c := F.covered free keeps support outgoing i
  exact ⟨c.modal V φ x,c.observed_bisimilar V x y⟩

include outgoing in
theorem reach (V : EquationPredicate (theory (F.system free keeps support)))
    (i : J) (x : (F.input i).program.State) :
    let f := F.into free keeps support i
    let W := f.equationMap.pullback V
    (semanticReach (graph (r (F.input i).program)) W x ↔
      semanticReach (theory (F.system free keeps support)) V (f.mapTerm x)) ∧
    (mustReach W x ↔ mustReach V (f.mapTerm x)) := by
  let c := F.covered free keeps support outgoing i
  exact ⟨c.reach V x,c.must V x⟩

theorem past
    (incoming : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
      LiftsPredecessors (F.movement free keeps u))
    (V : EquationPredicate (theory (F.system free keeps support)))
    (i : J) (x : (F.input i).program.State) :
    let f := F.into free keeps support i
    semanticBox (graph (r (F.input i).program)) (f.equationMap.pullback V) x ↔
      semanticBox (theory (F.system free keeps support)) V (f.mapTerm x) :=
  (box_iff_lifts (F.into free keeps support i)).mpr
    (F.lifts free keeps support .past incoming i) V x

#print axioms observations
#print axioms reach
#print axioms past

#print axioms lifts
#print axioms reflects
#print axioms reflects_inclusion_iff

end Family
end Mettapedia.GSLT.FamilyInterpretation.Positive
