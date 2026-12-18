module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedMaps

/-!
# Finite witnesses and exact observations across changing signatures

Each edge of a finite computation graph can ask a different question.
The joint witness is a family of actual scoped proofs at a single stage,
using one route for all vertices at the same origin. The witnesses
retain their positions and premises. They need not be unique.

Lifting a primitive step in the ambient language can require new rules
added later. The criterion below allows a witness at such a stage and
compares its endpoint up to the receiver's declared equations. This is
necessary and sufficient to reflect all existential one-step tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedMaps.Forward

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Core.InteractionComposition (EventPath)
open IndexedOperational IndexedOperational.OperationalColimits
open ScopedHistories (Fired executed Instance complete_execution fired_step)
open ConditionalExecution (conversion layer)

universe u v

/-- A conversion witness records a finite closure level of the
conditional equations, independent of any search bound. -/
abbrev Conversion (A : Language) (x y : Pattern) :=
  Σ k, PLift ((layer (data A).stage.compile k).r x y)

abbrev Event (A : Language) (x y : Pattern) :=
  Σ i, (executed (data A)).Event i x y

abbrev History (A : Language) (x y : Pattern) :=
  EventPath (executed (data A)) x y

def Evidence (A : Language) (x y : Pattern) : Test → Type
  | .same => PLift (x = y)
  | .equivalent => Conversion A x y
  | .contraction => Event A x y
  | .reach => History A x y
  | .modulo => Σ z : Pattern, History A x z × Conversion A z y

theorem conversion_iff (A : Language) (x y : Pattern) :
    (program.obj A).theory.Equiv x y ↔ Nonempty (Conversion A x y) :=
  ⟨fun ⟨k,h⟩ => ⟨⟨k,⟨h⟩⟩⟩, fun ⟨⟨k,h⟩⟩ => ⟨k,h.down⟩⟩

theorem event_iff (A : Language) (x y : Pattern) :
    (program.obj A).theory.Step x y ↔ Nonempty (Event A x y) :=
  ⟨fun h => complete_execution (data A) h,
    fun ⟨⟨_,e⟩⟩ => (executed (data A)).sound e⟩

theorem history_iff (A : Language) (x y : Pattern) :
    (program.obj A).theory.MultiStep x y ↔ Nonempty (History A x y) := by
  constructor
  · intro p
    refine GSLT.MultiStep.rec (S := (program.obj A).theory)
      (motive := fun x y _ => Nonempty (History A x y)) (fun x => ⟨.nil x⟩) ?_ p
    intro x z y step _ ih
    obtain ⟨⟨i,e⟩⟩ := (event_iff A x z).mp step
    exact ⟨.cons (site := i) e ih.some⟩
  · rintro ⟨p⟩
    exact EventPath.rec (presentation := executed (data A))
      (motive := fun x y _ => (program.obj A).theory.MultiStep x y)
      (fun x => .refl x) (fun e _ h => .step ((executed (data A)).sound e) h) p

theorem evidence_iff (A : Language) (x y : Pattern) (c : Test) :
    c.holds (program.obj A).theory x y ↔ Nonempty (Evidence A x y c) := by
  cases c with
  | same => exact ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩
  | equivalent => exact conversion_iff A x y
  | contraction => exact event_iff A x y
  | reach => exact history_iff A x y
  | modulo =>
    constructor
    · rintro ⟨z,p,e⟩
      obtain ⟨h⟩ := (history_iff A x z).mp p
      obtain ⟨q⟩ := (conversion_iff A z y).mp e
      exact ⟨⟨z,h,q⟩⟩
    · rintro ⟨⟨z,h,q⟩⟩
      exact ⟨z,(history_iff A x z).mpr ⟨h⟩,(conversion_iff A z y).mpr ⟨q⟩⟩

/-- At the path observation the endpoint may be converted. The
disjunction between equality moves and contractions is exactly the
one used by the public scoped evaluator. -/
theorem run_iff (A : Language) (x y : Pattern) :
    (data A).stage.Run (data A).select x y ↔ Nonempty (Evidence A x y .modulo) := by
  rw [← evidence_iff, FilteredExecution.Stage.run_iff]
  let forth := (ScopedObservations.compile (data A)).toOperational
  let back := (ScopedObservations.readback (data A)).toOperational
  exact ⟨Test.carry forth (x := x) (y := y) .modulo,
    Test.carry back (x := x) (y := y) .modulo⟩

noncomputable section

variable {X Y : IndDiagram Language}

/-- One stage answers all the questions using a shared system of
representatives. The same chosen leg handles every occurrence of a stage. -/
theorem common_evidence (X : IndDiagram Language) {V : Type u} {E : Type v} [Finite V] [Finite E]
    (stage : V → X.I) (x : V → Pattern) (src dst : E → V) (tests : E → Test) :
    (∀ e, (tests e).holds (theory (system X)) (atStage X (stage (src e)) (x (src e)))
      (atStage X (stage (dst e)) (x (dst e)))) ↔
    ∃ (j : X.I) (leg : ∀ i, i ∈ Set.range stage → (i ⟶ j)), Nonempty (∀ e,
      Evidence (X.F.obj j)
        ((X.F.map (leg _ (Set.mem_range_self (src e)))).hom.mapTerm (x (src e)))
        ((X.F.map (leg _ (Set.mem_range_self (dst e)))).hom.mapTerm (x (dst e)))
        (tests e)) := by
  apply (simultaneous (system X) stage x src dst tests).trans
  refine exists_congr fun j => exists_congr fun leg => ?_
  exact ⟨fun all => ⟨fun e => Classical.choice ((evidence_iff _ _ _ _).mp (all e))⟩,
    fun ⟨d⟩ e => (evidence_iff _ _ _ _).mpr ⟨d e⟩⟩

/-- Choose any representative of an ind-map at each vertex, even if
two choices for the same origin first arrive at different stages.
Their image graph still has a simultaneous proof. Without a declaration
on events, the target need not use the same sites as the source. -/
theorem image_evidence {f : X.value ⟶ Y.value} {V : Type u} {E : Type v} [Finite V] [Finite E]
    (stage : V → X.I) (x : V → Pattern) (src dst : E → V) (tests : E → Test)
    (given : ∀ e, (tests e).holds (theory (system X)) (atStage X (stage (src e)) (x (src e)))
      (atStage X (stage (dst e)) (x (dst e))))
    (target : V → Y.I) (map : ∀ v, X.F.obj (stage v) ⟶ Y.F.obj (target v))
    (presents : ∀ v, Represents f (stage v) (target v) (map v)) :
    ∃ (j : Y.I) (leg : ∀ i, i ∈ Set.range target → (i ⟶ j)), Nonempty (∀ e,
      Evidence (Y.F.obj j)
        ((Y.F.map (leg _ (Set.mem_range_self (src e)))).hom.mapTerm
          ((map (src e)).hom.mapTerm (x (src e))))
        ((Y.F.map (leg _ (Set.mem_range_self (dst e)))).hom.mapTerm
          ((map (dst e)).hom.mapTerm (x (dst e))))
        (tests e)) := by
  apply (common_evidence Y target (fun v => (map v).hom.mapTerm (x v)) src dst tests).mp
  intro e
  erw [← action_at (presents (src e)), ← action_at (presents (dst e))]
  exact (tests e).carry (action f) (given e)

/-- Compare endpoints initially presented at different stages. -/
theorem conversion_at (X : IndDiagram Language) {i j : X.I} (x y : Pattern) :
    Equivalent (system X) (atStage X i x) (atStage X j y) ↔
      ∃ (k : X.I) (u : i ⟶ k) (v : j ⟶ k), conversion (data (X.F.obj k)).stage.compile
        ((X.F.map u).hom.mapTerm x) ((X.F.map v).hom.mapTerm y) := by
  constructor
  · intro h
    obtain ⟨k,f,z,eq,matchY⟩ := (equivalent_from_stage_iff (system X) (site := i) x _).mp h
    obtain ⟨l,u,v,same⟩ := (inject_eq_iff_eventually_equal (system X) (first := k) (second := j) z y).mp matchY
    have right := ((system X).map u).mapEquiv eq
    rw [same] at right
    refine ⟨l,f ≫ u,v,?_⟩
    rw [X.F.map_comp]
    exact right
  · rintro ⟨k,u,v,e⟩
    exact (equivalent_iff_has_stage_equation (system X)).mpr
      ⟨k,_,_,(inject_along (system X) u x).symm,(inject_along (system X) v y).symm,e⟩

/-- A receiver may acquire a new contraction at any later stage.
An originating stage may also have to grow to simulate it. The two
resulting endpoints are compared at a common receiver by the compiled
conditional equations, including any newly introduced identifications. -/
def Lifts (f : X.value ⟶ Y.value) : Prop :=
  ∀ {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}, Represents f i j a →
    ∀ (x : Pattern) {k : Y.I} (g : j ⟶ k) y,
      Nonempty (Event (Y.F.obj k) ((Y.F.map g).hom.mapTerm (a.hom.mapTerm x)) y) →
      ∃ (l : X.I) (w : i ⟶ l) (z : Pattern) (m : Y.I) (b : X.F.obj l ⟶ Y.F.obj m),
        Nonempty (Event (X.F.obj l) ((X.F.map w).hom.mapTerm x) z) ∧ Represents f l m b ∧
        ∃ (n : Y.I) (u : m ⟶ n) (v : k ⟶ n), Nonempty (Conversion (Y.F.obj n)
          ((Y.F.map u).hom.mapTerm (b.hom.mapTerm z)) ((Y.F.map v).hom.mapTerm y))

theorem lifts_iff (f : X.value ⟶ Y.value) : Lifts f ↔ (action f).CoversClasses := by
  constructor
  · intro lift x y h
    obtain ⟨i,p,rfl⟩ := term_from_stage (system X) x
    obtain ⟨j,a,ha⟩ := IndDiagram.exists_rep f i
    erw [action_at ha p] at h
    obtain ⟨k,g,t,step,rfl⟩ :=
      (reduction_from_stage_iff (system Y) (site := j) (a.hom.mapTerm p) _).mp h
    obtain ⟨l,w,z,m,b,edge,hb,n,u,v,eq⟩ :=
      lift ha p g t ((event_iff _ _ _).mp step)
    refine ⟨atStage X l z, ?_, ?_⟩
    · exact (reduction_from_stage_iff (system X) (site := i) p _).mpr
        ⟨l,w,z,(event_iff _ _ _).mpr edge,rfl⟩
    · rw [action_at hb]
      exact (conversion_at Y (i := m) (j := k) _ t).mpr
        ⟨n,u,v,(conversion_iff _ _ _).mpr eq⟩
  · intro covered i j a ha x k g y edge
    have target : Reduction (system Y) ((action f).mapTerm (atStage X i x)) (atStage Y k y) := by
      erw [action_at ha x]
      exact (reduction_from_stage_iff (system Y) (site := j) _ _).mpr
        ⟨k,g,y,(event_iff _ _ _).mpr edge,rfl⟩
    obtain ⟨z,step,same⟩ := covered _ _ target
    obtain ⟨l,w,r,move,rfl⟩ := (reduction_from_stage_iff (system X) (site := i) x z).mp step
    obtain ⟨m,b,hb⟩ := IndDiagram.exists_rep f l
    erw [action_at hb r] at same
    obtain ⟨n,u,v,e⟩ := (conversion_at Y (i := m) (j := k) (b.hom.mapTerm r) y).mp same
    exact ⟨l,w,r,m,b,(event_iff _ _ _).mp move,hb,n,u,v,(conversion_iff _ _ _).mp e⟩

/-- These equivalences avoid requiring coverage of every diagram arrow.
The test is on this interpretation of the resulting languages. -/
theorem modal_iff (f : X.value ⟶ Y.value) :
    (Lifts f ↔ ∀ (P : EquationPredicate (theory (system Y))) x,
      semanticDiamond (theory (system Y)) P ((action f).mapTerm x) →
        semanticDiamond (theory (system X)) ((action f).equationMap.pullback P) x) ∧
    (Lifts f ↔ ∀ (P : EquationPredicate (theory (system Y))) x,
      allNext ((action f).equationMap.pullback P) x → allNext P ((action f).mapTerm x)) :=
  ⟨(lifts_iff f).trans (action f).reflects_iff.symm, (lifts_iff f).trans (action f).universal_iff.symm⟩

theorem eventual {f : X.value ⟶ Y.value} (h : Lifts f)
    (P : EquationPredicate (theory (system Y))) (x : Term (system X)) :
    let Q := (action f).equationMap.pullback P
    (semanticReach (theory (system X)) Q x ↔
      semanticReach (theory (system Y)) P ((action f).mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P ((action f).mapTerm x)) := by
  let m := (action f).covered ((lifts_iff f).mp h)
  exact ⟨m.reach P x, m.must P x⟩

/-- A target stream need not have finite support. Its lift gives one
consistent sequence of actual source contractions, with finite stage
witnesses for each edge. -/
theorem infinite {f : X.value ⟶ Y.value} (h : Lifts f)
    (x : Term (system X)) (path : ℕ → Term (system Y))
    (start : Equivalent (system Y) ((action f).mapTerm x) (path 0))
    (steps : ∀ n, Reduction (system Y) (path n) (path (n+1))) :
    ∃ run : ℕ → Term (system X), run 0 = x ∧
      (∀ n, Equivalent (system Y) ((action f).mapTerm (run n)) (path n)) ∧
      ∀ n, ∃ (i : X.I) (p q : Pattern), atStage X i p = run n ∧ atStage X i q = run (n+1) ∧
        Nonempty (Event (X.F.obj i) p q) := by
  obtain ⟨r,s,go,aligned⟩ :=
    ((action f).covered ((lifts_iff f).mp h)).infinite x path start steps
  refine ⟨r,s,aligned,fun n => ?_⟩
  obtain ⟨i,p,q,hp,hq,move⟩ := (reduction_iff_has_stage_reduction (system X)).mp (go n)
  exact ⟨i,p,q,hp,hq,(event_iff _ _ _).mp move⟩

/-- The same stages and arrows at the path observation. -/
def pathView (X : IndDiagram Language) : FilteredExecution.Diagram X.I where
  stage i := (data (X.F.obj i)).stage
  arrow f := toPaths.map (X.F.map f)
  identity i x := by rw [X.F.map_id]; rfl
  compose f g x := by rw [X.F.map_comp]; rfl

/-- Check each generating contraction of an equation in context and
each change of stage before treating a local predicate as an observable
type of the growing language. -/
theorem descends_iff (X : IndDiagram Language) (P : X.I → Pattern → Prop) :
    (∃! Q : EquationPredicate (theory (system X)), ∀ i x, Q.val (atStage X i x) ↔ P i x) ↔
      StagePredicates.Coherent (pathView X) P := by
  constructor
  · rintro ⟨Q,read,_⟩
    constructor
    · intro i j f x
      have same : atStage X i x = atStage X j (((pathView X).arrow f).mapTerm x) :=
        inject_along (system X) f x
      exact (read i x).symm.trans ((iff_of_eq (congrArg Q.val same)).trans (read j _))
    · intro i n x y g
      have law : (program.obj (X.F.obj i)).theory.Equiv x y :=
        ⟨n+1,Relation.EqvGen.rel _ _ g⟩
      exact (read i x).symm.trans ((Q.property ((inclusion (system X) i).mapEquiv law)).trans (read i y))
  · intro coherent
    let atTerm : Term (system X) → Prop := Quot.lift (fun t : StageTerm (system X) => P t.1 t.2)
      (by rintro _ _ ⟨f,x⟩; exact propext (coherent.arrow f x))
    have stable : EquationInvariant (theory (system X)) atTerm := by
      intro x y law
      obtain ⟨i,a,b,rfl,rfl,e⟩ := (equivalent_iff_has_stage_equation (system X)).mp law
      exact StagePredicates.local_invariant _ _ coherent i
        (((data (X.F.obj i)).converts _ _).mp e)
    refine ⟨⟨atTerm, stable⟩,fun _ _ => Iff.rfl,?_⟩
    intro Q read
    apply Subtype.ext
    funext x
    obtain ⟨i,a,rfl⟩ := term_from_stage (system X) x
    exact propext (read i a)

/-- Existential success in the one-step colimit can be witnessed by
one actual public scoped run, even if its final representative changes. -/
theorem may_run (X : IndDiagram Language) (P : EquationPredicate (theory (system X)))
    (i : X.I) (x : Pattern) :
    semanticReach (theory (system X)) P (atStage X i x) ↔
      ∃ (j : X.I) (f : i ⟶ j) (y : Pattern), (data (X.F.obj j)).stage.Run (data (X.F.obj j)).select
        ((X.F.map f).hom.mapTerm x) y ∧ P.val (atStage X j y) := by
  constructor
  · rintro ⟨z,run,hit⟩
    obtain ⟨j,f,y,p,rfl⟩ := (multiStep_from_stage_iff (system X) (site := i) x z).mp run
    refine ⟨j,f,y,(run_iff _ _ _).mpr ((evidence_iff _ _ _ .modulo).mp ?_),hit⟩
    exact ⟨y,p,(program.obj (X.F.obj j)).theory.equations.iseqv.refl _⟩
  · rintro ⟨j,f,y,h,p⟩
    obtain ⟨z,run,eq⟩ := (evidence_iff _ _ _ .modulo).mpr ((run_iff _ _ _).mp h)
    refine ⟨atStage X j z, (multiStep_from_stage_iff (system X) (site := i) x _).mpr
      ⟨j,f,z,run,rfl⟩, ?_⟩
    exact (P.property ((inclusion (system X) j).mapEquiv eq)).mpr p

/-- Arbitrary modal formulas and observed bisimilarity are preserved
and reflected at this weaker, eventual equation-class boundary. -/
theorem modal {f : X.value ⟶ Y.value} (h : Lifts f)
    {Atom : Type u} (V : Atom → EquationPredicate (theory (system Y)))
    (φ : HennessyMilner.Formula Atom Unit) (x y : Term (system X)) :
    let U := fun a => (action f).equationMap.pullback (V a)
    ((logic V).sat φ ((action f).mapTerm x) ↔ (logic U).sat φ x) ∧
    ((observed V).Bisimilar ((action f).mapTerm x) ((action f).mapTerm y) ↔
      (observed U).Bisimilar x y) := by
  let m := (action f).covered ((lifts_iff f).mp h)
  exact ⟨m.modal V φ x,m.observed_bisimilar V x y⟩

/-- Strong bisimilarity of the resulting step systems reflects under
an eventual lift, even if no individual source stage can supply all the
steps required at the receiver. -/
theorem behavior {f : X.value ⟶ Y.value} (h : Lifts f)
    (x y : Term (system X)) :
    (theory (system Y)).Bisimilar ((action f).mapTerm x) ((action f).mapTerm y) ↔
      (theory (system X)).Bisimilar x y := by
  let m := (action f).covered ((lifts_iff f).mp h)
  exact ⟨fun p => m.project.cover.reflectsBisimilar
    ((quotientProjection (theory (system Y))).cover.preservesBisimilar p),
    m.preservesBisimilar⟩

end

end Mettapedia.GSLT.Compilation.Correctness.ScopedMaps.Forward
