module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedDiagrams
public import Mettapedia.GSLT.Compilation.Correctness.ScopedWeights

/-!
# Quantitative observations of ind-objects

The state space is the operational colimit of the actual scoped programs.
A quantitative formula is evaluated on representatives. Its truth is
independent of the representative if each transition of the diagram
carries atomic observations and one of the indicated kinds of
weight data. An ind-morphism respecting those data on a family of
representatives then preserves and reflects every such formula.

This construction descends predicates. It makes no claim that adding
weights over different representatives of one occurrence is meaningful.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndWeights

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate)
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational.OperationalColimits
open ScopedMaps.Forward (Language data system atStage action action_at)
open ScopedWeights (Decoration)
open WeightedAdequacy (WeightedSpan Formula UpwardClosed)

variable {Atom Label K Θ : Type} [AddCommMonoid K] (passes : Θ → K → Prop)
    {A B : IndExecution.Language}

/-- Carry edges, carry finite totals, or split the coefficients
between the actual proof occurrences on both sides. The last case
admits infinite branching and matching up to receiving equations. -/
inductive Weights (d : Decoration A Atom Label K) (e : Decoration B Atom Label K)
    (f : Pattern → Pattern) : Prop
  | edges (move : ∀ l x, d.computed.Outgoing l x ≃ e.computed.Outgoing l (f x))
      (weight : ∀ l x z, e.computed.weight (move l x z).val = d.computed.weight z.val)
      (dest : ∀ l x z, e.computed.span.target (move l x z).val = f (d.computed.span.target z.val))
  | totals (first : d.computed.EdgeFinite) (second : e.computed.EdgeFinite)
      (upward : UpwardClosed passes)
      (balance : ∀ l x (U : EquationPredicate (ScopedObservations.steps B)),
        d.computed.weightInto first l x (U.val ∘ f) = e.computed.weightInto second l (f x) U.val)
  | coupling (upward : UpwardClosed passes)
      (parts : ∀ l x, ∃ (D : Type) (cost : D → K)
          (p : D → d.computed.span.Edge) (q : D → e.computed.span.Edge),
        d.computed.Marginal l x cost p ∧ e.computed.Marginal l (f x) cost q ∧
          ∀ i, (ScopedObservations.steps B).Equiv
            (f (d.computed.span.target (p i))) (e.computed.span.target (q i)))

structure Preserves (d : Decoration A Atom Label K) (e : Decoration B Atom Label K)
    (f : Pattern → Pattern) : Prop where
  atom : ∀ a x, (d.atom a).val x ↔ (e.atom a).val (f x)
  weight : Weights passes d e f

variable {passes}

theorem Preserves.sat {d : Decoration A Atom Label K} {e : Decoration B Atom Label K}
    {f : Pattern → Pattern} (h : Preserves passes d e f) (φ : Formula Atom Label Θ) (x : Pattern) :
    d.computed.sat passes φ x ↔ e.computed.sat passes φ (f x) := by
  let r : d.computed.Relabeling e.computed f :=
    ⟨fun a => a, fun k => k, fun a t => h.atom a t⟩
  suffices d.computed.sat passes φ x ↔
      e.computed.sat passes (φ.map id id) (f x) by
    erw [Formula.map_id φ] at this
    exact this
  cases h.weight with
  | edges move weight dest =>
    exact WeightedSpan.sat_of_bijection passes r move weight dest φ x
  | coupling upward parts =>
    apply (WeightedSpan.sat_iff_tests passes r).mpr _ φ x
    intro k s p θ
    obtain ⟨D,cost,left,right,h,g,targets⟩ := parts k s
    let V := e.computed.sat passes (p.map r.atom r.label)
    have agree (i : D) : (V ∘ f) (d.computed.span.target (left i)) ↔ V (e.computed.span.target (right i)) :=
      e.invariant passes _ (targets i)
    exact ⟨(h.dominated g fun i => (agree i).mp).reaches passes upward,
      (g.dominated h fun i => (agree i).mpr).reaches passes upward⟩
  | totals first second upward balance =>
    apply (WeightedSpan.sat_iff_tests passes r).mpr _ φ x
    intro k s p θ
    dsimp only
    rw [d.computed.reaches_iff_weightInto passes first upward,
      e.computed.reaches_iff_weightInto passes second upward]
    let V : EquationPredicate (ScopedObservations.steps B) :=
      ⟨_, e.invariant passes (p.map r.atom r.label)⟩
    exact iff_of_eq (congrArg (passes θ) (balance k s V))

variable (passes)

/-- Exact descent of one quantitative predicate, without an
assumption that stage arrows lift all outgoing edges. The local
invariance under equation generators follows from the actual scoped
event semantics. Only coherence along the arrows remains to test. -/
theorem descends_iff (X : IndDiagram Language)
    (d : ∀ i, Decoration (data (X.F.obj i)) Atom Label K) (φ : Formula Atom Label Θ) :
    (∃! Q : EquationPredicate (theory (system X)), ∀ i x,
      Q.val (atStage X i x) ↔ (d i).computed.sat passes φ x) ↔
      ∀ {i j : X.I} (f : i ⟶ j) x,
        (d i).computed.sat passes φ x ↔ (d j).computed.sat passes φ ((X.F.map f).hom.mapTerm x) := by
  apply (ScopedMaps.Forward.descends_iff X
    (fun i x => (d i).computed.sat passes φ x)).trans
  constructor
  · intro coherent i j f x
    exact coherent.arrow f x
  · intro along
    refine ⟨fun f x => along f x,?_⟩
    intro i n x y rule
    exact (d i).invariant passes φ ⟨n+1,Relation.EqvGen.rel _ _ rule⟩

/-- Stages may use different local enumerations, but changes of stage
must carry the declared quantitative observation. -/
structure Valuation (X : IndDiagram Language) (Atom Label : Type) (K : Type) [AddCommMonoid K]
    {Θ : Type} (passes : Θ → K → Prop) where
  atSite : ∀ i, Decoration (data (X.F.obj i)) Atom Label K
  along : ∀ {i j : X.I} (f : i ⟶ j),
    Preserves passes (atSite i) (atSite j) (X.F.map f).hom.mapTerm

namespace Valuation

variable {passes} {X Y : IndDiagram Language} (d : Valuation X Atom Label K passes)
    (e : Valuation Y Atom Label K passes)

def predicate (φ : Formula Atom Label Θ) : EquationPredicate (theory (system X)) where
  val := Quot.lift (fun t : StageTerm (system X) =>
    (d.atSite t.1).computed.sat passes φ t.2) (by
      rintro _ _ ⟨f, x⟩
      exact propext ((d.along f).sat φ x))
  property := by
    intro x y h
    change Equivalent (system X) x y at h
    induction h with
    | rel _ _ gen =>
      cases gen with
      | stage i edge => exact (d.atSite i).invariant passes φ edge
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb

theorem predicate_at (φ : Formula Atom Label Θ) (i : X.I) (x : Pattern) :
    (d.predicate φ).val (atStage X i x) ↔ (d.atSite i).written.sat passes φ x :=
  (d.atSite i).sat_iff passes φ x

/-- Commutation on the ind-morphism is equivalent to commutation
on the legs of any one presentation. Both observers are already
defined on the realizations. -/
theorem natural_iff {f : X.value ⟶ Y.value} (r : IndDiagram.Family X Y) (presents : r.hom = f)
    (φ : Formula Atom Label Θ) :
    (action f).equationMap.pullback (e.predicate φ) = d.predicate φ ↔
      ∀ i x, (d.atSite i).computed.sat passes φ x ↔
        (e.atSite (r.stage i)).computed.sat passes φ ((r.leg i).hom.mapTerm x) := by
  constructor
  · intro same i x
    have h := congrFun (congrArg Subtype.val same) (atStage X i x)
    change (e.predicate φ).val ((action f).mapTerm (atStage X i x)) =
      (d.predicate φ).val (atStage X i x) at h
    erw [action_at ((r.hom_eq_iff f).mp presents i) x] at h
    exact iff_of_eq h.symm
  · intro same
    apply Subtype.ext
    funext z
    obtain ⟨i, x, rfl⟩ := term_from_stage (system X) z
    change (e.predicate φ).val ((action f).mapTerm (atStage X i x)) =
      (d.predicate φ).val (atStage X i x)
    erw [action_at ((r.hom_eq_iff f).mp presents i) x]
    exact propext (same i x).symm

theorem natural {f : X.value ⟶ Y.value} (r : IndDiagram.Family X Y) (presents : r.hom = f)
    (carried : ∀ i, Preserves passes (d.atSite i) (e.atSite (r.stage i)) (r.leg i).hom.mapTerm)
    (φ : Formula Atom Label Θ) :
    (action f).equationMap.pullback (e.predicate φ) = d.predicate φ :=
  (natural_iff d e r presents φ).mpr fun i x => (carried i).sat φ x

open WeightedAdequacy (atLeastTest)

section Thresholds

variable (s : Valuation X Atom Label K atLeastTest)
    (t : Valuation Y Atom Label K atLeastTest)

/-- A criterion using only finite selections of actual firings at
the chosen legs. Atom observations must agree. For destinations
definable by a formula, every finite weight on either side must be
matched or exceeded by a finite weight on the other side. -/
theorem thresholds_iff {f : X.value ⟶ Y.value} (r : IndDiagram.Family X Y) (presents : r.hom = f) :
    (∀ φ, (action f).equationMap.pullback (t.predicate φ) = s.predicate φ) ↔
    ∀ i,
      let a := (s.atSite i).computed
      let b := (t.atSite (r.stage i)).computed
      let u := (r.leg i).hom.mapTerm
      (∀ atom x, a.observes atom x ↔ b.observes atom (u x)) ∧
      ∀ k x (p : Formula Atom Label K),
        let V := b.sat atLeastTest p
        a.Dominated b k k x (u x) (V ∘ u) V ∧ b.Dominated a k k (u x) x V (V ∘ u) := by
  refine (forall_congr' (fun φ => natural_iff s t r presents φ)).trans ?_
  rw [forall_comm]
  refine forall_congr' fun i => ?_
  let a := (s.atSite i).computed
  let b := (t.atSite (r.stage i)).computed
  let u := (r.leg i).hom.mapTerm
  constructor
  · intro sat
    have atoms : ∀ atom x, a.observes atom x ↔ b.observes atom (u x) := fun atom x => sat (.atom atom) x
    let rename : a.Relabeling b u := ⟨id,id,atoms⟩
    refine ⟨atoms,?_⟩
    have same := (WeightedSpan.sat_iff_dominated rename).mp (fun p x => by
      change _ ↔ b.sat atLeastTest (p.map id id) (u x)
      erw [Formula.map_id p]
      exact sat p x)
    intro k x p
    have h := same k x p
    dsimp only [rename] at h
    erw [Formula.map_id p] at h
    exact h
  · rintro ⟨atoms,weights⟩ p x
    let rename : a.Relabeling b u := ⟨id,id,atoms⟩
    have h := (WeightedSpan.sat_iff_dominated rename).mpr (by
      intro k y q
      dsimp only [rename]
      erw [Formula.map_id q]
      exact weights k y q) p x
    dsimp only [rename] at h
    erw [Formula.map_id p] at h
    exact h

end Thresholds

#print axioms natural
#print axioms thresholds_iff

end Valuation

end Mettapedia.GSLT.Compilation.Correctness.IndWeights
