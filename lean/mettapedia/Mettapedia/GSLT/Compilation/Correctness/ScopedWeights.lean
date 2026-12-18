module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedHistories
public import Mettapedia.GSLT.Logic.WeightedTransport

/-!
# Weighted tests on individual scoped firings

The weight unit is one occurrence with its site, witness, redex, contractum
and observed endpoints. This counts distinct endpoint representatives
separately. Two derivations of the same endpoint conversion do not give
two contributions. A different choice of what to count requires a different
edge type.

The theorem for finite tests allows infinite branching, because the
witness of each test is finite. Total-weight bisimilarity below requires
finite labeled edge fibres and a positive coefficient monoid.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedWeights

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndExecution (Language)
open ScopedHistories (Instance Fired Source fired_iff action)
open ScopedObservations (steps)
open WeightedAdequacy (WeightedSpan Formula Positive thresholdTest supportTest)

/-- A possible occurrence before checking its witness. -/
structure Occurrence where
  start : Pattern
  finish : Pattern
  site : Nat
  event : Instance

abbrev Test := Nat → Pattern → Pattern → Instance → Prop

def Admits (R : Test) (e : Occurrence) : Prop := R e.site e.start e.finish e.event

variable {Atom Label K Θ : Type} (A : Language)

/-- A raw endpoint observation distinguishes all output spellings.
An occurrence observation counts each enabled contraction at the term
it actually produced, before any choice of equivalent output. -/
inductive Outputs
  | representatives
  | contractum (enabled : Nat → Instance → Prop)

structure Decoration (A : Language) (Atom Label K : Type) where
  atom : Atom → EquationPredicate A.stage.source
  label : Nat → Instance → Label
  weight : Nat → Instance → K
  outputs : Outputs := .representatives

namespace Decoration

variable {A} (d : Decoration A Atom Label K)

def observed (R : Test) : Test :=
  match d.outputs with
  | .representatives => R
  | .contractum allow => fun i x y e => R i x y e ∧ y = e.contractum ∧ allow i e

def span (R : Test) : WeightedSpan Pattern K where
  span :=
    { Edge := {e // Admits (d.observed R) e}
      source e := e.val.start
      target e := e.val.finish }
  Label := Label
  label e := d.label e.val.site e.val.event
  weight e := d.weight e.val.site e.val.event
  Atom := Atom
  observes a := (d.atom a).val

abbrev written := d.span (Source A)
abbrev computed := d.span (Fired A)

/-- The edge predicates are obtained from two different checks, using
the same written credentials. Every coordinate of every occurrence
survives the transition to the active graph. -/
theorem occurrence_eq : d.computed = d.written := by
  apply congrArg d.span
  funext i x y e
  exact propext (fired_iff A i x y e)

variable [AddCommMonoid K] (passes : Θ → K → Prop)

/-- Interpret a formula on the compiled span at arbitrary branching. -/
theorem sat_iff (φ : Formula Atom Label Θ) (x : Pattern) :
    d.computed.sat passes φ x ↔ d.written.sat passes φ x := by
  unfold computed written
  have eq : Fired A = Source A := funext fun i => funext fun a => funext fun b =>
    funext fun e => propext (fired_iff A i a b e)
  rw [eq]

theorem total_iff (positive : Positive K) (finite : d.computed.EdgeFinite) (x y : Pattern) :
    d.computed.WeightBisimilar finite x y ↔
      ∀ φ : Formula Atom Label (WeightedAdequacy.Threshold K),
        d.written.sat thresholdTest φ x ↔ d.written.sat thresholdTest φ y := by
  rw [← d.computed.logicallyEquivalent_iff_weightBisimilar_of_positive positive finite]
  exact forall_congr' fun φ => iff_congr (d.sat_iff _ φ x) (d.sat_iff _ φ y)

/-- Support forgets the weights precisely at the nonzero edges. -/
theorem support_iff (nonzero : ∀ i x y e, d.observed (Fired A) i x y e → d.weight i e ≠ 0)
    (l : Label) (x : Pattern) (P : Pattern → Prop) :
    d.computed.Reaches supportTest l x P () ↔ ∃ y, action d.label (d.observed (Fired A)) l x y ∧ P y := by
  erw [d.computed.reaches_supportTest_iff]
  constructor
  · rintro ⟨⟨⟨s, t, i, e⟩, h⟩, lab, hx, pt, _⟩
    change s = x at hx
    subst s
    exact ⟨t, ⟨i, e, h, lab⟩, pt⟩
  · rintro ⟨y, ⟨i, e, h, lab⟩, py⟩
    exact ⟨⟨⟨x, y, i, e⟩, h⟩, lab, rfl, py, nonzero i x y e h⟩

omit [AddCommMonoid K] in
lemma move_start {R : Test} {e : Occurrence} {y : Pattern}
    (h : Admits (d.observed R) e)
    (move : Admits R e → Admits R {e with start := y}) :
    Admits (d.observed R) {e with start := y} := by
  unfold Admits observed at h ⊢
  cases choice : d.outputs with
  | representatives => rw [choice] at h; exact move h
  | contractum enabled => rw [choice] at h; exact ⟨move h.1,h.2⟩

omit [AddCommMonoid K] in
lemma change_start {x y : Pattern} (same : A.stage.source.Equiv x y) (l : Label)
    (e : d.written.Outgoing l x) :
    Admits (d.observed (Source A)) { e.val.val with start := y } := by
  have h : Admits (d.observed (Source A)) e.val.val := e.val.property
  have eq : e.val.val.start = x := e.property.2
  have move (s : Admits (Source A) e.val.val) : Admits (Source A) {e.val.val with start := y} :=
    ⟨A.stage.source.equations.iseqv.trans
      (A.stage.source.equations.iseqv.symm (eq.symm ▸ same)) s.1, s.2⟩
  exact d.move_start h move

/-- Replacing the supplied representative leaves all outgoing witnesses
intact, including their weights, labels and destination representatives. -/
def rebase {x y : Pattern} (same : A.stage.source.Equiv x y) (l : Label) :
    d.written.Outgoing l x ↪ d.written.Outgoing l y where
  toFun e := ⟨⟨{e.val.val with start := y}, d.change_start same l e⟩, e.property.1, rfl⟩
  inj' := by
    rintro ⟨⟨⟨a, b, i, u⟩, ha⟩, la, ax⟩ ⟨⟨⟨c, d, j, v⟩, hc⟩, lc, cx⟩ eq
    change a = x at ax
    change c = x at cx
    subst a
    subst c
    have h : Occurrence.mk y b i u = Occurrence.mk y d j v :=
      congrArg (fun e => e.val.val) eq
    cases h
    rfl

theorem reaches_rebase {x y : Pattern} (same : A.stage.source.Equiv x y) (l : Label)
    (P : Pattern → Prop) (θ : Θ) :
    d.written.Reaches passes l x P θ → d.written.Reaches passes l y P θ :=
  WeightedSpan.reaches_of_embedding _ _ passes (d.rebase same l)
    (fun _ => rfl) (fun _ p => p)

/-- The weighted modal logic descends through the declared equations. -/
theorem invariant (φ : Formula Atom Label Θ) :
    EquationInvariant (steps A) (d.computed.sat passes φ) := by
  intro x y e
  have eq := (A.converts _ _).mp e
  erw [d.sat_iff, d.sat_iff]
  induction φ with
  | top => exact Iff.rfl
  | atom a => exact (d.atom a).property eq
  | neg _ ih => exact not_congr ih
  | conj _ _ hp hq => exact and_congr hp hq
  | test k θ p _ => exact ⟨d.reaches_rebase passes eq k _ θ,
      d.reaches_rebase passes (A.stage.source.equations.iseqv.symm eq) k _ θ⟩

end Decoration

end Mettapedia.GSLT.Compilation.Correctness.ScopedWeights
