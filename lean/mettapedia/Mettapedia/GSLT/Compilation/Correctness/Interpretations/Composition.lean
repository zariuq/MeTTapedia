module

public import Mettapedia.GSLT.Compilation.Correctness.Execution.OpenRuleImages

/-!
# Composition of typed projections and expansion of steps
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

section ProjectionComposition

def projId (A : Submission) : Projection A A where
  claim := _root_.id
  images := (images_iff A A _root_.id).mpr ⟨𝟙 A.language, rfl⟩
  point := _root_.id
  law _ _ _ h := h

def projComp {A B C : Submission} (f : Projection A B) (g : Projection B C) :
    Projection A C where
  claim := g.claim ∘ f.claim
  images := (images_iff A C (g.claim ∘ f.claim)).mpr
    ⟨arrow f.claim f.images ≫ arrow g.claim g.images, rfl⟩
  point := g.point ∘ f.point
  law q x y h := g.law (f.claim q) (f.point x) (f.point y) (f.law q x y h)

theorem preservesSteps_id (A : Submission) :
    (projId A).preservesSteps :=
  fun _ _ _ h => h

theorem preservesSteps_comp {A B C : Submission}
    {f : Projection A B} {g : Projection B C}
    (hf : f.preservesSteps) (hg : g.preservesSteps) :
    (projComp f g).preservesSteps :=
  fun q x y h => hg (f.claim q) (f.point x) (f.point y) (hf q x y h)

theorem expands_id (A : Submission) :
    (projId A).expands :=
  (projId A).one_expands (preservesSteps_id A)

private theorem given_map {A B : Submission} (f : Projection A B) {q z : A.Claim}
    (h : A.program.given q z) : B.program.given (f.claim q) (f.claim z) := by
  apply (RuleExecution.accepts_iff _ _ B.program.presents [f.claim q] (f.claim z)).mpr
  have dA := (RuleExecution.accepts_iff _ _ A.program.presents [q] z).mp h
  have dB := (systems.map (arrow f.claim f.images)).derives
    (Γ := (· ∈ [q])) (Δ := (· ∈ [f.claim q])) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact .hyp List.mem_cons_self) dA
  exact dB

private theorem given_cut {P : Program} {p q r : P.Claim}
    (hpq : P.given p q) (hqr : P.given q r) : P.given p r := by
  apply (RuleExecution.accepts_iff _ _ P.presents [p] r).mpr
  have d1 := (RuleExecution.accepts_iff _ _ P.presents [p] q).mp hpq
  have d2 := (RuleExecution.accepts_iff _ _ P.presents [q] r).mp hqr
  exact (InferenceTheory.Translation.id P.system).derives
    (Γ := (· ∈ [q])) (Δ := (· ∈ [p])) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact d1) d2

private def dynamics_given_mono {P : Program} {p q : P.Claim} (hpq : P.given p q) :
    OperationalTranslation (P.dynamics (P.given q)) (P.dynamics (P.given p)) :=
  generatedMap _root_.id
    (fun _ _ ⟨z, k, dz⟩ => ⟨z, k, given_cut hpq dz⟩)
    (fun _ _ ⟨z, k, dz⟩ => ⟨z, k, given_cut hpq dz⟩)

/-- Multi-step open expansions compose cleanly: if `f` expands source steps into target
paths and `g` expands each intermediate target step into a further path, then `projComp f g`
expands source steps into composite paths via cut on open derivations. -/
theorem expands_comp {A B C : Submission}
    {f : Projection A B} {g : Projection B C}
    (hf : f.expands) (hg : g.expands) :
    (projComp f g).expands := by
  intro q x y hstep
  have hB := hf q x y hstep
  let hypC : C.Claim := g.claim (f.claim q)
  have mapEquiv : ∀ {u v : B.program.State},
      (B.program.dynamics (B.program.given (f.claim q))).Equiv u v →
      (C.program.dynamics (C.program.given hypC)).Equiv (g.point u) (g.point v) := by
    intro u v heq
    change Relation.EqvGen
      (PathConversion.equation B.program.view (B.program.given (f.claim q))) u v at heq
    induction heq with
    | rel a b rel =>
      obtain ⟨e, he, de⟩ := rel
      exact .rel _ _ ⟨g.claim e,
        (C.program.view_equation _ _ _).mpr
          (g.law e a b ((B.program.view_equation _ _ _).mp he)),
        given_map g de⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have mapStep : ∀ {u v : B.program.State},
      (B.program.dynamics (B.program.given (f.claim q))).Step u v →
      (C.program.dynamics (C.program.given hypC)).closure.Step (g.point u) (g.point v) := by
    rintro u v ⟨a, b, left, ⟨r, hr, dr⟩, right⟩
    have chain := hg r a b ((B.program.view_step _ _ _).mp hr)
    let mono : OperationalTranslation (C.program.dynamics (C.program.given (g.claim r)))
        (C.program.dynamics (C.program.given hypC)) :=
      dynamics_given_mono (given_map g dr)
    have mid : (C.program.dynamics (C.program.given hypC)).closure.Step (g.point a) (g.point b) := by
      simpa [Test.holds, mono, dynamics_given_mono, generatedMap] using
        Test.carry mono .modulo chain
    have shiftL : (C.program.dynamics (C.program.given hypC)).closure.Step
        (g.point u) (g.point a) := ⟨_, .refl _, mapEquiv left⟩
    exact (C.program.dynamics (C.program.given hypC)).closure.rewrites_resp_right
      (GSLT.closure_step_trans shiftL mid) (mapEquiv right)
  obtain ⟨z, multi, eqv⟩ := hB
  have multiC : (C.program.dynamics (C.program.given hypC)).closure.Step
      (g.point (f.point x)) (g.point z) := by
    have recStep : ∀ {u v : B.program.State},
        (B.program.dynamics (B.program.given (f.claim q))).MultiStep u v →
        (C.program.dynamics (C.program.given hypC)).closure.Step (g.point u) (g.point v) := by
      intro u v ms
      exact GSLT.MultiStep.rec
        (S := B.program.dynamics (B.program.given (f.claim q)))
        (motive := fun s t _ =>
          (C.program.dynamics (C.program.given hypC)).closure.Step (g.point s) (g.point t))
        (fun s => ⟨g.point s, GSLT.MultiStep.refl (S := C.program.dynamics (C.program.given hypC)) (g.point s), Relation.EqvGen.refl _⟩)
        (fun st _ ih => GSLT.closure_step_trans (mapStep st) ih)
        ms
    exact recStep multi
  exact (C.program.dynamics (C.program.given hypC)).closure.rewrites_resp_right
    multiC (mapEquiv eqv)

theorem outgoing_id (A : Submission) (x : A.program.State) :
    (projId A).outgoing x := by
  intro y w ok
  exact ⟨y, ⟨w, ok⟩, (A.program.converts_iff y y).mpr (Relation.EqvGen.refl y)⟩

theorem outgoing_comp {A B C : Submission}
    {f : Projection A B} {g : Projection B C}
    {x : A.program.State}
    (hf : f.outgoing x) (hg : g.outgoing (f.point x)) :
    (projComp f g).outgoing x := by
  intro y w ok
  obtain ⟨b, ⟨vB, okB⟩, convBC⟩ := hg y w ok
  obtain ⟨a, edgeA, convAB⟩ := hf b vB okB
  have eqAB : B.program.sourceGraph.Equiv (f.point a) b := (B.program.converts_iff _ _).mp convAB
  have eqBC : C.program.sourceGraph.Equiv (g.point b) y := (C.program.converts_iff _ _).mp convBC
  have eqAC : C.program.sourceGraph.Equiv (g.point (f.point a)) y :=
    C.program.sourceGraph.equations.iseqv.trans (g.preserves eqAB) eqBC
  exact ⟨a, edgeA, (C.program.converts_iff _ _).mpr eqAC⟩

theorem incoming_id (A : Submission) (x : A.program.State) :
    (projId A).incoming x := by
  intro y w ok
  exact ⟨y, ⟨w, ok⟩, (A.program.converts_iff y y).mpr (Relation.EqvGen.refl y)⟩

theorem incoming_comp {A B C : Submission}
    {f : Projection A B} {g : Projection B C}
    {x : A.program.State}
    (hf : f.incoming x) (hg : g.incoming (f.point x)) :
    (projComp f g).incoming x := by
  intro y w ok
  obtain ⟨b, ⟨vB, okB⟩, convBC⟩ := hg y w ok
  obtain ⟨a, edgeA, convAB⟩ := hf b vB okB
  have eqAB : B.program.sourceGraph.Equiv (f.point a) b := (B.program.converts_iff _ _).mp convAB
  have eqBC : C.program.sourceGraph.Equiv (g.point b) y := (C.program.converts_iff _ _).mp convBC
  have eqAC : C.program.sourceGraph.Equiv (g.point (f.point a)) y :=
    C.program.sourceGraph.equations.iseqv.trans (g.preserves eqAB) eqBC
  exact ⟨a, edgeA, (C.program.converts_iff _ _).mpr eqAC⟩

/-- Reflection of equations along a `Projection`, stated without requiring step
preservation. -/
def reflectsEquations {A B : Submission} (f : Projection A B) : Prop :=
  ∀ x y, (∃ w, B.program.converts (f.point x) (f.point y) w) →
    ∃ w, A.program.converts x y w

theorem reflectsEquations_iff_equiv {A B : Submission} (f : Projection A B) :
    reflectsEquations f ↔
      ∀ x y, B.program.sourceGraph.Equiv (f.point x) (f.point y) →
        A.program.sourceGraph.Equiv x y := by
  simp only [reflectsEquations, Program.converts_iff]

theorem reflectsEquations_id (A : Submission) :
    reflectsEquations (projId A) :=
  fun _ _ h => h

theorem reflectsEquations_comp {A B C : Submission}
    {f : Projection A B} {g : Projection B C}
    (hf : reflectsEquations f) (hg : reflectsEquations g) :
    reflectsEquations (projComp f g) :=
  fun x y h => hf x y (hg (f.point x) (f.point y) h)

theorem literal_reflection_id (A : Submission) :
    Function.Injective (projId A).point :=
  Function.injective_id

theorem literal_reflection_comp {A B C : Submission}
    {f : Projection A B} {g : Projection B C}
    (hf : Function.Injective f.point) (hg : Function.Injective g.point) :
    Function.Injective (projComp f g).point :=
  hg.comp hf

end ProjectionComposition

end Mettapedia.GSLT.FamilyInterpretation
