module

public import Mettapedia.CategoryTheory.IndRealization
public import Mettapedia.GSLT.Termination.Covers
public import Mettapedia.GSLT.Compilation.Correctness.InterpretedPaths
public import Mettapedia.GSLT.Compilation.Correctness.FilteredNormalForms
public import Mettapedia.GSLT.Contexts.TransitionProfile
public import Mettapedia.GSLT.Contexts.ImageObservation

/-!
# Normal results of contextual computations under interpretation

A computation can return a normal result even when a sibling branch never
ends. We ask about a specified endpoint and keep the path to it. Under
growth the path is finitely supported. Finality of its endpoint is a
condition on all future observations from that endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational IndexedOperational.OperationalColimits
open IndexedOperational.NonemptyPaths (positive enabled)
open Relation (TransGen)

universe u v

/-- A particular possible normal result, including an already normal input. -/
def NormalResult (S : GSLT.{u}) (x y : S.Term) : Prop :=
  S.MultiStep x y ∧ S.IsNormalForm y

namespace NormalResult

variable {S : GSLT.{u}} {T : GSLT.{v}}

/-- The exact extra condition to carry every specified normal result
along a simulation. Reflection of enabledness suffices, even when
the other choices in the two systems differ. -/
theorem carries_iff (a : OperationalTranslation S T) :
    (∀ x y, NormalResult S x y → NormalResult T (a.mapTerm x) (a.mapTerm y)) ↔
      ∀ y, T.IsRedex (a.mapTerm y) → S.IsRedex y := by
  constructor
  · intro carry y step
    by_contra quiet
    exact (carry y y ⟨.refl _, quiet⟩).2 step
  · rintro back x y ⟨path, quiet⟩
    exact ⟨carryPath a path, fun step => quiet (back y step)⟩

private theorem prepend {x y z : S.Term} (p : TransGen S.Step x y)
    (rest : S.MultiStep y z) : S.MultiStep x z := by
  induction p with
  | single h => exact .step h rest
  | tail _ h ih => exact ih (.step h rest)

/-- Grouping one or more genuine steps preserves and reflects reachability. -/
theorem multiStep_grouped (x y : S.Term) :
    (positive S).MultiStep x y ↔ S.MultiStep x y := by
  constructor
  · intro h
    exact GSLT.MultiStep.rec (S := positive S)
      (motive := fun a b _ => S.MultiStep a b)
      (fun a => GSLT.MultiStep.refl (S := S) a) (fun one _ more => prepend one more) h
  · intro h
    exact GSLT.MultiStep.rec (S := S)
      (motive := fun a b _ => (positive S).MultiStep a b)
      (fun a => GSLT.MultiStep.refl (S := positive S) a)
      (fun one _ more => GSLT.MultiStep.step (S := positive S) (.single one) more) h

theorem grouped (x y : S.Term) :
    NormalResult (positive S) x y ↔ NormalResult S x y :=
  and_congr (multiStep_grouped x y) (not_congr (enabled S y))

theorem change_input {x x' y : S.Term} (p : NormalResult S x y) (eq : S.Equiv x x') :
    ∃ z, NormalResult S x' z ∧ S.Equiv z y := by
  obtain ⟨run, quiet⟩ := p
  cases run with
  | refl =>
    refine ⟨x', ⟨.refl _, ?_⟩, S.equations.iseqv.symm eq⟩
    rintro ⟨b,step⟩
    obtain ⟨c,fire,_⟩ := S.rewrites_resp_left (S.equations.iseqv.symm eq) step
    exact quiet ⟨c,fire⟩
  | step one rest =>
    obtain ⟨w,fire,same⟩ := S.rewrites_resp_left eq one
    exact ⟨_,⟨.step (S.rewrites_resp_right fire (S.equations.iseqv.symm same)) rest,quiet⟩,
      S.equations.iseqv.refl _⟩

end NormalResult

namespace ContextMap

variable {S T : ContextTheory.{u}} (a : ContextMap S T)

/-- A translated term may take several steps per source step. Apply the
same interpretation to the surrounding context, even when the image of
plugging agrees only modulo the target equations. -/
theorem normal_result_in_context
    (forward : a.atNonemptyReduction.PreservesTransitions)
    (back : ∀ {i} (x : S.Term i), (T.gslt (a.interface i)).IsRedex (a.term x) →
      (S.gslt i).IsRedex x)
    {i j} (label : S.Label i j) {x : S.Term i} {y : S.Term j}
    (h : NormalResult (S.gslt j) (S.apply label x) y) :
    ∃ z, NormalResult (T.gslt (a.interface j)) (T.apply (a.context label) (a.term x)) z ∧
      (T.equations _).r z (a.term y) := by
  have move : a.atNonemptyReduction.PreservesRewrites := a.atNonemptyReduction.preservesRewrites_of_transitions forward
  let f : OperationalTranslation (positive (S.gslt j)) (positive (T.gslt (a.interface j))) :=
    ⟨a.term, a.term_resp, fun step => move step⟩
  have active : ∀ b, (positive (T.gslt (a.interface j))).IsRedex (f.mapTerm b) →
      (positive (S.gslt j)).IsRedex b :=
    fun b red => (enabled _ _).mpr (back b ((enabled _ _).mp red))
  have mapped := (NormalResult.grouped _ _).mp
    ((NormalResult.carries_iff f).mpr active _ _ ((NormalResult.grouped _ _).mpr h))
  exact mapped.change_input (a.apply_equivariant label x)

end ContextMap

namespace Compilation.Correctness.AuthoredStages.PositivePaths

open Mettapedia.OSLF.MeTTaIL Syntax

variable (X : IndDiagram Object)

/-- Every result comes with an actual compiled history, and a compiled
history suffices when no move can be made from its endpoint in any
extension. An intermediate extension can have a different signature. -/
theorem normal_result_iff (i : X.I) (x : Pattern) (z : Term (steps X)) :
    NormalResult (theory (steps X)) (inject (steps X) i x) z ↔
    ∃ (j : X.I) (f : i ⟶ j) (y : Pattern),
      inject (steps X) j y = z ∧
      Nonempty ((X.F.obj j).stage.History (X.F.obj j).stage.result ((X.F.map f).val x) y) ∧
      ∀ (k : X.I) (g : j ⟶ k) (t : Pattern),
        ¬ Nonempty ((X.F.obj k).stage.Edge (X.F.obj k).stage.result ((X.F.map g).val y) t) := by
  have runs (j : X.I) (a b : Pattern) :
      ((steps X).obj j).theory.MultiStep a b ↔
        Nonempty ((X.F.obj j).stage.History (X.F.obj j).stage.result a b) := by
    exact (NormalResult.multiStep_grouped (S := (X.F.obj j).stage.source) a b).trans
      ((X.F.obj j).stage.trace_iff a b)
  constructor
  · rintro ⟨p, quiet⟩
    obtain ⟨j,f,y,localRun,rfl⟩ := (multiStep_from_stage_iff (steps X) x z).mp p
    refine ⟨j,f,y,rfl,(runs j _ _).mp localRun,?_⟩
    rintro k g t ⟨e⟩
    have fire := ((X.F.obj k).stage.fires_iff _ _).mp ⟨e.1,e.2.down⟩
    exact quiet ⟨_,(reduction_from_stage_iff (steps X) y _).mpr ⟨k,g,t,.single fire,rfl⟩⟩
  · rintro ⟨j,f,y,rfl,history,quiet⟩
    refine ⟨(multiStep_from_stage_iff (steps X) x _).mpr ⟨j,f,y,(runs j _ _).mpr history,rfl⟩,?_⟩
    rintro ⟨t,fire⟩
    obtain ⟨k,g,b,advance,_⟩ := (reduction_from_stage_iff (steps X) y t).mp fire
    obtain ⟨c,step⟩ := (enabled (X.F.obj k).stage.source _).mp ⟨b,advance⟩
    obtain ⟨ev,edge⟩ := ((X.F.obj k).stage.fires_iff _ _).mpr step
    exact quiet k g c ⟨⟨ev,⟨edge⟩⟩⟩

open Mettapedia.CategoryTheory.IndDiagram (Represents)
open ContextSubstitution (Assignment substitute)

noncomputable section

/-- At every representative of the ind-morphism, transporting an
instantiated input gives exactly the instance of the translated
open term. All slots travel by the same arrow. -/
theorem application {Y : IndDiagram Object} {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (leg : Represents f i j a) (σ : Assignment) (p : Pattern) :
    (transport emitted f).mapTerm
      (inject (X.F ⋙ emitted) i (substitute σ p)) =
    inject (Y.F ⋙ emitted) j (substitute (a.val ∘ σ) (a.val p)) := by
  erw [transport_inject emitted leg]
  exact congrArg (inject (Y.F ⋙ emitted) j) (a.property.substitution σ p)

/-- A positive path map can add branches. For each represented
language change, ask only for reflection of the availability of
some move at some later stage. No particular rule need be reflected. -/
def ReflectsEnabled {Y : IndDiagram Object} (f : X.value ⟶ Y.value) :=
  ∀ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents f i j a →
    ∀ (x : Pattern) (k : Y.I) (g : j ⟶ k),
      (Y.F.obj k).stage.source.IsRedex ((Y.F.map g).val (a.val x)) →
      ∃ (l : X.I) (h : i ⟶ l), (X.F.obj l).stage.source.IsRedex ((X.F.map h).val x)

private theorem enabled_iff (i : X.I) (x : Pattern) :
    (theory (steps X)).IsRedex (inject (steps X) i x) ↔
      ∃ (j : X.I) (f : i ⟶ j), (X.F.obj j).stage.source.IsRedex ((X.F.map f).val x) := by
  constructor
  · rintro ⟨z,fire⟩
    obtain ⟨j,f,b,p,_⟩ := (reduction_from_stage_iff (steps X) x z).mp fire
    exact ⟨j,f,(enabled (X.F.obj j).stage.source _).mp ⟨b,p⟩⟩
  · rintro ⟨j,f,y,p⟩
    exact ⟨_,(reduction_from_stage_iff (steps X) x _).mpr ⟨j,f,y,.single p,rfl⟩⟩

theorem carries_normal_results_iff {Y : IndDiagram Object} (f : X.value ⟶ Y.value) :
    (∀ x y, NormalResult (theory (steps X)) x y →
      NormalResult (theory (steps Y)) ((transport source f).mapTerm x)
        ((transport source f).mapTerm y)) ↔ ReflectsEnabled X f := by
  apply (NormalResult.carries_iff (transport source f)).trans
  constructor
  · intro reflect i j a leg x k g ready
    apply (enabled_iff X i x).mp
    apply reflect
    erw [transport_inject source leg]
    exact (enabled_iff Y j (a.val x)).mpr ⟨k,g,ready⟩
  · intro reflect p active
    obtain ⟨i,x,rfl⟩ := term_from_stage (steps X) p
    obtain ⟨j,a,leg⟩ := IndDiagram.exists_rep f i
    erw [transport_inject source leg] at active
    obtain ⟨k,g,ready⟩ := (enabled_iff Y j (a.val x)).mp active
    exact (enabled_iff X i x).mpr (reflect i j a leg x k g ready)

/-- Carry a possibly terminating computation at a supplied open
expression. No uniform bound on the computations or the stages is used. -/
theorem carry_application {Y : IndDiagram Object} {f : X.value ⟶ Y.value}
    (reflect : ReflectsEnabled X f) {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (leg : Represents f i j a)
    (σ : Assignment) (p : Pattern) {z : Term (steps X)}
    (result : NormalResult (theory (steps X)) (inject (steps X) i (substitute σ p)) z) :
    NormalResult (theory (steps Y))
      (inject (steps Y) j (substitute (a.val ∘ σ) (a.val p))) ((transport source f).mapTerm z) := by
  have sent := (carries_normal_results_iff X f).mpr reflect _ _ result
  erw [transport_inject source leg] at sent
  erw [← a.property.substitution]
  exact sent

/-- Reindexing a presentation cofinally cannot change which terms have
normal results. In particular existence of an answer makes no choice
between two competing normal forms. -/
theorem normalizes_iso {Y : IndDiagram Object} (e : X.value ≅ Y.value) (x : Term (steps X)) :
    (∃ y, NormalResult (theory (steps X)) x y) ↔
      ∃ z, NormalResult (theory (steps Y)) ((transport source e.hom).mapTerm x) z := by
  have send {U V : IndDiagram Object} (u : U.value ≅ V.value) {s t : Term (steps U)}
      (h : NormalResult (theory (steps U)) s t) :
      NormalResult (theory (steps V)) ((transport source u.hom).mapTerm s)
        ((transport source u.hom).mapTerm t) := by
    refine ⟨carryPath (transport source u.hom) h.1, ?_⟩
    rintro ⟨z,hit⟩
    obtain ⟨_,back,_⟩ := (iso_cover source u).liftStep hit
    exact h.2 ⟨_,back⟩
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_,send e h⟩
  · rintro ⟨z,h⟩
    have result := send e.symm h
    erw [inverse_term source e] at result
    exact ⟨_,result⟩

#print axioms normalizes_iso

end

#print axioms application
#print axioms carries_normal_results_iff
#print axioms carry_application

#print axioms normal_result_iff
#print axioms ContextMap.normal_result_in_context

/-! ## Termination of the compiled realization -/

open Termination (WeaklyNormalizing StronglyNormalizing Diverges TerminationExact)

noncomputable section

abbrev machine := theory (X.F ⋙ emitted)

def correspondence :=
  IndDiagram.realizeIso (realization source) (realization emitted) natural X

def translate : OperationalTranslation (theory (steps X)) (machine X) :=
  (correspondence X).hom

def readback : OperationalTranslation (machine X) (theory (steps X)) :=
  (correspondence X).inv

theorem translate_at (i : X.I) (x : Pattern) :
    (translate X).mapTerm (inject (steps X) i x) = inject (X.F ⋙ emitted) i x :=
  congrArg (fun r : source.obj (X.F.obj i) ⟶ (realization emitted X).cocone.pt => r.mapTerm x)
    (IndDiagram.ι_realize (realization source) (realization emitted) natural.hom X i)

theorem square {Y : IndDiagram Object} (f : X.value ⟶ Y.value) (x : Term (steps X)) :
    (translate Y).mapTerm ((transport source f).mapTerm x) =
      (transport emitted f).mapTerm ((translate X).mapTerm x) :=
  congrArg (fun r : OperationalTranslation (theory (steps X)) (machine Y) => r.mapTerm x)
    (IndDiagram.realize_natural (realization source) (realization emitted) natural.hom f)

theorem source_roundtrip (x : Term (steps X)) :
    (readback X).mapTerm ((translate X).mapTerm x) = x :=
  congrArg (fun r : OperationalTranslation (theory (steps X)) (theory (steps X)) => r.mapTerm x)
    (correspondence X).hom_inv_id

theorem machine_roundtrip (z : (machine X).Term) :
    (translate X).mapTerm ((readback X).mapTerm z) = z :=
  congrArg (fun r : OperationalTranslation (machine X) (machine X) => r.mapTerm z)
    (correspondence X).inv_hom_id

theorem cover : Ultrainfinite.StepCover (theory (steps X)) (machine X) (translate X).mapTerm where
  mapStep := (translate X).mapStep
  liftStep := by
    intro x z h
    have back := (readback X).mapStep h
    erw [source_roundtrip X x] at back
    exact ⟨_,back,machine_roundtrip X z⟩

/-- Weak and strong normalization agree at every input class of an
arbitrary filtered presentation. The inferences here are committed,
nonempty blocks of emitted firings. -/
theorem termination :
    TerminationExact (A := theory (steps X)) (B := machine X)
      (fun x z => (translate X).mapTerm x = z) where
  weak := by
    rintro x _ rfl
    exact Termination.weaklyNormalizing_iff_of_cover (cover X) x
  strong := by
    rintro x _ rfl
    exact Termination.stronglyNormalizing_iff_of_cover (cover X) x

theorem answer_iff (i : X.I) (x : Pattern) :
    WeaklyNormalizing (machine X) (inject (X.F ⋙ emitted) i x) ↔
      ∃ (j : X.I) (f : i ⟶ j) (y : Pattern),
        Nonempty ((X.F.obj j).stage.History (X.F.obj j).stage.result ((X.F.map f).val x) y) ∧
        ∀ (k : X.I) (g : j ⟶ k) (t : Pattern),
          ¬ Nonempty ((X.F.obj k).stage.Edge (X.F.obj k).stage.result ((X.F.map g).val y) t) := by
  refine ((termination X).weak (translate_at X i x)).symm.trans ?_
  constructor
  · rintro ⟨z,res⟩
    obtain ⟨j,f,y,_,path,quiet⟩ := (normal_result_iff X i x z).mp res
    exact ⟨j,f,y,path,quiet⟩
  · rintro ⟨j,f,y,path,quiet⟩
    exact ⟨_,(normal_result_iff X i x _).mpr ⟨j,f,y,rfl,path,quiet⟩⟩

/-- The witness may change stages at every committed step. -/
theorem divergence_iff (i : X.I) (x : Pattern) :
    Diverges (machine X) (inject (X.F ⋙ emitted) i x) ↔
      ∃ p : Execution (steps X) (fun j => records (X.F.obj j).stage), p.state 0 = ⟨i,x⟩ := by
  refine ((termination X).diverges_iff (translate_at X i x)).symm.trans ?_
  constructor
  · rintro ⟨run,start,moves⟩
    obtain ⟨p,h,_⟩ := (infinite X i x run).mp ⟨start.symm,moves⟩
    exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    let run := fun k => project (steps X) (p.state k)
    obtain ⟨start,steps⟩ := (infinite X i x run).mpr ⟨p,h,fun _ => rfl⟩
    exact ⟨run,start.symm,steps⟩

theorem strong_iff (i : X.I) (x : Pattern) :
    StronglyNormalizing (machine X) (inject (X.F ⋙ emitted) i x) ↔
      ¬ ∃ p : Execution (steps X) (fun j => records (X.F.obj j).stage), p.state 0 = ⟨i,x⟩ := by
  exact (Termination.stronglyNormalizing_iff_not_diverges _).trans
    (not_congr (divergence_iff X i x))

/-- For may-termination alone, an image of a terminal state can still
move, provided that it can finish. Fixing the output instead requires
the stronger enabledness condition in `carries_normal_results_iff`. -/
theorem carries_may_iff {Y : IndDiagram Object} (f : X.value ⟶ Y.value) :
    (∀ x, WeaklyNormalizing (theory (steps X)) x →
      WeaklyNormalizing (machine Y) ((transport emitted f).mapTerm ((translate X).mapTerm x))) ↔
    ∀ i j (a : X.F.obj i ⟶ Y.F.obj j), IndDiagram.Represents f i j a →
      ∀ x : Pattern, (theory (steps X)).IsNormalForm (inject (steps X) i x) →
        WeaklyNormalizing (machine Y) (inject (Y.F ⋙ emitted) j (a.val x)) := by
  constructor
  · intro preserved i j a rep x quiet
    have yes := preserved _ (Termination.weaklyNormalizing_of_isNormalForm quiet)
    erw [← square,transport_inject source rep,translate_at] at yes
    exact yes
  · rintro final x ⟨y,path,quiet⟩
    erw [← square X f x]
    apply ((termination Y).weak rfl).mp
    apply Termination.weaklyNormalizing_of_multiStep (carryPath (transport source f) path)
    obtain ⟨i,p,rfl⟩ := term_from_stage (steps X) y
    obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
    erw [transport_inject source rep]
    exact ((termination Y).weak (translate_at Y j (a.val p))).mpr (final i j a rep p quiet)

#print axioms square
#print axioms termination
#print axioms answer_iff
#print axioms strong_iff
#print axioms divergence_iff
#print axioms carries_may_iff

end

end Compilation.Correctness.AuthoredStages.PositivePaths
namespace NormalResult.Examples

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-- Two distinct final answers coexist with a divergent branch. -/
inductive Move : ℕ → ℕ → Prop where
  | stay : Move 0 0
  | first : Move 0 1
  | other : Move 0 2

def fork := equalityGSLT ℕ Move

theorem two_answers_and_a_loop :
    NormalResult fork (0 : ℕ) (1 : ℕ) ∧ NormalResult fork (0 : ℕ) (2 : ℕ) ∧
      ∃ run : ℕ → fork.Term, run 0 = (0 : ℕ) ∧ ∀ k, fork.Step (run k) (run (k+1)) := by
  refine ⟨⟨.step Move.first (.refl _), ?_⟩, ⟨.step Move.other (.refl _), ?_⟩, fun _ => (0 : ℕ),
    rfl, fun _ => Move.stay⟩
  · rintro ⟨t,h⟩
    cases (show Move 1 t from h)
  · rintro ⟨t,h⟩
    cases (show Move 2 t from h)

/-- Even the existence of a normal result can fail to travel. Adding
a loop at each answer leaves no normal form reachable from the input. -/
def more := equalityGSLT ℕ (fun x y => Move x y ∨ x = y)

def extension : OperationalTranslation fork more where
  mapTerm x := x
  mapEquiv h := h
  mapStep h := Or.inl h

theorem lost :
    (∃ y, NormalResult fork (0 : ℕ) y) ∧ ¬ ∃ y, NormalResult more (extension.mapTerm (0 : ℕ)) y := by
  refine ⟨⟨_,two_answers_and_a_loop.1⟩,?_⟩
  rintro ⟨y,_,quiet⟩
  exact quiet ⟨y,Or.inr rfl⟩

/-- The receiving language adds one final simplification. Every input
still has a normal result, although the old result at zero has changed. -/
def finishing := equalityGSLT ℕ (fun x y => x = 0 ∧ y = 1)

def quiet := equalityGSLT ℕ (fun _ _ => False)

def simplify : OperationalTranslation quiet finishing where
  mapTerm x := x
  mapEquiv h := h
  mapStep h := False.elim h

theorem may_without_preserving_results :
    (∀ x, Termination.WeaklyNormalizing quiet x →
      Termination.WeaklyNormalizing finishing (simplify.mapTerm x)) ∧
    ¬ (∀ x y, NormalResult quiet x y →
      NormalResult finishing (simplify.mapTerm x) (simplify.mapTerm y)) := by
  constructor
  · intro x _
    by_cases zero : x = (0 : ℕ)
    · subst x
      exact ⟨(1 : ℕ),.step ⟨rfl,rfl⟩ (.refl _),fun ⟨_,h⟩ => Nat.one_ne_zero h.1⟩
    · exact ⟨_,.refl _,fun ⟨_,h⟩ => zero h.1⟩
  · exact fun carry => (carry (0 : ℕ) _ ⟨.refl _, fun ⟨_,h⟩ => h⟩).2 ⟨(1 : ℕ),rfl,rfl⟩

#print axioms may_without_preserving_results

#print axioms two_answers_and_a_loop
#print axioms lost

end NormalResult.Examples

end Mettapedia.GSLT
