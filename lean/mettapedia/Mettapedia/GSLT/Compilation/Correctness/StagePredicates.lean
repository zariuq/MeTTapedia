module

public import Mettapedia.GSLT.Compilation.Correctness.FairExecution
meta import Mettapedia.GSLT.Compilation.Correctness.FairExecution

/-!
# When observations on representatives define an OSLF predicate

A local test may distinguish presentations. Exactly two kinds of
agreement make it a predicate of an object in a growing language.
The test must agree across the compiled equation generators in context
and across the arrows of the diagram. Agreement on whole paths of
equations and on all representatives then follows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.StagePredicates

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Control.FilteredEvaluationSearch (Probe Cofinal)
open OpenTypingSearch (Test)

variable {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J) (P : J → Pattern → Prop)

structure Coherent : Prop where
  arrow : ∀ {i j : J} (f : i ⟶ j) (x : Pattern), P i x ↔ P j ((D.arrow f).mapTerm x)
  law : ∀ i n x y, ConditionalExecution.edge (ConditionalExecution.layer (D.stage i).compile n)
    (D.stage i).compile x y → (P i x ↔ P i y)

def descend (h : Coherent D P) : D.Object → Prop :=
  Quot.lift (fun t : StageTerm D.system => P t.1 t.2) (by
    rintro _ _ ⟨f,x⟩
    exact propext (h.arrow f x))

theorem local_invariant (h : Coherent D P) (i : J) :
    EquationInvariant (D.stage i).source (P i) := by
  intro x y eq
  obtain ⟨n, hit⟩ := (ConditionalExecution.conversion_iff (D.stage i).provider (D.stage i).language
    .schematic x y).mpr eq
  cases n with
  | zero => change x = y at hit; rw [hit]
  | succ n =>
    change Relation.EqvGen (ConditionalExecution.edge
      (ConditionalExecution.layer (D.stage i).compile n) (D.stage i).compile) x y at hit
    clear eq
    induction hit with
    | rel _ _ g => exact h.law i n _ _ g
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij

def predicate (h : Coherent D P) : EquationPredicate (theory D.system) where
  val := descend D P h
  property := by
    intro x y eq
    change Equivalent D.system x y at eq
    induction eq with
    | rel _ _ gen =>
      cases gen with
      | stage i edge => exact local_invariant D P h i edge
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right

theorem descends_iff :
    (∃! φ : EquationPredicate (theory D.system), ∀ i x, φ.val (D.atStage i x) ↔ P i x) ↔
      Coherent D P := by
  constructor
  · rintro ⟨φ,atStage,_⟩
    constructor
    · intro i j f x
      have eq : D.atStage i x = D.atStage j ((D.arrow f).mapTerm x) := inject_along D.system f x
      rw [← atStage,← atStage,eq]
    · intro i n x y step
      have eq := (ConditionalExecution.conversion_iff (D.stage i).provider (D.stage i).language
        .schematic x y).mp ⟨n + 1, Relation.EqvGen.rel _ _ step⟩
      exact (atStage i x).symm.trans ((φ.property ((inclusion D.system i).mapEquiv eq)).trans (atStage i y))
  · intro h
    refine ⟨predicate D P h,fun _ _ => Iff.rfl,?_⟩
    intro φ agree
    apply Subtype.ext
    funext x
    obtain ⟨i,t,rfl⟩ := term_from_stage D.system x
    exact propext (agree i t)

/-- With a positive test on each local representative, the reachable
property is itself positively testable. -/
def reach [IsFilteredOrEmpty J] {i : J} {probes : Nat → Option (Probe i i)}
    (h : Coherent D P) (hints : J → List Pattern) (covers : Cofinal probes)
    (test : ∀ k x, Test (P k x)) (x : Pattern) :
    Test ((semanticReach (theory D.system) (predicate D P h)).val (D.atStage i x)) :=
  FairExecution.observe D hints covers (predicate D P h) test x

#print axioms descends_iff
#print axioms reach

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open Control.ListedStageRoutes (sequenceProbes_cofinal)
open FilteredExecution.Examples (growing)

/-- A spelling test separates the two sides of Alias. -/
theorem spelling_fails : ¬ Coherent growing (fun _ x => x = atom "A") := by
  intro h
  have stable := local_invariant _ _ h 1
  have same := FilteredExecution.Examples.alias_equivalent
  have impossible : atom "B" = atom "A" := (stable same).mp rfl
  exact (by decide +kernel : atom "B" ≠ atom "A") impossible

/-- Different stage numbers can name the very same object. -/
theorem index_fails : ¬ Coherent growing (fun i _ => i = 0) := by
  intro h
  have impossible : 1 = (0 : Nat) := (h.arrow (homOfLE (Nat.zero_le 1)) (atom "A")).mp rfl
  cases impossible

def stepOnly : FilteredExecution.Stage :=
  ⟨LanguageDef.Source.ofRows "Step" [] [] [] [CallConversion.Examples.first],Engine.RelationEnv.empty,.presentation⟩

def copies : FilteredExecution.Diagram ℕ where
  stage _ := stepOnly
  arrow _ := {mapTerm := id, mapEquiv := fun h => h, mapStep := fun h => GSLT.closure_step_of_step h}
  identity _ _ := rfl
  compose _ _ _ := rfl

theorem atTerm (target : Pattern) : Coherent copies (fun _ x => x = target) where
  arrow _ _ := Iff.rfl
  law i n x y h := by
    have same := (ConditionalExecution.conversion_iff stepOnly.provider stepOnly.language .schematic x y).mp
      ⟨n + 1, Relation.EqvGen.rel _ _ h⟩
    change (ReferenceStep.equivalentSetoid stepOnly.provider stepOnly.language).r x y at same
    rw [ReferenceStep.equivalentSetoid_structural stepOnly.provider stepOnly.language rfl] at same
    have equal : x = y := (ReferenceStep.equivalent_iff_eq_of_isEquationFree
      (relEnv := stepOnly.provider) (language := stepOnly.language) rfl).mp same
    rw [equal]

def find (x y : Pattern) :=
  reach copies (fun _ t => t = y) (atTerm y) (fun _ => []) (sequenceProbes_cofinal 0 0)
    (fun _ t => Test.exactTest (t = y)) x

#guard (find (atom "B") (atom "C")).run 1
#guard !(find (atom "C") (atom "B")).run 1

end Examples

#print axioms Examples.spelling_fails
#print axioms Examples.index_fails
#print axioms Examples.find

end Mettapedia.GSLT.Compilation.Correctness.StagePredicates
