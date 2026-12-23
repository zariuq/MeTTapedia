module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CheckedInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyCoverage

/-!
# Recognizing maps that preserve and lift individual steps

An open rule interpretation suffices to send a single action to a
single action. A checked inverse also gives lifts and reflection.
We compare both composites with the identity at every declared
operation and judgment. Thus this sufficient test works for genuine
changes of notation, including permutations of arguments. A proper
extension can have coverage by other means.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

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

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Receiving (Plan Hop action atRank atRank_iff openAt OpenInterpretation maps_open)
open Receiving.Installation (identityAt Agreement)

namespace Reversible

variable {A B : Program} {a : ActionOf A B} {b : ActionOf B A} {h : Hop} {k : Nat}

def inverse (a : ActionOf A B) (b : ActionOf B A) : Bool :=
  OpenAction.agree A.root.entry (a.val.thenMap b.val) (OpenAction.identity A.root.judgments)

theorem undo (yes : inverse a b) (x : A.State) : b.state (a.state x) = x := by
  let q := reflClaim A x
  have back : b.claim (a.claim q) = q := by
    apply Subtype.ext
    change b.val.sequent (a.val.sequent _) = _
    rw [← OpenAction.composite_sequent]
    exact (OpenAction.Agreement.sequent yes q.property).trans (OpenAction.identity_sequent _)
  have change := Positive.maps_equation b _ _ _ (Positive.maps_equation a q _ _ (reflClaim_observe A x))
  rw [back,reflClaim_observe] at change
  exact Subtype.ext (PathPremises.Shape.equation.inj change.symm).1

theorem agreement (one : OpenInterpretation a) (two : OpenInterpretation b)
    (left : inverse a b) (right : inverse b a) : Agreement a := by
  have first := Positive.atScale (one.images (.one B))
  have second := Positive.atScale (two.images (.one A))
  refine ⟨one,fun y => ⟨_,undo right y⟩,fun x y => ⟨fun h => first.step h,?_⟩,
    fun x y => ⟨fun h => first.conversion h,?_⟩⟩
  · intro step
    have old : A.sourceGraph.Step (b.state (a.state x)) (b.state (a.state y)) :=
      second.step step
    erw [undo left x,undo left y] at old
    exact old
  · intro eq
    have old : A.sourceGraph.Equiv (b.state (a.state x)) (b.state (a.state y)) :=
      second.conversion eq
    erw [undo left x,undo left y] at old
    exact old

/-- An author may supply an inverse without adjoining a reverse arrow
to the indexing category. It too must pass the open derivation test. -/
def check (back : Hop → List Hop) (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  identityAt a h || openAt a h k && (back h).any fun g =>
    (atRank g B A k).any fun b => openAt b g k && inverse a b && inverse b a

variable {back : Hop → List Hop}

theorem accepts (a : ActionOf A A) (unit : a.val = OpenAction.identity A.root.judgments)
    (empty : h.actions = []) (back : Hop → List Hop) (k : Nat) :
    check back a h k :=
  Bool.or_eq_true_iff.mpr (.inl (Receiving.Installation.accepts a unit empty))

theorem sound (read : action h A B = some a.val) (yes : check back a h k) : Agreement a := by
  rcases Bool.or_eq_true_iff.mp yes with same | supplied
  · exact Receiving.Installation.agreement read same
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp supplied
  obtain ⟨g,_,found⟩ := List.any_eq_true.mp rest
  obtain ⟨b,typed,ok⟩ := (Option.any_eq_true ..).mp found
  obtain ⟨⟨second,left⟩,right⟩ := (by
    simp only [Bool.and_eq_true] at ok
    exact ok)
  exact agreement (maps_open read first) (maps_open (atRank_iff.mp typed).1 second) left right

theorem cover (read : action h A B = some a.val) (yes : check back a h k) :
    PositiveImages a (.one B) ∧
    ∀ x y, B.sourceGraph.Step (a.state x) y →
      ∃ z, A.sourceGraph.Step x z ∧ B.sourceGraph.Equiv (a.state z) y :=
  ⟨(sound read yes).maps.images _,(sound read yes).lifts⟩

end Reversible

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan) {k : Nat}

/-- A test on the declared list applies to the free generators, including
the ones never used in a particular question. -/
theorem on_generators {test : Test} (yes : D.allLinks test k)
    (law : ∀ {A B : Program}, ActionOf A B → Prop)
    (checked : ∀ {A B : Program} {a : ActionOf A B} {h},
      action h A B = some a.val → test a h k → law a)
    {i j : plan.square.shape.graph.Index} (u : i ⟶ j)
    (hu : listed plan.square.shape.index.arrows u) : law (D.path u) := by
  refine D.at_listed law (fun {i j} e => ?_) u hu
  obtain ⟨h,listed,tests⟩ := D.at_arrow yes e
  obtain ⟨_,known,_,parsed⟩ := D.atLink_source e
  cases Option.some.inj (known.symm.trans listed)
  exact checked (atRank_iff.mp parsed).1 tests

theorem carries_steps (commute : D.commutes) (images : D.PathsAllowed)
    (yes : D.allLinks openAt k) : (D.positiveFamily commute images).Carries Reading.one := by
  apply Positive.Family.carries_steps
  intro i j u hu
  exact D.on_generators yes (fun {_ B} a => PositiveImages a (.one B)) Receiving.maps_step u hu

theorem coverage (commute : D.commutes) (images : D.PathsAllowed)
    (back : Hop → List Hop) (yes : D.allLinks (Reversible.check back) k) :
    let F := D.positiveFamily commute images
    let free := plan.square.shape.graph.free
    let support := plan.square.supported D.source.cone
    ∃ keeps : F.Carries Reading.one, ∀ i,
      (F.into free keeps support i).CoversClasses ∧
      Positive.Direction.past.Lifts (F.into free keeps support i) ∧
      Positive.Reflects (F.into free keeps support i) := by
  intro F free support
  have checked {i j} (u : i ⟶ j) (hu : listed plan.square.shape.index.arrows u) :
      Agreement (F.action u) :=
    D.on_generators yes (fun a => Agreement a) Reversible.sound u hu
  have keeps : F.Carries Reading.one :=
    F.carries_steps fun u hu => (checked u hu).maps.images _
  refine ⟨keeps,fun i => ⟨?_,?_,?_⟩⟩
  · apply F.lifts free keeps support .future _ i
    exact fun u hu => (checked u hu).lifts
  · apply F.lifts free keeps support .past _ i
    intro j k u hu x y edge
    obtain ⟨z,rfl⟩ := (checked u hu).onto y
    exact ⟨z,((checked u hu).steps z x).mpr edge,
      (F.input k).program.sourceGraph.equations.iseqv.refl _⟩
  · apply F.reflects free keeps support _ i
    exact fun u hu x y => ((checked u hu).equations x y).mpr

end TypedDiagram

#print axioms Reversible.cover
#print axioms Reversible.accepts
#print axioms TypedDiagram.carries_steps
#print axioms TypedDiagram.coverage

end Mettapedia.GSLT.FamilyInterpretation
