module

public import Mettapedia.GSLT.Compilation.Correctness.AbsentPremisesInFamilies
public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationMaps
public import Mettapedia.GSLT.Core.OperationalColimitPoints

/-!
# Steps, paths and behaviour of a definition with `not`

In a definition with judgments `not J(a)` it is settled once and for all what holds, if no name leads back to itself
through `not` (`Program.existsUnique_meaning`). The claims that hold give the points, the equations and the steps
(`Program.dynamics`). A run of the compiled program proves a claim from finitely many judgments `not J(a)` that hold.

* **The runs give the same graph** (`Program.run_graph`). So a step, a run, a conversion, a modal formula and the
  behaviour of a point are the same in the definition and in the compiled program (`Program.observed_with_not`). Without
  `not` this is `Program.presentations` (`Program.meaning_nil`).
* **In a family** the arrows carry the claims that hold (`Negations.Family.kept`), so they carry equations and steps
  (`ObservationAction.graphs`). Finitely many observations hold in the family exactly when they hold together at one
  later stage, in the graph of its runs (`ObservationAction.common_stage_with_not`). `Core.OperationalColimitPoints`
  says what has to hold at the later stages for a negative or a universal question.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open Mettapedia.GSLT.TheoryWithNot (Negations)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndexedOperational
open IndexedOperational.OperationalColimits (Test inject)
open DependentJudgments

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}

namespace Program

variable (P : Program) (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

/-- What a run of the compiled program proves from finitely many of these claims. -/
def provedFrom (assumed : P.Claim → Prop) (q : P.Claim) : Prop :=
  ∃ known : List P.Claim, (∀ y ∈ known, assumed y) ∧ RuleExecution.proves P.system X a prior known q

/-- The runs prove what holds. -/
theorem runs_prove (M : Negations P.system) {holds : Set P.Claim} (meaning : M.theory.Meaning holds) :
    P.provedFrom X a prior (M.lacking holds) = (· ∈ holds) :=
  funext fun q => propext (M.holds_iff_run X a prior meaning q).symm

/-- **The definition and the compiled program have the same steps and equations**, also with `not`. -/
theorem run_graph (M : Negations P.system) {holds : Set P.Claim} (meaning : M.theory.Meaning holds) :
    P.dynamics (P.provedFrom X a prior (M.lacking holds)) = P.dynamics (· ∈ holds) :=
  congrArg P.dynamics (P.runs_prove X a prior M meaning)

/-- **The same observations can be made** in the definition and in the runs of the program. -/
theorem observed_with_not (M : Negations P.system) {holds : Set P.Claim} (meaning : M.theory.Meaning holds)
    (test : Test) (x y : P.State) :
    test.holds (P.dynamics (· ∈ holds)) x y ↔
      test.holds (P.dynamics (P.provedFrom X a prior (M.lacking holds))) x y := by
  rw [P.runs_prove X a prior M meaning]

/-- A definition that denies nothing means what it derives. -/
theorem meaning_nil : (P.negations []).theory.Meaning {q | P.closed q} := by
  have none (y : P.Claim) : ¬ (P.negations []).lacking {q | P.closed q} y := by
    rintro ⟨⟨d, no, _⟩, _⟩
    exact List.not_mem_nil no
  exact (P.negations []).meaning_iff.mpr fun q => (P.closed_iff q).trans
    ⟨(InferenceTheory.Translation.id P.system).derives fun _ no => no.elim,
      (InferenceTheory.Translation.id P.system).derives fun y lacks => (none y lacks).elim⟩

end Program

namespace ObservationAction

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : PresentedRoutes.Presentation J} {s : Actions P}
  (d : ObservationAction s) (free : P.Free) (exactly : d.single free) (certs : P.Supported)
  (N : Negations.Family ((P.diagram free certs (s.diagram free) (s.respects free)).F ⋙ systems))

/-- The claims that hold at a stage. -/
abbrev holdsAt (i : J) : Set (s.input i).Claim := N.holds (P.project.obj i)

theorem carried_claim {i j : J} (u : i ⟶ j) {q : (s.input i).Claim} (there : q ∈ holdsAt free certs N i) :
    s.act u q ∈ holdsAt free certs N j :=
  N.kept (P.project.map u) there

/-- **The stages with the steps and equations that hold there.** -/
def graphs : J ⥤ OperationalTheory where
  obj i := ⟨(s.input i).program.dynamics (· ∈ holdsAt free certs N i)⟩
  map {i j} u := generatedMap (d.point u)
    (by
      rintro x y ⟨q, seen, there⟩
      exact ⟨_, ((s.input j).program.view_equation ..).mpr ((d.project free u).law q x y
        (((s.input i).program.view_equation ..).mp seen)), carried_claim free certs N u there⟩)
    (by
      rintro x y ⟨q, seen, there⟩
      exact ⟨_, ((s.input j).program.view_step ..).mpr (d.one free exactly u q x y
        (((s.input i).program.view_step ..).mp seen)), carried_claim free certs N u there⟩)
  map_id i := OperationalTranslation.ext (funext (d.unit i))
  map_comp u v := OperationalTranslation.ext (funext (d.join u v))

theorem respects_graphs : P.Respects (d.graphs free exactly certs N) :=
  fun _ _ u v h => OperationalTranslation.ext (funext (d.agree u v h))

/-- The family with the steps and equations that hold in it. -/
noncomputable abbrev family :=
  (P.diagram free certs (d.graphs free exactly certs N) (d.respects_graphs free exactly certs N)).F

variable (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) {V E : Type*} [Finite V] [Finite E] {S : Finset J}
  {links : List Nat} (inside : P.Inside S links) (origin : V → J) (mem : ∀ v, origin v ∈ S)
  (x : ∀ v, (s.input (origin v)).program.State) (src dst : E → V)

include inside in
/-- **Finitely many observations hold in the family exactly when they hold together at one later stage**, in the graph
that the runs of its program give from finitely many judgments `not J(a)` that hold there. -/
theorem common_stage_with_not (ask : E → Test) :
    (∀ e, (ask e).holds (OperationalColimits.theory (d.family free exactly certs N))
      (inject (d.family free exactly certs N) (P.project.obj (origin (src e))) (x (src e)))
      (inject (d.family free exactly certs N) (P.project.obj (origin (dst e))) (x (dst e)))) ↔
    ∃ k word legs, P.Certified S links k word legs ∧ (s.input k).Witnessed ∧ ∀ e,
      (ask e).holds ((s.input k).program.dynamics
          ((s.input k).program.provedFrom X a prior (N.lacking (P.project.obj k))))
        (d.point (legs _ (mem (src e))) (x (src e))) (d.point (legs _ (mem (dst e))) (x (dst e))) := by
  refine (P.network free certs (d.family free exactly certs N) inside origin mem x src dst ask).trans ?_
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => ?_
  rw [and_iff_right (s.input k).witnessed]
  exact forall_congr' fun e => (s.input k).program.observed_with_not X a prior (N.negations (P.project.obj k))
    (N.meaning (P.project.obj k)) (ask e) _ _

end ObservationAction

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
