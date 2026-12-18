module

public import Mettapedia.CategoryTheory.CoconeInDiagram
public import Mettapedia.GSLT.Compilation.Correctness.IndCompilation
public import Mettapedia.GSLT.Compilation.Correctness.IndExecution

/-!
# Execution at the vertex of a commuting cocone

If a diagram has routes to a common stage and their interpretations commute
with all generators, positive and negative observations can be reduced to the
images there. This uses a retraction of the colimit, so it remains valid
when the chosen stage has nontrivial endomorphisms.

For an unbounded diagram a cone supplied on just a finite fragment yields
a positive test. A local negative answer does not then settle the question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConeExecution

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram CoconeInDiagram)
open IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.OSLF.MeTTaIL Syntax

universe u

variable {J : Type u} [SmallCategory J]

/-- Every ambient step can be sent to the chosen object. The converse
uses the injection of that object into the colimit. -/
theorem step {D : J ⥤ OperationalTheory.{u}} (p : CoconeInDiagram D)
    {i j : J} (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) :
    Reduction D (inject D i x) (inject D j y) ↔
      (D.obj p.tip).theory.Step
        ((D.map (p.route i)).mapTerm x) ((D.map (p.route j)).mapTerm y) := by
  constructor
  · intro edge
    exact (descend p.cocone).mapStep edge
  · intro edge
    rw [inject_along D (p.route i), inject_along D (p.route j)]
    exact (inclusion D p.tip).mapStep edge

/-- An ambient derivation of a closed judgment is equivalent to a
local proof at the vertex. -/
theorem holds {D : J ⥤ InferenceTheory.{u}} (p : CoconeInDiagram D)
    {i : J} (x : (D.obj i).Judgment) :
    (InferenceTheory.ambient D).Holds (InferenceTheory.inject D i x) ↔
      (D.obj p.tip).Holds ((D.map (p.route i)).map x) := by
  constructor
  · intro h
    have eq : (InferenceTheory.descend p.cocone).map (InferenceTheory.inject D i x) =
        (D.map (p.route i)).map x :=
      congrArg (fun f : D.obj i ⟶ D.obj p.tip => f.map x)
        ((InferenceTheory.isColimit D).fac p.cocone i)
    exact eq ▸ (InferenceTheory.descend p.cocone).holds h
  · intro h
    rw [← InferenceTheory.along D (p.route i) x]
    exact (InferenceTheory.inclusion D p.tip).holds h

theorem judgment (D : IndDiagram IndCompilation.Stage) (p : CoconeInDiagram D.F)
    (i : D.I) (x : IndCompilation.Address D i) :
    IndCompilation.Answer D i x ↔
      IndCompilation.Runs (D.F.obj p.tip) ((D.F.map (p.route i)).map x) :=
  (holds (p.map IndCompilation.compile) (i := i) x).trans
    (IndCompilation.holds_iff_calls _ _ _)

section Paths

variable {K : Type} [SmallCategory K] [IsFiltered K]
    (D : FilteredExecution.Diagram K) (select : K → Nat → Bool)

/-- Once all the squares commute, one route per endpoint suffices. -/
theorem path (p : CoconeInDiagram D.stages) (i j : K) (x y : Pattern) :
    Reduction (IndExecution.programs D select).F
      (IndExecution.runAt D select i x) (IndExecution.runAt D select j y) ↔
    (D.stage p.tip).Run (select p.tip) ((D.arrow (p.route i)).mapTerm x)
      ((D.arrow (p.route j)).mapTerm y) := by
  rw [IndExecution.at_iff, ← path_reduction_iff_multiStep D.stages]
  exact (step (p.map PathTheory.closure) (i := i) (j := j) x y).trans
    ((D.stage p.tip).run_iff (select p.tip) _ _).symm

/-- For a partial list of generators there is still a positive result,
using just the two routes actually checked. -/
theorem positive {i j k : K} (a : i ⟶ k) (b : j ⟶ k) {x y : Pattern}
    (h : (D.stage k).Run (select k) ((D.arrow a).mapTerm x) ((D.arrow b).mapTerm y)) :
    Reduction (IndExecution.programs D select).F
      (IndExecution.runAt D select i x) (IndExecution.runAt D select j y) :=
  (IndExecution.probes_iff D select i j x y).mpr ⟨k, a, b, h⟩

end Paths

section RouteWords

open Control.ListedStageRoutes (StageArrow listed generated_reads readRoute)
open Mettapedia.GSLT.Scope.DisparitySearch
  (diagonal exists_diagonal_eq listOfRank exists_listOfRank_eq)

/-- One word of generator indices per stage. The last stage uses the
remaining rank directly. -/
def words : (n : Nat) → Nat → Fin n → List Nat
  | 0, _ => Fin.elim0
  | 1, k => fun _ => listOfRank k
  | n + 2, k => Fin.cases (listOfRank (diagonal k).1) (words (n + 1) (diagonal k).2)

theorem words_surjective : ∀ n, Function.Surjective (words n)
  | 0 => fun _ => ⟨0, funext fun i => Fin.elim0 i⟩
  | 1 => by
    intro w
    obtain ⟨k, h⟩ := exists_listOfRank_eq (w 0)
    refine ⟨k, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact h
  | n + 2 => by
    intro w
    obtain ⟨i, hi⟩ := exists_listOfRank_eq (w 0)
    obtain ⟨j, hj⟩ := words_surjective (n + 1) (fun a => w a.succ)
    obtain ⟨k, hk⟩ := exists_diagonal_eq i j
    refine ⟨k, funext ?_⟩
    intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [words, hk, hi]
    · simp [words, hk, hj]

variable [DecidableEq J] {arrows : Nat → Option (StageArrow J)}

/-- Any finite number of legs to a common object is found by enumerating
vectors of words in the generators. -/
theorem listed_routes
    (gen : ∀ {i j : J} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    {n : Nat} (objects : Fin n → J) {tip : J} (route : ∀ i, objects i ⟶ tip) :
    ∃ k, ∀ i, readRoute arrows (objects i) (words n k i) = some ⟨tip, route i⟩ := by
  choose w hw using fun i => generated_reads (gen (route i))
  obtain ⟨k, hk⟩ := words_surjective n w
  exact ⟨k, hk.symm ▸ hw⟩

/-- In a finite presentation the enumeration reaches a commuting
certificate exactly when the quotient by arrow action is filtered.
Testing the action itself is a separate question. -/
theorem cone_iff {C : Type*} [Category* C] [Fintype J] (D : J ⥤ C)
    (edges : List (Σ i j : J, i ⟶ j))
    (generates : ∀ {i j : J} (f : i ⟶ j),
      (CoconeInDiagram.generatedBy edges).multiplicativeClosure f)
    (listedAll : ∀ {i j : J} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    {n : Nat} (objects : Fin n ≃ J) :
    IsFiltered (_root_.CategoryTheory.Quotient D.homRel) ↔
      ∃ (p : CoconeInDiagram D) (k : Nat), ∀ i,
        readRoute arrows (objects i) (words n k i) = some ⟨p.tip, p.route (objects i)⟩ := by
  rw [CoconeInDiagram.finite_generators_iff edges generates]
  exact ⟨fun ⟨p⟩ => ⟨p, listed_routes listedAll objects (fun i => p.route (objects i))⟩,
    fun ⟨p, _⟩ => ⟨p⟩⟩

/-- On any finite fragment of an ind-morphism, even between infinite
diagrams, further target words make all required squares commute at
one stage. The given representatives are retained. -/
theorem common_image {C : Type*} [Category.{u} C] {X Y : IndDiagram C}
    [DecidableEq Y.I] {listing : Nat → Option (StageArrow Y.I)}
    (gen : ∀ {i j : Y.I} (f : i ⟶ j), (listed listing).multiplicativeClosure f)
    {m n : Nat} (s : Fin m → X.I) (t : Fin n → Y.I)
    (edges : List (Σ i j : Fin m, s i ⟶ s j)) (links : List (Σ i j : Fin n, t i ⟶ t j))
    (target : Fin m → Fin n) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))
    {f : X.value ⟶ Y.value} (rep : ∀ i, IndDiagram.Represents f (s i) (t (target i)) (a i)) :
    ∃ (tip : Y.I) (u : ∀ j, t j ⟶ tip) (k : Nat),
      (∀ j, readRoute listing (t j) (words n k j) = some ⟨tip, u j⟩) ∧
      (∀ e ∈ links, e.2.2 ≫ u e.2.1 = u e.1) ∧
      ∀ e ∈ edges, X.F.map e.2.2 ≫ a e.2.1 ≫ Y.F.map (u (target e.2.1)) =
        a e.1 ≫ Y.F.map (u (target e.1)) := by
  obtain ⟨tip, u, compatible, commutes⟩ := IndDiagram.common_stage s t edges links target a rep
  obtain ⟨k, hk⟩ := listed_routes gen t u
  exact ⟨tip, u, k, hk, compatible, commutes⟩

end RouteWords

end Mettapedia.GSLT.Compilation.Correctness.ConeExecution
