module

public import Mettapedia.GSLT.Core.OperationalComparison
public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Compilation.Correctness.FairExecution
meta import Mettapedia.GSLT.Compilation.Correctness.FairExecution

/-!
# The scoped compiler on ind-objects of authored languages

A language at a stage carries its internal reading. In a path observation
one source reduction may be implemented by a finite path in the target.
The compiled transition is the reflexive transitive closure of actual
scoped moves. Its equations come from the finite layers of the compiled
conditional equations.

The comparison is natural on all stage translations and extends to their
ind-objects. A finite observation uses one stage even when its endpoints
were supplied at different stages. Cofinal reindexing preserves and
reflects the observation. No proposed focus selection is required to be
the same between stages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndExecution

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open IndexedOperational IndexedOperational.OperationalColimits
open FilteredExecution (Stage)
open ConditionalExecution (conversion conversion_iff)

/-- A stage with a choice of where to decompose proofs into contexts. -/
structure Language where
  stage : Stage
  select : Nat → Bool

namespace Language

variable (A : Language)

theorem converts (x y : Pattern) :
    conversion A.stage.compile x y ↔ A.stage.source.Equiv x y :=
  conversion_iff A.stage.provider A.stage.language .schematic x y

def paths : OperationalComparison A.stage.source.closure where
  conversion := conversion A.stage.compile
  reduction := A.stage.Run A.select
  converts := A.converts
  steps := A.stage.run_iff A.select

def equations : Setoid Pattern := A.paths.equations

/-- One observed edge is a finite sequence of compiled moves. -/
def runs : GSLT := A.paths.target

def agreement : (⟨A.stage.source.closure⟩ : OperationalTheory) ≅ ⟨A.runs⟩ :=
  A.paths.iso

end Language

instance : Category Language where
  Hom A B := PathTranslation A.stage.source B.stage.source
  id A := PathTranslation.id A.stage.source
  comp := PathTranslation.comp
  id_comp _ := PathTranslation.ext rfl
  comp_id _ := PathTranslation.ext rfl
  assoc _ _ _ := PathTranslation.ext rfl

def source : Language ⥤ PathTheory where
  obj A := ⟨A.stage.source⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def compile : Language ⥤ OperationalTheory where
  obj A := ⟨A.runs⟩
  map {A B} f :=
    { mapTerm := f.mapTerm
      mapEquiv := fun h => (B.converts _ _).mpr (f.mapEquiv ((A.converts _ _).mp h))
      mapStep := Stage.transport f B.select }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

def comparison : source ⋙ PathTheory.closure ≅ compile :=
  NatIso.ofComponents Language.agreement (fun _ => OperationalTranslation.ext rfl)

def sourceFullyFaithful : source.FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

def compileFullyFaithful : compile.FullyFaithful :=
  (sourceFullyFaithful.comp PathTheory.closureFullyFaithful).ofIso comparison

noncomputable section

/-- The functor on ind-objects with the path observation. -/
abbrev compileInd : Ind Language ⥤ Ind OperationalTheory := IndDiagram.lift compile

def comparisonInd :
    IndDiagram.lift source ⋙ IndDiagram.lift PathTheory.closure ≅ compileInd :=
  IndDiagram.liftComp source PathTheory.closure ≪≫ IndDiagram.liftFunctor.mapIso comparison

/-- Every equation- and path-preserving arrow between ind-objects of
compiled systems comes from a unique arrow of the presented languages. -/
def compileIndFullyFaithful : compileInd.FullyFaithful :=
  IndDiagram.liftFullyFaithful compileFullyFaithful

/-- The extension is characterized by its interpretation of authored
stages and preservation of filtered colimits. A different choice of
presentations cannot change it up to the stated natural isomorphism. -/
theorem unique_compiler (G : Ind Language ⥤ Ind OperationalTheory)
    [PreservesFilteredColimitsOfSize.{0,0} G]
    (e : (source ⋙ PathTheory.closure) ⋙ Ind.yoneda ≅ Ind.yoneda ⋙ G) :
    let a := Functor.isoWhiskerRight comparison Ind.yoneda
    let stages := IndDiagram.yonedaExtend (compile ⋙ Ind.yoneda) (IndDiagram.canonical _)
    ∃! β : compileInd ≅ G,
      a.hom ≫ stages.hom ≫ Functor.whiskerLeft Ind.yoneda β.hom = e.hom := by
  let a := Functor.isoWhiskerRight comparison Ind.yoneda
  obtain ⟨β, hβ, uniq⟩ :=
    IndDiagram.unique_extension (compile ⋙ Ind.yoneda) (IndDiagram.canonical _) (a.symm ≪≫ e)
  refine ⟨β, ?_, ?_⟩
  · exact (congrArg (a.hom ≫ ·) hβ).trans (a.hom_inv_id_assoc e.hom)
  · intro γ h
    apply uniq
    exact (cancel_epi a.hom).mp (h.trans (a.hom_inv_id_assoc e.hom).symm)

section Execution

variable {J K : Type} [SmallCategory J] [IsFiltered J] [SmallCategory K] [IsFiltered K]
  (D : FilteredExecution.Diagram J) (select : J → Nat → Bool)

abbrev sourceDiagram : IndDiagram PathTheory where
  I := J
  F := D.stages

abbrev languages : IndDiagram Language where
  I := J
  F :=
    { obj := fun i => ⟨D.stage i, select i⟩
      map := fun f => D.arrow f
      map_id := fun i => PathTranslation.ext (funext (D.identity i))
      map_comp := fun f g => PathTranslation.ext (funext (D.compose f g)) }

abbrev programs : IndDiagram OperationalTheory := mapDiagram compile (languages D select)

abbrev runAt (i : J) (x : Pattern) : Term (programs D select).F :=
  inject (programs D select).F i x

/-- The isomorphism compares actual carriers after all identifications. -/
def identify : (cocone D.system).pt ≅ (cocone (programs D select).F).pt :=
  let X := languages D select
  IndDiagram.descendIso (𝟭 _)
    (realization (𝟭 _) (mapDiagram (source ⋙ PathTheory.closure) X))
    (realization (𝟭 _) (programs D select)) (IndDiagram.mapNatIso comparison X)

lemma identify_at (i : J) (x : Pattern) :
    (identify D select).hom.mapTerm (D.atStage i x) = runAt D select i x :=
  transport_inject (𝟭 _) (IndDiagram.mapNat_rep comparison.hom (languages D select) i) x

/-- Comparing the two observations on arbitrary terms, even when their
original stages differ. -/
theorem compiled_iff (x y : D.Object) :
    Reduction (programs D select).F ((identify D select).hom.mapTerm x)
      ((identify D select).hom.mapTerm y) ↔ (theory D.system).MultiStep x y := by
  refine Iff.trans ?_ (path_reduction_iff_multiStep D.stages)
  exact (step_iff_iso (𝟭 _) (IndDiagram.mapNatIso comparison (languages D select)) x y).symm

theorem at_iff (i j : J) (x y : Pattern) :
    Reduction (programs D select).F (runAt D select i x) (runAt D select j y) ↔
      (theory D.system).MultiStep (D.atStage i x) (D.atStage j y) := by
  rw [← identify_at, ← identify_at, compiled_iff]

/-- Every mixed-stage compiled observation is realized by a single run
on one of the original compiled languages. -/
theorem common_stage (i j : J) (x y : Pattern) :
    Reduction (programs D select).F (runAt D select i x) (runAt D select j y) ↔
      ∃ k, ∃ a b : Pattern, D.atStage k a = D.atStage i x ∧ D.atStage k b = D.atStage j y ∧
        (D.stage k).Run (select k) a b :=
  (at_iff D select i j x y).trans (D.finite_stage select _ _)

/-- A common stage can be reached by actual routes out of the user's
two stages, even when the diagram identifies terms. -/
theorem probes_iff (i j : J) (x y : Pattern) :
    Reduction (programs D select).F (runAt D select i x) (runAt D select j y) ↔
      ∃ k, ∃ a : i ⟶ k, ∃ b : j ⟶ k,
        (D.stage k).Run (select k) ((D.arrow a).mapTerm x) ((D.arrow b).mapTerm y) := by
  refine (at_iff D select i j x y).trans
    ((Control.FilteredEvaluationSearch.between D.system x y).trans ?_)
  exact exists_congr fun k => exists_congr fun _ => exists_congr fun _ =>
    (closure_path_iff (D.stage k).source).trans ((D.stage k).run_iff (select k) _ _).symm

variable {D} {E : FilteredExecution.Diagram K} {i : J} {j : K}

/-- Arbitrary ind-morphisms act on the compiled observations. -/
theorem transport_run {i' : J} {j' : K} {f : (sourceDiagram D).value ⟶ (sourceDiagram E).value}
    {a : PathTranslation (D.stage i).source (E.stage j).source}
    {b : PathTranslation (D.stage i').source (E.stage j').source}
    (h : Represents f i j a) (k : Represents f i' j' b)
    (select : J → Nat → Bool) (choose : K → Nat → Bool) {x y : Pattern}
    (p : Reduction (programs D select).F (runAt D select i x) (runAt D select i' y)) :
    Reduction (programs E choose).F (runAt E choose j (a.mapTerm x))
      (runAt E choose j' (b.mapTerm y)) := by
  have t := (transport PathTheory.closure f).mapStep
    ((path_reduction_iff_multiStep D.stages).mpr ((at_iff D select _ _ _ _).mp p))
  apply (at_iff E choose _ _ _ _).mpr
  apply (path_reduction_iff_multiStep E.stages).mp
  erw [transport_inject PathTheory.closure h x, transport_inject PathTheory.closure k y] at t
  exact t

/-- A proof found at a future source stage travels to some future
target stage, through any representative of the ind-morphism. -/
theorem transport_future {f : (sourceDiagram D).value ⟶ (sourceDiagram E).value}
    {a : PathTranslation (D.stage i).source (E.stage j).source}
    (h : Represents f i j a) (select : J → Nat → Bool) (choose : K → Nat → Bool)
    {x y : Pattern}
    (p : ∃ k, ∃ r : i ⟶ k,
      (D.stage k).Run (select k) ((D.arrow r).mapTerm x) ((D.arrow r).mapTerm y)) :
    ∃ k, ∃ r : j ⟶ k, (E.stage k).Run (choose k)
      ((E.arrow r).mapTerm (a.mapTerm x)) ((E.arrow r).mapTerm (a.mapTerm y)) :=
  (E.along choose _ _).mp ((at_iff E choose _ _ _ _).mp
    (transport_run h h select choose ((at_iff D select _ _ _ _).mpr ((D.along select _ _).mpr p))))

variable (D)

def reindex (p : K ⥤ J) : FilteredExecution.Diagram K where
  stage k := D.stage (p.obj k)
  arrow a := D.arrow (p.map a)
  identity k x := by rw [p.map_id, D.identity]
  compose f g x := by rw [p.map_comp, D.compose]

/-- Changing the indexing category cofinally, or changing the proof
decomposition at any stage, leaves the answer unchanged. -/
theorem reindex_iff (p : K ⥤ J) [p.Final] (choose : K → Nat → Bool)
    (i j : K) (x y : Pattern) :
    Reduction (programs (reindex D p) choose).F
      (runAt (reindex D p) choose i x) (runAt (reindex D p) choose j y) ↔
    Reduction (programs D select).F
      (runAt D select (p.obj i) x) (runAt D select (p.obj j) y) := by
  rw [at_iff, at_iff, ← path_reduction_iff_multiStep (reindex D p).stages,
    ← path_reduction_iff_multiStep D.stages]
  exact reindex_reduction PathTheory.closure (sourceDiagram D) p i j x y

/-- Local lifting here concerns the declared path observation. A single
step simulation need not lift paths ending at equivalent representatives. -/
def Lifts : Prop :=
  ∀ {i j : J} (u : i ⟶ j), Ultrainfinite.StepCover
    (D.stage i).source.closure (D.stage j).source.closure (D.arrow u).mapTerm

abbrev coveredDiagram (h : Lifts D) : IndDiagram CoveredTheory where
  I := J
  F :=
    { obj := fun k => ⟨(D.stage k).source.closure⟩
      map := fun f => ⟨(D.arrow f).mapTerm, (D.arrow f).mapEquiv, h f⟩
      map_id := fun k => CoveredTranslation.ext (funext (D.identity k))
      map_comp := fun f g => CoveredTranslation.ext (funext (D.compose f g)) }

omit [IsFiltered J] in
/-- A path in the receiving colimit lifts back to one run at the original
stage, with precisely the given target endpoint after identification.
The original endpoint itself need not be unique. -/
theorem lift_answer (lifts : Lifts E)
    (a : CoveredTranslation (D.stage i).source.closure (E.stage j).source.closure)
    (choose : K → Nat → Bool) (x y : Pattern) (k : K) :
    Reduction (programs E choose).F (runAt E choose j (a.mapTerm x)) (runAt E choose k y) ↔
      ∃ z, (D.stage i).Run (select i) x z ∧ E.atStage j (a.mapTerm z) = E.atStage k y := by
  have cover := a.cover.comp (injection_cover (coveredDiagram E lifts).F j)
  erw [at_iff E choose j k (a.mapTerm x) y, ← path_reduction_iff_multiStep E.stages]
  constructor
  · intro step
    obtain ⟨z, r, hz⟩ := cover.liftStep (sourceTerm := x) (targetTerm := E.atStage k y) step
    exact ⟨z, ((D.stage i).run_iff (select i) _ _).mpr r, hz⟩
  · rintro ⟨z, r, hz⟩
    rw [← hz]
    exact cover.mapStep (((D.stage i).run_iff (select i) x z).mp r)

/-- Every ind-morphism of covered presentations has a representative
that lifts every such result simultaneously. -/
theorem covered_morphism (hD : Lifts D) (hE : Lifts E)
    (f : (coveredDiagram D hD).value ⟶ (coveredDiagram E hE).value)
    (choose : K → Nat → Bool) (i : J) :
    ∃ j, ∃ a : CoveredTranslation (D.stage i).source.closure (E.stage j).source.closure,
      Represents f i j a ∧ ∀ x y k, Reduction (programs E choose).F
        (runAt E choose j (a.mapTerm x)) (runAt E choose k y) ↔
          ∃ z, (D.stage i).Run (select i) x z ∧ E.atStage j (a.mapTerm z) = E.atStage k y := by
  obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
  exact ⟨j, a, ha, lift_answer D select hE a choose⟩

end Execution

end

section Search

open OpenTypingSearch (Test)
open Control.FilteredEvaluationSearch (Probe Cofinal)
open Control.ListedStageRoutes (StageArrow listed routeProbes_cofinal_of_generates)

variable {J K : Type} [SmallCategory J] [IsFiltered J] [SmallCategory K] [IsFiltered K]
  (D : FilteredExecution.Diagram J) (select : J → Nat → Bool)
  (hints : J → List Pattern) {i j : J}

/-- Search is effective given an enumeration of pairs of routes
reaching an extension of each common stage. -/
def search {probes : Nat → Option (Probe i j)} (covers : Cofinal probes) (x y : Pattern) :
    Test (Reduction (programs D select).F (runAt D select i x) (runAt D select j y)) :=
  (FairExecution.between D hints covers x y).via (at_iff D select i j x y).symm

/-- A listing of generators and equality on stage indices suffice.
No decision procedure for the ambient quotient is used. -/
def generated [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {i j : J} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    (i j : J) (x y : Pattern) :=
  search D select hints (routeProbes_cofinal_of_generates generates i j) x y

/-- Successful search is preserved eventually along any ind-morphism.
The two representatives, schedules and local hints can all differ. -/
theorem search_transport {E : FilteredExecution.Diagram K} {i' j' : K}
    {f : (sourceDiagram D).value ⟶ (sourceDiagram E).value}
    {a : PathTranslation (D.stage i).source (E.stage i').source}
    {b : PathTranslation (D.stage j).source (E.stage j').source}
    (ha : Represents f i i' a) (hb : Represents f j j' b)
    (choose : K → Nat → Bool) (extra : K → List Pattern)
    {p : Nat → Option (Probe i j)} (hp : Cofinal p)
    {q : Nat → Option (Probe i' j')} (hq : Cofinal q)
    (x y : Pattern) {n : Nat} (hit : (search D select hints hp x y).run n = true) :
    ∃ k, ∀ m ≥ k, (search E choose extra hq (a.mapTerm x) (b.mapTerm y)).run m = true :=
  (search E choose extra hq _ _).complete
    (transport_run ha hb select choose ((search D select hints hp x y).sound n hit))

end Search

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open FilteredExecution.Examples (growing)
open FairExecution.Examples (aliases)
open Control.ListedStageRoutes (sequenceProbes_cofinal)

/-- The initial language cannot perform the requested transition. An
equation used by a scoped premise at the next stage enables it. -/
theorem new_answer (select : Nat → Nat → Bool) :
    ¬ (growing.stage 0).Run (select 0) (atom "Ask") (atom "Done") ∧
      Reduction (programs growing select).F
        (runAt growing select 0 (atom "Ask")) (runAt growing select 0 (atom "Done")) :=
  ⟨(FilteredExecution.Examples.later_answer select).1,
    (at_iff growing select 0 0 _ _).mpr (FilteredExecution.Examples.later_answer select).2⟩

def test (x y : String) :=
  search growing (fun _ _ => false) aliases (sequenceProbes_cofinal 0 0) (atom x) (atom y)

#guard (test "Ask" "Done").run 4
#guard !(test "Done" "Ask").run 4

end Examples

end Mettapedia.GSLT.Compilation.Correctness.IndExecution
