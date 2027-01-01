module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedContexts
public import Mettapedia.GSLT.Core.OperationalColimitPathReflection
public import Mettapedia.GSLT.Core.OperationalColimitPathSupport

/-!
# Running compiled presentations along a filtered diagram

A translation between stages preserves the equations and can implement
a step by a path. Each finite observation in the filtered path colimit
has a witness consisting of one stage and a run of its compiled rules.
For two terms known at one stage a single outgoing arrow suffices for
both. A local negative answer only persists if no future stage connects
their images.

This is finite reachability. It gives no decision procedure for the
absence of a future run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FilteredExecution

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Ultrainfinite

open ScopedContexts (Reading)

structure Stage where
  language : LanguageDef.Source
  provider : Engine.RelationEnv
  reading : Reading

namespace Stage

abbrev policy (s : Stage) := ScopedContexts.policy s.provider s.language s.reading

abbrev source (s : Stage) := ScopedContexts.source s.provider s.language s.reading

abbrev compile (s : Stage) := ScopedContexts.compile s.provider s.language

/-- Conversion at internal calls is a choice of interpretation. It does
not change which rules the declaration vector contains. -/
def Run (s : Stage) (select : Nat → Bool) : Pattern → Pattern → Prop :=
  Relation.ReflTransGen (ScopedContexts.move s.reading select s.compile)

theorem run_iff (s : Stage) (select : Nat → Bool) (x y : Pattern) :
    s.Run select x y ↔ s.source.closure.Step x y :=
  ScopedContexts.run_iff s.provider s.language s.reading select x y

theorem transport {s t : Stage} (f : PathTranslation s.source t.source) {x y : Pattern}
    {first : Nat → Bool} (second : Nat → Bool) (run : s.Run first x y) :
    t.Run second (f.mapTerm x) (f.mapTerm y) :=
  (t.run_iff second _ _).mpr (f.mapPath ((s.run_iff first _ _).mp run))

end Stage

variable {J : Type} [SmallCategory J]

/-- A diagram is authored independently of the compiler. These are
the usual functor laws on the underlying maps of terms. -/
structure Diagram (J : Type) [SmallCategory J] where
  stage : J → Stage
  arrow : ∀ {i j : J}, (i ⟶ j) → PathTranslation (stage i).source (stage j).source
  identity : ∀ i (x : Pattern), (arrow (𝟙 i)).mapTerm x = x
  compose : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x : Pattern),
    (arrow (f ≫ g)).mapTerm x = (arrow g).mapTerm ((arrow f).mapTerm x)

namespace Diagram

variable (D : Diagram J)

def stages : J ⥤ PathTheory where
  obj i := ⟨(D.stage i).source⟩
  map f := D.arrow f
  map_id i := PathTranslation.ext (funext (D.identity i))
  map_comp f g := PathTranslation.ext (funext (D.compose f g))

abbrev system := D.stages ⋙ PathTheory.closure
abbrev Object := Term D.system
abbrev atStage (i : J) (x : Pattern) : D.Object := inject D.system i x

variable [IsFilteredOrEmpty J] (select : J → Nat → Bool)

/-- One common stage suffices, even if the endpoints were originally
given in different stages. Each stage can select its own context sites. -/
theorem finite_stage (x y : D.Object) :
    (theory D.system).MultiStep x y ↔
      ∃ i a b, D.atStage i a = x ∧ D.atStage i b = y ∧ (D.stage i).Run (select i) a b := by
  refine (path_reduction_iff_multiStep D.stages).symm.trans ?_
  rw [reduction_iff_has_stage_reduction]
  exact exists_congr fun i => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => ((D.stage i).run_iff (select i) a b).symm

/-- A pair of local terms travels along the same arrow. -/
theorem along {i : J} (x y : Pattern) :
    (theory D.system).MultiStep (D.atStage i x) (D.atStage i y) ↔
      ∃ j, ∃ f : i ⟶ j, (D.stage j).Run (select j) ((D.arrow f).mapTerm x) ((D.arrow f).mapTerm y) := by
  refine (path_reduction_iff_multiStep D.stages).symm.trans ?_
  refine (path_between_along_iff D.stages (i := i) x y).trans ?_
  exact exists_congr fun j => exists_congr fun f => ((D.stage j).run_iff (select j) _ _).symm

theorem absent {i : J} (x y : Pattern) :
    (¬ (theory D.system).MultiStep (D.atStage i x) (D.atStage i y)) ↔
      ∀ j (f : i ⟶ j), ¬ (D.stage j).Run (select j) ((D.arrow f).mapTerm x) ((D.arrow f).mapTerm y) := by
  rw [D.along select]
  simp only [not_exists]

/-- An answer can be settled locally precisely when paths between
the images reflect along every outgoing route for this query. -/
theorem settled_iff {i : J} (x y : Pattern) :
    ((theory D.system).MultiStep (D.atStage i x) (D.atStage i y) ↔ (D.stage i).Run (select i) x y) ↔
      ∀ j (f : i ⟶ j), (D.stage j).Run (select j) ((D.arrow f).mapTerm x) ((D.arrow f).mapTerm y) →
        (D.stage i).Run (select i) x y := by
  rw [D.along select]
  constructor
  · intro exactAt j f future
    exact exactAt.mp ⟨j,f,future⟩
  · intro reflects
    refine ⟨fun ⟨j,f,run⟩ => reflects j f run,fun localRun => ⟨i,𝟙 i,?_⟩⟩
    rw [D.identity, D.identity]
    exact localRun

#print axioms finite_stage
#print axioms along
#print axioms absent
#print axioms settled_iff

end Diagram

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

namespace Diagram

variable {J : Type} [SmallCategory J] [IsFilteredOrEmpty J] (D : Diagram J) (select : J → Nat → Bool)

/-- An invariant observation made at a stage has a finite witness in
one future stage. The input is transported along the very same route. -/
theorem observe {i : J} (x : Pattern) (φ : EquationPredicate (theory D.system)) :
    (semanticReach (theory D.system) φ).val (D.atStage i x) ↔
      ∃ j, ∃ f : i ⟶ j, ∃ y : Pattern, (D.stage j).Run (select j) ((D.arrow f).mapTerm x) y ∧
        φ.val (D.atStage j y) := by
  constructor
  · rintro ⟨last,path,seen⟩
    obtain ⟨j,f,y,step,eq⟩ := (path_from_stage_iff D.stages (site := i) x).mp
      ((path_reduction_iff_multiStep D.stages).mpr path)
    subst last
    exact ⟨j,f,y,((D.stage j).run_iff (select j) _ _).mpr step,seen⟩
  · rintro ⟨j,f,y,run,seen⟩
    exact ⟨_,(path_reduction_iff_multiStep D.stages).mp
      ((path_from_stage_iff D.stages (site := i) x).mpr
        ⟨j,f,y,((D.stage j).run_iff (select j) _ _).mp run,rfl⟩),seen⟩

end Diagram

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)

def early : Stage := ⟨LanguageDef.Source.empty "Initial", Engine.RelationEnv.empty, .presentation⟩
def late : Stage := ⟨CallConversion.Examples.language, Engine.RelationEnv.empty, .equational⟩

theorem early_eq {x y : Pattern} (same : early.source.Equiv x y) : x = y := by
  change (equivalentSetoid early.provider early.language).r x y at same
  rw [equivalentSetoid_structural early.provider early.language rfl] at same
  exact (equivalent_iff_eq_of_isEquationFree (relEnv := early.provider) (language := early.language) rfl).mp same

theorem early_no_step {x y : Pattern} (edge : early.source.Step x y) : False := by
  obtain ⟨_,_,_,⟨w,valid⟩,_⟩ := edge
  change StepValid _ _ _ _ _ .presentation at valid
  cases valid with
  | rule found _ _ _ => simp [early, LanguageDef.Source.empty] at found

def growing : Diagram ℕ where
  stage i := if i = 0 then early else late
  arrow {i j} f := {
    mapTerm := fun x => x
    mapEquiv := by
      intro x y same
      cases i with
      | zero =>
        have eq := early_eq same
        subst y
        exact (if j = 0 then early else late).source.equations.iseqv.refl _
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (leOfHom f))
        | succ _ => exact same
    mapStep := by
      intro x y step
      cases i with
      | zero => exact False.elim (early_no_step step)
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (leOfHom f))
        | succ _ => exact GSLT.closure_step_of_step step }
  identity _ _ := rfl
  compose _ _ _ := rfl

theorem alias_equivalent : late.source.Equiv (atom "A") (atom "B") := by
  refine ⟨1, .rel _ _ (.apply .hole (.inr ?_))⟩
  refine ⟨CallConversion.Examples.aliasLaw,List.mem_singleton_self _,.forward,0,?_⟩
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  exact ⟨by decide +kernel, [], by decide +kernel, [], [], .equationalNil _, by decide +kernel⟩

theorem late_step : late.source.Step (atom "Ask") (atom "Done") := by
  have E := late.source.equations.iseqv
  refine ⟨_,_,E.refl _,⟨CallConversion.Examples.exampleProof,
    .equationalRule (rule := CallConversion.Examples.second) (final := []) (by decide +kernel)
      (by decide +kernel) (.equationalCons ?_ (.equationalNil _)) (by decide +kernel)⟩,E.refl _⟩
  exact .equationalStep (source := atom "A") (target := atom "C") rfl (by decide +kernel)
    alias_equivalent (.equationalRule (rule := CallConversion.Examples.first) (final := [])
      (target := atom "C") (by decide +kernel) (by decide +kernel) (.equationalNil _) (by decide +kernel))
    (E.refl _) ⟨_, E.refl _, by decide +kernel⟩ (by decide +kernel)

theorem later_answer (select : ℕ → Nat → Bool) :
    ¬ early.Run (select 0) (atom "Ask") (atom "Done") ∧
      (theory growing.system).MultiStep (growing.atStage 0 (atom "Ask")) (growing.atStage 0 (atom "Done")) := by
  constructor
  · intro run
    obtain ⟨last,path,same⟩ := (early.run_iff _ _ _).mp run
    have stays : ∀ a b, early.source.MultiStep a b → a = b := by
      intro a b path
      cases path with
      | refl => rfl
      | step edge _ => exact False.elim (early_no_step edge)
    exact (by decide +kernel : atom "Ask" ≠ atom "Done") ((stays _ _ path).trans (early_eq same))
  · apply (growing.along select _ _).mpr
    refine ⟨1,homOfLE (Nat.zero_le _),?_⟩
    change late.Run (select 1) (atom "Ask") (atom "Done")
    apply (late.run_iff _ _ _).mpr
    apply GSLT.closure_step_of_step
    exact late_step

end Examples

#print axioms Diagram.observe
#print axioms Examples.later_answer

/-! ## Step-preserving diagrams

When each arrow already carries single steps to single steps, the same
compiled executions describe reachability in the ordinary operational
colimit. The proof transports a path and its final equation to one
stage, including their common middle term. -/

universe u

theorem closure_at_stage {K : Type u} [SmallCategory K] [IsFilteredOrEmpty K]
    (F : K ⥤ OperationalTheory.{u}) (x y : Term F) :
    (theory F).closure.Step x y ↔
      HasStageRelation F (fun i => (F.obj i).theory.closure.Step) x y := by
  constructor
  · rintro ⟨mid,path,eq⟩
    exact stage_relations_compose F (fun i => (F.obj i).theory.MultiStep)
      (fun i => (F.obj i).theory.Equiv) (fun i => (F.obj i).theory.closure.Step)
      (fun {_ _} f {_ _} h => carryPath (F.map f) h)
      (fun {_ _} f {_ _} h => (F.map f).mapEquiv h)
      (fun _ {_ m _} p e => ⟨m,p,e⟩)
      ((multiStep_iff_has_stage_path F).mp path) ((equivalent_iff_has_stage_equation F).mp eq)
  · rintro ⟨i,a,b,rfl,rfl,m,path,eq⟩
    exact ⟨_,carryPath (inclusion F i) path,(inclusion F i).mapEquiv eq⟩

namespace Diagram

variable {J : Type} [SmallCategory J] (D : Diagram J)

def PreservesSteps : Prop :=
  ∀ {i j : J} (f : i ⟶ j) {s t : Pattern}, (D.stage i).source.Step s t →
    (D.stage j).source.Step ((D.arrow f).mapTerm s) ((D.arrow f).mapTerm t)

def operational (strict : D.PreservesSteps) : J ⥤ OperationalTheory where
  obj i := ⟨(D.stage i).source⟩
  map f := ⟨(D.arrow f).mapTerm,(D.arrow f).mapEquiv,strict f⟩
  map_id i := OperationalTranslation.ext (funext (D.identity i))
  map_comp f g := OperationalTranslation.ext (funext (D.compose f g))

variable [IsFilteredOrEmpty J] (strict : D.PreservesSteps) (select : J → Nat → Bool)

theorem ordinary (x y : Term (D.operational strict)) :
    (theory (D.operational strict)).closure.Step x y ↔
      ∃ i a b, inject (D.operational strict) i a = x ∧ inject (D.operational strict) i b = y ∧
        (D.stage i).Run (select i) a b := by
  refine (closure_at_stage (D.operational strict) x y).trans ?_
  exact exists_congr fun i => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => ((D.stage i).run_iff (select i) a b).symm

theorem ordinary_along {i : J} (x y : Pattern) :
    let F := D.operational strict
    (theory F).closure.Step (inject F i x) (inject F i y) ↔
      ∃ j, ∃ f : i ⟶ j, (D.stage j).Run (select j) ((D.arrow f).mapTerm x) ((D.arrow f).mapTerm y) := by
  let F := D.operational strict
  refine (closure_at_stage F _ _).trans ?_
  refine (stage_relation_same_route_iff F (fun i => (F.obj i).theory.closure.Step)
    (fun {_ _} f {_ _} h => (D.arrow f).mapPath h) (i := i) x y).trans ?_
  exact exists_congr fun j => exists_congr fun f => ((D.stage j).run_iff (select j) _ _).symm

/-- Closing before transport or observing a path afterwards gives the same
answer at all pairs of terms brought from one stage. -/
theorem closure_agrees {i : J} (x y : Pattern) :
    let F := D.operational strict
    (theory F).closure.Step (inject F i x) (inject F i y) ↔
      (theory D.system).MultiStep (D.atStage i x) (D.atStage i y) :=
  (D.ordinary_along strict (fun _ _ => true) x y).trans (D.along (fun _ _ => true) x y).symm

end Diagram

#print axioms closure_at_stage
#print axioms Diagram.ordinary
#print axioms Diagram.closure_agrees

end Mettapedia.GSLT.Compilation.Correctness.FilteredExecution
