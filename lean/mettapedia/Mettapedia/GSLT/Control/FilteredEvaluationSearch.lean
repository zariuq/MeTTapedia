module

public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mettapedia.GSLT.Control.RecursiveEvaluationSearch
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Searching a filtered sequence of evaluation theories

A query names its two endpoints by representatives, possibly at different
stages. Transport both representatives to each accessible common stage and
try finite stage budgets in diagonal order. A successful old probe remains
among the probes tried later. The quotient carrier needs no equality oracle.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.FilteredEvaluationSearch
open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open scoped _root_.CategoryTheory
universe u

/-- Finite reachability can be witnessed with both of the caller's chosen
representatives, even when they start in distinct stages and the stage
translations identify terms. -/
theorem between {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : J ⥤ OperationalTheory.{u}) {i j : J} (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) :
    (theory D).MultiStep (inject D i x) (inject D j y) ↔
      ∃ k, ∃ f : i ⟶ k, ∃ g : j ⟶ k, (D.obj k).theory.MultiStep ((D.map f).mapTerm x) ((D.map g).mapTerm y) := by
  constructor
  · intro path
    obtain ⟨mid,f,z,walk,equal⟩ := (multiStep_from_stage_iff D x _).mp path
    obtain ⟨k,g,h,eq⟩ := (inject_eq_iff_eventually_equal D z y).mp equal
    refine ⟨k,f ≫ g,h,?_⟩
    rw [D.map_comp,← eq]
    exact carryPath (D.map g) walk
  · rintro ⟨k,f,g,walk⟩
    exact (multiStep_from_stage_iff D x _).mpr ⟨k,f,_,walk,(inject_along D g y).symm⟩

/-- A probe identifies a stage and the two maps by which the query's inputs
are brought there. An effective supply need only reach a later extension
of every cospan; it can omit stages and parallel arrows. -/
structure Probe {J : Type u} [SmallCategory J] (i j : J) where
  stage : J
  first : i ⟶ stage
  second : j ⟶ stage

def Cofinal {J : Type u} [SmallCategory J] {i j : J} (probes : Nat → Option (Probe i j)) : Prop :=
  ∀ c : Probe i j, ∃ n p, probes n = some p ∧ ∃ f : c.stage ⟶ p.stage,
    c.first ≫ f = p.first ∧ c.second ≫ f = p.second

def probeSearch {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u})
    {i j : J} (probes : Nat → Option (Probe i j))
    (test : ∀ k, (D.obj k).theory.Term → (D.obj k).theory.Term → Nat → Bool)
    (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) (budget : Nat) : Bool :=
  (List.range (budget+1)).any fun code => (probes code).any fun p =>
    (List.range (budget+1)).any fun fuel =>
      test p.stage ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y) fuel

/-- Fair search over an effective supply of common stages, for any filtered
index category. The structural coverage condition concerns cospans alone
and can be established before choosing a dynamics or a query. -/
theorem cofinal_search {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : J ⥤ OperationalTheory.{u}) {i j : J} (probes : Nat → Option (Probe i j)) (covers : Cofinal probes)
    (test : ∀ k, (D.obj k).theory.Term → (D.obj k).theory.Term → Nat → Bool)
    (localExact : ∀ k x y, (D.obj k).theory.MultiStep x y ↔ ∃ n, test k x y n = true)
    (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) :
    (theory D).MultiStep (inject D i x) (inject D j y) ↔
      ∃ n, ∀ b ≥ n, probeSearch D probes test x y b = true := by
  rw [between]
  constructor
  · rintro ⟨k,f,g,walk⟩
    obtain ⟨n,p,selected,h,fh,gh⟩ := covers ⟨k,f,g⟩
    have later := carryPath (D.map h) walk
    change f ≫ h = p.first at fh
    change g ≫ h = p.second at gh
    have transported : (D.obj p.stage).theory.MultiStep ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y) := by
      rw [← fh,← gh,D.map_comp,D.map_comp]
      exact later
    obtain ⟨m,hit⟩ := (localExact ..).mp transported
    refine ⟨max n m,fun b hb => List.any_eq_true.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩⟩
    rw [selected]
    exact List.any_eq_true.mpr ⟨m,List.mem_range.mpr (by omega),hit⟩
  · rintro ⟨n,h⟩
    obtain ⟨m,_,hit⟩ := List.any_eq_true.mp (h n le_rfl)
    cases e : probes m with
    | none => simp [e] at hit
    | some p =>
      rw [e] at hit
      obtain ⟨k,_,yes⟩ := List.any_eq_true.mp hit
      exact ⟨p.stage,p.first,p.second,(localExact ..).mpr ⟨k,yes⟩⟩

abbrev StageTest (D : ℕ ⥤ OperationalTheory.{0}) :=
  ∀ n, (D.obj n).theory.Term → (D.obj n).theory.Term → Nat → Bool

def naturalStages (i j n : Nat) : Option (Probe i j) :=
  if h : i ≤ n ∧ j ≤ n then some ⟨n,homOfLE h.1,homOfLE h.2⟩ else none

theorem naturalStages_cofinal (i j : Nat) : Cofinal (naturalStages i j) := by
  intro c
  have reached : i ≤ c.stage ∧ j ≤ c.stage := ⟨leOfHom c.first,leOfHom c.second⟩
  refine ⟨c.stage,c,?_,𝟙 _,by simp,by simp⟩
  simp only [naturalStages,reached]
  cases c
  congr

def scan {D : ℕ ⥤ OperationalTheory.{0}} (test : StageTest D) {i j : ℕ}
    (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) (budget : Nat) : Bool :=
  probeSearch D (naturalStages i j) test x y budget

theorem eventual_scan {D : ℕ ⥤ OperationalTheory.{0}} (test : StageTest D)
    (exactAt : ∀ n x y, (D.obj n).theory.MultiStep x y ↔ ∃ k, test n x y k = true)
    {i j : ℕ} (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) :
    (theory D).MultiStep (inject D i x) (inject D j y) ↔ ∃ n, ∀ b ≥ n, scan test x y b = true :=
  cofinal_search D _ (naturalStages_cofinal i j) test exactAt x y

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open AuthoredEvaluation

def stageTheory (s : RecursiveSearch.Search) (env : RelationEnv) : OperationalTheory :=
  ⟨Mettapedia.OSLF.Framework.GSLTTypeSynthesis.equalityGSLT Pattern (SourceStep env s.language s.spec)⟩

private theorem stage_path (s : RecursiveSearch.Search) (env : RelationEnv) (x y : Pattern) :
    (stageTheory s env).theory.MultiStep x y ↔ Relation.ReflTransGen (SourceStep env s.language s.spec) x y := by
  constructor
  · intro p
    exact GSLT.MultiStep.rec (S := (stageTheory s env).theory)
      (motive := fun a b _ => Relation.ReflTransGen (SourceStep env s.language s.spec) a b)
      (fun _ => .refl) (fun step _ ih => Relation.ReflTransGen.head step ih) p
  · intro p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head step _ ih => exact .step step ih

/-- The diagram receives an actual operational translation between adjacent
stages. Each stage's computable test is the generated recursive-premise frame
search. No stage is required to decide a global negative query. -/
def sequence (machines : ℕ → RecursiveSearch.Search) (env : ℕ → RelationEnv)
    (advance : ∀ n, stageTheory (machines n) (env n) ⟶ stageTheory (machines (n+1)) (env (n+1))) :=
  Functor.ofSequence advance

def stageRun (machines : ℕ → RecursiveSearch.Search) (env : ℕ → RelationEnv)
    (advance : ∀ n, stageTheory (machines n) (env n) ⟶ stageTheory (machines (n+1)) (env (n+1))) :
    StageTest (sequence machines env advance) :=
  fun i x y fuel => decide ((show Pattern from y) ∈ (machines i).run (env i) fuel x)

theorem found_iff (machines : ℕ → RecursiveSearch.Search) (env : ℕ → RelationEnv)
    (advance : ∀ n, stageTheory (machines n) (env n) ⟶ stageTheory (machines (n+1)) (env (n+1)))
    {i j : ℕ} (x y : Pattern) :
    let D := sequence machines env advance
    (theory D).MultiStep (inject D i x) (inject D j y) ↔
      ∃ n, ∀ b ≥ n, scan (stageRun machines env advance) (i := i) (j := j) x y b = true := by
  apply eventual_scan
  intro n a b
  change (stageTheory (machines n) (env n)).theory.MultiStep a b ↔ _
  rw [stage_path (machines n) (env n) (show Pattern from a) (show Pattern from b)]
  constructor
  · intro path
    obtain ⟨k,found⟩ := (RecursiveSearch.found_iff (machines n) (env n) a b).mp path
    exact ⟨k,decide_eq_true (found k le_rfl)⟩
  · rintro ⟨k,h⟩
    have mem : (show Pattern from b) ∈ (machines n).run (env n) k (show Pattern from a) := of_decide_eq_true h
    rw [RecursiveSearch.run_exact (machines n) (env n) k (show Pattern from a)] at mem
    obtain ⟨d,_,inLayer⟩ := List.mem_flatMap.mp mem
    exact RecursiveSearch.layer_sound (machines n) (env n) k a d b inLayer

end Mettapedia.GSLT.Control.FilteredEvaluationSearch
