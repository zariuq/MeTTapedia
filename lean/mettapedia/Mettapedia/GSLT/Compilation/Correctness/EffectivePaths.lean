module

public import Mettapedia.GSLT.Compilation.Correctness.ListedExecution

/-!
# Effective paths in filtered families of operational theories

A stage enumerates the terms reachable from a given term. It can use
its own representation, presentation of internal calls, and search
algorithm. A map has to preserve finite paths. The combined search
does not identify the algorithms or their witnesses.

To search for an observable result from one input, it suffices to
cover the arrows out of its stage. Comparing two inputs calls for
common stages covering their cospans. Only the latter search compares
two local representatives for equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.EffectivePaths

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Control.FairOccurrenceEnumeration (Enumerates)
open Control.FilteredEvaluationSearch (Probe Cofinal)
open OpenTypingSearch (Test)

universe u

structure Search (S : GSLT.{u}) where
  results : Nat → S.Term → List S.Term
  exactAt : ∀ x, Enumerates (fun b => results b x) (S.MultiStep x)

def ofClosure (S : GSLT.{u}) (ends : Nat → S.Term → List S.Term)
    (correct : ∀ x, Enumerates (fun b => ends b x) (S.closure.Step x)) : Search S.closure where
  results := ends
  exactAt x := ⟨fun b y h => (closure_path_iff S).mpr ((correct x).sound b y h),
    fun y h => (correct x).complete y ((closure_path_iff S).mp h)⟩

def listed (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (showing : PresentedCalls.Present) (hints : List Pattern) :
    Search (ListedExecution.source showing env lang).closure :=
  ofClosure _ (ListedExecution.paths showing env lang hints)
    (ListedExecution.paths_exact showing env lang hints)

def ordinary (stage : FilteredExecution.Stage) (hints : List Pattern) : Search stage.source.closure :=
  ofClosure _ (FairExecution.paths stage hints) (FairExecution.paths_exact stage hints)

def Search.inspect {S : GSLT.{u}} (e : Search S) (x : S.Term) {P : S.Term → Prop}
    (see : ∀ y, Test (P y)) : Test (∃ y, S.MultiStep x y ∧ P y) where
  run n := (e.results n x).any fun y => (see y).run n
  sound n hit := by
    obtain ⟨y,mem,ok⟩ := List.any_eq_true.mp hit
    exact ⟨y,(e.exactAt x).sound n y mem,(see y).sound n ok⟩
  complete := by
    rintro ⟨y,run,ok⟩
    obtain ⟨i,h⟩ := (e.exactAt x).complete y run
    obtain ⟨j,g⟩ := (see y).complete ok
    exact ⟨max i j,fun n le => List.any_eq_true.mpr ⟨y,h n (by omega),g n (by omega)⟩⟩

def Search.connect {S : GSLT.{u}} (e : Search S) [DecidableEq S.Term] (x y : S.Term) :
    Test (S.MultiStep x y) :=
  (e.inspect x (fun z => Test.exactTest (z = y))).via (by simp)

/-- A finite batch can contain several alternative routes, including
repetitions, at one index. Give all of them the same remaining depth. -/
def diagonal {α : Type u} (batch : Nat → List α) {P : α → Prop}
    (check : ∀ p, Test (P p)) : Test (∃ i p, p ∈ batch i ∧ P p) where
  run n := (List.range (n+1)).any fun i => (batch i).any fun p => (check p).run (n-i)
  sound n hit := by
    obtain ⟨i,_,hit⟩ := List.any_eq_true.mp hit
    obtain ⟨p,h,yes⟩ := List.any_eq_true.mp hit
    exact ⟨i,p,h,(check p).sound _ yes⟩
  complete := by
    rintro ⟨i,p,h,ok⟩
    obtain ⟨d,hd⟩ := (check p).complete ok
    exact ⟨i+d,fun n le => List.any_eq_true.mpr ⟨i,List.mem_range.mpr (by omega),
      List.any_eq_true.mpr ⟨p,h,hd (n-i) (by omega)⟩⟩⟩

variable {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : J ⥤ OperationalTheory.{u}) (search : ∀ j, Search (D.obj j).theory)
    {i j : J}

def Common (probes : Nat → List (Probe i j)) :=
  ∀ c : Probe i j, ∃ n p, p ∈ probes n ∧ ∃ f : c.stage ⟶ p.stage,
    c.first ≫ f = p.first ∧ c.second ≫ f = p.second

omit [IsFilteredOrEmpty J] in
theorem common_of_cofinal {probes : Nat → Option (Probe i j)} (h : Cofinal probes) :
    Common (fun n => (probes n).toList) := by
  intro c
  obtain ⟨n,p,hit,rest⟩ := h c
  exact ⟨n,p,by simp [hit],rest⟩

def between [∀ k, DecidableEq (D.obj k).theory.Term]
    {probes : Nat → List (Probe i j)} (covers : Common probes)
    (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term) :
    Test ((theory D).MultiStep (inject D i x) (inject D j y)) :=
  (diagonal probes fun p => (search p.stage).connect
    ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y)).via (by
      rw [Control.FilteredEvaluationSearch.between]
      constructor
      · rintro ⟨_,p,_,path⟩
        exact ⟨p.stage,p.first,p.second,path⟩
      · rintro ⟨k,f,g,path⟩
        obtain ⟨n,p,hit,u,hf,hg⟩ := covers ⟨k,f,g⟩
        change f ≫ u = p.first at hf
        change g ≫ u = p.second at hg
        refine ⟨n,p,hit,?_⟩
        rw [← hf,← hg,D.map_comp,D.map_comp]
        exact carryPath (D.map u) path)

structure Visit {K : Type u} [SmallCategory K] (i : K) where
  stage : K
  route : i ⟶ stage

def Covers {K : Type u} [SmallCategory K] {start : K}
    (visits : Nat → List (Visit start)) : Prop :=
  ∀ k (f : start ⟶ k), ∃ n v, v ∈ visits n ∧ ∃ g : k ⟶ v.stage, f ≫ g = v.route

omit [IsFilteredOrEmpty J] in
theorem covers_of_common {probes : Nat → List (Probe i i)} (h : Common probes) :
    Covers (fun n => (probes n).map fun p => ⟨p.stage,p.first⟩) := by
  intro k f
  obtain ⟨n,p,hit,g,e,_⟩ := h ⟨k,f,f⟩
  exact ⟨n,_,List.mem_map.mpr ⟨p,hit,rfl⟩,g,e⟩

def observe {visits : Nat → List (Visit i)} (covers : Covers visits)
    (φ : EquationPredicate (theory D)) (see : ∀ k y, Test (φ.val (inject D k y)))
    (x : (D.obj i).theory.Term) :
    Test ((semanticReach (theory D) φ).val (inject D i x)) :=
  (diagonal visits fun v =>
    (search v.stage).inspect ((D.map v.route).mapTerm x) (see v.stage)).via (by
      constructor
      · rintro ⟨_,p,_,y,run,detected⟩
        exact ⟨_,(multiStep_from_stage_iff D x _).mpr ⟨p.stage,p.route,y,run,rfl⟩,detected⟩
      · rintro ⟨last,path,seen⟩
        obtain ⟨k,f,y,localPath,rfl⟩ := (multiStep_from_stage_iff D x last).mp path
        obtain ⟨n,v,hit,g,comp⟩ := covers k f
        refine ⟨n,v,hit,(D.map g).mapTerm y,?_,?_⟩
        · rw [← comp,D.map_comp]
          exact carryPath (D.map g) localPath
        · exact (inject_along D g y) ▸ seen)

#print axioms listed
#print axioms ordinary
#print axioms between
#print axioms observe

end Mettapedia.GSLT.Compilation.Correctness.EffectivePaths
