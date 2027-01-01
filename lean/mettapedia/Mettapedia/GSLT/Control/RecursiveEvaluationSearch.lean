module

public import Mettapedia.GSLT.Control.ReferenceEvaluationMachine
public import Mettapedia.GSLT.Control.ApproximatingSearch

/-! # Evaluation search with recursive rule premises

A bound on proof depth provides a finite candidate list at each focused
redex. Every genuine root witness is included at every sufficiently large
bound. A level of the search also bounds the number of source contractions.
These two bounds yield an eventually complete positive observation for every
equation-free validated presentation with an authored evaluation strategy.
A missed candidate at a bounded layer leaves this query pending.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.RecursiveSearch
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open FairOccurrenceEnumeration (layer)
open LanguageDef.ModuleSource (Module ApplicationPolicy)

structure Family (lang : LanguageDef.Source) (spec : Spec) : Prop where
  valid : lang.validate = []
  strategy : WellScoped lang spec
  equationFree : lang.isEquationFree = true

structure Search where
  language : LanguageDef.Source
  spec : Spec
  allowed : Family language spec

def derive (lang : LanguageDef.Source) (spec : Spec) : Except DerivationError Search :=
  if v : lang.validate = [] then
    if w : issues lang spec = [] then
      if e : lang.isEquationFree = true then .ok ⟨lang,spec,v,(issues_iff ..).mp w,e⟩
      else .error .equationalSearch
    else .error (.strategy (issues lang spec))
  else .error (.invalidPresentation lang.validate)

theorem derive_iff (lang : LanguageDef.Source) (spec : Spec) (search : Search) :
    derive lang spec = .ok search ↔ search.language = lang ∧ search.spec = spec := by
  constructor
  · unfold derive
    split <;> try simp
    split <;> try simp
    split <;> simp
    rintro rfl
    exact ⟨rfl,rfl⟩
  · obtain ⟨l,s,h⟩ := search
    rintro ⟨rfl,rfl⟩
    simp [derive,h.valid,(issues_iff ..).mpr h.strategy,h.equationFree]

def readModule (library : List (String × Module)) (m : Module) (text : String)
    (policy : ApplicationPolicy := .nominal) : Except DerivationError Search := do
  let lang ← (LanguageDef.ModuleSource.elaborate library m policy).mapError .source
  let spec ← (read text).mapError .syntax
  derive lang spec

theorem read_iff (library : List (String × Module)) (m : Module) (text : String)
    (policy : ApplicationPolicy) (search : Search) :
    readModule library m text policy = .ok search ↔
      LanguageDef.ModuleSource.elaborate library m policy = .ok search.language ∧ Written text search.spec := by
  unfold readModule
  rw [← AuthoredEvaluation.read_iff]
  cases h : LanguageDef.ModuleSource.elaborate library m policy with
  | error e => simp [bind,Except.bind,Except.mapError]
  | ok l =>
    cases w : read text with
    | error err => simp [bind,Except.bind,Except.mapError]
    | ok spec =>
      simp only [Except.mapError,bind,Except.bind,Except.ok.injEq,derive_iff]
      exact and_congr eq_comm eq_comm

theorem coverage (library : List (String × Module)) (m : Module) (text : String) (policy : ApplicationPolicy) :
    (∃ s, readModule library m text policy = .ok s) ↔
      ∃ l decl, LanguageDef.ModuleSource.elaborate library m policy = .ok l ∧ Written text decl ∧ Family l decl := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨elabOk,written⟩ := (read_iff ..).mp h
    exact ⟨_,_,elabOk,written,s.allowed⟩
  · rintro ⟨l,d,e,w,h⟩
    exact ⟨⟨l,d,h⟩,(read_iff ..).mpr ⟨e,w⟩⟩

def offers (s : Search) (env : RelationEnv) (fuel : Nat) (r : Pattern) :=
  if s.spec.declaration.isValue r then [] else stepsAt env s.language fuel r

def Search.strategy (s : Search) (env : RelationEnv) (fuel : Nat) :=
  s.spec.declaration.strategy s.allowed.strategy.wellFormed (offers s env fuel)
    (fun _ entry => [entry.2])

def Search.next (s : Search) (env : RelationEnv) (fuel : Nat) (t : Pattern) : List Pattern :=
  ((s.strategy env fuel).source (s.spec.declaration.decompose ())).step t

def Approx (s : Search) (env : RelationEnv) (fuel : Nat) (r u : Pattern) : Prop :=
  s.spec.declaration.isValue r = false ∧ ∃ w, (w,u) ∈ stepsAt env s.language fuel r

private theorem choices (s : Search) (env : RelationEnv) (fuel : Nat) (r u : Pattern) :
    u ∈ Declaration.contracta (V := TermView.ofPattern) (offers s env fuel) (fun _ e => [e.2]) r ↔
      Approx s env fuel r u := by
  simp only [Declaration.contracta,List.mem_flatMap,List.mem_singleton,offers,Approx]
  cases s.spec.declaration.isValue r <;> simp

theorem next_iff (s : Search) (env : RelationEnv) (fuel : Nat) (t u : Pattern) :
    u ∈ s.next env fuel t ↔ Declaration.Lowered s.spec.declaration (Approx s env fuel) t u := by
  have eq := funext fun r => funext fun v => propext (choices s env fuel r v)
  exact (Declaration.source_step_iff s.allowed.strategy.wellFormed ()
    (fun r v h => ((choices s env fuel r v).mp h).1) t u).trans (eq ▸ Iff.rfl)

theorem one_sound (s : Search) (env : RelationEnv) {fuel : Nat} {t u : Pattern}
    (seen : u ∈ s.next env fuel t) : SourceStep env s.language s.spec t u := by
  have bounded := (next_iff ..).mp seen
  obtain ⟨kind,context,r,v,ready,⟨nv,w,member⟩,src,dst⟩ :=
    (Declaration.lowered_iff_closure s.allowed.strategy.wellFormed ()).mp bounded
  exact (Declaration.lowered_iff_closure s.allowed.strategy.wellFormed ()).mpr
    ⟨kind,context,r,v,ready,⟨nv,(LanguageClasses.stepModulo_iff_step s.allowed.equationFree).mpr
      ⟨w,stepValid_of_mem_stepsAt env s.language member⟩⟩,src,dst⟩

theorem eventually_one (s : Search) (env : RelationEnv) {t u : Pattern}
    (one : SourceStep env s.language s.spec t u) : ∃ n, ∀ b ≥ n, u ∈ s.next env b t := by
  obtain ⟨kind,context,r,v,ready,⟨nv,h⟩,src,dst⟩ :=
    (Declaration.lowered_iff_closure s.allowed.strategy.wellFormed ()).mp one
  obtain ⟨w,valid⟩ := (LanguageClasses.stepModulo_iff_step s.allowed.equationFree).mp h
  refine ⟨w.depth,fun b hb => (next_iff ..).mpr ?_⟩
  exact (Declaration.lowered_iff_closure s.allowed.strategy.wellFormed ()).mpr
    ⟨kind,context,r,v,ready,⟨nv,w,mem_stepsAt_of_stepValid env s.language valid hb⟩,src,dst⟩

/-- An empty reference list is conclusive at a focused redex when its
premise-depth check certifies that all witnesses fit the budget. -/
theorem root_complete (s : Search) (env : RelationEnv) (fuel : Nat) (r u : Pattern)
    (enoughDepth : enough env s.language fuel r = true) :
    Approx s env fuel r u ↔ Root env s.language s.spec r u := by
  simp only [Approx,Root,LanguageClasses.stepModulo_iff_step s.allowed.equationFree,
    step_iff_mem_of_enough enoughDepth,List.mem_map]
  constructor
  · rintro ⟨nv,w,h⟩
    exact ⟨nv,_,h,rfl⟩
  · rintro ⟨nv,⟨w,v⟩,h,rfl⟩
    exact ⟨nv,w,h⟩

/-- Both budgets increase on one diagonal. Testing a finite prefix never
requires deciding general recursive reachability. -/
def Search.endpoints (s : Search) (env : RelationEnv) (budget : Nat) (t : Pattern) : List Pattern :=
  (List.range (budget+1)).flatMap fun depth => layer (s.next env budget) depth [t]

private theorem enumerates_steps (s : Search) (env : RelationEnv) (x : Pattern) :
    FairOccurrenceEnumeration.Enumerates (fun b => s.next env b x) (SourceStep env s.language s.spec x) :=
  ⟨fun _ _ h => one_sound s env h,fun _ h => eventually_one s env h⟩

theorem layer_sound (s : Search) (env : RelationEnv) (b : Nat) (t : Pattern) (depth : Nat) :
    ∀ u ∈ layer (s.next env b) depth [t], Relation.ReflTransGen (SourceStep env s.language s.spec) t u :=
  FairOccurrenceEnumeration.layer_reachable (enumerates_steps s env) b t depth

theorem eventual_reach (s : Search) (env : RelationEnv) (t u : Pattern) :
    Relation.ReflTransGen (SourceStep env s.language s.spec) t u ↔
      ∃ n, ∀ b ≥ n, u ∈ s.endpoints env b t :=
  (FairOccurrenceEnumeration.endpoints_enumerate (enumerates_steps s env) t).eventually u

open Mettapedia.Machines.Refocusing
open Mettapedia.GSLT.Distinction

private theorem readbacks {g : Signature} {C : Type} {root : g.Kind}
    {strategy : BranchingStrategy g C} {decompose : g.Term → Decomposition g root}
    {terms : List g.Term} {states : List (Configuration g C root)}
    (h : List.Forall₂ (BlockSimulation.StableRelated Configuration.stable (strategy.Block decompose)) terms states) :
    states.map Configuration.readback = terms := by
  induction h with
  | nil => rfl
  | @cons t q ts qs h rest ih =>
    obtain ⟨single,stable⟩ := h
    have read : q.readback = t := by
      cases q with
      | attempt => contradiction
      | search | focus | blocked => exact (List.singleton_inj.mp single.1).symm
    simp [read,ih]

/-- At each finite depth the query actually settles the generated frame
machine and reads its configurations back to guest terms. -/
def Search.run (s : Search) (env : RelationEnv) (budget : Nat) (t : Pattern) : List Pattern :=
  let strategy := s.strategy env budget
  let credits := s.spec.declaration.credits s.allowed.strategy.wellFormed
  let settled := strategy.saturated credits ()
  let roots := strategy.entry credits () t
  (List.range (budget+1)).flatMap fun depth =>
    (layer settled.step depth roots).map Configuration.readback

theorem run_exact (s : Search) (env : RelationEnv) (budget : Nat) (t : Pattern) :
    s.run env budget t = s.endpoints env budget t := by
  let strategy := s.strategy env budget
  let credits := s.spec.declaration.credits s.allowed.strategy.wellFormed
  have unique := s.spec.declaration.unique s.allowed.strategy.wellFormed ()
  have sim := strategy.orderedSimulation credits unique
  have roots := strategy.frontiers credits unique 0 t
  exact List.flatMap_congr fun d _ => readbacks (FairOccurrenceEnumeration.layer_related sim roots d)

theorem found_iff (s : Search) (env : RelationEnv) (t u : Pattern) :
    Relation.ReflTransGen (SourceStep env s.language s.spec) t u ↔ ∃ n, ∀ b ≥ n, u ∈ s.run env b t := by
  simpa only [run_exact] using eventual_reach s env t u

inductive Verdict where
  | found | pending
  deriving Repr, DecidableEq

def ask (lib : List (String × Module)) (m : Module) (text : String) (env : RelationEnv)
    (budget : Nat) (t u : Pattern) (policy : ApplicationPolicy := .nominal) :
    Except DerivationError Verdict := do
  let search ← readModule lib m text policy
  return if u ∈ search.run env budget t then .found else .pending

end Mettapedia.GSLT.Control.AuthoredEvaluation.RecursiveSearch
