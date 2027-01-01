module

public import Mettapedia.GSLT.Control.AuthoredEvaluationStrategy
public import Mettapedia.GSLT.Core.LanguageClasses
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-! # Deriving a frame machine for evaluation over finite reference-rule scans

The source relation closes the presentation's reference steps modulo equations
under the declared evaluation contexts. Its values are terminal. In an
equation-free presentation whose premises never call the language step, a
single rule scan is complete, including freshness, queries, quantified
premises and declared occurrence substitutions. The machine retains source
rule order and the multiplicity of instantiations in each scan.

This module supplies the declaration, root-contraction and refocusing stages
for this family. Nontrivial equational search and recursive premise service
need further execution policies at the root-contraction boundary.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.Machines.Refocusing
open Mettapedia.GSLT.LanguageClasses (NoStepPremises asksStep stepsAt_succ_eq_one stepModulo_iff_step)

def Root (env : RelationEnv) (lang : LanguageDef.Source) (spec : Spec) (t u : Pattern) : Prop :=
  spec.declaration.isValue t = false ∧ OnePass.StepModulo env lang t u

def SourceStep (env : RelationEnv) (lang : LanguageDef.Source) (spec : Spec) :=
  Declaration.Lowered spec.declaration (Root env lang spec)

/-- Source conditions for the finite reference-rule scan, independent of the
machine and of its successful derivation. -/
structure RuleScanClass (lang : LanguageDef.Source) (spec : Spec) : Prop where
  valid : lang.validate = []
  strategy : WellScoped lang spec
  equationFree : lang.isEquationFree = true
  noRecursivePremise : NoStepPremises lang

inductive DerivationError where
  | source (failure : LanguageDef.ModuleSource.Error)
  | syntax (message : String)
  | invalidPresentation (errors : List ValidationError)
  | strategy (issues : List Issue)
  | equationalSearch
  | recursivePremise (rule : String)
  deriving Repr

def recursive? (lang : LanguageDef.Source) :=
  lang.rewrites.find? fun rule => rule.premises.any asksStep

theorem quiet_iff (lang : LanguageDef.Source) : recursive? lang = none ↔ NoStepPremises lang := by
  simp [recursive?,List.find?_eq_none,NoStepPremises,List.any_eq_true]

structure Machine where
  language : LanguageDef.Source
  spec : Spec
  admitted : RuleScanClass language spec

def derive (lang : LanguageDef.Source) (spec : Spec) : Except DerivationError Machine :=
  if valid : lang.validate = [] then
    if scopedOk : issues lang spec = [] then
      if eqFree : lang.isEquationFree = true then
        match quiet : recursive? lang with
        | none => .ok ⟨lang,spec,⟨valid,(issues_iff ..).mp scopedOk,eqFree,(quiet_iff _).mp quiet⟩⟩
        | some r => .error (.recursivePremise r.name)
      else .error .equationalSearch
    else .error (.strategy (issues lang spec))
  else .error (.invalidPresentation lang.validate)

theorem derive_of_class {lang : LanguageDef.Source} {spec : Spec} (h : RuleScanClass lang spec) :
    derive lang spec = .ok ⟨lang,spec,h⟩ := by
  unfold derive
  simp only [dite_eq_left h.valid,dite_eq_left ((issues_iff ..).mpr h.strategy),dite_eq_left h.equationFree]
  split
  · rfl
  · rename_i r bad
    rw [(quiet_iff _).mpr h.noRecursivePremise] at bad
    contradiction

theorem derive_iff (lang : LanguageDef.Source) (spec : Spec) (m : Machine) :
    derive lang spec = .ok m ↔ m.language = lang ∧ m.spec = spec := by
  constructor
  · unfold derive
    split <;> try simp
    split <;> try simp
    split <;> try simp
    split <;> simp
    rintro rfl
    exact ⟨rfl,rfl⟩
  · obtain ⟨ml,ms,admitted⟩ := m
    rintro ⟨rfl,rfl⟩
    exact derive_of_class admitted

theorem coverage (lang : LanguageDef.Source) (spec : Spec) :
    (∃ m, derive lang spec = .ok m) ↔ RuleScanClass lang spec := by
  constructor
  · rintro ⟨m,returned⟩
    obtain ⟨rfl,rfl⟩ := (derive_iff ..).mp returned
    exact m.admitted
  · exact fun admitted => ⟨_,derive_of_class admitted⟩

/-- The public reader uses the ordinary module elaborator and PeTTa expression reader. -/
def deriveModule (library : List (String × LanguageDef.ModuleSource.Module)) (module_ : LanguageDef.ModuleSource.Module)
    (strategyText : String) (policy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) :
    Except DerivationError Machine := do
  let lang ← (LanguageDef.ModuleSource.elaborate library module_ policy).mapError .source
  let spec ← (read strategyText).mapError .syntax
  derive lang spec

/-- Text-level coverage and readback. The source condition uses the module
elaboration, the authored field grammar, and the independent source class. -/
theorem deriveModule_iff (library : List (String × LanguageDef.ModuleSource.Module))
    (module_ : LanguageDef.ModuleSource.Module) (text : String) (policy : LanguageDef.ModuleSource.ApplicationPolicy)
    (m : Machine) :
    deriveModule library module_ text policy = .ok m ↔
      LanguageDef.ModuleSource.elaborate library module_ policy = .ok m.language ∧ Written text m.spec := by
  unfold deriveModule
  rw [← read_iff]
  cases elabbed : LanguageDef.ModuleSource.elaborate library module_ policy with
  | error err => simp [bind,Except.bind,Except.mapError]
  | ok lang =>
    cases parsed : read text with
    | error err => simp [bind,Except.bind,Except.mapError]
    | ok spec =>
      simp only [Except.mapError,bind,Except.bind,Except.ok.injEq,derive_iff]
      exact and_congr eq_comm eq_comm

theorem module_coverage (library : List (String × LanguageDef.ModuleSource.Module))
    (module_ : LanguageDef.ModuleSource.Module) (text : String) (policy : LanguageDef.ModuleSource.ApplicationPolicy) :
    (∃ m, deriveModule library module_ text policy = .ok m) ↔
      ∃ lang spec, LanguageDef.ModuleSource.elaborate library module_ policy = .ok lang ∧
        Written text spec ∧ RuleScanClass lang spec := by
  constructor
  · rintro ⟨m,returned⟩
    obtain ⟨input,strategy⟩ := (deriveModule_iff ..).mp returned
    exact ⟨_,_,input,strategy,m.admitted⟩
  · rintro ⟨l,s,input,strategy,admitted⟩
    exact ⟨⟨l,s,admitted⟩,(deriveModule_iff ..).mpr ⟨input,strategy⟩⟩

/-- Try one rule occurrence; keep its premise witnesses until the reduct is constructed. -/
def attempt (env : RelationEnv) (l : LanguageDef.Source) (redex : Pattern) (i : Nat) : List (Witness × Pattern) :=
  match l.rewrites[i]? with
  | none => []
  | some rule =>
    (matchRule rule redex).flatMap fun initial =>
      (premisesAtUsing env l (fun _ => []) (captureSites rule) initial rule.premises).filterMap fun entry =>
        (ruleReduct? rule entry.2).map fun target => (.rule i initial entry.1,target)

def candidates (l : LanguageDef.Source) (_ : Pattern) := List.range l.rewrites.length

def targets (env : RelationEnv) (l : LanguageDef.Source) (spec : Spec) (t : Pattern) (i : Nat) : List Pattern :=
  if spec.declaration.isValue t then [] else (attempt env l t i).map Prod.snd

theorem scan_order (env : RelationEnv) (l : LanguageDef.Source) (s : Spec) (t : Pattern) :
    Declaration.contracta (V := TermView.ofPattern) (candidates l) (targets env l s) t =
      if s.declaration.isValue t then [] else (stepsAt env l 1 t).map Prod.snd := by
  unfold Declaration.contracta targets candidates
  cases s.declaration.isValue t with
  | false =>
    change _ = ((List.range l.rewrites.length).flatMap (attempt env l t)).map Prod.snd
    rw [List.map_flatMap]
    rfl
  | true => simp [List.flatMap_eq_nil_iff]

theorem contract_iff (env : RelationEnv) (m : Machine) (t u : Pattern) :
    u ∈ Declaration.contracta (V := TermView.ofPattern) (candidates m.language)
        (targets env m.language m.spec) t ↔ Root env m.language m.spec t u := by
  rw [scan_order]
  unfold Root
  rw [stepModulo_iff_step m.admitted.equationFree,step_iff_exists_mem_stepsAt]
  cases h : m.spec.declaration.isValue t with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,true_and,List.mem_map]
    constructor
    · rintro ⟨⟨w,z⟩,inside,rfl⟩
      exact ⟨1,w,inside⟩
    · rintro ⟨fuel,w,inside⟩
      cases fuel with
      | zero => simp [stepsAt] at inside
      | succ k =>
        rw [stepsAt_succ_eq_one m.admitted.noRecursivePremise] at inside
        exact ⟨_,inside,rfl⟩

def Machine.strategy (m : Machine) (env : RelationEnv) :=
  m.spec.declaration.strategy m.admitted.strategy.wellFormed (candidates m.language) (targets env m.language m.spec)

def Machine.step (m : Machine) (env : RelationEnv) := ((m.strategy env).machine ()).step

theorem machine_source_step (m : Machine) (env : RelationEnv) (t u : Pattern) :
    u ∈ ((m.strategy env).source (m.spec.declaration.decompose ())).step t ↔
      SourceStep env m.language m.spec t u := by
  have roots : (fun r u => u ∈ Declaration.contracta (V := TermView.ofPattern) (candidates m.language)
      (targets env m.language m.spec) r) = Root env m.language m.spec :=
    funext fun r => funext fun u => propext (contract_iff env m r u)
  exact (Declaration.source_step_iff m.admitted.strategy.wellFormed () (fun r u hit =>
    ((contract_iff env m r u).mp hit).1) t u).trans (roots ▸ Iff.rfl)

theorem machine_blocks (m : Machine) (env : RelationEnv) :
    Mettapedia.GSLT.Distinction.BlockSimulation ((m.strategy env).source (m.spec.declaration.decompose ()))
      ((m.strategy env).machine ()) Configuration.stable ((m.strategy env).Block (m.spec.declaration.decompose ())) :=
  m.spec.declaration.blockSimulation m.admitted.strategy.wellFormed _ _ ()

theorem ordered_outcomes (m : Machine) (env : RelationEnv) (fuel : Nat) (t : Pattern) :
    let d := m.spec.declaration
    let s := m.strategy env
    ((s.source (d.decompose ())).runFrontier fuel [t]).filterMap (s.sourceOutcome (d.decompose ())) =
      ((s.saturated (d.credits m.admitted.strategy.wellFormed) ()).runFrontier fuel
        (s.entry (d.credits m.admitted.strategy.wellFormed) () t)).filterMap s.outcome :=
  m.spec.declaration.outcomes m.admitted.strategy.wellFormed _ _ () fuel t

end Mettapedia.GSLT.Control.AuthoredEvaluation
