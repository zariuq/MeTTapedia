module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-! # Fair finite-prefix queries over recursive data evaluation

The public answer-demand scheduler walks one breadth-first frontier at a time.
Each occurrence keeps its guest-witness word in reverse order until publication.
A visible value can be shared by several derivations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.StructuralValues (State publications next Evaluates)
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Control.FairOccurrenceEnumeration (layer batch prefixAnswers status)

abbrev Thread := List Witness × State Control.TermView.ofPattern

def Program.advance (p : Program) (env : Engine.RelationEnv) (thread : Thread) : List Thread :=
  (next (p.code.strategy p.language env) p.scan thread.2).map
    (fun (events,q) => (events.reverse ++ thread.1,q))

def publish : Thread → Option (List Witness × Pattern)
  | (revEvents,.ret v []) => some (revEvents.reverse,v)
  | _ => none

def Program.ask (p : Program) (env : Engine.RelationEnv) (t : Pattern) (rounds : Nat) (q : AnswerDemand) :=
  q.run (p.advance env) publish rounds [([], .run (.eval t) [])]

def extend (revEvents : List Witness) (a : List Witness × Pattern) :=
  (revEvents.reverse ++ a.1,a.2)

/-- The whole ordered reporting layer equals the list of source-machine
publications at its depth, with the witness history of each live branch. -/
theorem batch_forest (p : Program) (env : Engine.RelationEnv) (roots : List Thread) (n : Nat) :
    batch (p.advance env) publish roots n = roots.flatMap fun (h,q) =>
      (publications (p.code.strategy p.language env) p.scan n q).map (extend h) := by
  induction n generalizing roots with
  | zero =>
    simp only [batch,layer]
    induction roots with
    | nil => rfl
    | cons hd rest ih =>
      obtain ⟨h,q⟩ := hd
      cases q with
      | run => simp [List.filterMap_cons,publish,publications,ih]
      | ret v k => cases k <;> simp [List.filterMap_cons,publish,publications,extend,ih]
  | succ n ih =>
    rw [batch,← AnswerDemand.layer_shift]
    change batch _ _ _ n = _
    rw [ih,List.flatMap_assoc]
    apply List.flatMap_congr
    rintro ⟨revHistory,q⟩ _
    simp only [Program.advance,List.flatMap_map,publications,List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨events,r⟩ _
    simp [extend,List.map_map,Function.comp_def,List.append_assoc]

theorem batch_single (p : Program) (env : Engine.RelationEnv) (t : Pattern) (n : Nat) :
    batch (p.advance env) publish [([], .run (.eval t) [])] n =
      publications (p.code.strategy p.language env) p.scan n (.run (.eval t) []) := by
  rw [batch_forest]
  have unit : extend [] = id := by funext a; cases a; simp [extend]
  simp [unit]

theorem Program.ask_exact (p : Program) (env : Engine.RelationEnv) (t : Pattern) (n : Nat) (q : AnswerDemand) :
    p.ask env t n q = q.observe ((List.range n).flatMap (fun depth =>
        publications (p.code.strategy p.language env) p.scan depth (.run (.eval t) [])))
      (status (p.advance env) [([], .run (.eval t) [])] n) := by
  simp only [Program.ask,AnswerDemand.run_exact,prefixAnswers]
  rw [funext (batch_single p env t)]

/-- Every finite returning source derivation eventually appears even in
the presence of an infinite sibling. Every reported witness is a source derivation. -/
theorem Program.fair (p : Program) (env : Engine.RelationEnv) (t v : Pattern) (w : List Witness) :
    (∃ rounds, (w,v) ∈ (p.ask env t rounds .all).answers) ↔
      Evaluates (p.code.strategy p.language env) (.eval t) w v := by
  rw [← p.answers env]
  simp only [Program.ask_exact,AnswerDemand.observe,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨n,d,_,reported⟩
    exact ⟨d,reported⟩
  · rintro ⟨d,reported⟩
    exact ⟨d+1,d,Nat.lt_succ_self _,reported⟩

open LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted checkOpenPatternWellSorted
  checkOpenPatternWellSorted_eq_true_iff)

/-- The selected theory checks the entered term before any observer runs,
including a request for zero answers. -/
def withInput {A : Type} (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (key : String)
    (free : FreeTypeContext) (bound : List TypeExpr) (sort : TypeExpr) (t : Pattern) (theoryName : Option String)
    (observe : Program → A) : Except String A := do
  let p ← compileLocal lib d key theoryName
  if checkOpenPatternWellSorted p.language free bound sort t then return observe p
  else throw s!"input does not inhabit the selected sort and context: {reprStr sort}"

theorem withInput_iff {A : Type} {lib : ModuleProgram.Library} {d : LanguageDef.ModuleSource.Document} {key : String}
    {free : FreeTypeContext} {bound sort t theoryName} (observe : Program → A) (answer : A) :
    withInput lib d key free bound sort t theoryName observe = .ok answer ↔
      ∃ p, compileLocal lib d key theoryName = .ok p ∧ OpenPatternWellSorted p.language free bound sort t ∧ observe p = answer := by
  cases h : compileLocal lib d key theoryName with
  | error why => simp [withInput,h,bind,Except.bind]
  | ok p =>
    by_cases valid : checkOpenPatternWellSorted p.language free bound sort t = true <;>
      simp [withInput,h,valid,←checkOpenPatternWellSorted_eq_true_iff,bind,Except.bind,pure,Except.pure,throw]

def askLocal (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (key : String)
    (env : Engine.RelationEnv) (free : FreeTypeContext) (bound : List TypeExpr) (sort : TypeExpr)
    (t : Pattern) (rounds : Nat) (q : AnswerDemand) (theoryName : Option String := none) :=
  withInput lib d key free bound sort t theoryName (fun p => p.ask env t rounds q)

theorem askLocal_iff {lib : ModuleProgram.Library} {d : LanguageDef.ModuleSource.Document} {key : String}
    {env : Engine.RelationEnv} {free : FreeTypeContext} {bound sort t rounds q theoryName answers} :
    askLocal lib d key env free bound sort t rounds q theoryName = .ok answers ↔
      ∃ p, compileLocal lib d key theoryName = .ok p ∧ OpenPatternWellSorted p.language free bound sort t ∧
        p.ask env t rounds q = answers := withInput_iff _ _

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
