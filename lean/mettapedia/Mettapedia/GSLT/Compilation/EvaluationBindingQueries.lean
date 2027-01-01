module

public import Mettapedia.GSLT.Compilation.EvaluationBindingRuns
public import Mettapedia.GSLT.Compilation.EvaluationStrictQueries

/-! # Closed public value queries for authored binding evaluators

Preparation records the original module, the evaluation strategy text, both
public compiler results and the exact selected control rows. The caller then
supplies only closed guest terms. The decision returned by the target
runner observes eventual source value membership.

The target in this comparison is the generated table with fixed
request inputs. The source machine retains its declared reduction.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Report deriveModule)
open Mettapedia.Machines.Refocusing (State Context Configuration)
open LanguageDef.WellSorted (checkOpenPatternWellSorted checkOpenPatternWellSorted_sound FreeTypeContext)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open StrictExecution (Node Local initial)

structure Prepared (lib : ModuleProgram.Library) (source : Module) (text sort : String)
    (supply : List String) (policy : ApplicationPolicy) where
  machine : Machine
  guest : ModuleProgram.Output (.base sort)
  out : DerivedEvaluator.Output
  derived : deriveModule lib source text policy = .ok machine
  checkedGuest : ModuleProgram.compileAt lib source (.base sort) supply policy = .ok guest
  emitted : DerivedEvaluator.compile lib source text supply {} policy = .ok out
  same : guest.entry.language.eraseBinderMetadata = machine.language
  rows : check machine out.code.layout out.entry.language.eraseBinderMetadata sort = true
  free : out.entry.language.eraseBinderMetadata.isEquationFree = true

/-- Recognize the binding profile of the outputs of the two existing public
compilers. All operational decisions remain in the emitted program. -/
def prepare? (lib : ModuleProgram.Library) (source : Module) (text sort : String) (supply : List String)
    (policy : ApplicationPolicy := .nominal) : Option (Prepared lib source text sort supply policy) :=
  match hM : deriveModule lib source text policy,
        hG : ModuleProgram.compileAt lib source (.base sort) supply policy,
        hO : DerivedEvaluator.compile lib source text supply {} policy with
  | .ok machine, .ok guest, .ok out =>
    if same : guest.entry.language.eraseBinderMetadata = machine.language then
      if rows : check machine out.code.layout out.entry.language.eraseBinderMetadata sort = true then
        if free : out.entry.language.eraseBinderMetadata.isEquationFree = true then
          some ⟨machine,guest,out,hM,hG,hO,same,rows,free⟩
        else none
      else none
    else none
  | _,_,_ => none

namespace Prepared
variable {lib : ModuleProgram.Library} {source : Module} {text sort : String} {supply : List String}
variable {policy : ApplicationPolicy} (p : Prepared lib source text sort supply policy)

def accepts (start goal : Pattern) : Bool :=
  let checkWire := checkOpenPatternWellSorted p.out.entry.language.eraseBinderMetadata FreeTypeContext.empty
    [] (.base p.out.code.sort)
  checkOpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start &&
    checkWire (load p.out.code.layout sort start) && checkWire (value p.out.code.layout sort goal)

/-- Exact finite reachability of all represented control states, with
the complete typed stack retained at each endpoint. -/
theorem reaches_iff (env targetEnv : RelationEnv) (sorted : p.guest.entry.SortedRows env)
    {start : Pattern} (well : Object p.machine.language sort start) (w : Pattern) :
    Relation.ReflTransGen (Step targetEnv p.out.entry.language.eraseBinderMetadata) (load p.out.code.layout sort start) w ↔
      ∃ node, Relation.ReflTransGen (Local p.machine env) (initial p.machine start) node ∧
        Typed p.machine sort node ∧ w = Node.wire p.machine p.out.code.layout sort node := by
  let run := realization p.checkedGuest p.same p.rows env targetEnv sorted
  exact run.reaches_iff (show run.Invariant (initial p.machine start) from ⟨trivial,well⟩) w

/-- Reflection of every finite intermediate endpoint, and the original source
path to its readback, both hold for every admitted relation provider. -/
theorem reflected_endpoint (env targetEnv : RelationEnv) (sorted : p.guest.entry.SortedRows env)
    {start w : Pattern} (well : Object p.machine.language sort start)
    (reached : Relation.ReflTransGen (Step targetEnv p.out.entry.language.eraseBinderMetadata)
      (load p.out.code.layout sort start) w) :
    ∃ node, w = Node.wire p.machine p.out.code.layout sort node ∧ Object p.machine.language sort (Node.readback p.machine node) ∧
      Relation.ReflTransGen (SourceStep env p.machine.language p.machine.spec) start (Node.readback p.machine node) ∧
      Relation.ReflTransGen (fun a b => b ∈ ((p.machine.strategy env).machine ()).step a)
        (Configuration.search (.eval start .nil)) (Node.configuration p.machine node) := by
  let run := realization p.checkedGuest p.same p.rows env targetEnv sorted
  obtain ⟨node,wire,typed,sourcePath,machinePath⟩ := run.reflected_endpoint
    (show run.Invariant (initial p.machine start) from ⟨trivial,well⟩) reached
  exact ⟨node,wire,typed_readback p.rows node typed,sourcePath,machinePath⟩

theorem closed_value_iff (start goal : Pattern) (ok : p.accepts start goal = true) :
    let sourceValue := Relation.ReflTransGen (SourceStep RelationEnv.empty p.machine.language p.machine.spec) start goal ∧
      p.machine.spec.declaration.isValue goal = true
    ((∃ depth fuel, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start)
      (value p.out.code.layout sort goal) fuel depth = .yes) ↔ sourceValue) ∧
    (∀ fuel depth, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start)
      (value p.out.code.layout sort goal) fuel depth = .no → ¬ sourceValue) := by
  obtain ⟨⟨sourceTyped,atStart⟩,atGoal⟩ := (by simpa only [accepts,Bool.and_eq_true] using ok : _ ∧ _)
  have sorted : p.guest.entry.SortedRows RelationEnv.empty := by
    intro rel req row ts sig member
    cases member
  have provider : p.out.Provider RelationEnv.empty := by
    refine fun _ => ⟨?_,Uniform.EquationRules.Controls.empty_dataRows _⟩
    intro rel req row ts sig member
    cases member
  let run := realization p.checkedGuest p.same p.rows RelationEnv.empty RelationEnv.empty sorted
  have init : run.Invariant (initial p.machine start) := ⟨trivial,checkOpenPatternWellSorted_sound sourceTyped⟩
  have sourceLaw := run.value_iff init goal
  have targetLaw := DerivedEvaluator.equationFree_reach_exact p.out RelationEnv.empty provider p.free []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty)
    ⟨_,checkOpenPatternWellSorted_sound atStart⟩ ⟨_,checkOpenPatternWellSorted_sound atGoal⟩
  exact ⟨targetLaw.1.trans sourceLaw,fun fuel depth no yes => targetLaw.2 fuel depth no (sourceLaw.mpr yes)⟩

/-- The fair source answer query and the installed Transform program agree
on membership, including the meaning of a completed negative verdict. -/
theorem closed_answers_iff (start goal : Pattern) (ok : p.accepts start goal = true) :
    let seen := ∃ rounds, goal ∈ (p.machine.askAnswers RelationEnv.empty .all Report.value? rounds start).answers
    ((∃ depth fuel, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start)
      (value p.out.code.layout sort goal) fuel depth = .yes) ↔ seen) ∧
    (∀ fuel depth, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start)
      (value p.out.code.layout sort goal) fuel depth = .no → ¬ seen) := by
  have target := p.closed_value_iff start goal ok
  have sourceLaw := StrictExecution.fair_value_iff p.machine RelationEnv.empty start goal
  exact ⟨target.1.trans sourceLaw.symm,fun fuel depth no hit => target.2 fuel depth no (sourceLaw.mp hit)⟩

end Prepared
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
