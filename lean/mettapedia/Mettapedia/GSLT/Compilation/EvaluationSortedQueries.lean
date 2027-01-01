module

public import Mettapedia.GSLT.Compilation.EvaluationSortedRuns
public import Mettapedia.GSLT.Compilation.EvaluationStrictQueries

/-! # Public reachability for an evaluator with many-sorted strict operands

An ordinary module read is shared by the independent checks at each occurring
guest result sort. The root sort remains fixed for the user query while the
active object may switch sorts at every nested strict position.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Report deriveModule)
open Mettapedia.Machines.Refocusing (State Context Configuration)
open LanguageDef.WellSorted (checkOpenPatternWellSorted checkOpenPatternWellSorted_sound FreeTypeContext)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open StrictExecution (Node Local initial)
open BindingExecution (Object)

structure Prepared (lib : ModuleProgram.Library) (source : Module) (text sort : String)
    (supply : List String) (policy : ApplicationPolicy) where
  machine : Machine
  guest : ModuleProgram.Entry
  out : DerivedEvaluator.Output
  derived : deriveModule lib source text policy = .ok machine
  read : ModuleProgram.read lib source policy = .ok guest
  sorted : guestChecks machine guest supply = true
  emitted : DerivedEvaluator.compile lib source text supply {} policy = .ok out
  same : guest.language.eraseBinderMetadata = machine.language
  rows : check machine out.code.layout out.entry.language.eraseBinderMetadata sort = true
  free : out.entry.language.eraseBinderMetadata.isEquationFree = true

/-- Check the guest sorts and the concrete control rows produced from the
same authored source and strategy text. -/
def prepare? (lib : ModuleProgram.Library) (source : Module) (text sort : String) (supply : List String)
    (policy : ApplicationPolicy := .nominal) : Option (Prepared lib source text sort supply policy) :=
  match hM : deriveModule lib source text policy,
        hG : ModuleProgram.read lib source policy,
        hO : DerivedEvaluator.compile lib source text supply {} policy with
  | .ok machine, .ok guest, .ok out =>
    if sorted : guestChecks machine guest supply = true then
      if same : guest.language.eraseBinderMetadata = machine.language then
        if rows : check machine out.code.layout out.entry.language.eraseBinderMetadata sort = true then
          if free : out.entry.language.eraseBinderMetadata.isEquationFree = true then
            some ⟨machine,guest,out,hM,hG,sorted,hO,same,rows,free⟩
          else none
        else none
      else none
    else none
  | _,_,_ => none

namespace Prepared
variable {lib : ModuleProgram.Library} {source : Module} {text sort : String} {supply : List String}
variable {policy : ApplicationPolicy} (p : Prepared lib source text sort supply policy)

def acceptsEndpoint (start endpoint : Pattern) : Bool :=
  let checkWire := checkOpenPatternWellSorted p.out.entry.language.eraseBinderMetadata FreeTypeContext.empty
    [] (.base p.out.code.sort)
  checkOpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start &&
    checkWire (load p.out.code.layout sort start) && checkWire endpoint

def accepts (start goal : Pattern) : Bool := p.acceptsEndpoint start (value p.out.code.layout sort goal)

private theorem emptyRows : p.guest.SortedRows RelationEnv.empty := by
  intro rel req row ts sig member
  cases member

private theorem queried (start endpoint : Pattern) (ok : p.acceptsEndpoint start endpoint = true) :
    let reached := Relation.ReflTransGen (Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata)
      (load p.out.code.layout sort start) endpoint
    Object p.machine.language sort start ∧
    ((∃ depth fuel, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start) endpoint fuel depth = .yes) ↔ reached) ∧
    (∀ fuel depth, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start) endpoint fuel depth = .no → ¬ reached) := by
  obtain ⟨⟨sourceTyped,atStart⟩,atGoal⟩ := (by simpa only [acceptsEndpoint,Bool.and_eq_true] using ok : _ ∧ _)
  have provider : p.out.Provider RelationEnv.empty := by
    refine fun _ => ⟨?_,Uniform.EquationRules.Controls.empty_dataRows _⟩
    intro rel req row ts sig member
    cases member
  exact ⟨checkOpenPatternWellSorted_sound sourceTyped,DerivedEvaluator.equationFree_reach_exact p.out RelationEnv.empty provider
    p.free [] (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty)
    ⟨_,checkOpenPatternWellSorted_sound atStart⟩ ⟨_,checkOpenPatternWellSorted_sound atGoal⟩⟩

/-- Exact finite reachability of all represented control states, with
the complete typed stack retained at each endpoint. -/
theorem reaches_iff (env targetEnv : RelationEnv) (sorted : p.guest.SortedRows env)
    {start : Pattern} (well : Object p.machine.language sort start) (w : Pattern) :
    Relation.ReflTransGen (Step targetEnv p.out.entry.language.eraseBinderMetadata) (load p.out.code.layout sort start) w ↔
      ∃ node, Relation.ReflTransGen (Local p.machine env) (initial p.machine start) node ∧
        Typed p.machine sort node ∧ w = wire p.machine p.out.code.layout sort node := by
  let run := realization p.read p.same p.sorted p.rows env targetEnv sorted
  exact run.reaches_iff (show run.Invariant (initial p.machine start) from ⟨trivial,well⟩) w

/-- The published Transform reach query can inspect any well-sorted
intermediate configuration, including its precise mixed-sort continuation. -/
theorem closed_endpoint_iff (start endpoint : Pattern) (ok : p.acceptsEndpoint start endpoint = true) :
    let witness := ∃ q, Relation.ReflTransGen (Local p.machine RelationEnv.empty) (initial p.machine start) q ∧
      Typed p.machine sort q ∧ endpoint = wire p.machine p.out.code.layout sort q
    ((∃ depth fuel, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start) endpoint fuel depth = .yes) ↔ witness) ∧
    (∀ fuel depth, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start) endpoint fuel depth = .no → ¬ witness) := by
  obtain ⟨typed,yes,no⟩ := p.queried start endpoint ok
  have law := p.reaches_iff RelationEnv.empty RelationEnv.empty p.emptyRows typed endpoint
  exact ⟨yes.trans law,fun f d h w => no f d h (law.mpr w)⟩

/-- Reflection of every finite intermediate endpoint, and the original source
path to its readback, both hold for every admitted relation provider. -/
theorem reflected_endpoint (env targetEnv : RelationEnv) (sorted : p.guest.SortedRows env)
    {start w : Pattern} (well : Object p.machine.language sort start)
    (reached : Relation.ReflTransGen (Step targetEnv p.out.entry.language.eraseBinderMetadata)
      (load p.out.code.layout sort start) w) :
    ∃ node, w = wire p.machine p.out.code.layout sort node ∧ Object p.machine.language sort (Node.readback p.machine node) ∧
      Relation.ReflTransGen (SourceStep env p.machine.language p.machine.spec) start (Node.readback p.machine node) ∧
      Relation.ReflTransGen (fun a b => b ∈ ((p.machine.strategy env).machine ()).step a)
        (Configuration.search (.eval start .nil)) (Node.configuration p.machine node) := by
  let run := realization p.read p.same p.sorted p.rows env targetEnv sorted
  obtain ⟨node,wire,typed,sourcePath,machinePath⟩ := run.reflected_endpoint
    (show run.Invariant (initial p.machine start) from ⟨trivial,well⟩) reached
  exact ⟨node,wire,typed_readback p.rows node typed,sourcePath,machinePath⟩

/-- An infinite execution must make genuine guest contractions at the
active operand sort arbitrarily far along the run. -/
theorem recurring_contractions (env targetEnv : RelationEnv) (sorted : p.guest.SortedRows env)
    {start : Pattern} (well : Object p.machine.language sort start) (trace : Nat → Pattern)
    (init : trace 0 = load p.out.code.layout sort start)
    (moves : ∀ i, Step targetEnv p.out.entry.language.eraseBinderMetadata (trace i) (trace (i+1))) (offset : Nat) :
    ∃ j ≥ offset, ∃ (i : (StrictExecution.Sig p.machine).Kind) (ctx : StrictExecution.Frames p.machine i)
      (r : (StrictExecution.Sig p.machine).Redex i) (u : Pattern),
      trace j = wire p.machine p.out.code.layout sort (.ready ctx r) ∧
      trace (j+1) = wire p.machine p.out.code.layout sort (.scanning (.eval u ctx)) ∧ Step env p.machine.language r.1 u := by
  let sys := realization p.read p.same p.sorted p.rows env targetEnv sorted
  have valid : sys.Invariant (initial p.machine start) := ⟨trivial,well⟩
  obtain ⟨j,after',a,b,here,there,phase,act⟩ := sys.recurring_contractions valid trace init moves offset
  cases a with
  | scanning | done => contradiction
  | ready ctx r =>
    cases act with
    | contract takes => exact ⟨j,after',_,ctx,r,_,here,there,(StrictExecution.contract_guest p.machine env r _).mp takes⟩

theorem closed_value_iff (start goal : Pattern) (ok : p.accepts start goal = true) :
    let sourceValue := Relation.ReflTransGen (SourceStep RelationEnv.empty p.machine.language p.machine.spec) start goal ∧
      p.machine.spec.declaration.isValue goal = true
    ((∃ depth fuel, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start)
      (value p.out.code.layout sort goal) fuel depth = .yes) ↔ sourceValue) ∧
    (∀ fuel depth, p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort start)
      (value p.out.code.layout sort goal) fuel depth = .no → ¬ sourceValue) := by
  obtain ⟨typed,yes,no⟩ := p.queried start (value p.out.code.layout sort goal) ok
  let sys := realization p.read p.same p.sorted p.rows RelationEnv.empty RelationEnv.empty p.emptyRows
  have valid : sys.Invariant (initial p.machine start) := ⟨trivial,typed⟩
  have law := sys.value_iff valid goal
  exact ⟨yes.trans law,fun f d h w => no f d h (law.mpr w)⟩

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
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
