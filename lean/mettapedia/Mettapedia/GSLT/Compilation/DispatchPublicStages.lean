module

public import Mettapedia.GSLT.Compilation.DispatchStageRuns
public import Mettapedia.GSLT.Compilation.DispatchRunRefinement
public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries

/-! # Static correctness of the public compiled dispatch

Prepare the program once, then use its qualification for any accepted input
and proposed publication. Qualification examines syntax and the emitted
rules. It never needs to enumerate possible stores or replies.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchPublicStages
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open LanguageDef.ModuleSource (ApplicationPolicy Module)
open LanguageDef.WellSorted (checkOpenPatternWellSorted checkOpenPatternWellSorted_sound FreeTypeContext)
open Control.AuthoredEvaluation (Machine deriveModule)
open DispatchSourceResolution (Result Resolves)
open DispatchRunRefinement (guest)
open EvaluationMachineLowering (load value)
open EvaluationMachineLowering.StrictExecution (initial)
open DispatchStageMachine (State wire Qualified alphabet source_reach)

structure Prepared (lib : ModuleProgram.Library) (src : Module) (text : String) (supply : List String)
    (f : AuthoredDispatchMachine.Interface) (policy : ApplicationPolicy) where
  out : DerivedEvaluator.Output
  dispatch : AuthoredDispatchMachine.Derived
  stage : Machine
  stageEntry : ModuleProgram.Entry
  emitted : DerivedEvaluator.compile lib src text supply f policy = .ok out
  selected : out.boundary = .dispatch dispatch
  reading : deriveModule lib dispatch.module_ dispatch.strategy policy = .ok stage
  read : ModuleProgram.read lib dispatch.module_ policy = .ok stageEntry
  signatures : EvaluationMachineLowering.SortedExecution.guestChecks stage stageEntry supply = true
  aligned : stageEntry.language.eraseBinderMetadata = stage.language
  frames : EvaluationMachineLowering.SortedExecution.check stage out.code.layout out.entry.language.eraseBinderMetadata dispatch.sort = true
  eqFree : out.entry.language.eraseBinderMetadata.isEquationFree = true
  qualifies : Qualified dispatch.stem (guest dispatch RelationEnv.empty) dispatch.declaration.arms stage

def prepare? (lib : ModuleProgram.Library) (src : Module) (text : String) (supply : List String)
    (f : AuthoredDispatchMachine.Interface := {}) (policy : ApplicationPolicy := .nominal) :
    Option (Prepared lib src text supply f policy) :=
  match emitted : DerivedEvaluator.compile lib src text supply f policy with
  | .error _ => none
  | .ok out =>
    match selected : out.boundary with
    | .term => none
    | .dispatch d =>
      match reading : deriveModule lib d.module_ d.strategy policy, read : ModuleProgram.read lib d.module_ policy with
      | .ok stage,.ok entry =>
        if sg : EvaluationMachineLowering.SortedExecution.guestChecks stage entry supply = true then
          if aligned : entry.language.eraseBinderMetadata = stage.language then
            if frames : EvaluationMachineLowering.SortedExecution.check stage out.code.layout out.entry.language.eraseBinderMetadata d.sort = true then
              if free : out.entry.language.eraseBinderMetadata.isEquationFree = true then
                if qualifies : DispatchStageMachine.check d.stem (guest d RelationEnv.empty) d.declaration.arms stage = true then
                  some ⟨out,d,stage,entry,emitted,selected,reading,read,sg,aligned,frames,free,(DispatchStageMachine.check_iff ..).mp qualifies⟩
                else none
              else none
            else none
          else none
        else none
      | _,_ => none

namespace Prepared
variable {lib : ModuleProgram.Library} {src : Module} {text : String} {supply : List String}
    {f : AuthoredDispatchMachine.Interface} {policy : ApplicationPolicy} (b : Prepared lib src text supply f policy)

def start (w : Pattern) := load b.out.code.layout b.dispatch.sort (wire b.dispatch.stem (.scan 0 w))
def goal (r : Result) := value b.out.code.layout b.dispatch.sort (wire b.dispatch.stem (.done_ r))

def acceptsStore (w : Pattern) : Bool :=
  let g := b.out.entry.language.eraseBinderMetadata
  EvaluationMachineLowering.RootExecution.ranked (alphabet b.dispatch.guest) false w &&
    checkOpenPatternWellSorted b.stage.language FreeTypeContext.empty [] (.base b.dispatch.sort) (wire b.dispatch.stem (.scan 0 w)) &&
    checkOpenPatternWellSorted g FreeTypeContext.empty [] (.base b.out.code.sort) (b.start w)

def accepts (w : Pattern) (r : Result) : Bool := b.acceptsStore w &&
  checkOpenPatternWellSorted b.out.entry.language.eraseBinderMetadata FreeTypeContext.empty [] (.base b.out.code.sort) (b.goal r)

theorem start_port (w : Pattern) : b.start w = DispatchRunRefinement.checkpoint b.out b.dispatch (.scan 0 w) := by
  simp [start,DispatchRunRefinement.checkpoint,wire,State.parts,DispatchStageMachine.Head.suffix,
    AuthoredDispatchMachine.stageName,String.append_assoc]

theorem publication_port (r : Result) : b.goal r = DispatchRunRefinement.publish b.out b.dispatch r := by
  obtain ⟨o,w⟩ := r
  cases o <;> rfl

theorem source_origin :
    AuthoredDispatchMachine.Written text b.dispatch.declaration ∧
      LanguageDef.ModuleSource.elaborate lib src policy = .ok b.dispatch.guest ∧ b.dispatch.interface = f :=
  DerivedEvaluator.dispatch_origin b.emitted b.selected

theorem empty_provider : b.out.Provider RelationEnv.empty := by
  refine fun _ => ⟨?_,Uniform.EquationRules.Controls.empty_dataRows _⟩
  intro rel req rows tys signature member
  cases member

theorem empty_rows : b.stageEntry.SortedRows RelationEnv.empty := by
  intro rel req row ts sig member
  cases member

/-- The installed evaluator executes the fixed-input rules. Its service
calls are interpreted by the schematic judgment of the original guest. -/
theorem reference_value (w : Pattern) (r : Result) (accepted : b.acceptsStore w = true) :
    Relation.ReflTransGen (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata)
      (b.start w) (b.goal r) ↔ Resolves (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w r := by
  obtain ⟨⟨object,typed⟩,_⟩ := (by simpa only [acceptsStore,Bool.and_eq_true] using accepted : _ ∧ _)
  let run := EvaluationMachineLowering.SortedExecution.realization b.read b.aligned b.signatures b.frames
    RelationEnv.empty RelationEnv.empty b.empty_rows
  let input := wire b.dispatch.stem (.scan 0 w)
  let result := wire b.dispatch.stem (.done_ r)
  have live : run.Invariant (initial b.stage input) := ⟨trivial,checkOpenPatternWellSorted_sound typed⟩
  have value_ : b.stage.spec.declaration.isValue result = true := DispatchStageMachine.done_value b.qualifies r
  exact (run.value_iff live result).trans ((and_iff_left value_).trans (source_reach b.qualifies w object r))

open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)

theorem schematic_value (w : Pattern) (r : Result) (accepted : b.acceptsStore w = true)
    (reading : enabled b.out.entry.language.eraseBinderMetadata) :
    Relation.ReflTransGen (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata)
      (b.start w) (b.goal r) ↔ Resolves (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w r := by
  rw [← steps_eq RelationEnv.empty reading]
  exact b.reference_value w r accepted

/-- This equivalence applies to cyclic and unbounded computations. A
bounded negative is used only when the compiled observer certifies it. -/
theorem reach_iff (w : Pattern) (r : Result) (accepted : b.accepts w r = true) :
    ((∃ depth fuel, b.out.target.reach RelationEnv.empty [] (b.start w) (b.goal r) fuel depth = .yes) ↔
      Resolves (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w r) ∧
    (∀ fuel depth, b.out.target.reach RelationEnv.empty [] (b.start w) (b.goal r) fuel depth = .no →
      ¬ Resolves (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w r) := by
  obtain ⟨source,atGoal⟩ := Bool.and_eq_true_iff.mp accepted
  have atStart := (Bool.and_eq_true_iff.mp source).2
  have yesno := DerivedEvaluator.equationFree_reach_exact b.out RelationEnv.empty b.empty_provider b.eqFree []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty)
    ⟨_,checkOpenPatternWellSorted_sound atStart⟩ ⟨_,checkOpenPatternWellSorted_sound atGoal⟩
  have exactPath := b.reference_value w r source
  exact ⟨yesno.1.trans exactPath,fun f d h yes => yesno.2 f d h (exactPath.mpr yes)⟩

/-- On the uniform backend, source success already entails target typing.
A client need only qualify the input to realize every eventual publication. -/
theorem realize (w : Pattern) (r : Result) (accepted : b.acceptsStore w = true)
    (uniform : b.out.installed.backend = .uniform)
    (found : Resolves (guest b.dispatch RelationEnv.empty) b.dispatch.declaration.arms w r) :
    ∃ depth fuel, b.out.target.reach RelationEnv.empty [] (b.start w) (b.goal r) fuel depth = .yes := by
  have std : ModuleProgram.compileAt [] b.out.code.module_ (.base b.out.code.sort) b.out.names = .ok b.out.target := by
    simpa only [ModuleProgram.compileAt,b.out.read,uniform,DerivedEvaluator.Certifies] using DerivedEvaluator.compiled_target b.out
  have read := ((ModuleProgram.compileAt_iff ..).mp std).1
  have same := Except.ok.inj (read.symm.trans b.out.read)
  have rows : b.out.target.entry.SortedRows RelationEnv.empty := by
    intro rel req row ts sig member
    cases member
  have initially := checkOpenPatternWellSorted_sound (Bool.and_eq_true_iff.mp accepted).2
  have path := (b.reference_value w r accepted).mpr found
  have preserve {t : Pattern} (run : Relation.ReflTransGen (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.Step
      RelationEnv.empty b.out.entry.language.eraseBinderMetadata) (b.start w) t) :
      LanguageDef.WellSorted.OpenPatternWellSorted b.out.entry.language.eraseBinderMetadata FreeTypeContext.empty
        [] (.base b.out.code.sort) t := by
    induction run with
    | refl => exact initially
    | tail _ step typed =>
      rw [← same] at typed step ⊢
      exact LanguageDef.SortedRewriting.sortedStep_preserves ((ModuleProgram.referenceStep_iff_sorted std
        RelationEnv.empty rows [] LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty typed).mp step)
  have goalTyped := LanguageDef.WellSorted.checkOpenPatternWellSorted_complete (preserve path)
  exact ((b.reach_iff w r (Bool.and_eq_true_iff.mpr ⟨accepted,goalTyped⟩)).1).mpr found

end Prepared
end Mettapedia.GSLT.Compilation.DispatchPublicStages
