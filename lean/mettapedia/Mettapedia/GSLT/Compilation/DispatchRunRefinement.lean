module

public import Mettapedia.GSLT.Compilation.DispatchSourceResolution
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach
public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-! # Dispatch observations on the emitted Transform program

The reference operations are read in the original guest. Their answers
determine the required control checkpoints. The verifier follows complete,
singleton-successor intervals in the reread machine and checks the port
where the decision and final store are published. A successful certificate
realizes the source result and rules out every competing published result.
Failure to obtain a certificate leaves the semantic question open.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchRunRefinement
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted)
open AuthoredDispatchMachine (Derived stageName)
open DerivedEvaluator (Output)
open DispatchSourceResolution (Source Point Plan Result Resolves)
open DeterministicSegments (Interval successors successors_exact checkRoute)

structure Budget where
  premiseDepth : Nat
  serviceSteps : Nat
  machineSteps : Nat

def guest (d : Derived) (env : RelationEnv) : Source :=
  ⟨d.guest,env,d.interface,d.declaration.mode⟩

def checkpoint (out : Output) (d : Derived) : Point → Pattern
  | .scan i w => EvaluationMachineLowering.load out.code.layout d.sort (.apply (stageName d.stem "Scan" i) [w])
  | .trial i arm w =>
    let op := if d.declaration.mode == .immediate then d.interface.liveOp else d.interface.privateOp
    EvaluationMachineLowering.load out.code.layout d.sort
      (.apply (stageName d.stem "Trial" i) [.apply op [.apply arm [],w],w])

def decision (d : Derived) : Result → Pattern
  | (.pending a,w) => .apply d.wait [.apply a [],w]
  | (.exhausted,w) => .apply d.exhausted [w]
  | (.commit a answer,w) => .apply d.commit [.apply a [],answer,w]

def publish (out : Output) (d : Derived) (r : Result) : Pattern :=
  EvaluationMachineLowering.value out.code.layout d.sort (decision d r)

def visible (out : Output) (d : Derived) : Pattern → Bool
  | .apply op [_] => op == out.code.layout.done_ d.sort
  | _ => false

theorem visible_publish (out : Output) (d : Derived) (r : Result) : visible out d (publish out d r) = true := by
  simp [visible,publish,EvaluationMachineLowering.value]

theorem publish_injective (out : Output) (d : Derived) : Function.Injective (publish out d) := by
  rintro ⟨a,w⟩ ⟨b,v⟩ h
  cases a <;> cases b <;>
    simp [publish,EvaluationMachineLowering.value,decision,Derived.wait,Derived.exhausted,Derived.commit] at h ⊢ <;> grind

def route (out : Output) (env : RelationEnv) (limits : Budget) (w : Pattern) (d : Derived) (p : Plan) :=
  checkRoute (successors env out.entry.language.eraseBinderMetadata limits.premiseDepth) (visible out d)
    limits.machineSteps (publish out d p.result) (p.visits.map (checkpoint out d)) (checkpoint out d (.scan 0 w))

/-- Check only the operations called from this world, including the guard
at each visited arm and the trial selected by the declared mode. -/
def check (out : Output) (env : RelationEnv) (limits : Budget) (w : Pattern) : Option Result :=
  match out.boundary with
  | .term => none
  | .dispatch d =>
    match DispatchSourceResolution.plan (guest d env) limits.premiseDepth limits.serviceSteps d.declaration.arms 0 w with
    | none => none
    | some p => if route out env limits w d p then some p.result else none

/-- Every checked invocation has a finite forced path in the actual emitted
presentation. Every source outcome is the certified outcome. -/
theorem checked (out : Output) (env : RelationEnv) (limits : Budget) (w : Pattern)
    (d : Derived) (boundary : out.boundary = .dispatch d) (r : Result) (accepted : check out env limits w = some r) :
    (∀ y, Resolves (guest d env) d.declaration.arms w y ↔ y = r) ∧
    (∃ n ≤ (2 * d.declaration.arms.length + 1) * limits.machineSteps,
      Interval (Step env out.entry.language.eraseBinderMetadata) (visible out d) n
        (checkpoint out d (.scan 0 w)) (publish out d r)) ∧
    (∀ t, ¬ Step env out.entry.language.eraseBinderMetadata (publish out d r) t) := by
  unfold check at accepted
  rw [boundary] at accepted
  cases hp : DispatchSourceResolution.plan (guest d env) limits.premiseDepth limits.serviceSteps d.declaration.arms 0 w with
  | none => simp [hp] at accepted
  | some p =>
    simp only [hp] at accepted
    cases h : route out env limits w d p with
    | false => simp [h] at accepted
    | true =>
      obtain rfl : p.result = r := by simpa [h] using accepted
      obtain ⟨bound,source⟩ := DispatchSourceResolution.plan_exact _ _ _ _ _ _ _ hp
      obtain ⟨⟨n,le,path⟩,stop⟩ := DeterministicSegments.route_sound (fun _ _ proof => successors_exact proof) _ _ _ _ _ h
      refine ⟨source,⟨n,?_,path⟩,stop⟩
      simp only [List.length_map] at le
      exact le_trans le (Nat.mul_le_mul_right _ (by omega))

theorem reference_iff (out : Output) (env : RelationEnv) (limits : Budget) (w : Pattern) (d : Derived)
    (boundary : out.boundary = .dispatch d) {r : Result} (accepted : check out env limits w = some r) (y : Result) :
    Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) (checkpoint out d (.scan 0 w)) (publish out d y) ↔
      Resolves (guest d env) d.declaration.arms w y := by
  obtain ⟨meaning,⟨_,_,path⟩,stop⟩ := checked out env limits w d boundary r accepted
  rw [path.publication_iff stop (visible_publish out d y),meaning y]
  exact (publish_injective out d).eq_iff

/-- On the declared linear fragment, the fixed-input query and the
schematic search agree on every step, including steps on open terms.
A completed exclusion rules out publication at every execution length. -/
theorem public_exact (out : Output) (env : RelationEnv) (limits : Budget) (w : Pattern) (d : Derived)
    (boundary : out.boundary = .dispatch d) {r : Result} (accepted : check out env limits w = some r)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (provider : out.Provider env)
    (reading : enabled out.entry.language.eraseBinderMetadata)
    (y : Result) (startTyped : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty []
      (.base out.code.sort) (checkpoint out d (.scan 0 w)))
    (goalTyped : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty []
      (.base out.code.sort) (publish out d y)) :
    ((∃ depth fuel, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d y) fuel depth = .yes) ↔
      Resolves (guest d env) d.declaration.arms w y) ∧
    (∀ fuel depth, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d y) fuel depth = .no →
      ¬ Resolves (guest d env) d.declaration.arms w y) := by
  rw [← reference_iff out env limits w d boundary accepted, ← steps_eq env reading]
  exact DerivedEvaluator.equationFree_reach_exact out env provider free [] (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty)
    ⟨_,startTyped⟩ ⟨_,goalTyped⟩

end Mettapedia.GSLT.Compilation.DispatchRunRefinement
