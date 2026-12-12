module

public import Mettapedia.GSLT.Compilation.DispatchRunControls
import all Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.DispatchRunControls
public import Mettapedia.GSLT.Compilation.DispatchRelationalView
import all Mettapedia.GSLT.Compilation.DispatchRelationalView
public meta import Mettapedia.GSLT.Compilation.DispatchRelationalView
public import Mettapedia.GSLT.Compilation.FiniteServiceReplies
import all Mettapedia.GSLT.Compilation.FiniteServiceReplies
public meta import Mettapedia.GSLT.Compilation.FiniteServiceReplies
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.DispatchSourceResolution
import all Mettapedia.GSLT.Compilation.DispatchSourceResolution
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
/-! # The snapshot in a generated trial continuation

The first authored arm returns Miss(Written) starting from either store.
At that reply the control, active operation and private written store agree.
The continuation's saved store decides what the next arm sees under rollback.
Concrete physical checks follow the compiled guest to this internal phase
and from there to its unique terminal publication.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open GuardedResolution.DispatchMachine (Mode)
open DispatchSourceResolution (Source Result Resolves plan)
open DispatchRunRefinement (checkpoint decision publish visible)
open DeterministicSegments (firstReply follow_sound route_sound successors successors_exact checkRoute)
open AuthoredDispatchMachine (Derived stageName modeName)
open DerivedEvaluator (Output)
open Core.NonFactorization (Factors NonTrivialFiber)
open scoped LanguageDef.ModuleSource.ComputedViews
open Mettapedia.GSLT.Compilation.DispatchSourceResolution (trial_exact)
open Mettapedia.GSLT.Compilation.DispatchSourceResolution (guard_exact)

abbrev authored := DispatchRunRefinement.Controls.EffectfulDispatch.module
def language : LanguageDef := module_language_view% DispatchRunRefinement.Controls.EffectfulDispatch.language.toOption
def source (mode : Mode) : Source := ⟨language,RelationEnv.empty,{},mode⟩
/-- The reified language used by the source proofs is exactly the ordinary
elaboration of the authored file. -/
theorem source_reads (mode : Mode) :
    DispatchRunRefinement.Controls.EffectfulDispatch.language.toOption = some (source mode).language := by
  change DispatchRunRefinement.Controls.EffectfulDispatch.language.toOption = some language
  decide +kernel

def atom (key : String) : Pattern := .apply key []
def world (written : Bool) := atom (if written then "Written" else "Clean")
def readout (mode : Mode) (saved : Bool) : Result :=
  let written := mode == .immediate || saved
  (.commit "Offer" (atom (if written then "ReadWritten" else "ReadClean")),
   world (if mode == .preview then saved else true))

def afterFailure (mode : Mode) (saved : Bool) :=
  mode.isolation.afterFailure (world saved) (world true)

def serviceView (mode : Mode) (saved : Bool) :=
  ((source mode).guard 1 4 "Draft" (world saved),(source mode).trial 1 4 "Draft" (world saved))

private theorem replies (mode : Mode) (saved : Bool) :
    serviceView mode saved = (some .yes,some (none,world true)) := by
  cases mode <;> cases saved <;> decide_cbv

private theorem published_plans (mode : Mode) (saved : Bool) :
    (plan (source mode) 1 4 ["Draft","Offer"] 0 (world saved)).map (·.result) = some (readout mode saved) ∧
    (plan (source mode) 1 4 ["Offer"] 1 (afterFailure mode saved)).map (·.result) = some (readout mode saved) := by
  cases mode <;> cases saved <;> decide_cbv

private theorem resolved {src : Source} {arms : List String} {i : Nat} {w : Pattern} {r : Result}
    (result : (plan src 1 4 arms i w).map (·.result) = some r) (candidate : Result) :
    Resolves src arms w candidate ↔ candidate = r := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp result
  exact (DispatchSourceResolution.plan_exact src 1 4 arms i w p h).2 candidate

/-- At the intermediate service boundary, these are the actual first guest
replies and all possible final guest outcomes, for either initial store. -/
theorem authored_residual (mode : Mode) (saved : Bool) :
    let s := source mode
    firstReply (Step s.env s.language) s.guardReply (s.guardTerm "Draft" (world saved)) .yes ∧
    firstReply (Step s.env s.language) s.trialReply (s.trialTerm "Draft" (world saved)) (none,world true) ∧
    ∀ r, (Resolves s ["Draft","Offer"] (world saved) r ↔ r = readout mode saved) ∧
      (Resolves s ["Offer"] (afterFailure mode saved) r ↔ r = readout mode saved) := by
  have reply := replies mode saved
  have plans := published_plans mode saved
  have g : (source mode).guard 1 4 "Draft" (world saved) = some .yes := congrArg Prod.fst reply
  have trial : (source mode).trial 1 4 "Draft" (world saved) = some (none,world true) := congrArg Prod.snd reply
  exact ⟨(guard_exact (source mode) g _).mpr rfl,
    (trial_exact (source mode) trial _).mpr rfl,
    fun r => ⟨resolved plans.1 r,resolved plans.2 r⟩⟩

def future (mode : Mode) (saved : Bool) : Set Result :=
  {r | Resolves (source mode) ["Offer"] (afterFailure mode saved) r}

/-- Both executions see exactly the same guard and complete trial reply.
Their possible publications disagree because rollback restores the saved
store before executing Offer. -/
theorem reply_alone_is_insufficient :
    ¬ Factors (serviceView .speculative) (future .speculative) := by
  apply NonTrivialFiber.not_factors
  refine ⟨false,true,(replies ..).trans (replies ..).symm,?_⟩
  intro same
  have real : readout .speculative false ∈ future .speculative false :=
    ((authored_residual ..).2.2 _).2.mpr rfl
  rw [same] at real
  have impossible := ((authored_residual .speculative true).2.2 _).2.mp real
  contradiction

/-- With immediate effects the same two histories do merge at the second
arm: both now read Written. -/
theorem immediate_forgets_saved (saved : Bool) :
    future .immediate saved = {readout .immediate true} := by
  ext r
  exact (((authored_residual .immediate saved).2.2 r).2).trans (by cases saved <;> rfl)

/-- A coarse resolver cannot rescue the collapsed two-store observation by
allowing both answers. Reflection at either original store would then
invent a publication, even though its own guard and trial are complete. -/
theorem merge_has_no_cover (coarse : Source) (view : Pattern → Pattern)
    (collapsed : view (world false) = view (world true)) :
    ¬ DispatchRelationalView.Covers (source .speculative) coarse view Set.univ {world false,world true} := by
  intro covers
  have observed (b : Bool) (out : Result) := DispatchRelationalView.results covers ["Draft","Offer"]
    (fun _ _ => trivial) (world b) (by cases b <;> simp) out
  let r := readout .speculative false
  have actual := ((authored_residual .speculative false).2.2 r).1.mpr rfl
  have found := (observed false _).mpr ⟨r,actual,rfl⟩
  rw [collapsed] at found
  obtain ⟨u,allowed,pub⟩ := (observed true _).mp found
  have exactResult := ((authored_residual .speculative true).2.2 u).1.mp allowed
  rw [exactResult] at pub
  have first := congrArg (fun x : Result => x.1) pub
  exact (by decide : (readout .speculative true).1 ≠ (readout .speculative false).1) first

def branchingModule := {authored with entry := some (["Branching"],[])}
def loadedBranch := (LanguageDef.ModuleSource.elaborate [] branchingModule).toOption
def branchingLanguage : LanguageDef := module_language_view% loadedBranch
def branch : Source := ⟨branchingLanguage,RelationEnv.empty,{},.speculative⟩

theorem branch_reads : (LanguageDef.ModuleSource.elaborate [] branchingModule).toOption = some branch.language := by
  decide +kernel

private theorem guardChoices :
    FiniteServiceReplies.collect (successors branch.env branch.language 1) branch.guardReply (fun _ => true) 2
      (branch.guardTerm "Draft" (world false)) = some [.yes,.no] := by decide_cbv

/-- Two distinct first replies from the authored branching interface. The
transaction/preview theorem still projects all outcomes of this guest. -/
theorem branching_preview (names : List String) (out : Result) :
    DispatchRelationalView.Guard branch "Draft" (world false) .yes ∧
    DispatchRelationalView.Guard branch "Draft" (world false) .no ∧
    (Resolves {branch with mode := .preview} names (world false) out ↔
      ∃ r, Resolves branch names (world false) r ∧ (r.1,world false) = out) := by
  have exactReplies := FiniteServiceReplies.answers_exact (fun _ _ pr => successors_exact pr) _ _ guardChoices
  exact ⟨(exactReplies _).mpr (by decide),(exactReplies _).mpr (by decide),
    DispatchRelationalView.preview_speculative branch names (world false) out⟩

/-- The machine is returning from the private or live trial operation.
Written appears inside its reply, and the original world is in its frame. -/
def failedReply (out : Output) (d : Derived) (saved : Pattern) : Pattern :=
  let n := out.code.layout
  let frame := n.frame (stageName d.stem "Trial" 0) 0
  .apply (n.ret d.interface.trialSort)
    [.apply d.interface.miss [world true],.apply frame [saved,.apply (n.halt d.sort) []]]

/-- Keep the phase, reply (including the written world), frame identity
and outer continuation; erase only the world saved in the trial frame. -/
def omitSaved : Pattern → Option (String × Pattern × String × Pattern)
  | .apply op [r,.apply frame [_,k]] => some (op,r,frame,k)
  | _ => none

theorem same_reply_frame (out : Output) (d : Derived) :
    omitSaved (failedReply out d (world false)) = omitSaved (failedReply out d (world true)) := rfl

def check (out : Output) (d : Derived) (saved : Bool) : Bool :=
  checkRoute (successors RelationEnv.empty out.entry.language.eraseBinderMetadata 1) (visible out d)
    48 (publish out d (readout d.declaration.mode saved)) [failedReply out d (world saved)]
    (checkpoint out d (.scan 0 (world saved)))

/-- The intermediate states really occur, and their entire visible suffix,
including any other proposed publication, is classified by the certificate. -/
theorem checked (out : Output) (d : Derived) (saved : Bool) (passed : check out d saved = true) :
    let e := Step RelationEnv.empty out.entry.language.eraseBinderMetadata
    Relation.ReflTransGen e (checkpoint out d (.scan 0 (world saved))) (failedReply out d (world saved)) ∧
    ∀ r, Relation.ReflTransGen e (failedReply out d (world saved)) (publish out d r) ↔ r = readout d.declaration.mode saved := by
  simp only [check,checkRoute] at passed
  obtain ⟨first,last,ends⟩ := by simpa only [Bool.and_eq_true] using passed
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp first
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp last
  have certify := fun (x : Pattern) (ys : List Pattern) (pr : successors RelationEnv.empty out.entry.language.eraseBinderMetadata 1 x = some ys) =>
    fun y => successors_exact pr y
  have stem := (follow_sound certify _ _ hi).2.2
  have tail := (follow_sound certify _ _ hj).2.2
  have term := DeterministicSegments.stopped_sound certify ends
  exact ⟨stem.reachable,fun r =>
    (tail.publication_iff term (DispatchRunRefinement.visible_publish out d r)).trans
      (DispatchRunRefinement.publish_injective out d).eq_iff⟩

/-- On these two reachable machine checkpoints the projected focus and
frame agree but the sets of future publications differ. -/
theorem machine_needs_saved (out : Output) (d : Derived) (mode : d.declaration.mode = .speculative)
    (accepted : ∀ b, check out d b = true) :
    ¬ Factors (fun b => omitSaved (failedReply out d (world b)))
      (fun b => {r : Result | Relation.ReflTransGen (Step RelationEnv.empty out.entry.language.eraseBinderMetadata)
          (failedReply out d (world b)) (publish out d r)}) := by
  apply NonTrivialFiber.not_factors
  refine ⟨false,true,same_reply_frame out d,?_⟩
  intro same
  let goal := readout .speculative false
  have possible := ((checked out d false (accepted false)).2 goal).mpr (by rw [mode])
  have other := (Set.ext_iff.mp same goal).mp possible
  have impossible := ((checked out d true (accepted true)).2 goal).mp other
  rw [mode] at impossible
  exact (by decide : readout .speculative false ≠ readout .speculative true) impossible

private def publicCheck (mode : Mode) : Option (Bool × Bool) := do
  let text := "(dispatch (arms \"Draft\" \"Offer\") (effects " ++ modeName mode ++ "))"
  let out ← (DerivedEvaluator.compile [] authored text []).toOption
  let .dispatch d := out.boundary | none
  return (check out d false,check out d true)

#guard publicCheck .immediate == some (true,true)
#guard publicCheck .speculative == some (true,true)
#guard publicCheck .preview == some (true,true)

end Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints
