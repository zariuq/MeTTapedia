module

public import Mettapedia.GSLT.Compilation.DispatchStageProtocol
public import Mettapedia.GSLT.Compilation.DispatchPublicStages
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# Binding the dispatch store to a live occurrence

The generated stage retains a saved world while its service is running.
A recognized trial reply licenses an update at the policy's publication
boundary. The update uses a captured owner, revision and dependency epoch.
An unchanged logical world can still belong to a newer capture.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DispatchLiveWorld

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open DispatchSourceResolution (Result Resolves Source)
open DispatchStageMachine (State Move distinct wire)
open GuardedResolution.DispatchMachine (Mode)

def world : State → Pattern
  | .scan _ saved | .guard_ _ saved _ | .trial _ saved _ => saved
  | .done_ outcome => outcome.2

/-- Recognizing a reply and exposing its store are separate events. -/
def write (s : Source) : State → Option Pattern
  | .trial _ _ term =>
    match s.trialReply term with
    | none => none
    | some (none, written) => if s.mode = .immediate then some written else none
    | some (some _, written) => if s.mode = .preview then none else some written
  | _ => none

theorem move_world {s : Source} {arms : List String} {x y : State}
    (move : Move s arms x y) : (write s x).getD (world x) = world y := by
  cases x with
  | done_ result => exact False.elim move
  | scan i saved =>
    cases arm : arms[i]? with
    | none =>
      have finished : i = arms.length ∧ y = .done_ (.exhausted, saved) := by
        simpa [Move, arm] using move
      simp [write, world, finished.2]
    | some name =>
      have enters : y = .guard_ i saved (s.guardTerm name saved) := by
        simpa [Move, arm] using move
      simp [write, world, enters]
  | guard_ i saved term =>
    obtain ⟨name, _, reply⟩ := move
    cases observed : s.guardReply term with
    | none =>
      obtain ⟨_, _, rfl⟩ := (by simpa [observed] using reply :
        ∃ v, Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step s.env s.language term v ∧
          y = .guard_ i saved v)
      rfl
    | some verdict =>
      have returns : y = DispatchStageMachine.guardReturn s i name saved verdict := by
        simpa [observed] using reply
      cases verdict <;> simp [write, world, returns, DispatchStageMachine.guardReturn]
  | trial i saved term =>
    obtain ⟨name, _, reply⟩ := move
    cases observed : s.trialReply term with
    | none =>
      obtain ⟨_, _, rfl⟩ := (by simpa [observed] using reply :
        ∃ v, Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step s.env s.language term v ∧
          y = .trial i saved v)
      simp [write, world, observed]
    | some result =>
      have returns : y = DispatchStageMachine.trialReturn s i name saved result := by
        simpa [observed] using reply
      rcases result with ⟨answer, written⟩
      cases answer <;> cases mode : s.mode <;>
        simp [write, world, observed, returns, mode, DispatchStageMachine.trialReturn,
          Mode.isolation, Mode.afterSuccess, GuardedResolution.Isolation.afterFailure]

@[ext] structure Capture where
  owner : Nat
  revision : Nat
  dependencies : Nat
  value : Pattern
  deriving DecidableEq

def Capture.applyWrite (current : Capture) (revision : Nat) : Option Pattern → Capture
  | none => current
  | some written => {current with revision := revision, value := written}

/-- An acknowledged control move reads the captured live store and either
keeps it or publishes the new world. A no-write acknowledgement still
requires the saved capture to be current. Publication may advance the
physical revision by more than one. -/
def commit (s : Source) (x : State) (saved current : Capture) (revision : Nat) : Option Capture :=
  if saved = current ∧ saved.value = world x ∧
      (write s x = none ∨ current.revision < revision) then
    some (current.applyWrite revision (write s x))
  else none

theorem commit_exact {s : Source} {arms : List String} {x y : State}
    (move : Move s arms x y) (saved current result : Capture) (revision : Nat) :
    commit s x saved current revision = some result ↔
      (saved = current ∧ saved.value = world x ∧ (write s x = none ∨ current.revision < revision)) ∧
      result.owner = current.owner ∧ result.dependencies = current.dependencies ∧
      result.revision = (if (write s x).isSome then revision else current.revision) ∧
      result.value = world y := by
  by_cases allowed : saved = current ∧ saved.value = world x ∧
      (write s x = none ∨ current.revision < revision)
  · rw [commit, ite_eq_left allowed]
    let updated := current.applyWrite revision (write s x)
    have old : current.value = world x := (congrArg Capture.value allowed.1).symm.trans allowed.2.1
    have value : updated.value = world y := by
      have exposed := move_world move
      cases written : write s x <;> simpa [updated, Capture.applyWrite, written, old] using exposed
    have owner : updated.owner = current.owner := by
      cases written : write s x <;> simp [updated, Capture.applyWrite, written]
    have dependencies : updated.dependencies = current.dependencies := by
      cases written : write s x <;> simp [updated, Capture.applyWrite, written]
    have rev : updated.revision = (if (write s x).isSome then revision else current.revision) := by
      cases written : write s x <;> simp [updated, Capture.applyWrite, written]
    constructor
    · intro ok
      have equal : updated = result := Option.some.inj ok
      subst result
      exact ⟨allowed, owner, dependencies, rev, value⟩
    · rintro ⟨_, sameOwner, sameDependencies, sameRevision, sameWorld⟩
      apply congrArg some
      exact Capture.ext (owner.trans sameOwner.symm) (rev.trans sameRevision.symm)
        (dependencies.trans sameDependencies.symm)
        (value.trans sameWorld.symm)
  · rw [commit, ite_eq_right allowed]
    constructor
    · intro impossible
      cases impossible
    · intro resultFacts
      exact False.elim (allowed resultFacts.1)

/-- The compiler's control inventory authorizes the same publication.
The host cannot acknowledge an arbitrary proposed successor. -/
theorem emitted_commit (s : Source) (arms : List String) (distinct_ : distinct s.interface)
    (stem : String) (start : State) (target : Pattern) (saved current result : Capture) (revision : Nat)
    (fired : ∃ rule ∈ AuthoredDispatchMachine.controlInventory
        (AuthoredDispatchMachine.RegisterNames.forLanguage s.language) stem s.interface
        ⟨s.mode, arms⟩,
      EvaluationMachineLowering.Administration.Fires rule (wire stem start) target)
    (published : commit s start saved current revision = some result) :
    ∃ next, Move s arms start next ∧ target = wire stem next ∧
      saved = current ∧ result.value = world next := by
  obtain ⟨next, control, encoded⟩ :=
    (DispatchStageMachine.control_exact stem s arms start target).mp fired
  have move := DispatchStageMachine.control_move s distinct_ arms start next control
  have committed := (commit_exact move saved current result revision).mp published
  exact ⟨next, move, encoded, committed.1.1, committed.2.2.2.2⟩

theorem changed_revision {s : Source} {x : State} {saved current : Capture}
    (changed : saved.revision ≠ current.revision) (revision : Nat) :
    commit s x saved current revision = none := by
  have stale : saved ≠ current := fun same => changed (congrArg Capture.revision same)
  simp [commit, stale]

theorem changed_dependencies {s : Source} {x : State} {saved current : Capture}
    (changed : saved.dependencies ≠ current.dependencies) (revision : Nat) :
    commit s x saved current revision = none := by
  have stale : saved ≠ current := fun same => changed (congrArg Capture.dependencies same)
  simp [commit, stale]

/-- Recreating the same world cannot recover the authority of an earlier
capture. Owner, dependency epoch and payload alone lose this distinction. -/
theorem revision_needed (s : Source) (x : State) (saved : Capture) (reflects : saved.value = world x) :
    ¬ Core.NonFactorization.Factors (fun c : Capture => (c.owner, c.dependencies, c.value))
      (fun c => (commit s x saved c (c.revision + 1)).isSome) := by
  let replaced := {saved with revision := saved.revision + 1}
  have stale : saved.revision ≠ replaced.revision := by
    change saved.revision ≠ saved.revision + 1
    omega
  apply Core.NonFactorization.NonTrivialFiber.not_factors
  refine ⟨saved, replaced, rfl, ?_⟩
  have staleCommit := changed_revision (s := s) (x := x) stale (replaced.revision + 1)
  change (commit s x saved saved (saved.revision + 1)).isSome ≠
    (commit s x saved replaced (replaced.revision + 1)).isSome
  rw [staleCommit]
  simp [commit, reflects]

def LiveMove (s : Source) (arms : List String) (x y : State × Capture) : Prop :=
  Move s arms x.1 y.1 ∧ ∃ revision, commit s x.1 x.2 x.2 revision = some y.2

/-- Readback uses the revision in the returned capture. The unobserved
reservation for a read-only publication is unnecessary. -/
theorem commit_readback {s : Source} {x : State} {saved current result : Capture}
    {revision : Nat} (accepted : commit s x saved current revision = some result) :
    commit s x saved current result.revision = some result := by
  by_cases allowed : saved = current ∧ saved.value = world x ∧
      (write s x = none ∨ current.revision < revision)
  · have updated : current.applyWrite revision (write s x) = result :=
      Option.some.inj (by simpa only [commit, ite_eq_left allowed] using accepted)
    cases effect : write s x with
    | none =>
      have safe : saved = current ∧ saved.value = world x ∧
          (write s x = none ∨ current.revision < result.revision) :=
        ⟨allowed.1, allowed.2.1, .inl effect⟩
      rw [commit, ite_eq_left safe]
      exact congrArg some (by simpa [Capture.applyWrite, effect] using updated)
    | some value =>
      have sameRevision : result.revision = revision := by
        simpa [Capture.applyWrite, effect] using (congrArg Capture.revision updated).symm
      simpa only [sameRevision] using accepted
  · simp [commit, allowed] at accepted

def checkReceipt (s : Source) (x : State) (before current after : Capture) : Bool :=
  decide (commit s x before current after.revision = some after)

theorem live_move_iff_receipt {s : Source} {arms : List String} {x y : State}
    {before after : Capture} :
    LiveMove s arms (x, before) (y, after) ↔
      Move s arms x y ∧ checkReceipt s x before before after = true := by
  constructor
  · rintro ⟨step, _, committed⟩
    exact ⟨step, decide_eq_true (commit_readback committed)⟩
  · rintro ⟨step, checked⟩
    exact ⟨step, after.revision, of_decide_eq_true checked⟩

/-- In a chain, the consumer checks the actual live capture against the
receipt it was given. A new revision cannot reuse that receipt. -/
theorem receipt_requires_capture {s : Source} {arms : List String} {x y : State}
    {before current after : Capture} (step : Move s arms x y)
    (checked : checkReceipt s x before current after = true) :
    current = before ∧ after.value = world y := by
  have facts := (commit_exact step before current after after.revision).mp
    (of_decide_eq_true checked)
  exact ⟨facts.1.1.symm, facts.2.2.2.2⟩

theorem receipt_refuses_new_revision {s : Source} {x : State} {before current after : Capture}
    (changed : before.revision ≠ current.revision) :
    checkReceipt s x before current after = false := by
  simp [checkReceipt, changed_revision changed]

/-- In the absence of external writes, finite source executions and live
executions reach the same control states and worlds. The physical revisions
may vary while the owner and dependencies stay fixed. -/
theorem live_reach {s : Source} {arms : List String} {x y : State} {current : Capture}
    (initial : current.value = world x) :
    (∃ result, Relation.ReflTransGen (LiveMove s arms) (x, current) (y, result) ∧
      result.value = world y ∧ result.owner = current.owner ∧
      result.dependencies = current.dependencies) ↔
    Relation.ReflTransGen (Move s arms) x y := by
  constructor
  · rintro ⟨result, path, _, _, _⟩
    exact Relation.ReflTransGen.lift (fun (p : State × Capture) => p.1)
      (fun a b (edge : LiveMove s arms a b) => edge.1) (x, current) (y, result) path
  · intro path
    induction path with
    | refl => exact ⟨current, .refl, initial, rfl, rfl⟩
    | @tail before after _ edge ih =>
      obtain ⟨observed, history, aligned, owner, dependencies⟩ := ih
      let revision := observed.revision + 1
      let result := observed.applyWrite revision (write s before)
      have updated : commit s before observed observed revision = some result := by
        simp [commit, result, aligned, revision]
      have exactUpdate := (commit_exact edge observed observed result revision).mp updated
      exact ⟨result, history.tail ⟨edge, revision, updated⟩, exactUpdate.2.2.2.2,
        exactUpdate.2.1.trans owner, exactUpdate.2.2.1.trans dependencies⟩

def Publishes (s : Source) (arms : List String) (current : Capture) (r : Result) : Prop :=
    ∃ result, Relation.ReflTransGen (LiveMove s arms)
      (.scan 0 current.value, current) (.done_ r, result) ∧
      result.value = r.2 ∧ result.owner = current.owner ∧
      result.dependencies = current.dependencies

theorem live_publication (s : Source) (arms : List String) (current : Capture) (r : Result) :
    Publishes s arms current r ↔ Resolves s arms current.value r :=
  (live_reach (x := .scan 0 current.value) (y := .done_ r) rfl).trans
    (DispatchStageMachine.reach_iff s arms arms 0 current.value r List.drop_zero (Nat.zero_le _))

/-- The public compiled observer classifies the same publications as the
live transition model. A bounded refusal excludes a live publication. -/
theorem compiled_publication {lib : ModuleProgram.Library} {src : LanguageDef.ModuleSource.Module}
    {text : String} {supply : List String} {f : AuthoredDispatchMachine.Interface}
    {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    (b : DispatchPublicStages.Prepared lib src text supply f policy)
    (current : Capture) (r : Result) (accepted : b.accepts current.value r = true) :
    let publishes := Publishes (DispatchRunRefinement.guest b.dispatch RelationEnv.empty)
      b.dispatch.declaration.arms current r
    ((∃ depth fuel,
      b.out.target.reach RelationEnv.empty [] (b.start current.value) (b.goal r) fuel depth = .yes) ↔
      publishes) ∧
    (∀ fuel depth,
      b.out.target.reach RelationEnv.empty [] (b.start current.value) (b.goal r) fuel depth = .no →
      ¬ publishes) := by
  have compiled := b.reach_iff current.value r accepted
  have live := live_publication (DispatchRunRefinement.guest b.dispatch RelationEnv.empty)
    b.dispatch.declaration.arms current r
  exact ⟨compiled.1.trans live.symm, fun fuel depth denied ack => compiled.2 fuel depth denied (live.mp ack)⟩

end Mettapedia.GSLT.Compilation.DispatchLiveWorld
