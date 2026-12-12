module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutRenaming

@[expose] public section

/-!
# Public observation of live HE calls

A finished occurrence carries its value and classes through the
scheduler. Only the outer report observer performs the public read.
Private collectors and pending parent returns keep their own occurrences.
The public word exposes marks and optionally the logical readout at a
requested list of names, not the representation order of binding classes.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy readResult)
open HELiveRawBodies (Answer Environment Work HostAbort AbortsAt AbortedRun Instruction Opens expression machineInstruction)
open HELiveRawReturns (Session)
open HERawTypedPreparation (CastReads)
open HECanonicalReports (Presented renameReport)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Machines.ProgressObservation (observePath)

def readName (graph : RawBindingReadout.Graph) (name : String) : Value :=
  match RawBindingReadout.resolve graph ⟨[], name⟩ with
  | .value value => value
  | .missing | .cycle => .var name

def presentRaw (keys : List String) (result : HERawEquationEntry.Result) : Presented :=
  let graph := RawBindingScopeExit.graph result.2
  (RawBindingReadout.materialize graph result.1, keys.map fun key => (key, readName graph key))

theorem raw_public_value_is_a_source_read (keys : List String) (result : HERawEquationEntry.Result) :
    RawBindingReadout.Materializes (RawBindingScopeExit.graph result.2) result.1 (presentRaw keys result).1 :=
  (RawBindingReadout.materializes_iff _ _ _).mpr rfl

def present (policy : Policy) (keys : List String) : Answer → Presented
  | .raw result => presentRaw keys result
  | .ordinary result =>
    ((readResult policy result).1, keys.map fun key => (key, Value.resolve result.2.environment key))

def word (policy : Policy) (keys : List String) (occurrences : List Answer) : List Presented :=
  occurrences.map (present policy keys)

def atoms (policy : Policy) (occurrences : List Answer) : List Mettapedia.Languages.MeTTa.OSLFCore.Atom :=
  (word policy [] occurrences).map (fun report => report.1.erase)

theorem word_prefix (policy : Policy) (keys : List String) (occurrences : List Answer) (length : Nat) :
    word policy keys (occurrences.take length) = (word policy keys occurrences).take length := by
  simp [word, List.map_take]

variable {Context World Parent : Type} [DecidableEq Parent]

theorem collector_step_has_no_public_read {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {original inside received completion before reached emitted}
    (ran : machineInstruction (Parent := Parent) env policy casts bounds
      (.collect original inside received completion) before emitted reached) (keys : List String) :
    word policy keys (emitted.filterMap ScheduledAlternatives.Offer.answer?) = [] := by
  rw [ExpressionCollection.collection_is_private ran]
  rfl

/-- The observable sequence is read from the actual firing path. The
endpoint uses the raw word from that path; equality of public values need
not recover that word or its bindings. -/
theorem completed_public_word_iff (Frame : Type) (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (before reached : Session World Parent)
    (work : Work Context Parent) (keys : List String) (expected : List Presented) :
    (∃ occurrences, ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression
        (Opens policy env.dispatch) before work occurrences reached ∧ word policy keys occurrences = expected) ↔
      let machine := ScheduledAlternatives.machine Frame (machineInstruction env policy casts bounds)
      ∃ (first last : Fired machine) (path : Quiver.Path first last),
        Represents first (ScheduledAlternatives.quiescent Frame ⟨before, [.ordinary work], []⟩) ∧
        Represents last (ScheduledAlternatives.quiescent Frame ⟨reached, [], observePath (publication machine) path⟩) ∧
        word policy keys (observePath (publication machine) path) = expected := by
  dsimp only
  constructor
  · rintro ⟨occurrences, completed, viewed⟩
    obtain ⟨first, last, path, start, finish, read⟩ :=
      (HELiveRawBodies.completed_call_firings_iff Frame env policy casts bounds before reached work occurrences).mp completed
    refine ⟨first, last, path, start, ?_, ?_⟩
    · simpa only [read] using finish
    · simpa only [read] using viewed
  · rintro ⟨first, last, path, start, finish, viewed⟩
    let actual := observePath (publication (ScheduledAlternatives.machine Frame
      (machineInstruction env policy casts bounds))) path
    refine ⟨actual, ?_, viewed⟩
    exact (HELiveRawBodies.completed_call_firings_iff Frame env policy casts bounds before reached work actual).mpr
      ⟨first, last, path, start, finish, rfl⟩

/-- An aborted prefix is not a returned word, even if the prefix is
empty or all its earlier occurrences were successes. -/
inductive RunObservation where
  | completed (reports : List Presented)
  | aborted (fault : HostAbort) (published : List Presented)

def ObservesSource (env : Environment Context World) (policy : Policy) (casts : Context → CastReads World) (bounds : Nat)
    (before reached : Session World Parent) (work : Work Context Parent) (keys : List String) : RunObservation → Prop
  | .completed expected =>
    ∃ occurrences, ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression
      (Opens policy env.dispatch) before work occurrences reached ∧ word policy keys occurrences = expected
  | .aborted fault published =>
    ∃ occurrences, AbortedRun env policy casts bounds before work reached fault occurrences ∧ word policy keys occurrences = published

def ObservesFiring (Frame : Type) (env : Environment Context World) (policy : Policy) (casts : Context → CastReads World) (bounds : Nat)
    (before reached : Session World Parent) (work : Work Context Parent) (keys : List String) (outcome : RunObservation) : Prop :=
  let machine := ScheduledAlternatives.machine Frame (machineInstruction env policy casts bounds)
  match outcome with
  | .completed expected =>
    ∃ (first last : Fired machine) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Frame ⟨before,[.ordinary work],[]⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Frame ⟨reached,[],observePath (publication machine) path⟩) ∧
      word policy keys (observePath (publication machine) path) = expected
  | .aborted fault published =>
    ∃ older active, ∃ (first last : Fired machine) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Frame ⟨before,[.ordinary work],[]⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Frame ⟨reached,older ++ [active],observePath (publication machine) path⟩) ∧
      AbortsAt env reached active fault ∧ word policy keys (observePath (publication machine) path) = published

theorem public_execution_iff (Frame : Type) (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (before reached : Session World Parent)
    (work : Work Context Parent) (keys : List String) (outcome : RunObservation) :
    ObservesSource env policy casts bounds before reached work keys outcome ↔
      ObservesFiring Frame env policy casts bounds before reached work keys outcome := by
  cases outcome with
  | completed expected => exact completed_public_word_iff Frame env policy casts bounds before reached work keys expected
  | aborted fault published =>
    constructor
    · rintro ⟨occurrences,aborted,viewed⟩
      obtain ⟨older,active,first,last,path,origin,stop,observed,fails⟩ :=
        (HELiveRawBodies.aborted_firing_iff Frame env policy casts bounds before work reached fault occurrences).mp aborted
      refine ⟨older,active,first,last,path,origin,?_,fails,?_⟩
      · simpa only [observed] using stop
      · simpa only [observed] using viewed
    · rintro ⟨older,active,first,last,path,origin,stop,fails,viewed⟩
      let occurrences := observePath (publication (ScheduledAlternatives.machine Frame
        (machineInstruction env policy casts bounds))) path
      exact ⟨occurrences,(HELiveRawBodies.aborted_firing_iff Frame env policy casts bounds before work reached fault occurrences).mpr
        ⟨older,active,first,last,path,origin,stop,rfl,fails⟩,viewed⟩

#print axioms public_execution_iff

def RenamedRaw (names : Equiv.Perm String) (before after_ : HERawEquationEntry.Result) : Prop :=
  after_.1 = before.1.rename names ∧
    RawBindingReadout.RenamesLookups names (RawBindingScopeExit.graph before.2) (RawBindingScopeExit.graph after_.2)

theorem readName_renames (names : Equiv.Perm String) {first second : RawBindingReadout.Graph}
    (related : RawBindingReadout.RenamesLookups names first second) (key : String) :
    readName second (names key) = (readName first key).rename names := by
  have read := RawBindingReadout.resolve_renames_reply names related ⟨[], key⟩
  simp only [RawBindingReadout.Request.rename, List.map_nil] at read
  unfold readName
  rw [read]
  cases RawBindingReadout.resolve first ⟨[], key⟩ <;> simp [RawBindingReadout.Reply.rename]

theorem presentRaw_renames (names : Equiv.Perm String) (keys : List String)
    {before after_ : HERawEquationEntry.Result} (related : RenamedRaw names before after_) :
    presentRaw (keys.map names) after_ = renameReport names (presentRaw keys before) := by
  apply Prod.ext
  · simpa only [presentRaw, renameReport, related.1] using
      RawBindingReadout.materialize_renames_value names related.2 before.1
  · simp only [presentRaw, renameReport, Value.renameEnvironment, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro key _
    exact Prod.ext rfl (readName_renames names related.2 key)

inductive RenamedAnswer (names : Equiv.Perm String) : Answer → Answer → Prop where
  | raw {before after_} : RenamedRaw names before after_ → RenamedAnswer names (.raw before) (.raw after_)
  | ordinary (result : Spec.Eval.Completed.Result) :
      RenamedAnswer names (.ordinary result) (.ordinary (result.rename names))

theorem present_renames (policy : Policy) (names : Equiv.Perm String) (keys : List String)
    {before after_ : Answer} (related : RenamedAnswer names before after_) :
    present policy (keys.map names) after_ = renameReport names (present policy keys before) := by
  cases related with
  | raw relation => exact presentRaw_renames names keys relation
  | ordinary result =>
    apply Prod.ext
    · have observed := congrArg (fun item : Spec.Eval.Completed.Result => item.1)
        (Spec.Eval.Completed.readResult_rename names policy result)
      simpa only [present, renameReport, Spec.Eval.Completed.Result.rename_fst] using observed
    · simp only [present, Spec.Eval.Completed.Result.rename_snd, Spec.Eval.Completed.Frame.rename_environment,
        renameReport, Value.renameEnvironment, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro key _
      exact Prod.ext rfl (Value.resolve_renameEnvironment names result.2.environment key)

theorem word_renames (policy : Policy) (names : Equiv.Perm String) (keys : List String)
    {before after_ : List Answer} (related : List.Forall₂ (RenamedAnswer names) before after_) :
    word policy (keys.map names) after_ = (word policy keys before).map (renameReport names) := by
  induction related with
  | nil => rfl
  | cons first _ later =>
    simp only [word, List.map_cons, present_renames policy names keys first]
    exact congrArg (List.cons (renameReport names (present policy keys _))) later

/-- The ordinal book follows the entire public word, irrespective of how
successive answers carried their bindings. -/
def canonicalWord (policy : Policy) (authored keys : List String) (occurrences : List Answer) :
    List (List HECanonicalReports.Report) :=
  HECanonicalReports.canonicalize authored ((word policy keys occurrences).map fun report => [report])

theorem coherent_word_gets_the_same_ordinals (policy : Policy) (authored keys : List String)
    (names : Equiv.Perm String) (fixed : MachineReports.UpToRenaming.Fixes (↑authored.toFinset : Set String) names)
    {before after_ : List Answer} (related : List.Forall₂ (RenamedAnswer names) before after_) :
    canonicalWord policy authored (keys.map names) after_ = canonicalWord policy authored keys before := by
  unfold canonicalWord
  rw [word_renames policy names keys related]
  have batches := HECanonicalReports.canonicalize_rename authored names fixed
    ((word policy keys before).map fun report => [report])
  simpa only [List.map_map, Function.comp_def, List.map_cons, List.map_nil] using batches

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

end
