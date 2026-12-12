module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives

@[expose] public section

/-!
# HE's scheduled raw returns

A cast issues pending occurrences. The return resolves its parent when it
is popped, not when the cast issues it. The shared session carries the
current world, private-name supply, and parent scopes; a pending alternative
instead carries its own logical bindings. A reached scope transfer keeps
the names of a departed chain in the parent of its installed continuation.

At a return with no retained classes the ordinary framed continuation can
resume without conversion of binding representations. A nonempty raw frame
is not discarded to make that transition available.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Rel)
open Spec.Eval.Completed (Result Frame Policy WorldEnvironment)
open RecursiveTasks.Contextual (Control Continuation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HERawTypedPreparation (ReturnTo Returned CastReads)
open ScheduledAlternatives (Offer)

variable {World Parent Context : Type}

structure Session (World Parent : Type) where
  ambient : World
  names : TypeReadSupply.Supply
  parentScope : Parent → Option (List String)
  snapshots : RawBindingSnapshots.Store := []
  snapshotAccess : Option HERawSnapshotRestore.Access := none
  sharedScopes : HERawFunctionFrames.SharedScopes := []
  /-- The depth of an enclosing source frame, when the external
  continuation supplies it. For a generated range this is the saved
  `metta_call` invocation, not the active evalc or the agenda length. -/
  parentSourceDepth : Parent → Option Nat := fun _ => none

/-- Local class operations use the profile at their reached history.
An absent choice of grounded semantics is not a failed comparison. -/
def Session.bindingProfile (state : Session World Parent) : Option RawBindingReconciliation.Profile :=
  state.snapshotAccess.map fun access =>
    access.profile.atSnapshots access.compareGround state.snapshots access.equalityDepth

def Session.inherit [DecidableEq Parent] (before : Session World Parent) (parent : Parent)
    (retained : List String) : Session World Parent :=
  {before with parentScope := fun address =>
    (before.parentScope address).map fun outer => if address = parent then outer ++ retained else outer}

@[simp] theorem Session.inherit_here [DecidableEq Parent] (before : Session World Parent)
    (parent : Parent) (retained : List String) :
    (before.inherit parent retained).parentScope parent = (before.parentScope parent).map (· ++ retained) := by
  simp [Session.inherit]

theorem Session.inherit_elsewhere [DecidableEq Parent] (before : Session World Parent)
    {parent other : Parent} (different : other ≠ parent) (retained : List String) :
    (before.inherit parent retained).parentScope other = before.parentScope other := by
  simp [Session.inherit, different]

structure Site (Context Parent : Type) where
  parent : Parent
  target : ReturnTo
  label : Context
  continuation : List Continuation
  localScope : List String := []
  typingContext : Option Context := none
  /-- The scope copied into an installed source handler. With no copy,
  visibility is read at the ordinary parent address. -/
  savedScope : Option (List String) := none

/-- Ordinary typed calls and type reads use this space. A primitive
that reads the interpreter's current space instead still uses `label`. -/
def Site.typeContext (site : Site Context Parent) : Context :=
  site.typingContext.getD site.label

def Site.withTypeContext (site : Site Context Parent) (context : Context) : Site Context Parent :=
  {site with typingContext := some context}

/-- An enclosed demand keeps its own saved names but still consults the
live parent on every return. Its scope does not modify a sibling. -/
def Site.retaining (site : Site Context Parent) (names : List String) : Site Context Parent :=
  {site with localScope := site.localScope ++ names}

def Site.withSavedScope (site : Site Context Parent) (names : List String) : Site Context Parent :=
  {site with savedScope := some names, localScope := []}

def Site.baseScope (site : Site Context Parent) (world : Session World Parent) : Option (List String) :=
  match site.savedScope with
  | none => world.parentScope site.parent
  | some names => some names

def Site.visible (site : Site Context Parent) (world : Session World Parent) : Option (List String) :=
  match site.localScope with
  | [] => site.baseScope world
  | names@(_ :: _) => (site.baseScope world).map (· ++ names)

theorem Site.visible_eq (site : Site Context Parent) (world : Session World Parent) :
    site.visible world = (site.baseScope world).map (· ++ site.localScope) := by
  cases local_ : site.localScope <;> simp [visible, local_]

theorem Site.retaining_extends_visibility (site : Site Context Parent) (world : Session World Parent)
    (names : List String) : (site.retaining names).visible world = (site.visible world).map (· ++ names) := by
  simp only [visible_eq, retaining, baseScope, Option.map_map, Function.comp_def, List.append_assoc]

@[simp] theorem Site.visible_with_saved_scope (site : Site Context Parent) (world : Session World Parent)
    (names : List String) : (site.withSavedScope names).visible world = some names := rfl

theorem Site.typed_scope_preserves_current_and_parent (site : Site Context Parent)
    (context : Context) (before : Session World Parent) :
    (site.withTypeContext context).label = site.label ∧
      (site.withTypeContext context).typeContext = context ∧
      (site.withTypeContext context).visible before = site.visible before :=
  ⟨rfl,rfl,rfl⟩

inductive Work (Context Parent : Type) where
  | cast (site : Site Context Parent) (record : Bindings)
  | returnToParent (site : Site Context Parent) (raw : HEPullRawCast.Result)
  | resumeParent (site : Site Context Parent) (after : Returned)
  | installedChain (parent : Parent) (retained : List String) (installed : Work Context Parent)
  | ordinary (label : Context) (control : Control Context) (stack : List Continuation)

def castOffers (site : Site Context Parent) (word : List HEPullRawCast.Result) : List (Offer (Work Context Parent) Result) :=
  word.map (fun raw => .pending (.returnToParent site raw))

abbrev ordinary (env : WorldEnvironment Context World) (policy : Policy) (label : Context) :=
  heWorldMachine env.view env.services env.dispatch env.lookup policy label env.arguments

inductive Instruction [DecidableEq Parent] (env : WorldEnvironment Context World) (policy : Policy)
    (reads : Context → CastReads World) : ScheduledAlternatives.Instruction (Session World Parent) (Work Context Parent) Result where
  | cast {site record before visible reached word} :
      site.visible before = some visible →
      Rel policy.reentry (site.target.requestAt record visible).original.status
        (site.target.requestAt record visible).original.erase (site.target.requestAt record visible).expected .cast →
      (reads site.typeContext).ReadAt before.ambient site.target visible record before.names reached word →
      Instruction env policy reads (.cast site record) before (castOffers site word) {before with names := reached}
  | scopeExit {site raw before visible after} :
      site.visible before = some visible → site.target.ExitsAt visible raw after →
      Instruction env policy reads (.returnToParent site raw) before [.pending (.resumeParent site after)] before
  | resumeEmpty {site after before} :
      site.typeContext = site.label →
      after.frame = [] →
      Instruction env policy reads (.resumeParent site after) before
        [.pending (.ordinary site.label (.returning [(after.value,Frame.empty)]) site.continuation)] before
  | inherit {parent retained installed before visible} :
      before.parentScope parent = some visible →
      Instruction env policy reads (.installedChain parent retained installed) before
        [.pending installed] (before.inherit parent retained)
  | ordinaryMove {label control frames before reached destination remaining} :
      (ordinary env policy label).transition before.ambient (control,frames) reached (destination,remaining) →
      Instruction env policy reads (.ordinary label control frames) before
        [.pending (.ordinary label destination remaining)] {before with ambient := reached}
  | ordinaryReport {label control destination before answer} :
      (ordinary env policy label).publish control = some (answer,destination) →
      Instruction env policy reads (.ordinary label control []) before
        [.finished answer,.pending (.ordinary label destination [])] before
  | ordinaryDone {label before} : Instruction env policy reads (.ordinary label (.returning []) []) before [] before

theorem pop_cast_returns (site : Site Context Parent) (word : List HEPullRawCast.Result) (waiting : List (Work Context Parent)) :
    ((castOffers site word).filterMap Offer.work?).reverse ++ waiting =
      word.reverse.map (Work.returnToParent site) ++ waiting := by
  have pending : (castOffers site word).filterMap Offer.work? = word.map (Work.returnToParent site) := by
    induction word with
    | nil => rfl
    | cons raw rest ih =>
      change (Offer.pending (Work.returnToParent site raw) :: castOffers site rest).filterMap Offer.work? = _
      simp only [List.filterMap_cons, Offer.work?, List.map_cons, ih]
  rw [pending, List.map_reverse]

variable [DecidableEq Parent]

theorem scope_exit_exact {env : WorldEnvironment Context World} {policy : Policy} {reads : Context → CastReads World}
    {site : Site Context Parent} {raw : HEPullRawCast.Result} {before reached : Session World Parent}
    {word : List (Offer (Work Context Parent) Result)} :
    Instruction env policy reads (.returnToParent site raw) before word reached ↔
      reached = before ∧ ∃ visible after, site.visible before = some visible ∧
        site.target.ExitsAt visible raw after ∧ word = [.pending (.resumeParent site after)] := by
  constructor
  · intro rule
    cases rule with
    | scopeExit live exposed => exact ⟨rfl,_,_,live,exposed,rfl⟩
  · rintro ⟨rfl,_,_,live,exposed,rfl⟩
    exact .scopeExit live exposed

theorem missing_base_scope_cannot_return {env : WorldEnvironment Context World} {policy : Policy} {reads : Context → CastReads World}
    {site : Site Context Parent} {raw : HEPullRawCast.Result} {before reached : Session World Parent}
    {word : List (Offer (Work Context Parent) Result)} (missing : site.baseScope before = none) :
    ¬ Instruction env policy reads (.returnToParent site raw) before word reached := by
  rintro rule
  obtain ⟨_, _, _, live, _, _⟩ := scope_exit_exact.mp rule
  rw [site.visible_eq, missing] at live
  cases live

theorem cannot_discard_retained_frame {env : WorldEnvironment Context World} {policy : Policy} {reads : Context → CastReads World}
    {site : Site Context Parent} {after : Returned} {before reached : Session World Parent}
    {word : List (Offer (Work Context Parent) Result)} (stillLive : after.frame ≠ []) :
    ¬ Instruction env policy reads (.resumeParent site after) before word reached := by
  intro bypass
  cases bypass with
  | resumeEmpty _ erased => exact stillLive erased

theorem cannot_discard_typing_context {env : WorldEnvironment Context World} {policy : Policy}
    {reads : Context → CastReads World} {site : Site Context Parent} {after : Returned}
    {before reached : Session World Parent} {word : List (Offer (Work Context Parent) Result)}
    (separate : site.typeContext ≠ site.label) :
    ¬ Instruction env policy reads (.resumeParent site after) before word reached := by
  intro moved
  cases moved with
  | resumeEmpty same _ => exact separate same

theorem visible_binding_survives {target : ReturnTo} {visible : List String} {raw : HEPullRawCast.Result}
    {after : Returned} {name : String} {slot : RawBindingReadout.Slot}
    (seen : (RawBindingReadout.ofRecord raw.2).lookup name = some slot)
    (visibleNow : name ∈ visible) (returned : target.ExitsAt visible raw after) :
    name ∈ RawBindingScopeExit.names after.frame := by
  obtain ⟨classes,schedule,value,kept,shape,exited,rfl⟩ := returned
  rw [shape.reads name] at seen
  obtain ⟨earlier,later,layout,_⟩ := List.lookup_eq_some_iff.mp seen
  have inGraph : (name,slot) ∈ RawBindingScopeExit.graph classes := by rw [layout]; simp
  obtain ⟨group,found,inGroup⟩ := List.mem_flatMap.mp inGraph
  obtain ⟨member,belongs,same⟩ := List.mem_map.mp inGroup
  have eqNames : member = name := congrArg Prod.fst same
  have inNames : name ∈ RawBindingScopeExit.names classes :=
    List.mem_flatMap.mpr ⟨group,found,by rwa [← eqNames]⟩
  exact (exited.visible_members shape.distinct name).mpr ⟨inNames,List.contains_iff_mem.mpr visibleNow⟩

def ordinaryAt (waiting : List (Work Context Parent)) (label : Context) (enclosing : Session World Parent)
    (state : Config World (Control Context) Continuation Result) :
    ScheduledAlternatives.Source (Session World Parent) (Work Context Parent) Result :=
  ⟨{enclosing with ambient := state.world}, waiting ++ [.ordinary label state.control state.stack], state.emitted⟩

/-- A live ordinary continuation uses its original HE transition relation.
The new schedule changes neither its stack operations nor its world effects. -/
theorem ordinary_step_lifts {env : WorldEnvironment Context World} {policy : Policy} {reads : Context → CastReads World}
    (waiting : List (Work Context Parent)) (label : Context) (enclosing : Session World Parent)
    {before reached : Config World (Control Context) Continuation Result}
    (ran : (ordinary env policy label).Step before reached) :
    ScheduledAlternatives.SourceStep (Instruction env policy reads)
      (ordinaryAt waiting label enclosing before) (ordinaryAt waiting label enclosing reached) := by
  cases ran with
  | internal moved => exact ScheduledAlternatives.SourceStep.pop (Instruction.ordinaryMove moved)
  | publish emitted => exact ScheduledAlternatives.SourceStep.pop (Instruction.ordinaryReport emitted)

theorem ordinary_run_lifts {env : WorldEnvironment Context World} {policy : Policy} {reads : Context → CastReads World}
    (waiting : List (Work Context Parent)) (label : Context) (enclosing : Session World Parent)
    {before reached : Config World (Control Context) Continuation Result}
    (ran : Relation.ReflTransGen (ordinary env policy label).Step before reached) :
    Relation.ReflTransGen (ScheduledAlternatives.SourceStep (Instruction env policy reads))
      (ordinaryAt waiting label enclosing before) (ordinaryAt waiting label enclosing reached) :=
  Relation.ReflTransGen.lift (ordinaryAt waiting label enclosing)
    (fun _ _ move => ordinary_step_lifts waiting label enclosing move) _ _ ran

#print axioms Session.inherit_here
#print axioms Session.inherit_elsewhere
#print axioms Site.retaining_extends_visibility
#print axioms Site.typed_scope_preserves_current_and_parent
#print axioms pop_cast_returns
#print axioms scope_exit_exact
#print axioms missing_base_scope_cannot_return
#print axioms cannot_discard_retained_frame
#print axioms cannot_discard_typing_context
#print axioms visible_binding_survives
#print axioms ordinary_step_lifts
#print axioms ordinary_run_lifts

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns

end
