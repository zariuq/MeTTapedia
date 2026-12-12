module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedReceiverSymbolRange
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedReplyCoordinates
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveIndexedRangeAgenda

/-!
# Ordered symbolic replies to an already installed typed call

The ordered word can carry materialized native emissions or equation
hits. The receiver belongs to the invocation, while each reply has
its own binding frame. A later cast may grow the name map without
changing the receiver, previously published reports, or waiting jobs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawRangeContinuation (rangeMettaDepth names_map_agrees)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported word supported_raw_agenda_replay)
open IndexedSpaceQuery (NameExtension OutputCoordinates)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda)
open TypeReadSupply (Supply)

abbrev CheckedEmission (checked : String → Prop) :=
  {item : EmittedReply // ∃ subject, item.value = .symbol subject ∧ checked subject}

def checkedEmissionCoordinates (checked : String → Prop) : OutputCoordinates (CheckedEmission checked) where
  support entry := entry.1.support
  rename p entry := ⟨entry.1.rename p, by
    obtain ⟨subject,symbolic,allowed⟩ := entry.2
    refine ⟨subject,?_,allowed⟩
    simp only [entry.1.value_renamed,symbolic,Value.rename_symbol]⟩
  agrees _ _ _ entry known same := Subtype.ext (entry.1.rename_agrees known same)

def ChecksSymbol (policy : Policy) (maximum : Nat) (parentDepth : Option Nat)
    (call : Call) (space : GroundedValue) (symbol : String) : Prop :=
  let args := symbolicReturnArgs call space symbol
  args.shortcut = none ∧
    HERawInvocationSyntax.mettaEntryAction policy.reentry args.received.status args.received.erase args.range.erase = .cast ∧
    HERawStackDepth.atInstruction maximum (parentDepth.map rangeMettaDepth) true args.mettaInstruction = .enter

structure TypedReplyWorlds {Context Parent World : Type} (left right : Site Context Parent)
    (leftWorld rightWorld : World) (parentDepth : Option Nat) (entry : TypedReplyEntry) (space token : GroundedValue)
    (otherCall : Call) (otherReceiver : Receiver) (p : Equiv.Perm String) (live : List String)
    (first second : Session World Parent) : Prop where
  worlds : RangeCastWorlds left right leftWorld rightWorld p live first second
  leftDepth : first.parentSourceDepth left.parent = parentDepth
  rightDepth : second.parentSourceDepth right.parent = parentDepth
  scopes : second.sharedScopes = first.sharedScopes.map (List.map p)
  scopeKnown : first.sharedScopes.flatten ⊆ live
  entryKnown : entry.support space token ⊆ live
  callAligned : otherCall = entry.call.rename p
  receiverAligned : otherReceiver = (entry.receiver space token).rename p

theorem TypedReplyWorlds.with_names {Context Parent World : Type} {left right : Site Context Parent}
    {leftWorld rightWorld : World} {parentDepth : Option Nat} {entry : TypedReplyEntry} {space token : GroundedValue}
    {otherCall : Call} {otherReceiver : Receiver} {p q : Equiv.Perm String} {live reached : List String}
    {first second : Session World Parent} {issued otherIssued : Supply}
    (state : TypedReplyWorlds left right leftWorld rightWorld parentDepth entry space token otherCall otherReceiver p live first second)
    (growth : NameExtension p live q reached) (leftUsed : reached ⊆ issued.used) (rightUsed : reached.map q ⊆ otherIssued.used) :
    TypedReplyWorlds left right leftWorld rightWorld parentDepth entry space token otherCall otherReceiver q reached
      {first with names := issued} {second with names := otherIssued} := by
  have same (name : String) (member : name ∈ live) : p name = q name := (growth.agrees name member).symm
  refine ⟨⟨state.worlds.leftAmbient,state.worlds.rightAmbient,?_,?_,leftUsed,rightUsed⟩,
    state.leftDepth,state.rightDepth,?_,?_,?_,?_,?_⟩
  · exact state.worlds.caller.trans (visible_word_renaming_agrees (left.visible first) state.worlds.callerKnown same)
  · exact fun _ found => growth.keeps (state.worlds.callerKnown found)
  · refine state.scopes.trans ?_
    apply List.map_congr_left
    intro scope found
    exact names_map_agrees (fun _ known => state.scopeKnown (List.mem_flatten.mpr ⟨scope,found,known⟩)) same
  · exact fun _ found => growth.keeps (state.scopeKnown found)
  · exact fun _ found => growth.keeps (state.entryKnown found)
  · exact state.callAligned.trans (entry.call.rename_agrees
      (fun _ known => state.entryKnown (entry.call_supported space token known)) same)
  · exact state.receiverAligned.trans (prepared_receiver_agrees space token entry.supply entry.visible entry.call entry.address p q
      (fun name member => same name (state.entryKnown member)))

variable {Context Parent World : Type} [DecidableEq Parent]

/-- Replay from the reached reply word, after either producer has finished
dispatch. Each step opens the same installed range receiver with the
reply's own frame. The right-hand call and receiver are the ones already
queued there; the induction never reinstalls them. -/
theorem emitted_symbol_agenda_related {env : Environment Context World} {policy : Policy} {bounds : Nat}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (left right : Site Context Parent) (leftWorld rightWorld : World)
    (parentDepth : Option Nat) (entry : TypedReplyEntry) (otherCall : Call) (otherReceiver : Receiver)
    (sameSpace : env.services.contextPayload left.typeContext = env.services.contextPayload right.typeContext)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext leftWorld) (view right.typeContext rightWorld))
    (entries : List (CheckedEmission (ChecksSymbol policy env.maxStackDepth parentDepth entry.call
      (env.services.contextPayload left.typeContext)))) (p : Equiv.Perm String) (live keys : List String)
    {first second last : Session World Parent} {reports : List Answer}
    (keyKnown : keys ⊆ live) (waiting : entries.flatMap (fun entry => entry.1.support) ⊆ live)
    (initial : TypedReplyWorlds left right leftWorld rightWorld parentDepth entry
      (env.services.contextPayload left.typeContext) env.rangeReturnToken otherCall otherReceiver p live first second) :
    let space := env.services.contextPayload left.typeContext
    let checked := ChecksSymbol policy env.maxStackDepth parentDepth entry.call space
    let leftJob := fun item : CheckedEmission checked => item.1.job left entry.call (entry.receiver space env.rangeReturnToken)
    let rightJob := fun item : CheckedEmission checked => item.1.job right otherCall otherReceiver
    let leftCasts := fun context => CastReads.indexedAt (view context) leftWorld object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) rightWorld object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    EvalAgenda (machineInstruction env policy leftCasts bounds) first (entries.map leftJob) reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : Session World Parent),
      NameExtension p live q reached ∧
      TypedReplyWorlds left right leftWorld rightWorld parentDepth entry space env.rangeReturnToken
        otherCall otherReceiver q reached last otherLast ∧ RawWordSupported reached reports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (machineInstruction env policy (rightCasts depth) bounds) second
        ((entries.map ((checkedEmissionCoordinates checked).rename p)).map rightJob) replies otherLast ∧
        word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro ran
  let space := env.services.contextPayload left.typeContext
  let checked := ChecksSymbol policy env.maxStackDepth parentDepth entry.call space
  refine supported_raw_agenda_replay policy keys (checkedEmissionCoordinates checked)
    (fun item => item.1.job left entry.call (entry.receiver space env.rangeReturnToken))
    (fun item => item.1.job right otherCall otherReceiver)
    (TypedReplyWorlds left right leftWorld rightWorld parentDepth entry space env.rangeReturnToken otherCall otherReceiver)
    _ _ entries ?_ p live keyKnown waiting initial ran
  intro start names a b reached item reports _ state _ completed
  obtain ⟨subject,symbolic,shortcut,casts,guard⟩ := item.2
  have available : HEImportedRawTypes.RelatedViews (view left.typeContext a.ambient) (view right.typeContext b.ambient) := by
    simpa only [state.worlds.leftAmbient,state.worlds.rightAmbient] using views
  have arrived := (EmittedReply.symbol_job_iff symbolic).mp completed
  have entered : EvalWork (machineInstruction env policy
      (fun context => CastReads.indexedAt (view context) a.ambient object external base ground probes limits) bounds)
      a (.ordinary (receiveProduced left (ReturnDemand.ofCall entry.call entry.call.range) (.symbol subject) item.1.frame
        (entry.receiver space env.rangeReturnToken))) reports reached := by
    simpa only [state.worlds.leftAmbient] using arrived
  obtain ⟨next,retained,required,issued,otherIssued,growth,leftUsed,rightUsed,final,supported,replay⟩ :=
    completed_installed_symbol_receiver_related (env := env) (first := a) (second := b)
      view object external base otherBase ground probes limits start names left right entry.call entry.supply entry.visible
      entry.address (ReturnDemand.ofCall entry.call entry.call.range) (ReturnDemand.ofCall otherCall otherCall.range)
      subject item.1.frame available sameSpace (state.leftDepth.trans state.rightDepth.symm) state.scopes
      state.worlds.leftNames state.worlds.rightNames state.worlds.caller state.worlds.callerKnown
      (fun _ known => state.entryKnown (entry.call_supported space env.rangeReturnToken known)) shortcut casts
      (by simpa only [state.leftDepth] using guard) entered
  refine ⟨next,retained,required,{b with names := otherIssued},growth,?_,supported,?_⟩
  · rw [final]
    exact state.with_names growth leftUsed rightUsed
  · intro depth enough
    obtain ⟨replies,returned,agrees⟩ := replay depth enough
    have moved : (item.1.rename start).value = .symbol subject := by
      simp only [EmittedReply.value_renamed,symbolic,Value.rename_symbol]
    refine ⟨replies,(EmittedReply.symbol_job_iff moved).mpr ?_,agrees⟩
    simpa only [state.worlds.rightAmbient,state.receiverAligned,EmittedReply.frame_renamed,TypedReplyEntry.receiver]
      using returned

#print axioms TypedReplyWorlds.with_names
#print axioms emitted_symbol_agenda_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
