module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatch
-- decide evaluates Nat.repr on fresh binder names
import all Init.Data.Repr
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls

/-!
# Controls from a native transition with a repeated reply

The named producer changes the world and sends two occurrences of the
same variable and patch. The ordinary typed scheduler retains both.
Materializing a different patch can instead reveal a function wrapper.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HERawGroundedInvocation (ExecuteBindings PrimitiveReply Outcome NativeOccurrence installExecution renameOccurrence renameEmission
  readValue reached_source_entry_exact)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawEquationEntry (Call)
open Spec.Eval (SelectedTypePolicy IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open RawBindingReconciliation (structural structural_renaming newlyAssigned)
open RawBindingScopeExit (Class Frame renameFrame)
open IndexedSpaceQuery (NameExtension)
open ScheduledAlternatives (SourceStep)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (view ground external)

protected def hook : GroundedValue := .custom "Executor" "publish-later"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (hook)
protected def expected : Atom := .symbol "Ticket"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (expected)
protected def invoke : Value := .expression .active [.grounded hook]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (invoke)
protected def call : Call := ⟨invoke,expected,[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (call)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",expected],[],expected,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (signature)
protected def site : Site Bool Nat := ⟨0,.head ⟨⟨[],[],.active,.grounded hook,[],expected⟩,signature⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (site)
protected def base : Environment Bool Nat where
  view _ _ := Space.empty
  services := {
    contextPayload := fun named => .custom "Space" (if named then "named" else "current")
    nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := {executable := fun value => value = .grounded hook, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (base)

protected def casts (_ : Bool) : CastReads Nat := CastReads.indexedAt (fun _ => view) 1
  ⟨"type-match"⟩ external "annotation" ground 8 ⟨8,8⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (casts)
protected def patch (name : String) (value : Value) : Frame := [newlyAssigned name value]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (patch)
protected def occurrence (name : String) : NativeOccurrence := (.var name,patch name (.symbol "ticket"))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (occurrence)
protected def word (name : String) : List NativeOccurrence := [occurrence name,occurrence name]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (word)
protected def response (name : String) : PrimitiveReply := .ok ((word name).map fun one => (one.1,some one.2))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (response)

protected def executeAt (name : String) : ExecuteBindings Bool Nat :=
  fun named before operator arguments reply after =>
    named = true ∧ before = 0 ∧ operator = hook ∧ arguments = [] ∧ reply = response name ∧ after = 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (executeAt)

protected abbrev State := Session Nat Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (State)
protected def live : List String := ["old"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (live)
protected def p : Equiv.Perm String := Equiv.swap "old" "moved-old"
protected def first : State := {ambient := 0, names := ⟨live,0⟩, parentScope := fun _ => some live, sharedScopes := [live]}
protected def second : State :=
  {ambient := 0, names := ⟨["moved-old"],11⟩, parentScope := fun _ => some ["moved-old"], sharedScopes := [["moved-old"]]}
protected def a := enterTypedEvalc base site true HELiveTypedEmissionDispatchControls.first live call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (a)
protected def b := enterTypedEvalc base site true HELiveTypedEmissionDispatchControls.second (live.map HELiveTypedEmissionDispatchControls.p) (call.rename HELiveTypedEmissionDispatchControls.p)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (b)
protected def beforeReports : List Answer := [.raw (.var "old",[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (beforeReports)
protected def otherReports : List Answer := [.raw (.var "moved-old",[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (otherReports)
protected abbrev machine (name : String) := machineInstruction (Parent := Nat) (installExecution base (executeAt name)) .ready casts 8
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (machine)

private theorem occurrence_renamed (q : Equiv.Perm String) (name : String) :
    renameOccurrence q (occurrence name) = occurrence (q name) := by
  simp [renameOccurrence,occurrence,patch,newlyAssigned,renameFrame,Class.rename]

private theorem response_renamed (q : Equiv.Perm String) (name : String) :
    (response name).rename q = response (q name) := by
  simp [PrimitiveReply.rename,renameEmission,response,word,occurrence,patch,newlyAssigned,renameFrame,Class.rename]

private theorem execute_related (q : Equiv.Perm String) (kept : q "old" = "moved-old")
    (operator : GroundedValue) (args : List Value) (reply : PrimitiveReply)
    (ran : executeAt "old" true 0 operator args reply 1) :
    executeAt "moved-old" true 0 operator (args.map (Value.rename q)) (reply.rename q) 1 := by
  obtain ⟨space,world,enabled,noArgs,recorded,advanced⟩ := ran
  refine ⟨space,world,enabled,by simp [noArgs],?_,advanced⟩
  rw [recorded,response_renamed,kept]

private theorem served (name : String) :
    (installExecution base (executeAt name)).groundedAt a.state a.lookup call 8 .materialized .emitted
      (.occurrences (word name)) 1 :=
  (reached_source_entry_exact base (executeAt name) a.state a.lookup call 8 .materialized .emitted
    (.occurrences (word name)) 1).mpr
    ⟨rfl,rfl,rfl,.active,hook,[],response name,by cbv,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by rfl⟩

private theorem clean : ¬IsErrorRel call.reduced.erase := by simp [call,HELiveTypedEmissionDispatchControls.invoke,Value.erase,IsErrorRel]

private theorem plain (name : String) (leaf : startsFunction (readValue .materialized (occurrence name).2 (occurrence name).1) = false) :
    ∀ one ∈ word name, startsFunction (readValue .materialized one.2 one.1) = false := by
  intro one member
  have same : one = occurrence name := by simpa [word] using member
  subst one
  exact leaf

theorem both_native_steps_keep_two_occurrences_and_their_reached_world :
    SourceStep (machine "old") ⟨HELiveTypedEmissionDispatchControls.first,[.ordinary (.invoke site call .typed (.named true))],beforeReports⟩
      ⟨afterGrounded a.state 1 (.occurrences (word "old")),nativePendingWord a.site a.receiver call (word "old"),beforeReports⟩ ∧
    SourceStep (machine "moved-old") ⟨HELiveTypedEmissionDispatchControls.second,[.ordinary (.invoke site (call.rename HELiveTypedEmissionDispatchControls.p) .typed (.named true))],otherReports⟩
      ⟨afterGrounded b.state 1 (.occurrences (word "moved-old")),
        nativePendingWord b.site b.receiver (call.rename HELiveTypedEmissionDispatchControls.p) (word "moved-old"),otherReports⟩ := by
  have rightNames : live.map HELiveTypedEmissionDispatchControls.p ⊆ HELiveTypedEmissionDispatchControls.second.names.used := by
    rw [show live.map HELiveTypedEmissionDispatchControls.p = HELiveTypedEmissionDispatchControls.second.names.used from by cbv]
  have profiles : ∀ q : Equiv.Perm String, RawBindingReconciliation.ProfileRenaming q
      (base.bindingProfile {HELiveTypedEmissionDispatchControls.first with ambient := 1} true) (base.bindingProfile {HELiveTypedEmissionDispatchControls.second with ambient := 1} true) :=
    structural_renaming
  have oldScopes : HELiveTypedEmissionDispatchControls.first.sharedScopes.flatten ⊆ live := by simp [HELiveTypedEmissionDispatchControls.first]
  obtain ⟨q,reached,growth,_,_,_,_,_,_,_,one,replay⟩ := paired_typed_emission_dispatch
    base (executeAt "old") (executeAt "moved-old") .ready 8 casts site site (.named true) (.named true)
    HELiveTypedEmissionDispatchControls.first HELiveTypedEmissionDispatchControls.second 1 1 call (word "old") HELiveTypedEmissionDispatchControls.p live live [] [] beforeReports otherReports clean rfl (by cbv) rfl
    (fun _ member => member) rightNames (by cbv) oldScopes
    (fun next _ _ => profiles next)
    (fun next names registered => execute_related next
      ((registered.agrees "old" (List.mem_append_left _ List.mem_cons_self)).trans (by cbv)))
    (served "old") (plain "old" (by cbv))
  have two := replay casts
  have fixed : q "old" = "moved-old" := (growth.agrees "old" (List.mem_append_left _ List.mem_cons_self)).trans (by cbv)
  have same : (word "old").map (renameOccurrence q) = word "moved-old" := by
    simp only [word,List.map_cons,List.map_nil,occurrence_renamed,fixed]
  rw [same] at two
  exact ⟨one,two⟩

def functionBody : Value := .expression .held
  [.symbol "function",.expression .active [.symbol "return",.symbol "ticket"]]

theorem the_materialized_value_not_the_unread_variable_decides_the_function_branch :
    startsFunction (readValue .raw (patch "old" functionBody) (.var "old")) = false ∧
    startsFunction (readValue .materialized (patch "old" functionBody) (.var "old")) = true :=
  ⟨by cbv,by cbv⟩

protected def range := prepareTypedRange (base.services.contextPayload true) base.rangeReturnToken HELiveTypedEmissionDispatchControls.first.names live call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (range)
private def cursor := range.cursor call (base.services.contextPayload true) HELiveTypedEmissionDispatchControls.first.sharedScopes.length
protected def demand := ReturnDemand.ofCall call call.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (demand)
protected def ticket : Value := .symbol "ticket"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (ticket)
protected def resumed : HERawRangeContinuation.Resumption :=
  ⟨⟨call.reduced,ticket,.ofAtom call.range,base.services.contextPayload true⟩,range.allocation.names.returned,base.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (resumed)
protected def layout := resumed.layout range.saved.scope range.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (layout)
protected def future := (HERawRangeContinuation.allocateCheck a.state.names layout []).binder
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (future)
protected def collisionWord : List NativeOccurrence := [occurrence future,(ticket,[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (collisionWord)
protected def beforeCheck : State := afterGrounded a.state 1 (.occurrences collisionWord)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (beforeCheck)
protected def check := prepareRangeCheck a.site resumed layout [] beforeCheck
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (check)
protected def collisionReply : PrimitiveReply := .ok [(.var future,some (patch future ticket)),(ticket,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (collisionReply)
protected def collisionExecute : ExecuteBindings Bool Nat :=
  fun named before operator arguments reply after =>
    named = true ∧ before = 0 ∧ operator = hook ∧ arguments = [] ∧ reply = collisionReply ∧ after = 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (collisionExecute)
protected def collisionEnv := installExecution base collisionExecute
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (collisionEnv)
protected abbrev collisionMachine := machineInstruction (Parent := Nat) collisionEnv .ready casts 8
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (collisionMachine)
protected abbrev Job := ExpressionCollection.Job (Work Bool Nat) Atom Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (Job)
protected def waitingSibling : Job := .ordinary (.nativeOccurrence a.site a.receiver call .materialized .emitted (occurrence future))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (waitingSibling)

private theorem collision_served :
    collisionEnv.groundedAt a.state a.lookup call 8 .materialized .emitted (.occurrences collisionWord) 1 :=
  (reached_source_entry_exact base collisionExecute a.state a.lookup call 8 .materialized .emitted
    (.occurrences collisionWord) 1).mpr
    ⟨rfl,rfl,rfl,.active,hook,[],collisionReply,by cbv,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by rfl⟩

/-- The name chosen without the packet is now reserved by its waiting
sibling. The same source path installs a check using a different name. -/
theorem the_waiting_sibling_blocks_reusing_its_name :
    Relation.ReflTransGen (SourceStep collisionMachine)
      ⟨HELiveTypedEmissionDispatchControls.first,[.ordinary (.invoke site call .typed (.named true))],beforeReports⟩
      ⟨check.2,[waitingSibling,.ordinary (.rangeCheck a.site demand check.1 [])],beforeReports⟩ ∧
    a.state.names.used.contains future = false ∧ beforeCheck.names.used.contains future = true ∧
    check.1.readback.any (fun instruction => instruction.names.contains future) = false := by
  refine ⟨?_,by cbv,by cbv,by cbv⟩
  have issue := generated_plain_grounded_word_step collisionEnv .ready casts 8 site (.named true) HELiveTypedEmissionDispatchControls.first live call
    .materialized collisionWord 1 [] beforeReports clean rfl collision_served (by cbv)
  have unwrap : SourceStep collisionMachine
      ⟨beforeCheck,[waitingSibling,.ordinary (.nativeOccurrence a.site a.receiver call .materialized .emitted (ticket,[]))],
        beforeReports⟩
      ⟨beforeCheck,[waitingSibling,.ordinary (.produced a.site a.receiver demand .emitted ticket [])],beforeReports⟩ :=
    SourceStep.pop (waiting := [waitingSibling]) (past := beforeReports)
      (ExpressionCollection.Instruction.ordinary (Instruction.nativeOccurrence (reply := (ticket,[]))))
  have resume : SourceStep collisionMachine
      ⟨beforeCheck,[waitingSibling,.ordinary (.produced a.site a.receiver demand .emitted ticket [])],beforeReports⟩
      ⟨beforeCheck,[waitingSibling,.ordinary (.functionValue a.site demand cursor ticket [])],beforeReports⟩ :=
    SourceStep.pop (waiting := [waitingSibling]) (past := beforeReports)
      (ExpressionCollection.Instruction.ordinary (Instruction.emittedValue (by simp [functionHead,ticket,Value.erase])))
  have arrives := range_receives_at_suffix (env := collisionEnv) (policy := .ready) (casts := casts) (bounds := 8)
    (site := a.site) (demand := demand) (cursor := cursor) (saved := range.saved) (address := HELiveTypedEmissionDispatchControls.first.sharedScopes.length)
    (before := beforeCheck) (value := ticket) (projected := ticket) (frame := []) (kept := []) (schedule := ⟨[],[]⟩)
    [waitingSibling] beforeReports rfl rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    (resume_range_exact.mpr ⟨resumed,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩)
  exact (((Relation.ReflTransGen.single issue).tail unwrap).tail resume).trans arrives

protected def carriedClasses : Frame :=
  [⟨["member"],"representative",some (.expression .held [.symbol "Payload",.var "contained"])⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls (carriedClasses)

theorem reservation_reaches_the_representative_and_the_stored_payload :
    let packet := Outcome.occurrences [(.symbol "result",carriedClasses)]
    let prior : Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply.Supply := ⟨["member"],9⟩
    (packet.reserve prior).used = ["member","representative","contained"] ∧ (packet.reserve prior).next = 9 :=
  ⟨by cbv,rfl⟩

#print axioms both_native_steps_keep_two_occurrences_and_their_reached_world
#print axioms the_materialized_value_not_the_unread_variable_decides_the_function_branch
#print axioms the_waiting_sibling_blocks_reusing_its_name
#print axioms reservation_reaches_the_representative_and_the_stored_payload

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatchControls
