import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatch
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls

/-!
# Controls from a native transition with a repeated reply

The named producer changes the world and sends two occurrences of the
same variable and patch. The ordinary typed scheduler retains both.
Materializing a different patch can instead reveal a function wrapper.
-/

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
open private view ground external from Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls

private def hook : GroundedValue := .custom "Executor" "publish-later"
private def expected : Atom := .symbol "Ticket"
private def invoke : Value := .expression .active [.grounded hook]
private def call : Call := ⟨invoke,expected,[],[],[]⟩
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",expected],[],expected,rfl⟩
private def site : Site Bool Nat := ⟨0,.head ⟨⟨[],[],.active,.grounded hook,[],expected⟩,signature⟩,false,[],[],none,none⟩
private def base : Environment Bool Nat where
  view _ _ := Space.empty
  services := {
    contextPayload := fun named => .custom "Space" (if named then "named" else "current")
    nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := {executable := fun value => value = .grounded hook, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => structural

private def casts (_ : Bool) : CastReads Nat := CastReads.indexedAt (fun _ => view) 1
  ⟨"type-match"⟩ external "annotation" ground 8 ⟨8,8⟩
private def patch (name : String) (value : Value) : Frame := [newlyAssigned name value]
private def occurrence (name : String) : NativeOccurrence := (.var name,patch name (.symbol "ticket"))
private def word (name : String) : List NativeOccurrence := [occurrence name,occurrence name]
private def response (name : String) : PrimitiveReply := .ok ((word name).map fun one => (one.1,some one.2))

private def executeAt (name : String) : ExecuteBindings Bool Nat :=
  fun named before operator arguments reply after =>
    named = true ∧ before = 0 ∧ operator = hook ∧ arguments = [] ∧ reply = response name ∧ after = 1

private abbrev State := Session Nat Nat
private def live : List String := ["old"]
private def p : Equiv.Perm String := Equiv.swap "old" "moved-old"
private def first : State := {ambient := 0, names := ⟨live,0⟩, parentScope := fun _ => some live, sharedScopes := [live]}
private def second : State :=
  {ambient := 0, names := ⟨["moved-old"],11⟩, parentScope := fun _ => some ["moved-old"], sharedScopes := [["moved-old"]]}
private def a := enterTypedEvalc base site true first live call
private def b := enterTypedEvalc base site true second (live.map p) (call.rename p)
private def beforeReports : List Answer := [.raw (.var "old",[])]
private def otherReports : List Answer := [.raw (.var "moved-old",[])]
private abbrev machine (name : String) := machineInstruction (Parent := Nat) (installExecution base (executeAt name)) .ready casts 8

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

private theorem clean : ¬IsErrorRel call.reduced.erase := by simp [call,invoke,Value.erase,IsErrorRel]

private theorem plain (name : String) (leaf : startsFunction (readValue .materialized (occurrence name).2 (occurrence name).1) = false) :
    ∀ one ∈ word name, startsFunction (readValue .materialized one.2 one.1) = false := by
  intro one member
  have same : one = occurrence name := by simpa [word] using member
  subst one
  exact leaf

theorem both_native_steps_keep_two_occurrences_and_their_reached_world :
    SourceStep (machine "old") ⟨first,[.ordinary (.invoke site call .typed (.named true))],beforeReports⟩
      ⟨afterGrounded a.state 1 (.occurrences (word "old")),nativePendingWord a.site a.receiver call (word "old"),beforeReports⟩ ∧
    SourceStep (machine "moved-old") ⟨second,[.ordinary (.invoke site (call.rename p) .typed (.named true))],otherReports⟩
      ⟨afterGrounded b.state 1 (.occurrences (word "moved-old")),
        nativePendingWord b.site b.receiver (call.rename p) (word "moved-old"),otherReports⟩ := by
  have rightNames : live.map p ⊆ second.names.used := by
    rw [show live.map p = second.names.used from by cbv]
    exact fun _ mem => mem
  have profiles : ∀ q : Equiv.Perm String, RawBindingReconciliation.ProfileRenaming q
      (base.bindingProfile {first with ambient := 1} true) (base.bindingProfile {second with ambient := 1} true) :=
    structural_renaming
  have oldScopes : first.sharedScopes.flatten ⊆ live := by simp [first]
  obtain ⟨q,reached,growth,_,_,_,_,_,_,_,one,replay⟩ := paired_typed_emission_dispatch
    base (executeAt "old") (executeAt "moved-old") .ready 8 casts site site (.named true) (.named true)
    first second 1 1 call (word "old") p live live [] [] beforeReports otherReports clean rfl (by cbv) rfl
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

private def functionBody : Value := .expression .held
  [.symbol "function",.expression .active [.symbol "return",.symbol "ticket"]]

theorem the_materialized_value_not_the_unread_variable_decides_the_function_branch :
    startsFunction (readValue .raw (patch "old" functionBody) (.var "old")) = false ∧
    startsFunction (readValue .materialized (patch "old" functionBody) (.var "old")) = true :=
  ⟨by cbv,by cbv⟩

private def range := prepareTypedRange (base.services.contextPayload true) base.rangeReturnToken first.names live call
private def cursor := range.cursor call (base.services.contextPayload true) first.sharedScopes.length
private def demand := ReturnDemand.ofCall call call.range
private def ticket : Value := .symbol "ticket"
private def resumed : HERawRangeContinuation.Resumption :=
  ⟨⟨call.reduced,ticket,.ofAtom call.range,base.services.contextPayload true⟩,range.allocation.names.returned,base.rangeReturnToken⟩
private def layout := resumed.layout range.saved.scope range.saved.scope
private def future := (HERawRangeContinuation.allocateCheck a.state.names layout []).binder
private def collisionWord : List NativeOccurrence := [occurrence future,(ticket,[])]
private def beforeCheck : State := afterGrounded a.state 1 (.occurrences collisionWord)
private def check := prepareRangeCheck a.site resumed layout [] beforeCheck
private def collisionReply : PrimitiveReply := .ok [(.var future,some (patch future ticket)),(ticket,none)]
private def collisionExecute : ExecuteBindings Bool Nat :=
  fun named before operator arguments reply after =>
    named = true ∧ before = 0 ∧ operator = hook ∧ arguments = [] ∧ reply = collisionReply ∧ after = 1
private def collisionEnv := installExecution base collisionExecute
private abbrev collisionMachine := machineInstruction (Parent := Nat) collisionEnv .ready casts 8
private abbrev Job := ExpressionCollection.Job (Work Bool Nat) Atom Answer
private def waitingSibling : Job := .ordinary (.nativeOccurrence a.site a.receiver call .materialized .emitted (occurrence future))

private theorem collision_served :
    collisionEnv.groundedAt a.state a.lookup call 8 .materialized .emitted (.occurrences collisionWord) 1 :=
  (reached_source_entry_exact base collisionExecute a.state a.lookup call 8 .materialized .emitted
    (.occurrences collisionWord) 1).mpr
    ⟨rfl,rfl,rfl,.active,hook,[],collisionReply,by cbv,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by rfl⟩

/-- The name chosen without the packet is now reserved by its waiting
sibling. The same source path installs a check using a different name. -/
theorem the_waiting_sibling_blocks_reusing_its_name :
    Relation.ReflTransGen (SourceStep collisionMachine)
      ⟨first,[.ordinary (.invoke site call .typed (.named true))],beforeReports⟩
      ⟨check.2,[waitingSibling,.ordinary (.rangeCheck a.site demand check.1 [])],beforeReports⟩ ∧
    a.state.names.used.contains future = false ∧ beforeCheck.names.used.contains future = true ∧
    check.1.readback.any (fun instruction => instruction.names.contains future) = false := by
  refine ⟨?_,by cbv,by cbv,by cbv⟩
  have issue := generated_plain_grounded_word_step collisionEnv .ready casts 8 site (.named true) first live call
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
    (site := a.site) (demand := demand) (cursor := cursor) (saved := range.saved) (address := first.sharedScopes.length)
    (before := beforeCheck) (value := ticket) (projected := ticket) (frame := []) (kept := []) (schedule := ⟨[],[]⟩)
    [waitingSibling] beforeReports rfl rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    (resume_range_exact.mpr ⟨resumed,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩)
  exact (((Relation.ReflTransGen.single issue).tail unwrap).tail resume).trans arrives

private def carriedClasses : Frame :=
  [⟨["member"],"representative",some (.expression .held [.symbol "Payload",.var "contained"])⟩]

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
