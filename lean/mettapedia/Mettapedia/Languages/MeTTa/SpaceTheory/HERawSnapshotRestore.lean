module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
public import Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots

/-!
# Restoring HE binding snapshots using the reached classes

The whole packet is read before any alternative is offered. For each
occurrence, merge its stored frame on the left of the current caller,
then discard looping results. A successful return includes the stored
atom itself, not the result of reading that atom through the merged frame.
The caller's subsequent continuation owns any scope exit or readout.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value Status)
open RawBindingScopeExit (Frame)
open RawBindingSnapshots (Result Store ReadsPacket readPacket read_packet_iff)
open RawBindingReconciliation (Profile Query Request Reply ask evaluate queryCovered traverseWord collectWords looping)

def accept (value : Value) (frame : Frame) : Option Result :=
  if looping frame then none else some (value,frame)

def prepare (caller : Frame) (rows : List Result) : Query (Option (List Result)) :=
  traverseWord rows (fun source => map (Option.map (List.filterMap (accept source.1)))
    (ask (.merge source.2 caller)))

theorem prepare_word (read : Request → Reply) (caller : Frame) (rows : List Result) :
    (run read (prepare caller rows)).answer = collectWords rows (fun source =>
      (read (.merge source.2 caller)).map (List.filterMap (accept source.1))) := by
  rw [prepare,RawBindingReconciliation.run_traverse_word]
  simp only [run_map,ask,run]

inductive Outcome where
  | malformed
  | ready (word : List Result)

/-- `none` indicates an unfinished comparison. Failed decoding is not
an empty successful result, and a well-formed empty packet needs no reads. -/
def restore (profile : Profile) (depth : Nat) (store : Store) (caller : Frame) (packed : Value) : Option Outcome :=
  match readPacket store packed with
  | none => some .malformed
  | some rows =>
    let query := prepare caller rows
    if queryCovered profile depth query then (run (evaluate profile depth) query).answer.map Outcome.ready
    else none

/-- The packet read and every nested grounded comparison use the same
reached snapshot history. The traversal and non-snapshot grounded
semantics remain properties of the selected HE profile. -/
def restoreAt (profile : Profile) (compareGround : RawBindingSnapshots.Equality.GroundDecision)
    (mergeDepth equalityDepth : Nat) (store : Store) (caller : Frame) (packed : Value) : Option Outcome :=
  restore (profile.atSnapshots compareGround store equalityDepth) mergeDepth store caller packed

theorem ready_iff (profile : Profile) (depth : Nat) (store : Store) (caller : Frame) (packed : Value)
    (word : List Result) : restore profile depth store caller packed = some (.ready word) ↔
      ∃ input, ReadsPacket store packed input ∧ queryCovered profile depth (prepare caller input) = true ∧
        collectWords input (fun source => (evaluate profile depth (.merge source.2 caller)).map
          (List.filterMap (accept source.1))) = some word := by
  constructor
  · intro ready
    cases decoded : readPacket store packed with
    | none => simp [restore,decoded] at ready
    | some rows =>
      simp only [restore,decoded] at ready
      split at ready
      · rename_i license
        obtain ⟨emitted,replayed,same⟩ := Option.map_eq_some_iff.mp ready
        exact ⟨rows,(read_packet_iff ..).mp decoded,license,
          (prepare_word ..).symm.trans (replayed.trans (congrArg some (Outcome.ready.inj same)))⟩
      · simp at ready
  · rintro ⟨input,read,license,replay⟩
    simp [restore,(read_packet_iff ..).mpr read,license,prepare_word,replay]

theorem malformed_iff (profile : Profile) (depth : Nat) (store : Store) (caller : Frame) (packed : Value) :
    restore profile depth store caller packed = some .malformed ↔ ¬ ∃ rows, ReadsPacket store packed rows := by
  cases decoded : readPacket store packed with
  | none => simp [restore,← read_packet_iff,decoded]
  | some rows =>
    have valid : ∃ rows, ReadsPacket store packed rows := ⟨rows,(read_packet_iff ..).mp decoded⟩
    simp only [restore,decoded,valid,not_true_eq_false]
    split
    · cases (run (evaluate profile depth) (prepare caller rows)).answer <;> simp
    · simp

theorem publication_requires_every_merge {profile : Profile} {depth : Nat} {store : Store} {caller : Frame}
    {packed : Value} {word : List Result} (ready : restore profile depth store caller packed = some (.ready word)) :
    ∃ input, ReadsPacket store packed input ∧
      ∀ source ∈ input, ∃ merged, evaluate profile depth (.merge source.2 caller) = some merged := by
  obtain ⟨input,loaded,_,read⟩ := (ready_iff ..).mp ready
  refine ⟨input,loaded,?_⟩
  intro source member
  obtain ⟨_,completed⟩ := RawBindingReconciliation.every_collected_word_completed read source member
  obtain ⟨merged,compared,_⟩ := Option.map_eq_some_iff.mp completed
  exact ⟨merged,compared⟩

theorem published_value_is_unread {profile : Profile} {depth : Nat} {store : Store} {caller : Frame}
    {packed : Value} {word : List Result} (ready : restore profile depth store caller packed = some (.ready word))
    {reply : Result} (occurs : reply ∈ word) : ∃ rows, ReadsPacket store packed rows ∧
      ∃ source ∈ rows, reply.1 = source.1 ∧ looping reply.2 = false ∧
        ∃ merged, evaluate profile depth (.merge source.2 caller) = some merged ∧ reply.2 ∈ merged := by
  obtain ⟨rows,read,_,word⟩ := (ready_iff ..).mp ready
  obtain ⟨source,stored,emitted,mark,location⟩ := RawBindingReconciliation.collected_word_occurs word occurs
  obtain ⟨merged,obtained,rfl⟩ := Option.map_eq_some_iff.mp mark
  obtain ⟨frame,generated,sent⟩ := List.mem_filterMap.mp location
  cases cycle : looping frame with
  | true => simp [accept,cycle] at sent
  | false =>
    have result : (source.1,frame) = reply := by simpa [accept,cycle] using sent
    subst reply
    exact ⟨rows,read,source,stored,rfl,cycle,merged,obtained,generated⟩

theorem ready_stable {profile : Profile} {depth : Nat} {store : Store} {caller : Frame}
    {packed : Value} {word : List Result} (ready : restore profile depth store caller packed = some (.ready word))
    (extra : Nat) : restore profile (depth + extra) store caller packed = some (.ready word) := by
  obtain ⟨rows,read,license,seen⟩ := (ready_iff ..).mp ready
  have more := RawBindingReconciliation.query_covered_later profile depth extra (prepare caller rows) license
  have replay := RawBindingReconciliation.query_replay profile depth extra (prepare caller rows) license
  simp [restore,(read_packet_iff ..).mpr read,more,replay,prepare_word,seen]

theorem captured_word_restores (profile : Profile) (depth : Nat) (store : Store) (caller : Frame)
    (observed : List Result)
    (license : queryCovered profile depth (prepare caller (RawBindingSnapshots.survivors observed)) = true) :
    let captured := RawBindingSnapshots.capture store observed
    restore profile depth captured.2 caller captured.1 =
      (collectWords (RawBindingSnapshots.survivors observed) (fun source =>
        (evaluate profile depth (.merge source.2 caller)).map (List.filterMap (accept source.1)))).map Outcome.ready := by
  dsimp only
  simp [restore,RawBindingSnapshots.read_capture,license,prepare_word]

/-- The explicitly selected reading of opaque values. The renderer is
only used to formulate the diagnostic, and reads the same history. -/
structure Access where
  profile : Profile
  compareGround : RawBindingSnapshots.Equality.GroundDecision
  equalityDepth : Nat
  display : Store → Value → Option String

def Recognizes (input : Value) : Prop :=
  ∃ status args, input = .expression status (.symbol "superpose-bind" :: args)

theorem Recognizes.embedded {input : Value} (entered : Recognizes input) :
    Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  obtain ⟨_,_,rfl⟩ := entered
  simp [Value.erase,Spec.Eval.Minimal.embeddedInstruction]

def disassemble : Value → Option (List Value)
  | .expression _ (.symbol "superpose-bind" :: args) => some args
  | _ => none

theorem disassemble_exact (input : Value) (args : List Value) : disassemble input = some args ↔
    ∃ status, input = .expression status (.symbol "superpose-bind" :: args) := by
  constructor
  · intro reading
    cases input with
    | symbol _ | var _ | grounded _ => cases reading
    | expression status children =>
      cases children with
      | nil => cases reading
      | cons head tail =>
        cases head with
        | var _ | grounded _ | expression _ _ => cases reading
        | symbol name =>
          by_cases isHead : name = "superpose-bind"
          · subst name
            have same : tail = args := Option.some.inj reading
            exact ⟨status,by rw [same]⟩
          · simp [disassemble,isHead] at reading
  · rintro ⟨_,rfl⟩
    rfl

def inspect (access : Access) (depth : Nat) (store : Store) (caller : Frame) : List Value → Option Outcome
  | [packet] => restoreAt access.profile access.compareGround depth access.equalityDepth store caller packet
  | _ => some .malformed

def Invalid (store : Store) (args : List Value) : Prop :=
  ¬ ∃ packet word, args = [packet] ∧ ReadsPacket store packet word

theorem inspect_malformed_iff (access : Access) (depth : Nat) (store : Store) (caller : Frame)
    (args : List Value) : inspect access depth store caller args = some .malformed ↔ Invalid store args := by
  rcases args with _ | ⟨first,_ | ⟨second,rest⟩⟩
  · simp [inspect,Invalid]
  · simp [inspect,Invalid,restoreAt,malformed_iff]
  · simp [inspect,Invalid]

def malformedMessage (displayed : String) : String :=
  "expected: (superpose-bind (: <collapsed> Expression)), where <collapsed> is a list of (<atom> <bindings>) pairs, found: " ++ displayed

/-- The actual input, including its annotations, is the error subject. -/
def malformedValue (input : Value) (displayed : String) : Value :=
  .expression .active [.symbol "Error",input,.symbol (malformedMessage displayed)]

/-- This is a completed primitive result word, before either publication
or a parent's normal scope exit. No prefix is returned on an open read. -/
def readCall (access : Access) (depth : Nat) (store : Store) (caller : Frame) (input : Value) : Option (List Result) :=
  (disassemble input).bind fun args =>
    (inspect access depth store caller args).bind fun
      | .ready word => some word
      | .malformed => (access.display store input).map fun shown => [(malformedValue input shown,caller)]

theorem completed_call_exact {access : Access} {depth : Nat} {store : Store} {caller : Frame}
    {input : Value} {word : List Result} : readCall access depth store caller input = some word ↔
      ∃ status args, input = .expression status (.symbol "superpose-bind" :: args) ∧
        ((∃ packet, args = [packet] ∧ restoreAt access.profile access.compareGround depth access.equalityDepth
            store caller packet = some (.ready word)) ∨
          (Invalid store args ∧ ∃ displayed, access.display store input = some displayed ∧
            word = [(malformedValue input displayed,caller)])) := by
  constructor
  · intro read
    obtain ⟨args,parsed,inspected⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨status,shape⟩ := (disassemble_exact ..).mp parsed
    obtain ⟨verdict,done,offered⟩ := Option.bind_eq_some_iff.mp inspected
    refine ⟨status,args,shape,?_⟩
    cases verdict with
    | malformed =>
      obtain ⟨displayed,available,same⟩ := Option.map_eq_some_iff.mp offered
      exact .inr ⟨(inspect_malformed_iff ..).mp done,displayed,available,same.symm⟩
    | ready result =>
      have same : result = word := Option.some.inj offered
      subst result
      rcases args with _ | ⟨first,_ | ⟨second,later⟩⟩
      · cases done
      · exact .inl ⟨first,rfl,done⟩
      · cases done
  · rintro ⟨status,args,shape,ready | ⟨invalid,displayed,available,rfl⟩⟩
    · obtain ⟨packet,rfl,ready⟩ := ready
      simp [readCall,shape,disassemble,inspect,ready]
    · have verdict := (inspect_malformed_iff access depth store caller args).mpr invalid
      have known := (disassemble_exact input args).mpr ⟨status,shape⟩
      simp [readCall,known,verdict,available]

theorem completed_call_recognized {access : Access} {depth : Nat} {store : Store} {caller : Frame}
    {input : Value} {word : List Result} (done : readCall access depth store caller input = some word) :
    Recognizes input := by
  obtain ⟨status,args,shape,_⟩ := completed_call_exact.mp done
  exact ⟨status,args,shape⟩

theorem incomplete_packet_does_not_return {access : Access} {depth : Nat} {store : Store} {caller : Frame}
    {status : Status} {packet : Value} (waiting : restoreAt access.profile access.compareGround depth
      access.equalityDepth store caller packet = none) :
    readCall access depth store caller (.expression status [.symbol "superpose-bind",packet]) = none := by
  simp [readCall,disassemble,inspect,waiting]

#print axioms prepare_word
#print axioms ready_iff
#print axioms malformed_iff
#print axioms publication_requires_every_merge
#print axioms published_value_is_unread
#print axioms ready_stable
#print axioms captured_word_restores
#print axioms Recognizes.embedded
#print axioms disassemble_exact
#print axioms inspect_malformed_iff
#print axioms completed_call_exact
#print axioms incomplete_packet_does_not_return

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore
